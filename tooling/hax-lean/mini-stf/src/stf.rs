// CAMBIADO: ya no hace falta `HashSet` -- el conteo de datos distintos va con
// dos loops. `HashMap` se queda: `root_to_slot` lo sigue usando, y solo con
// `get` e `insert`, que no llevan closures.
use std::collections::HashMap;

// CAMBIADO: los tipos vienen de este crate en vez de `ethlambda_types`.
use crate::tipos::{
    AggregatedAttestations, AggregationBits, AttestationData, Block, BlockHeader, Checkpoint,
    H256, HashTreeRoot as _, JustificationRoots, JustificationValidators, ShortRoot, State,
    HISTORICAL_ROOTS_LIMIT, MAX_ATTESTATIONS_DATA,
};
// CAMBIADO: `tracing` y `metrics` son stubs sin efecto, definidos en este crate.
use crate::stubs::{info_stub as info, warn_stub as warn};
// CAMBIADO: `justifications` dejo de ser un HashMap. Ver src/mapa.rs.
use crate::mapa::MapaVotos;
use crate::{justified_slots_ops, stubs::metrics};

// QUITADO: `pub mod beacon;` (otra cadena de bloques, 47.160 lineas, no es la STF
// de lean) y las declaraciones de `justified_slots_ops` y `metrics`, que en este
// crate viven en la raiz.

#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("target slot {target_slot} is in the past (current is {current_slot})")]
    StateSlotIsNewer { target_slot: u64, current_slot: u64 },
    #[error("advanced state slot {state_slot} is different from block slot {block_slot}")]
    SlotMismatch { state_slot: u64, block_slot: u64 },
    #[error("parent slot {parent_slot} is newer than block slot {block_slot}")]
    ParentSlotIsNewer { parent_slot: u64, block_slot: u64 },
    #[error("invalid proposer: expected {expected}, found {found}")]
    InvalidProposer { expected: u64, found: u64 },
    #[error("parent root mismatch: expected {expected}, found {found}")]
    InvalidParent { expected: H256, found: H256 },
    #[error("no validators in state")]
    NoValidators,
    #[error("state root mismatch: expected {expected}, computed {computed}")]
    StateRootMismatch { expected: H256, computed: H256 },
    #[error("slot gap {gap} would exceed historical roots limit (current: {current}, max: {max})")]
    SlotGapTooLarge {
        gap: u64,
        current: usize,
        max: usize,
    },
    #[error("zero hash found in justifications_roots")]
    ZeroHashInJustificationRoots,
    #[error(
        "justification vote list length {actual} does not equal tracked-root count times validator count {expected}"
    )]
    JustificationVotesLengthMismatch { expected: usize, actual: usize },
    #[error("aggregated attestation has no participants")]
    EmptyAggregationBits,
    #[error("aggregation bit set at index {index} beyond validator count {validator_count}")]
    AggregationBitsOutOfBounds {
        index: usize,
        validator_count: usize,
    },
    #[error(
        "justified slot {slot} is outside the tracked range (finalized_boundary={finalized_slot}, tracked_length={tracked_length})"
    )]
    JustifiedSlotOutOfRange {
        slot: u64,
        finalized_slot: u64,
        tracked_length: usize,
    },
    #[error("block carries {count} distinct AttestationData entries; maximum is {max}")]
    TooManyAttestationData { count: usize, max: usize },
}

/// Transition the given pre-state to the block's post-state.
///
/// Similar to the spec's `State.state_transition`: https://github.com/leanEthereum/leanSpec/blob/bf0f606a75095cf1853529bc770516b1464d9716/src/lean_spec/subspecs/containers/state/state.py#L569
pub fn state_transition(state: &mut State, block: &Block) -> Result<(), Error> {
    let _timing = metrics::time_state_transition();

    process_slots(state, block.slot)?;
    process_block(state, block)?;

    // Uncomment for debugging state transitions
    // std::fs::write(
    //     &format!("block_slot_{}.ssz", state.slot),
    //     block.as_ssz_bytes(),
    // )
    // .unwrap();
    // std::fs::write(
    //     &format!("post_state_slot_{}.ssz", state.slot),
    //     state.as_ssz_bytes(),
    // )
    // .unwrap();

    let computed_state_root = state.hash_tree_root();
    if block.state_root != computed_state_root {
        return Err(Error::StateRootMismatch {
            expected: block.state_root,
            computed: computed_state_root,
        });
    }
    Ok(())
}

/// Advance the state through empty slots up to, but not including, target_slot.
///
/// The spec (`state.py` process_slots) iterates slot-by-slot in a while loop.
/// We jump directly to target_slot instead, which is equivalent because:
///
/// 1. The state root is only cached on the first iteration (when state_root == ZERO).
///    After that, subsequent iterations only increment the slot counter.
/// 2. The hash is computed from the same state in both approaches: slot = current,
///    state_root = ZERO (the check happens before the slot assignment).
/// 3. No other state fields are modified in the spec's loop body.
///
/// If the spec ever adds per-slot side effects, this must be revisited.
pub fn process_slots(state: &mut State, target_slot: u64) -> Result<(), Error> {
    let _timing = metrics::time_slots_processing();

    if state.slot >= target_slot {
        return Err(Error::StateSlotIsNewer {
            target_slot,
            current_slot: state.slot,
        });
    }
    if state.latest_block_header.state_root == H256::ZERO {
        state.latest_block_header.state_root = state.hash_tree_root();
    }
    let slots_processed = target_slot - state.slot;
    state.slot = target_slot;
    metrics::inc_slots_processed(slots_processed);
    Ok(())
}

/// Apply full block processing including header and body.
pub fn process_block(state: &mut State, block: &Block) -> Result<(), Error> {
    let _timing = metrics::time_block_processing();

    process_block_header(state, block)?;
    process_attestations(state, &block.body.attestations)?;

    Ok(())
}

/// Validate the block header and update header-linked state.
fn process_block_header(state: &mut State, block: &Block) -> Result<(), Error> {
    let parent_header = &state.latest_block_header;

    // Validation

    // TODO: this is redundant if we assume process_slots has been called
    if block.slot != state.slot {
        return Err(Error::SlotMismatch {
            state_slot: state.slot,
            block_slot: block.slot,
        });
    }
    if block.slot <= parent_header.slot {
        return Err(Error::ParentSlotIsNewer {
            parent_slot: parent_header.slot,
            block_slot: block.slot,
        });
    }
    let num_validators = state.validators.len() as u64;
    let expected_proposer =
        current_proposer(block.slot, num_validators).ok_or(Error::NoValidators)?;
    if block.proposer_index != expected_proposer {
        return Err(Error::InvalidProposer {
            expected: expected_proposer,
            found: block.proposer_index,
        });
    }
    // TODO: this is redundant in normal operation
    let parent_root = parent_header.hash_tree_root();
    if block.parent_root != parent_root {
        return Err(Error::InvalidParent {
            expected: parent_root,
            found: block.parent_root,
        });
    }

    // Guard: reject blocks whose slot gap would overflow historical_block_hashes.
    // The spec relies on the SSZ list limit (HISTORICAL_ROOTS_LIMIT) to enforce
    // this implicitly during serialization. We check explicitly before allocating
    // to prevent OOM from a crafted block with a large slot gap.
    let gap = block.slot - parent_header.slot - 1;
    let current_len = state.historical_block_hashes.len();
    // CAMBIADO: en el original el error se arma con un closure
    // (`slot_gap_error`) y las cuentas van con `usize::try_from(..).map_err`,
    // `checked_add(..).and_then(..).ok_or_else(..)`. Aca son `match`.
    let num_empty_slots = match justified_slots_ops::a_usize(gap) {
        Some(n) => n,
        None => {
            return Err(Error::SlotGapTooLarge {
                gap,
                current: current_len,
                max: HISTORICAL_ROOTS_LIMIT,
            });
        }
    };
    let new_total = match current_len.checked_add(1) {
        Some(total) => match total.checked_add(num_empty_slots) {
            Some(total) => total,
            None => {
                return Err(Error::SlotGapTooLarge {
                    gap,
                    current: current_len,
                    max: HISTORICAL_ROOTS_LIMIT,
                });
            }
        },
        None => {
            return Err(Error::SlotGapTooLarge {
                gap,
                current: current_len,
                max: HISTORICAL_ROOTS_LIMIT,
            });
        }
    };
    if new_total > HISTORICAL_ROOTS_LIMIT {
        return Err(Error::SlotGapTooLarge {
            gap,
            current: current_len,
            max: HISTORICAL_ROOTS_LIMIT,
        });
    }

    // State Updates

    // Special case: first block after genesis.
    // TODO: this could be moved to genesis state initialization
    let is_genesis_parent = parent_header.slot == 0;
    let finalized_slot = if is_genesis_parent {
        0
    } else {
        state.latest_finalized.slot
    };

    // Extend justified_slots to cover slots up to (block.slot - 1)
    //
    // The storage is relative to the finalized boundary.
    // The current block's slot is not materialized until processing completes,
    // so we only extend up to the last materialized slot.
    let last_materialized_slot = block.slot - 1;
    justified_slots_ops::extend_to_slot(
        &mut state.justified_slots,
        finalized_slot,
        last_materialized_slot,
    )?;

    let mut historical_block_hashes: Vec<_> =
        std::mem::take(&mut state.historical_block_hashes).into_inner();
    historical_block_hashes.push(parent_root);
    // CAMBIADO respecto del original, que decia:
    //     historical_block_hashes.extend(std::iter::repeat_n(H256::ZERO, num_empty_slots));
    // `repeat_n` y `Vec::extend` no estan en CoreModels y el proyecto Lean no
    // tipa. El loop hace lo mismo.
    for _ in 0..num_empty_slots {
        historical_block_hashes.push(H256::ZERO);
    }
    // CAMBIADO: el original tiene aca
    //     debug_assert_eq!(historical_block_hashes.len(), new_total);
    // que en una compilacion optimizada no hace nada. No se copia.

    state.historical_block_hashes = historical_block_hashes
        .try_into()
        .expect("pre-validated: total does not exceed limit");

    if is_genesis_parent {
        state.latest_justified = Checkpoint {
            slot: 0,
            root: parent_root,
        };
        state.latest_finalized = Checkpoint {
            slot: 0,
            root: parent_root,
        };
    }

    let new_header = BlockHeader {
        slot: block.slot,
        proposer_index: block.proposer_index,
        parent_root: block.parent_root,
        body_root: block.body.hash_tree_root(),
        // Zeroed out until local state root computation.
        // This is later filled with the state root after all processing is done.
        state_root: H256::ZERO,
    };
    state.latest_block_header = new_header;
    Ok(())
}

/// Determine the proposer for a given slot using round-robin selection.
///
/// Returns `None` when `num_validators` is zero. The spec (validator.py L25)
/// does `slot % num_validators` without checking for zero, which would panic
/// on division by zero. This can't happen in practice (genesis always has at
/// least one validator), but we guard explicitly to avoid panics from crafted
/// inputs.
fn current_proposer(slot: u64, num_validators: u64) -> Option<u64> {
    (num_validators > 0).then(|| slot % num_validators)
}

/// Check if a validator is the proposer for a given slot.
///
/// Proposer selection uses simple round-robin: `slot % num_validators`.
pub fn is_proposer(validator_index: u64, slot: u64, num_validators: u64) -> bool {
    current_proposer(slot, num_validators) == Some(validator_index)
}

// ---------------------------------------------------------------------------
// Helpers de la reescritura. NO ESTAN EN EL ORIGINAL.
//
// Cada uno existe por una de dos razones:
//
//   1. Reemplaza un iterador con closure, que Aeneas no traduce.
//   2. Saca un loop que estaba adentro de otro. Un loop anidado falla con
//      "Could not match the contexts"; el mismo loop en una funcion aparte,
//      llamada desde el loop de afuera, traduce sin problema.
//
// Ninguno busca cambiar el comportamiento. La evidencia son los tests; lo que
// no cubren, y una diferencia conocida, estan en PROPUESTA.md.
// ---------------------------------------------------------------------------

/// Lecturas POR COPIA de las colecciones.
///
/// Existen por una regla que costo encontrar: ligar una referencia sacada de
/// una coleccion (un `Some(a)` de un `.get()`) adentro de un loop que ademas
/// muta otra coleccion hace fallar a Aeneas con "Internal error". Cada cosa
/// por separado pasa; las dos juntas no. Sacando la lectura a una funcion, la
/// referencia ya no se liga adentro del loop.
fn dato_en(atts: &AggregatedAttestations, i: usize) -> AttestationData {
    match atts.get(i) {
        Some(a) => a.data,
        None => AttestationData::default(),
    }
}

fn bits_largo_en(atts: &AggregatedAttestations, i: usize) -> usize {
    match atts.get(i) {
        Some(a) => a.aggregation_bits.len(),
        None => 0,
    }
}

fn bits_en_uno_en(atts: &AggregatedAttestations, i: usize) -> usize {
    match atts.get(i) {
        Some(a) => a.aggregation_bits.count_ones(),
        None => 0,
    }
}

fn bit_en(atts: &AggregatedAttestations, i: usize, j: usize) -> bool {
    match atts.get(i) {
        Some(a) => a.aggregation_bits.get(j) == Some(true),
        None => false,
    }
}

fn raiz_justificacion_en(roots: &JustificationRoots, i: usize) -> H256 {
    match roots.get(i) {
        Some(r) => *r,
        None => H256::ZERO,
    }
}

fn hash_historico_en(state: &State, slot: usize) -> Option<H256> {
    match state.historical_block_hashes.get(slot) {
        Some(r) => Some(*r),
        None => None,
    }
}

fn slot_de_raiz(m: &HashMap<H256, u64>, root: &H256) -> Option<u64> {
    match m.get(root) {
        Some(s) => Some(*s),
        None => None,
    }
}

fn posicion_en(v: &Vec<Option<usize>>, i: usize) -> Option<usize> {
    match v.get(i) {
        Some(p) => *p,
        None => None,
    }
}

/// `true` si el dato de la posicion `j` de `vistos` es `dato`.
fn dato_es(vistos: &Vec<AttestationData>, j: usize, dato: &AttestationData) -> bool {
    match vistos.get(j) {
        Some(b) => b == dato,
        None => false,
    }
}

/// `true` si `dato` esta entre los `vistos`. Corta apenas lo encuentra.
///
/// El loop vive aca y no en `contar_datos_distintos` para no anidar.
fn dato_visto(vistos: &Vec<AttestationData>, dato: &AttestationData) -> bool {
    let mut esta = false;
    let mut j = 0;
    while !esta && j < vistos.len() {
        if dato_es(vistos, j, dato) {
            esta = true;
        }
        j += 1;
    }
    esta
}

/// Cuantos datos de attestation distintos trae el bloque, contados con la
/// lista de los datos ya vistos.
///
/// Cada attestation se compara contra los distintos que hubo antes, no contra
/// todas las anteriores: en un bloque valido son a lo sumo
/// MAX_ATTESTATIONS_DATA. Con muchos datos distintos es cuadratica, y por eso
/// `contar_datos_distintos` la usa solo cuando no pasan del tope, o como
/// respaldo.
fn contar_buscando(attestations: &AggregatedAttestations) -> usize {
    let mut vistos: Vec<AttestationData> = Vec::new();
    for i in 0..attestations.len() {
        let dato = dato_en(attestations, i);
        if !dato_visto(&vistos, &dato) {
            vistos.push(dato);
        }
    }
    vistos.len()
}

/// `true` si el bloque trae mas datos distintos que MAX_ATTESTATIONS_DATA.
/// Corta apenas pasa el tope, asi que compara cada attestation contra nueve
/// datos a lo sumo.
fn pasa_el_tope(attestations: &AggregatedAttestations) -> bool {
    let n = attestations.len();
    let mut vistos: Vec<AttestationData> = Vec::new();
    let mut i = 0;
    while vistos.len() <= MAX_ATTESTATIONS_DATA && i < n {
        let dato = dato_en(attestations, i);
        if !dato_visto(&vistos, &dato) {
            vistos.push(dato);
        }
        i += 1;
    }
    vistos.len() > MAX_ATTESTATIONS_DATA
}

/// Un orden estricto entre datos de attestation, campo por campo: primero
/// los cuatro slots y despues las tres raices. No significa nada para el
/// protocolo: sirve para que, ordenados, los datos iguales queden juntos.
fn dato_antes(a: &AttestationData, b: &AttestationData) -> bool {
    if a.slot != b.slot {
        a.slot < b.slot
    } else if a.head.slot != b.head.slot {
        a.head.slot < b.head.slot
    } else if a.target.slot != b.target.slot {
        a.target.slot < b.target.slot
    } else if a.source.slot != b.source.slot {
        a.source.slot < b.source.slot
    } else if a.head.root != b.head.root {
        a.head.root < b.head.root
    } else if a.target.root != b.target.root {
        a.target.root < b.target.root
    } else {
        a.source.root < b.source.root
    }
}

/// Como `toma_izquierda`, comparando los datos de las attestations.
fn toma_izquierda_datos(
    atts: &AggregatedAttestations,
    a: &Vec<usize>,
    i: usize,
    mid: usize,
    j: usize,
    hi: usize,
) -> bool {
    if i >= mid {
        false
    } else if j >= hi {
        true
    } else {
        let x = dato_en(atts, indice_en(a, i));
        let y = dato_en(atts, indice_en(a, j));
        !dato_antes(&y, &x)
    }
}

/// Como `mezclar`, comparando los datos de las attestations.
fn mezclar_datos(
    atts: &AggregatedAttestations,
    a: &Vec<usize>,
    lo: usize,
    mid: usize,
    hi: usize,
    salida: &mut Vec<usize>,
) {
    let mut i = lo;
    let mut j = mid;
    for _ in lo..hi {
        if toma_izquierda_datos(atts, a, i, mid, j, hi) {
            salida.push(indice_en(a, i));
            i += 1;
        } else {
            salida.push(indice_en(a, j));
            j += 1;
        }
    }
}

/// Como `pasada`, comparando los datos de las attestations.
fn pasada_datos(atts: &AggregatedAttestations, a: &Vec<usize>, ancho: usize) -> Vec<usize> {
    let n = a.len();
    let mut salida: Vec<usize> = Vec::new();
    let mut lo = 0;
    while lo < n {
        let mid = if n - lo > ancho { lo + ancho } else { n };
        let hi = if n - mid > ancho { mid + ancho } else { n };
        mezclar_datos(atts, a, lo, mid, hi, &mut salida);
        lo = hi;
    }
    salida
}

/// Los indices `0..n` de las attestations, ordenados por su dato con un
/// ordenamiento por mezcla: `n log n` comparaciones.
fn ordenar_datos(atts: &AggregatedAttestations) -> Vec<usize> {
    let n = atts.len();
    let mut a: Vec<usize> = Vec::new();
    for i in 0..n {
        a.push(i);
    }
    let mut ancho = 1;
    while ancho < n {
        a = pasada_datos(atts, &a, ancho);
        ancho = if n - ancho > ancho { ancho + ancho } else { n };
    }
    a
}

/// Chequea que `orden` sirva para contar: que nombre todas las attestations
/// y que cada dato sea igual al anterior o venga despues en `dato_antes`.
/// Con eso los datos iguales estan juntos.
fn orden_de_datos_valido(atts: &AggregatedAttestations, orden: &Vec<usize>) -> bool {
    let n = atts.len();
    let mut ok = orden.len() == n;
    let mut visto: Vec<bool> = Vec::new();
    for _ in 0..n {
        visto.push(false);
    }
    for k in 0..n {
        let i = indice_en(orden, k);
        if i >= n {
            ok = false;
        } else {
            marcar_visto(&mut visto, i);
        }
    }
    for i in 0..n {
        if !visto_en(&visto, i) {
            ok = false;
        }
    }
    for k in 1..n {
        let x = dato_en(atts, indice_en(orden, k - 1));
        let y = dato_en(atts, indice_en(orden, k));
        if !dato_antes(&x, &y) {
            if x != y {
                ok = false;
            }
        }
    }
    ok
}

/// Cuantos datos distintos hay, recorriendo las attestations en `orden`:
/// cuenta el primero y cada uno que difiere del anterior. Es la cantidad de
/// datos distintos cuando `orden` pasa `orden_de_datos_valido`.
fn contar_corridas(atts: &AggregatedAttestations, orden: &Vec<usize>) -> usize {
    let n = atts.len();
    let mut c = 0;
    for k in 0..n {
        if k == 0 {
            c += 1;
        } else {
            let x = dato_en(atts, indice_en(orden, k - 1));
            let y = dato_en(atts, indice_en(orden, k));
            if x != y {
                c += 1;
            }
        }
    }
    c
}

/// Cuantos datos de attestation distintos trae el bloque.
///
/// Reemplaza al `HashSet` del original.
///
/// 1. Si no pasan de MAX_ATTESTATIONS_DATA, que es lo que pasa en todo
///    bloque valido, se cuentan con la lista de los ya vistos
///    (`contar_buscando`): a lo sumo ocho comparaciones por attestation.
/// 2. Si pasan, el bloque se va a rechazar, pero el error informa cuantos
///    son. Se ordenan las attestations por su dato (`ordenar_datos`,
///    `n log n` comparaciones) y se cuentan los cambios entre vecinos.
/// 3. El orden igual se chequea (`orden_de_datos_valido`), y si el chequeo
///    fallara se contaria buscando, que es cuadratico.
fn contar_datos_distintos(attestations: &AggregatedAttestations) -> usize {
    if pasa_el_tope(attestations) {
        let orden = ordenar_datos(attestations);
        if orden_de_datos_valido(attestations, &orden) {
            contar_corridas(attestations, &orden)
        } else {
            contar_buscando(attestations)
        }
    } else {
        contar_buscando(attestations)
    }
}

/// Reemplaza a `.iter().any(|root| root == &H256::ZERO)`. Corta en la primera.
fn hay_raiz_cero(roots: &JustificationRoots) -> bool {
    let mut hay = false;
    let mut i = 0;
    while !hay && i < roots.len() {
        if raiz_justificacion_en(roots, i) == H256::ZERO {
            hay = true;
        }
        i += 1;
    }
    hay
}

/// `true` si las raices pendientes vienen en orden estrictamente creciente,
/// que es como las escribe `serialize_justifications`. En ese orden ninguna
/// se repite.
fn raices_en_orden(roots: &JustificationRoots) -> bool {
    let mut en_orden = true;
    let mut i = 1;
    while en_orden && i < roots.len() {
        let anterior = raiz_justificacion_en(roots, i - 1);
        let actual = raiz_justificacion_en(roots, i);
        if !(anterior < actual) {
            en_orden = false;
        }
        i += 1;
    }
    en_orden
}

/// `n` votos en false. Reemplaza a `std::iter::repeat_n(false, n).collect()`.
fn votos_vacios(n: usize) -> Vec<bool> {
    let mut v: Vec<bool> = Vec::new();
    for _ in 0..n {
        v.push(false);
    }
    v
}

/// El segmento de votos de la raiz `i` dentro de la lista plana del estado.
fn votos_del_segmento(state: &State, i: usize, validator_count: usize) -> Vec<bool> {
    let mut v: Vec<bool> = Vec::new();
    for j in (i * validator_count)..((i + 1) * validator_count) {
        v.push(state.justifications_validators.get(j) == Some(true));
    }
    v
}

/// Desarma la lista plana del estado en el mapa de votos, buscando cada raiz
/// antes de ponerla.
///
/// El original arma un `HashMap` con `.collect()`, asi que si
/// `justifications_roots` trae una raiz repetida se queda con los votos de la
/// ULTIMA aparicion. `poner` hace lo mismo que `HashMap::insert`, y por eso se
/// usa aca en vez de `poner_si_falta`. Hay un test.
///
/// Cada `poner` recorre el mapa entero: con R raices son R*R/2 comparaciones.
fn construir_mapa_buscando(state: &State, validator_count: usize) -> MapaVotos {
    let mut m = MapaVotos::nuevo();
    for i in 0..state.justifications_roots.len() {
        let r = raiz_justificacion_en(&state.justifications_roots, i);
        m.poner(r, votos_del_segmento(state, i, validator_count));
    }
    m
}

/// Lo mismo, sin buscar: agrega cada raiz al final. Solo sirve cuando las
/// raices no se repiten.
fn construir_mapa_directo(state: &State, validator_count: usize) -> MapaVotos {
    let mut m = MapaVotos::nuevo();
    for i in 0..state.justifications_roots.len() {
        let r = raiz_justificacion_en(&state.justifications_roots, i);
        m.agregar(r, votos_del_segmento(state, i, validator_count));
    }
    m
}

/// Desarma la lista plana del estado en el mapa de votos.
///
/// Tiene tres caminos, y los tres arman el mismo diccionario:
///
/// 1. Si las raices vienen en orden estrictamente creciente no hay
///    repetidas, y buscar antes de poner no cambia nada: se arma de una
///    pasada. Es el caso de todo estado que escribio la STF.
/// 2. Si no, se ordenan los indices por raiz (`ordenar_indices`, `n log n`
///    comparaciones) y se arma recorriendolas en ese orden, mirando solo la
///    ultima clave (`construir_mapa_desde_orden`). El mapa queda con las
///    claves en orden creciente, y por eso lo que sigue (`claves_ordenadas`,
///    `posiciones_de`) tambien es de una pasada.
/// 3. El orden que devuelve `ordenar_indices` igual se chequea
///    (`orden_valido`), y si el chequeo fallara se armaria buscando, que es
///    cuadratico. Esta demostrado que no falla nunca (teorema 67): este
///    tercer camino no corre en ningun estado.
fn construir_mapa_de_votos(state: &State, validator_count: usize) -> MapaVotos {
    if raices_en_orden(&state.justifications_roots) {
        construir_mapa_directo(state, validator_count)
    } else {
        let orden = ordenar_indices(&state.justifications_roots);
        if orden_valido(&state.justifications_roots, &orden) {
            construir_mapa_desde_orden(state, validator_count, &orden)
        } else {
            construir_mapa_buscando(state, validator_count)
        }
    }
}

/// Lee un indice de un `Vec<usize>` por copia.
fn indice_en(v: &Vec<usize>, i: usize) -> usize {
    match v.get(i) {
        Some(x) => *x,
        None => 0,
    }
}

/// Lee una bandera de un `Vec<bool>` por copia.
fn visto_en(v: &Vec<bool>, i: usize) -> bool {
    match v.get(i) {
        Some(true) => true,
        _ => false,
    }
}

/// Prende la bandera `i`.
fn marcar_visto(v: &mut Vec<bool>, i: usize) {
    match v.get_mut(i) {
        Some(b) => *b = true,
        None => {}
    }
}

/// En la mezcla de dos tramos ordenados, `a[i..mid]` y `a[j..hi]`: `true` si
/// toca tomar del izquierdo. Ante raices iguales toma del izquierdo, y por
/// eso el ordenamiento conserva el orden de los indices entre iguales.
fn toma_izquierda(
    roots: &JustificationRoots,
    a: &Vec<usize>,
    i: usize,
    mid: usize,
    j: usize,
    hi: usize,
) -> bool {
    if i >= mid {
        false
    } else if j >= hi {
        true
    } else {
        let x = raiz_justificacion_en(roots, indice_en(a, i));
        let y = raiz_justificacion_en(roots, indice_en(a, j));
        !(y < x)
    }
}

/// Mezcla los tramos ordenados `a[lo..mid]` y `a[mid..hi]` y agrega el
/// resultado al final de `salida`.
fn mezclar(
    roots: &JustificationRoots,
    a: &Vec<usize>,
    lo: usize,
    mid: usize,
    hi: usize,
    salida: &mut Vec<usize>,
) {
    let mut i = lo;
    let mut j = mid;
    for _ in lo..hi {
        if toma_izquierda(roots, a, i, mid, j, hi) {
            salida.push(indice_en(a, i));
            i += 1;
        } else {
            salida.push(indice_en(a, j));
            j += 1;
        }
    }
}

/// Una pasada del ordenamiento por mezcla: junta de a dos los tramos de
/// largo `ancho`.
fn pasada(roots: &JustificationRoots, a: &Vec<usize>, ancho: usize) -> Vec<usize> {
    let n = a.len();
    let mut salida: Vec<usize> = Vec::new();
    let mut lo = 0;
    while lo < n {
        let mid = if n - lo > ancho { lo + ancho } else { n };
        let hi = if n - mid > ancho { mid + ancho } else { n };
        mezclar(roots, a, lo, mid, hi, &mut salida);
        lo = hi;
    }
    salida
}

/// Los indices `0..n` ordenados por la raiz que tienen, con un ordenamiento
/// por mezcla de abajo hacia arriba: `n log n` comparaciones.
fn ordenar_indices(roots: &JustificationRoots) -> Vec<usize> {
    let n = roots.len();
    let mut a: Vec<usize> = Vec::new();
    for i in 0..n {
        a.push(i);
    }
    let mut ancho = 1;
    while ancho < n {
        a = pasada(roots, &a, ancho);
        ancho = if n - ancho > ancho { ancho + ancho } else { n };
    }
    a
}

/// Chequea que `orden` sea lo que tiene que ser: cada indice de `0..n` una
/// sola vez, las raices en orden no decreciente y, a igual raiz, los indices
/// en orden creciente.
fn orden_valido(roots: &JustificationRoots, orden: &Vec<usize>) -> bool {
    let n = roots.len();
    let mut ok = orden.len() == n;
    let mut visto: Vec<bool> = Vec::new();
    for _ in 0..n {
        visto.push(false);
    }
    for k in 0..n {
        let i = indice_en(orden, k);
        if i >= n || visto_en(&visto, i) {
            ok = false;
        } else {
            marcar_visto(&mut visto, i);
        }
    }
    for k in 1..n {
        let i0 = indice_en(orden, k - 1);
        let i1 = indice_en(orden, k);
        let x = raiz_justificacion_en(roots, i0);
        let y = raiz_justificacion_en(roots, i1);
        if y < x {
            ok = false;
        } else if x == y && !(i0 < i1) {
            ok = false;
        }
    }
    ok
}

/// Arma el mapa recorriendo las raices en el orden dado, sin buscar: cada
/// raiz se compara solo con la ultima clave del mapa (`poner_al_final`). Con
/// las raices llegando en orden no decreciente, de cada grupo de raices
/// iguales quedan los votos de la ultima, que es la de indice mas alto: lo
/// mismo que `HashMap::insert`.
fn construir_mapa_desde_orden(
    state: &State,
    validator_count: usize,
    orden: &Vec<usize>,
) -> MapaVotos {
    let mut m = MapaVotos::nuevo();
    for k in 0..orden.len() {
        let i = indice_en(orden, k);
        let r = raiz_justificacion_en(&state.justifications_roots, i);
        m.poner_al_final(r, votos_del_segmento(state, i, validator_count));
    }
    m
}

/// Mapea cada raiz a su slot mas reciente.
///
/// Sigue siendo un `HashMap`: se construye con hasta HISTORICAL_ROOTS_LIMIT
/// entradas y solo se consulta con `get`, nunca se recorre. El
/// `entry().and_modify().or_insert()` del original era un closure y quedo como
/// `get` mas `insert`.
fn construir_root_to_slot(state: &State) -> HashMap<H256, u64> {
    let mut m: HashMap<H256, u64> = HashMap::new();
    // CAMBIADO: el original usa `saturating_add(1)`, `u64::try_from(len)
    // .expect(..)` y `usize::try_from(slot).expect(..)`. El largo entra en un
    // u64 y un slot menor que el largo entra en un usize, asi que las dos
    // conversiones son las de antes.
    let desde = match state.latest_finalized.slot.checked_add(1) {
        Some(d) => d,
        None => u64::MAX,
    };
    for slot in desde..state.historical_block_hashes.len() as u64 {
        match hash_historico_en(state, slot as usize) {
            Some(root) => {
                let nuevo = match slot_de_raiz(&m, &root) {
                    Some(x) => {
                        if x > slot {
                            x
                        } else {
                            slot
                        }
                    }
                    None => slot,
                };
                m.insert(root, nuevo);
            }
            None => {}
        }
    }
    m
}

/// El primer bit en true a partir de `desde`. Reemplaza al `.find()`, y corta
/// apenas lo encuentra.
fn primer_bit_fuera_de_rango(
    atts: &AggregatedAttestations,
    idx: usize,
    desde: usize,
) -> Option<usize> {
    let largo = bits_largo_en(atts, idx);
    let mut encontrado: Option<usize> = None;
    let mut i = desde;
    while encontrado.is_none() && i < largo {
        if bit_en(atts, idx, i) {
            encontrado = Some(i);
        }
        i += 1;
    }
    encontrado
}

/// Marca en el mapa que cada validador de la agregacion voto.
/// Reemplaza a `votes.iter_mut().enumerate().take(...)`.
fn marcar_votos(mapa: &mut MapaVotos, p: usize, atts: &AggregatedAttestations, idx: usize) {
    let largo = bits_largo_en(atts, idx);
    for validator_id in 0..largo {
        if bit_en(atts, idx, validator_id) {
            mapa.votar(p, validator_id);
        }
    }
}

/// Reemplaza a `(desde..hasta).any(|slot| slot_is_justifiable_after(...))`.
/// Corta en el primero, igual que `any`.
fn hay_slot_justificable(desde: u64, hasta: u64, finalized: u64) -> bool {
    let mut hay = false;
    let mut slot = desde;
    while !hay && slot < hasta {
        if slot_is_justifiable_after(slot, finalized) {
            hay = true;
        }
        slot += 1;
    }
    hay
}

/// Vuelca en la lista plana, a partir de `base`, los votos de la entrada del
/// mapa que esta en la posicion `posicion`. Con `None` no escribe nada.
/// Reemplaza al `flat_map().enumerate().filter().for_each()`.
fn volcar_votos(
    destino: &mut JustificationValidators,
    origen: &MapaVotos,
    posicion: Option<usize>,
    base: usize,
) {
    match posicion {
        Some(p) => {
            let n = origen.largo_votos(p);
            for k in 0..n {
                if origen.voto(p, k) {
                    destino
                        .set(base + k, true)
                        .expect("we just updated the capacity");
                }
            }
        }
        None => {}
    }
}

/// Apply attestations and update justification/finalization
/// according to the Lean Consensus 3SF-mini rules.
fn process_attestations(
    state: &mut State,
    attestations: &AggregatedAttestations,
) -> Result<(), Error> {
    let _timing = metrics::time_attestations_processing();

    // Cap the distinct attestation data a block may carry (leanSpec #536).
    //
    // CAMBIADO: el original usaba un `HashSet<&AttestationData>` construido con
    // `.iter().map().collect()`. Mismo resultado, contado con la lista de los
    // datos ya vistos.
    let distintos = contar_datos_distintos(attestations);
    if distintos > MAX_ATTESTATIONS_DATA {
        return Err(Error::TooManyAttestationData {
            count: distintos,
            max: MAX_ATTESTATIONS_DATA,
        });
    }

    let validator_count = state.validators.len();

    // An empty registry leaves no segment width, so the flat layout cannot be
    // recovered.
    if validator_count == 0 {
        return Err(Error::NoValidators);
    }

    // The flat vote list must hold exactly one full validator segment per tracked
    // root (leanSpec #1178).
    let expected_vote_count = state.justifications_roots.len() * validator_count;
    let actual_vote_count = state.justifications_validators.len();
    if actual_vote_count != expected_vote_count {
        return Err(Error::JustificationVotesLengthMismatch {
            expected: expected_vote_count,
            actual: actual_vote_count,
        });
    }

    // The zero hash marks a skipped slot, never a real block (spec state.py L389).
    // CAMBIADO: era `.iter().any(...)`.
    if hay_raiz_cero(&state.justifications_roots) {
        return Err(Error::ZeroHashInJustificationRoots);
    }

    let mut attestations_processed: u64 = 0;
    // CAMBIADO: `justifications` es un MapaVotos, no un HashMap. Ver src/mapa.rs.
    let mut justifications = construir_mapa_de_votos(state, validator_count);
    let root_to_slot = construir_root_to_slot(state);

    // CAMBIADO. En el original esto es `for attestation in attestations` con
    // dos `return` y un `continue` adentro. Aca va por indice y, sobre todo,
    // con UNA SOLA SALIDA: nada de `break` ni `continue`, todo guardado por
    // banderas.
    //
    // Por que. Aeneas no soporta "early returns inside of loops", asi que los
    // `return` tenian que irse igual. Pero convertirlos en `break` tampoco
    // alcanzo: un loop con cuatro salidas distintas (el final mas tres breaks)
    // lo hace fallar con "Could not match the contexts" -- no logra unificar
    // el estado de todas las ramas. Con una sola salida, todas las vueltas
    // tienen la misma forma.
    //
    // El comportamiento es el mismo: una vez que `fallo` tiene algo, las
    // vueltas que quedan no hacen nada, igual que si hubiera cortado.
    let mut fallo: Option<Error> = None;
    for idx in 0..attestations.len() {
        if fallo.is_none() {
            let datos = dato_en(attestations, idx);
            let bits_en_uno = bits_en_uno_en(attestations, idx);
            let source = datos.source;
            let target = datos.target;

            let valido = match is_valid_vote(state, &datos) {
                Ok(v) => v,
                Err(e) => {
                    fallo = Some(e);
                    false
                }
            };

            // The spec asserts that an aggregated attestation references at
            // least one validator; the failed assert invalidates the whole
            // block.
            if fallo.is_none() && valido && bits_en_uno == 0 {
                fallo = Some(Error::EmptyAggregationBits);
            }

            // A set bit beyond the validator set crashes the spec (IndexError)
            // and invalidates the whole block.
            if fallo.is_none() && valido {
                match primer_bit_fuera_de_rango(attestations, idx, validator_count) {
                    Some(index) => {
                        fallo = Some(Error::AggregationBitsOutOfBounds {
                            index,
                            validator_count,
                        });
                    }
                    None => {}
                }
            }

            if fallo.is_none() && valido {
                // Record the vote
                attestations_processed += 1;
                let p =
                    justifications.poner_si_falta(target.root, votos_vacios(validator_count));

                // Mark that each validator in this aggregation has voted.
                marcar_votos(&mut justifications, p, attestations, idx);

                // Check whether the vote count crosses the supermajority
                // threshold
                let vote_count = justifications.cuenta_votos(p);
                if 3 * vote_count >= 2 * validator_count {
                    // A tie keeps the current checkpoint, matching Checkpoint.advance_to.
                    if target.slot > state.latest_justified.slot {
                        state.latest_justified = target;
                    }
                    // CAMBIADO: en el original es `set_justified(..)?`, un
                    // cuarto `return` adentro del loop. Va a `fallo`, como
                    // los otros tres.
                    match justified_slots_ops::set_justified(
                        &mut state.justified_slots,
                        state.latest_finalized.slot,
                        target.slot,
                    ) {
                        Ok(_) => {}
                        Err(e) => {
                            fallo = Some(e);
                        }
                    }

                    if fallo.is_none() {
                        let justified_slot = target.slot;
                        let threshold = (2 * validator_count).div_ceil(3);
                        info!(
                            justified_slot,
                            justified_root = %ShortRoot(&target.root.0),
                            vote_count,
                            threshold,
                            "Checkpoint justified"
                        );

                        // CAMBIADO: era `justifications.remove(&target.root)`.
                        justifications.sin(&target.root);

                        try_finalize(state, source, target, &mut justifications, &root_to_slot);
                    }
                }
            }
        }
    }

    // El original corta con `return Err(...)` adentro del loop, en cuatro
    // lugares: el `?` de `is_valid_vote`, `EmptyAggregationBits`,
    // `AggregationBitsOutOfBounds` y el `?` de `set_justified`. Aca no se
    // puede: Aeneas rechaza los
    // early returns adentro de un loop, asi que el error se junta en
    // `fallo` y se propaga recien aca.
    //
    // Tiene que ser ANTES de `serialize_justifications`: el original, al
    // cortar adentro del loop, nunca llega a serializar.
    match fallo {
        Some(e) => return Err(e),
        None => {}
    }

    serialize_justifications(state, justifications, validator_count);
    metrics::inc_attestations_processed(attestations_processed);
    Ok(())
}

/// Returns whether an attestation should be counted for fork choice.
///
/// Checks (all must pass):
/// 1. Source is already justified
/// 2. Target is not yet justified
/// 3. Both checkpoints match the canonical chain at their slots (which also
///    rejects zero-hash source or target roots)
/// 4. Target slot > source slot
/// 5. Target slot is justifiable after the finalized slot
///
/// A failed check drops the vote and leaves the block valid, matching the
/// spec's `continue` semantics. The exception is a source or target slot past
/// the tracked justification window: that has no justification status to read
/// at all, so it invalidates the whole block via `JustifiedSlotOutOfRange`
/// (leanSpec #1023). After `process_block_header` the window covers up to
/// `block.slot - 1`, so this is exactly a vote whose source or target slot is
/// at or beyond the importing block's own slot.
fn is_valid_vote(state: &State, data: &AttestationData) -> Result<bool, Error> {
    let source = data.source;
    let target = data.target;

    // Check that the source is already justified
    if !justified_slots_ops::is_slot_justified(
        &state.justified_slots,
        state.latest_finalized.slot,
        source.slot,
    )? {
        return Ok(false);
    }

    // Ignore votes for targets that have already reached consensus
    if justified_slots_ops::is_slot_justified(
        &state.justified_slots,
        state.latest_finalized.slot,
        target.slot,
    )? {
        return Ok(false);
    }

    // Ensure the vote refers to blocks that actually exist on our chain;
    // also rejects zero-hash source or target inline.
    if !attestation_data_matches_chain(&state.historical_block_hashes, data) {
        return Ok(false);
    }

    // Ensure time flows forward
    if target.slot <= source.slot {
        return Ok(false);
    }

    // Ensure the target falls on a slot that can be justified after the finalized one.
    if !slot_is_justifiable_after(target.slot, state.latest_finalized.slot) {
        return Ok(false);
    }

    Ok(true)
}

/// Attempt to advance finalization from source to target.
///
/// Finalization advances only when the source lies past the old finalized point
/// and there are no justifiable slots between source.slot and target.slot
/// (exclusive). A source at or behind the finalized boundary is already final:
/// it may justify a newer target, but it must not re-finalize or scan below the
/// finalized boundary. When finalization advances, shifts the justified_slots
/// window and prunes stale justifications.
fn try_finalize(
    state: &mut State,
    source: Checkpoint,
    target: Checkpoint,
    justifications: &mut MapaVotos,
    root_to_slot: &HashMap<H256, u64>,
) {
    // A stale or boundary source is already finalized; advancing from it would
    // rewind the finalized checkpoint and scan slots below the boundary.
    if source.slot <= state.latest_finalized.slot {
        return;
    }

    // Consider whether finalization can advance.
    let Some(first_open_slot) = source.slot.checked_add(1) else {
        metrics::inc_finalizations("error");
        return;
    };
    // CAMBIADO: era `(first_open_slot..target.slot).any(...)`.
    if hay_slot_justificable(first_open_slot, target.slot, state.latest_finalized.slot) {
        metrics::inc_finalizations("error");
        return;
    }

    let old_finalized_slot = state.latest_finalized.slot;
    state.latest_finalized = source;
    metrics::inc_finalizations("success");

    let finalized_slot = source.slot;
    let previous_finalized = old_finalized_slot;
    let justified_slot = state.latest_justified.slot;
    info!(
        finalized_slot,
        finalized_root = %ShortRoot(&source.root.0),
        previous_finalized,
        justified_slot,
        "Checkpoint finalized"
    );

    // Shift window to drop finalized slots from the front
    // CAMBIADO: era `usize::try_from(..).unwrap_or(usize::MAX)`.
    let delta = match justified_slots_ops::a_usize(state.latest_finalized.slot - old_finalized_slot)
    {
        Some(d) => d,
        None => usize::MAX,
    };
    justified_slots_ops::shift_window(&mut state.justified_slots, delta);

    // Prune justifications whose roots are at or below the finalized slot.
    // The spec asserts all roots must be in root_to_slot (state.py L560).
    // A missing root means its slot <= finalized_slot, so prune it.
    //
    // CAMBIADO: era `justifications.retain(|root, _| ...)`, un closure sobre un
    // HashMap. Ahora se decide afuera cuales quedan y despues se filtra.
    let mut conservar: Vec<bool> = Vec::new();
    for i in 0..justifications.largo() {
        let root = justifications.clave(i);
        let queda = match slot_de_raiz(root_to_slot, &root) {
            Some(slot) => slot > state.latest_finalized.slot,
            None => {
                warn!(
                    root = %ShortRoot(&root.0),
                    finalized_slot = state.latest_finalized.slot,
                    "Justification root missing from root_to_slot, pruning"
                );
                false
            }
        };
        conservar.push(queda);
    }
    justifications.filtrado(&conservar);
}

/// Convert the in-memory vote HashMap back into SSZ-compatible state fields.
///
/// Sorts roots for deterministic output, then flattens vote bitfields
/// into `state.justifications_roots` and `state.justifications_validators`.
fn serialize_justifications(
    state: &mut State,
    justifications: MapaVotos,
    validator_count: usize,
) {
    // Sorting ensures that every node produces identical state representation.
    // CAMBIADO: era `justifications.keys().cloned().collect()` mas `.sort()`.
    // El orden lo hace `claves_ordenadas`, con insercion escrita a mano.
    let justification_roots = justifications.claves_ordenadas();

    let mut justifications_validators =
        JustificationValidators::with_length(justification_roots.len() * validator_count)
            .expect("maximum validator justifications reached");

    // CAMBIADO: era `.iter().flat_map(...).enumerate().filter(...).for_each(...)`.
    // El loop interno vive en `volcar_votos` para no anidar. Donde esta cada
    // raiz en el mapa se averigua antes, de una vez, en `posiciones_de`:
    // buscarlas una por una adentro del loop era cuadratico.
    let posiciones = justifications.posiciones_de(&justification_roots);
    let mut base = 0usize;
    for i in 0..justification_roots.len() {
        let p = posicion_en(&posiciones, i);
        volcar_votos(&mut justifications_validators, &justifications, p, base);
        base += validator_count;
    }

    state.justifications_roots = justification_roots
        .try_into()
        .expect("justifications_roots limit exceeded");
    state.justifications_validators = justifications_validators;
}

/// Whether the source, target, and head checkpoints in `data` match the chain
/// at their slots.
///
/// Callers pass a chain view as it would appear after `process_block_header`
/// on the consuming block: covering `[0, block.slot - 1]` with `parent_root`
/// at the parent slot and `H256::ZERO` for empty slots between parent and the
/// candidate.
///
/// Checking `head` against the canonical view keeps counted votes internally
/// consistent: justification is keyed on `target.root`, so a sibling head must
/// not pair a canonical FFG vote with an LMD head on a non-canonical fork.
pub fn attestation_data_matches_chain(
    historical_block_hashes: &[H256],
    data: &AttestationData,
) -> bool {
    if data.source.root == H256::ZERO
        || data.target.root == H256::ZERO
        || data.head.root == H256::ZERO
    {
        return false;
    }
    // CAMBIADO: era un `let (Ok(..), Ok(..), Ok(..)) = (usize::try_from(..),
    // ..) else { return false; }`.
    let Some(source_slot) = justified_slots_ops::a_usize(data.source.slot) else {
        return false;
    };
    let Some(target_slot) = justified_slots_ops::a_usize(data.target.slot) else {
        return false;
    };
    let Some(head_slot) = justified_slots_ops::a_usize(data.head.slot) else {
        return false;
    };
    if source_slot >= historical_block_hashes.len()
        || target_slot >= historical_block_hashes.len()
        || head_slot >= historical_block_hashes.len()
    {
        return false;
    }
    historical_block_hashes[source_slot] == data.source.root
        && historical_block_hashes[target_slot] == data.target.root
        && historical_block_hashes[head_slot] == data.head.root
}

/// Checks if the slot is a valid candidate for justification after a given finalized slot.
///
/// According to the 3SF-mini specification, a slot is justifiable if its
/// distance (`delta`) from the last finalized slot is:
///     1. Less than or equal to 5.
///     2. A perfect square (e.g., 9, 16, 25...).
///     3. A pronic number (of the form x^2 + x, e.g., 6, 12, 20...).
///
/// See https://github.com/ethereum/research/blob/c003fe1c1a785797e7b53e3cbf9569b989be6e93/3sf-mini/consensus.py#L52-L54
/// for the 3SF-mini reference.
///
/// For why we have unjustifiable slots, consider that in high-latency
/// scenarios, validators may vote for many different slots, making none of them
/// reach the supermajority threshold. By having unjustifiable slots, we can
/// funnel votes towards only some slots, increasing finalization chances.
pub fn slot_is_justifiable_after(slot: u64, finalized_slot: u64) -> bool {
    let Some(delta) = slot.checked_sub(finalized_slot) else {
        // Candidate slot must not be before finalized slot
        return false;
    };
    // Rule 1: The first 5 slots after finalization are always justifiable.
    //
    // Examples: delta = 0, 1, 2, 3, 4, 5
    delta <= 5
        // Rule 2: Slots at perfect square distances are justifiable.
        //
        // Examples: delta = 1, 4, 9, 16, 25, 36, 49, 64, ...
        // Check: integer square root squared equals delta
        || delta.isqrt().pow(2) == delta
        // Rule 3: Slots at pronic number distances are justifiable.
        //
        // Pronic numbers have the form n(n+1): 2, 6, 12, 20, 30, 42, 56, ...
        // Mathematical insight: For pronic delta = n(n+1), we have:
        //   4*delta + 1 = 4n(n+1) + 1 = (2n+1)^2
        // Check: 4*delta+1 is an odd perfect square
        || delta
            .checked_mul(4)
            .and_then(|v| v.checked_add(1))
            .is_some_and(|val| val.isqrt().pow(2) == val && val % 2 == 1)
}


// ---------------------------------------------------------------------------
// Los tests del original, copiados tal cual de
// lambdaclass/ethlambda, crates/blockchain/state_transition/src/lib.rs (MIT).
//
// Son la red de seguridad de la reescritura: si pasan antes y despues de
// convertir los iteradores en loops de indice, tenemos evidencia de que el
// comportamiento se preservo. No es una demostracion de equivalencia, pero es
// mucho mejor que una promesa.
//
// De los seis de ellos, lo unico cambiado son los `use`. Los cinco ultimos son
// nuestros, y cada uno dice arriba por que esta.
//
// OJO: `hash_tree_root` en este crate es un sustituto polinomico, no SSZ. Las
// raices que da no son las de ellos. Ver README.
// ---------------------------------------------------------------------------
#[cfg(test)]
mod tests {
    use super::*;
    // CAMBIADO: los tipos y la lista vienen de este crate.
    use crate::ssz::SszList;
    use crate::tipos::{
        AggregatedAttestation, AggregationBits, AttestationData, BlockBody, Checkpoint, H256,
        HashTreeRoot as _, JustifiedSlots, State, StateConfig, Validator,
    };

    fn make_validators(n: usize) -> Vec<Validator> {
        (0..n)
            .map(|i| Validator {
                attestation_pubkey: [i as u8; 32],
                proposal_pubkey: [i as u8; 32],
                index: i as u64,
            })
            .collect()
    }

    fn make_bits(set: &[usize], len: usize) -> AggregationBits {
        let mut b = AggregationBits::with_length(len).unwrap();
        for &i in set {
            b.set(i, true).unwrap();
        }
        b
    }

    fn make_attestation(
        att_slot: u64,
        src: (u64, H256),
        tgt: (u64, H256),
        head: (u64, H256),
        bits_set: &[usize],
        bits_len: usize,
    ) -> AggregatedAttestation {
        AggregatedAttestation {
            aggregation_bits: make_bits(bits_set, bits_len),
            data: AttestationData {
                slot: att_slot,
                source: Checkpoint {
                    slot: src.0,
                    root: src.1,
                },
                target: Checkpoint {
                    slot: tgt.0,
                    root: tgt.1,
                },
                head: Checkpoint {
                    slot: head.0,
                    root: head.1,
                },
            },
        }
    }

    /// leanSpec #833: `attestation_data_matches_chain` must reject a vote whose
    /// head sits off the canonical chain, even when source and target are both
    /// canonical. Justification is keyed on `target.root`, so accepting a
    /// canonical FFG vote paired with a sibling LMD head would decouple the two.
    #[test]
    fn matches_chain_rejects_off_canonical_head() {
        let r1 = H256([1u8; 32]);
        let r2 = H256([2u8; 32]);
        let sibling = H256([0x99u8; 32]);

        // Canonical chain: slot 0 genesis (ZERO is fine for source here only if
        // non-zero; use explicit roots), slot 1 -> r1, slot 2 -> r2.
        let g = H256([7u8; 32]);
        let hashes: Vec<H256> = vec![g, r1, r2];

        // source=(0,g), target=(1,r1) both canonical; head=(2, sibling) is not.
        let off_head = AttestationData {
            slot: 2,
            source: Checkpoint { slot: 0, root: g },
            target: Checkpoint { slot: 1, root: r1 },
            head: Checkpoint {
                slot: 2,
                root: sibling,
            },
        };
        assert!(
            !attestation_data_matches_chain(&hashes, &off_head),
            "off-canonical head must be rejected"
        );

        // Control: the same vote with the canonical head=(2, r2) is accepted.
        let canonical_head = AttestationData {
            head: Checkpoint { slot: 2, root: r2 },
            ..off_head
        };
        assert!(
            attestation_data_matches_chain(&hashes, &canonical_head),
            "fully canonical vote must be accepted"
        );

        // A zero-hash head is also rejected up front.
        let zero_head = AttestationData {
            head: Checkpoint {
                slot: 2,
                root: H256::ZERO,
            },
            ..off_head
        };
        assert!(
            !attestation_data_matches_chain(&hashes, &zero_head),
            "zero-hash head must be rejected"
        );

        // A head slot beyond the chain view is rejected.
        let out_of_range_head = AttestationData {
            head: Checkpoint { slot: 99, root: r2 },
            ..off_head
        };
        assert!(
            !attestation_data_matches_chain(&hashes, &out_of_range_head),
            "out-of-range head slot must be rejected"
        );
    }

    /// Regression: `process_attestations` must not let `state.latest_justified`
    /// regress within a single block when attestations appear in body order
    /// whose target slots are not monotonically increasing.
    ///
    /// Observed on devnet at canonical slot 27984: a block carried three
    /// supermajority attestations targeting slots 27978, 27981, and 27974 (in
    /// that order). Each reached the supermajority threshold and the
    /// unconditional `state.latest_justified = target` assignment caused the
    /// post-state to end at `latest_justified.slot = 27974`. Because the
    /// store had already latched `latest_justified = 27978` from importing a
    /// fork block, every subsequent proposal failed
    /// `JustifiedDivergenceNotClosed` and the chain froze.
    ///
    /// Compressed setup: finalized=0, source=3 (justified), targets in body
    /// order 4 / 9 / 6 — all justifiable from finalized=0 (Δ=4 ≤ 5, Δ=9=3²,
    /// Δ=6=2·3). With 4 validators, three votes is supermajority, so each
    /// attestation crosses the threshold.
    #[test]
    fn latest_justified_does_not_regress_within_block() {
        const NUM_VALIDATORS: usize = 4;
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let r6 = H256([6u8; 32]);
        let r9 = H256([9u8; 32]);

        // historical_block_hashes indexed by slot. Genesis at slot 0 is ZERO
        // (matches the default finalized checkpoint), then we place the
        // canonical roots at slots 3 / 4 / 6 / 9. Other slots are empty and
        // are not referenced by any attestation in the test.
        let mut hashes: Vec<H256> = vec![H256::ZERO; 10];
        hashes[3] = r3;
        hashes[4] = r4;
        hashes[6] = r6;
        hashes[9] = r9;

        let validators = make_validators(NUM_VALIDATORS);
        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 9).unwrap();
        // Mark slot 3 as justified so source=(3, r3) passes is_valid_vote.
        justified_slots_ops::set_justified(&mut justified_slots, 0, 3).unwrap();

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 10,
            latest_block_header: BlockHeader {
                slot: 9,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint { slot: 3, root: r3 },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(hashes).unwrap(),
            justified_slots,
            validators: SszList::try_from(validators).unwrap(),
            justifications_roots: Default::default(),
            justifications_validators: JustificationValidators::new(),
        };

        // Three supermajority attestations (3 of 4 validators each), all from
        // source=(3, r3), in body order targeting slots 4 → 9 → 6.
        let atts: Vec<AggregatedAttestation> = vec![
            make_attestation(3, (3, r3), (4, r4), (4, r4), &[0, 1, 3], NUM_VALIDATORS),
            make_attestation(3, (3, r3), (9, r9), (9, r9), &[0, 1, 2], NUM_VALIDATORS),
            make_attestation(3, (3, r3), (6, r6), (6, r6), &[0, 2, 3], NUM_VALIDATORS),
        ];
        let atts: AggregatedAttestations = atts.try_into().unwrap();

        process_attestations(&mut state, &atts).expect("process_attestations should succeed");

        // After processing, the chain's view of "latest justified" must be the
        // highest justified target (slot 9), not the last-processed one
        // (slot 6). Pre-fix this assertion fails with slot=6.
        assert_eq!(
            state.latest_justified.slot,
            9,
            "latest_justified regressed: got slot={}, root={}; expected slot=9",
            state.latest_justified.slot,
            ShortRoot(&state.latest_justified.root.0)
        );
        assert_eq!(state.latest_justified.root, r9);
    }

    /// Regression (leanSpec #802): a supermajority attestation whose source sits
    /// at or behind the finalized boundary may justify a newer target, but must
    /// never advance (rewind) finalization below that boundary.
    ///
    /// Setup: finalized = justified = slot 4. A supermajority votes from a stale
    /// source at slot 1 to a fresh target at slot 6 (Δ=2 is pronic, so the target
    /// is justifiable). The target should become justified while the finalized
    /// checkpoint stays pinned at slot 4.
    #[test]
    fn stale_finalized_source_justifies_without_rewinding_finalization() {
        const NUM_VALIDATORS: usize = 4;
        let r1 = H256([1u8; 32]);
        let r4 = H256([4u8; 32]);
        let r6 = H256([6u8; 32]);

        let mut hashes: Vec<H256> = vec![H256::ZERO; 7];
        hashes[1] = r1;
        hashes[4] = r4;
        hashes[6] = r6;

        let validators = make_validators(NUM_VALIDATORS);
        // Window is relative to finalized=4; cover up to slot 6 (slots 5 and 6).
        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 4, 6).unwrap();

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 7,
            latest_block_header: BlockHeader {
                slot: 6,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint { slot: 4, root: r4 },
            latest_finalized: Checkpoint { slot: 4, root: r4 },
            historical_block_hashes: SszList::try_from(hashes).unwrap(),
            justified_slots,
            validators: SszList::try_from(validators).unwrap(),
            justifications_roots: Default::default(),
            justifications_validators: JustificationValidators::new(),
        };

        // Supermajority (3 of 4) attesting from the stale source (slot 1) to the
        // fresh target (slot 6). Source slot 1 <= finalized 4, so it is implicitly
        // justified and passes is_valid_vote.
        let atts: Vec<AggregatedAttestation> = vec![make_attestation(
            7,
            (1, r1),
            (6, r6),
            (6, r6),
            &[0, 1, 2],
            NUM_VALIDATORS,
        )];
        let atts: AggregatedAttestations = atts.try_into().unwrap();

        process_attestations(&mut state, &atts).expect("process_attestations should succeed");

        // The target is justified.
        assert_eq!(state.latest_justified.slot, 6);
        assert_eq!(state.latest_justified.root, r6);
        // Finalization stays pinned at the boundary: the stale source must not
        // rewind or re-finalize.
        assert_eq!(state.latest_finalized.slot, 4);
        assert_eq!(state.latest_finalized.root, r4);
    }

    /// leanSpec #1178: a `State` whose flat justification vote list is not
    /// tracked-root count × validator count is rejected with a typed error rather
    /// than silently producing short vote segments. Reachable via a malformed
    /// checkpoint-sync anchor, whose SSZ decoding cannot enforce this cross-field
    /// invariant.
    #[test]
    fn process_attestations_rejects_justification_votes_length_mismatch() {
        const NUM_VALIDATORS: usize = 4;
        let r1 = H256([1u8; 32]);

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 2,
            latest_block_header: BlockHeader {
                slot: 1,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(vec![H256::ZERO, r1]).unwrap(),
            justified_slots: JustifiedSlots::new(),
            validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
            // One tracked root, but a vote list of the wrong width (3, not 1 * 4).
            justifications_roots: SszList::try_from(vec![r1]).unwrap(),
            justifications_validators: JustificationValidators::with_length(3).unwrap(),
        };

        let atts: AggregatedAttestations = Vec::<AggregatedAttestation>::new().try_into().unwrap();
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(
                err,
                Error::JustificationVotesLengthMismatch {
                    expected: 4,
                    actual: 3
                }
            ),
            "expected JustificationVotesLengthMismatch {{ expected: 4, actual: 3 }}, got {err:?}"
        );
    }

    /// A vote whose target is already justified must be SKIPPED, not rejected:
    /// `is_valid_vote` returns `Ok(false)` and the loop does `continue`, so the
    /// block carrying it still applies cleanly.
    ///
    /// The block builder relies on this. It deliberately packs such votes,
    /// because they carry no justification value but still move LMD-GHOST
    /// (`insert_signed_block` records every attestation a block carries as a
    /// fork-choice vote, whatever this function decides). If the transition
    /// ever started erroring here instead, every proposer packing a settled
    /// target would produce blocks the network rejects.
    #[test]
    fn process_attestations_skips_an_already_justified_target_without_rejecting_the_block() {
        const NUM_VALIDATORS: usize = 4;
        let r1 = H256([1u8; 32]);
        let r2 = H256([2u8; 32]);

        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 1).unwrap();
        justified_slots_ops::set_justified(&mut justified_slots, 0, 1).unwrap();

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 3,
            latest_block_header: BlockHeader {
                slot: 2,
                proposer_index: 0,
                parent_root: r1,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint { slot: 1, root: r1 },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(vec![H256::ZERO, r1, r2]).unwrap(),
            justified_slots,
            validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
            justifications_roots: SszList::try_from(vec![]).unwrap(),
            justifications_validators: JustificationValidators::new(),
        };

        // Target slot 1 is already justified above; source is genesis.
        let vote = AggregatedAttestation {
            aggregation_bits: make_bits(&[0, 1, 2], NUM_VALIDATORS),
            data: AttestationData {
                slot: 2,
                head: Checkpoint { slot: 1, root: r1 },
                target: Checkpoint { slot: 1, root: r1 },
                source: Checkpoint {
                    slot: 0,
                    root: H256::ZERO,
                },
            },
        };

        let before = state.latest_justified;
        let atts: AggregatedAttestations = vec![vote].try_into().unwrap();

        process_attestations(&mut state, &atts)
            .expect("an already-justified target is skipped, not an error");

        assert_eq!(
            state.latest_justified, before,
            "the skipped vote must not move justification"
        );
        assert!(
            state.justifications_roots.is_empty(),
            "the skipped vote must not open a tally for a settled target"
        );
    }

    /// leanSpec #1178: `process_attestations` on a state with no validators is
    /// rejected with a typed error. Belt-and-suspenders: the header stage already
    /// rejects an empty registry first in the normal flow, but the flat-vote
    /// unpack relies on a non-zero segment width directly.
    #[test]
    fn process_attestations_rejects_empty_validator_registry() {
        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 1,
            latest_block_header: BlockHeader {
                slot: 0,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(vec![H256::ZERO]).unwrap(),
            justified_slots: JustifiedSlots::new(),
            validators: SszList::try_from(make_validators(0)).unwrap(),
            justifications_roots: Default::default(),
            justifications_validators: JustificationValidators::new(),
        };

        let atts: AggregatedAttestations = Vec::<AggregatedAttestation>::new().try_into().unwrap();
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(err, Error::NoValidators),
            "expected NoValidators, got {err:?}"
        );
    }
    /// NUEVO: no esta en la suite de ethlambda. `process_attestations` tiene
    /// que RECHAZAR el bloque cuando una attestation por lo demas valida no
    /// referencia a ningun validador.
    ///
    /// Por que lo agregamos. El original corta con `return Err(...)` adentro
    /// del loop, en tres lugares. Aca el loop tiene UNA SOLA SALIDA (Aeneas
    /// no soporta early returns adentro de loops) y el error se junta en la
    /// bandera `fallo`. La primera version de esa reescritura guardaba la
    /// bandera y no la miraba nunca: devolvia `Ok(())` con un bloque
    /// invalido, y encima serializaba, cosa que el original no hace al cortar.
    ///
    /// Los seis tests que trajimos de ethlambda no cubren este camino: los dos
    /// que chequean errores prueban los de ANTES del loop. Por eso el agujero
    /// paso desapercibido. Este test lo cierra.
    #[test]
    fn process_attestations_rejects_empty_aggregation_bits() {
        const NUM_VALIDATORS: usize = 4;
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);

        let mut hashes: Vec<H256> = vec![H256::ZERO; 10];
        hashes[3] = r3;
        hashes[4] = r4;

        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 9).unwrap();
        // Slot 3 justificado para que source=(3, r3) pase is_valid_vote.
        justified_slots_ops::set_justified(&mut justified_slots, 0, 3).unwrap();

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 10,
            latest_block_header: BlockHeader {
                slot: 9,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint { slot: 3, root: r3 },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(hashes).unwrap(),
            justified_slots,
            validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
            justifications_roots: Default::default(),
            justifications_validators: JustificationValidators::new(),
        };

        // El mismo voto valido del test de regresion, pero sin un solo bit.
        let atts: Vec<AggregatedAttestation> =
            vec![make_attestation(3, (3, r3), (4, r4), (4, r4), &[], NUM_VALIDATORS)];
        let atts: AggregatedAttestations = atts.try_into().unwrap();

        let before = state.latest_justified;
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(err, Error::EmptyAggregationBits),
            "expected EmptyAggregationBits, got {err:?}"
        );
        assert_eq!(
            state.latest_justified, before,
            "un bloque rechazado no puede mover la justificacion"
        );
    }

    /// NUEVO: no esta en la suite de ethlambda. El otro error que vivia adentro
    /// del loop: un bit prendido mas alla del conjunto de validadores.
    ///
    /// Los bits van de largo 6 con los indices 0, 1 y 5 prendidos, sobre 4
    /// validadores. El 5 esta fuera de rango. Los otros dos alcanzan para que
    /// NO sea el caso de EmptyAggregationBits, asi que el test distingue los
    /// dos errores en vez de confundirlos.
    #[test]
    fn process_attestations_rejects_an_out_of_range_bit() {
        const NUM_VALIDATORS: usize = 4;
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);

        let mut hashes: Vec<H256> = vec![H256::ZERO; 10];
        hashes[3] = r3;
        hashes[4] = r4;

        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 9).unwrap();
        justified_slots_ops::set_justified(&mut justified_slots, 0, 3).unwrap();

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 10,
            latest_block_header: BlockHeader {
                slot: 9,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint { slot: 3, root: r3 },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(hashes).unwrap(),
            justified_slots,
            validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
            justifications_roots: Default::default(),
            justifications_validators: JustificationValidators::new(),
        };

        let atts: Vec<AggregatedAttestation> =
            vec![make_attestation(3, (3, r3), (4, r4), (4, r4), &[0, 1, 5], 6)];
        let atts: AggregatedAttestations = atts.try_into().unwrap();

        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(
                err,
                Error::AggregationBitsOutOfBounds {
                    index: 5,
                    validator_count: 4
                }
            ),
            "expected AggregationBitsOutOfBounds {{ index: 5, validator_count: 4 }}, got {err:?}"
        );
    }

    /// NUEVO: no esta en la suite de ethlambda. Un voto con supermayoria cuyo
    /// target tiene el MISMO slot que `latest_justified` y otra raiz no le
    /// cambia la raiz: ante un empate queda el que estaba, igual que
    /// `Checkpoint.advance_to` de la especificacion, que compara con `>`
    /// estricto.
    ///
    /// Hasta el cambio de ethlambda de dic 2026 el original usaba
    /// `max_by_key(latest_justified, target, |c| c.slot)`, que ante un empate
    /// devuelve el SEGUNDO argumento, o sea el target, y este test mostraba
    /// que asi la raiz cambiaba sin subir de slot (lo que prohibe `ST-7`).
    ///
    /// El empate con raiz distinta se arma desde un estado incoherente:
    /// `latest_justified` apunta al slot 4 con una raiz que NO es la que
    /// `historical_block_hashes` guarda en el slot 4, y el slot 4 tampoco
    /// figura como justificado en `justified_slots`. Un estado asi puede
    /// entrar por un ancla de checkpoint-sync mal formada: la decodificacion
    /// SSZ no chequea invariantes entre campos.
    ///
    /// La segunda mitad es el control: el mismo voto sobre el mismo estado,
    /// con la raiz coherente. No cambia nada.
    #[test]
    fn a_same_slot_tie_keeps_the_current_justified_root() {
        const NUM_VALIDATORS: usize = 4;
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let ajena = H256([0xAAu8; 32]);

        let armar = |raiz_justificada: H256| {
            let mut hashes: Vec<H256> = vec![H256::ZERO; 10];
            hashes[3] = r3;
            hashes[4] = r4;

            let mut justified_slots = JustifiedSlots::new();
            justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 9).unwrap();
            // Slot 3 justificado para que source=(3, r3) pase is_valid_vote.
            // El slot 4 NO se marca, aunque `latest_justified` apunte a el.
            justified_slots_ops::set_justified(&mut justified_slots, 0, 3).unwrap();

            State {
                config: StateConfig { genesis_time: 0 },
                slot: 10,
                latest_block_header: BlockHeader {
                    slot: 9,
                    proposer_index: 0,
                    parent_root: H256::ZERO,
                    state_root: H256::ZERO,
                    body_root: BlockBody::default().hash_tree_root(),
                },
                latest_justified: Checkpoint {
                    slot: 4,
                    root: raiz_justificada,
                },
                latest_finalized: Checkpoint {
                    slot: 0,
                    root: H256::ZERO,
                },
                historical_block_hashes: SszList::try_from(hashes).unwrap(),
                justified_slots,
                validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
                justifications_roots: Default::default(),
                justifications_validators: JustificationValidators::new(),
            }
        };
        // Supermayoria (3 de 4) de source=(3, r3) a target=(4, r4), el target
        // que el historial tiene en el slot 4.
        let voto = || -> AggregatedAttestations {
            let atts: Vec<AggregatedAttestation> = vec![make_attestation(
                3,
                (3, r3),
                (4, r4),
                (4, r4),
                &[0, 1, 2],
                NUM_VALIDATORS,
            )];
            atts.try_into().unwrap()
        };

        // Estado incoherente: la raiz justificada no es la del historial.
        let mut state = armar(ajena);
        process_attestations(&mut state, &voto()).expect("process_attestations should succeed");
        assert_eq!(
            state.latest_justified.slot, 4,
            "el slot justificado no tenia que moverse"
        );
        assert_eq!(
            state.latest_justified.root, ajena,
            "ante un empate de slots queda la raiz que estaba"
        );
        assert_ne!(state.latest_justified.root, r4);

        // Control: la misma situacion con la raiz coherente. Nada cambia.
        let mut state = armar(r4);
        let before = state.latest_justified;
        process_attestations(&mut state, &voto()).expect("process_attestations should succeed");
        assert_eq!(
            state.latest_justified, before,
            "con la raiz coherente el checkpoint justificado queda igual entero"
        );
    }

    /// Test nuestro. Ninguno de los del original llama a `process_block_header`,
    /// y es una de las cuatro funciones que reescribimos: donde ellos hacen
    /// `extend(repeat_n(H256::ZERO, num_empty_slots))`, aca hay un loop con
    /// `push`. Esto ejercita ese loop.
    ///
    /// El valor esperado sale de leer que hace el original, no de correrlo: el
    /// historial queda como estaba, mas la raiz del padre, mas un cero por cada
    /// slot vacio entre el padre y el bloque.
    ///
    /// Dos casos: con dos slots vacios en el medio, y sin ninguno (el loop no
    /// da ninguna vuelta).
    #[test]
    fn process_block_header_fills_empty_slots_with_zero_hashes() {
        const NUM_VALIDATORS: usize = 4;
        let r0 = H256([0x10u8; 32]);
        let r1 = H256([0x11u8; 32]);

        // Ultimo header en el slot 2, un hash por slot en el historial (slots
        // 0 y 1), y el estado ya avanzado al slot del bloque, como lo deja
        // `process_slots`.
        let armar = |slot_del_bloque: u64| {
            let mut justified_slots = JustifiedSlots::new();
            justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 1).unwrap();
            State {
                config: StateConfig { genesis_time: 0 },
                slot: slot_del_bloque,
                latest_block_header: BlockHeader {
                    slot: 2,
                    proposer_index: 2,
                    parent_root: r1,
                    state_root: H256([0x22u8; 32]),
                    body_root: BlockBody::default().hash_tree_root(),
                },
                latest_justified: Checkpoint { slot: 0, root: r0 },
                latest_finalized: Checkpoint { slot: 0, root: r0 },
                historical_block_hashes: SszList::try_from(vec![r0, r1]).unwrap(),
                justified_slots,
                validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
                justifications_roots: Default::default(),
                justifications_validators: JustificationValidators::new(),
            }
        };
        let bloque = |state: &State, slot: u64| Block {
            slot,
            proposer_index: slot % NUM_VALIDATORS as u64,
            parent_root: state.latest_block_header.hash_tree_root(),
            state_root: H256::ZERO,
            body: BlockBody::default(),
        };

        // Bloque en el slot 5: los slots 3 y 4 quedaron vacios.
        let mut state = armar(5);
        let block = bloque(&state, 5);
        let padre = block.parent_root;
        let justificado = state.latest_justified;
        let finalizado = state.latest_finalized;
        process_block_header(&mut state, &block).expect("process_block_header should succeed");
        assert_eq!(
            &state.historical_block_hashes[..],
            &[r0, r1, padre, H256::ZERO, H256::ZERO][..],
            "el historial es el viejo, la raiz del padre y un cero por slot vacio"
        );
        assert_eq!(state.latest_block_header.slot, 5);
        assert_eq!(state.latest_block_header.parent_root, padre);
        assert_eq!(state.latest_block_header.state_root, H256::ZERO);
        // La ventana cubre del finalizado + 1 al slot anterior al bloque.
        assert_eq!(state.justified_slots.len(), 4);
        // El padre no es el del genesis: los checkpoints no se tocan.
        assert_eq!(state.latest_justified, justificado);
        assert_eq!(state.latest_finalized, finalizado);

        // Bloque en el slot 3: no hay slots vacios, el loop no da vueltas.
        let mut state = armar(3);
        let block = bloque(&state, 3);
        let padre = block.parent_root;
        process_block_header(&mut state, &block).expect("process_block_header should succeed");
        assert_eq!(
            &state.historical_block_hashes[..],
            &[r0, r1, padre][..],
            "sin slots vacios solo se agrega la raiz del padre"
        );
        assert_eq!(state.justified_slots.len(), 2);
    }

    /// Test nuestro, sobre un estado con invariantes rotas: la misma raiz dos
    /// veces en `justifications_roots`, cada una con su tramo de votos.
    ///
    /// El original arma el mapa de votos con `.collect()` sobre los pares
    /// (raiz, votos), y un `HashMap` armado asi se queda con los votos de la
    /// ULTIMA aparicion. La primera version de nuestra reescritura se quedaba
    /// con la primera. Esto fija el comportamiento del original.
    ///
    /// El valor esperado sale de leer el original, no de correrlo. Sin
    /// attestations en el bloque, `process_attestations` solo desarma el mapa y
    /// lo vuelve a escribir: una sola raiz, con los votos del segundo tramo.
    /// El camino que ordena arma el mismo diccionario que el que busca, con
    /// raices desordenadas y repetidas.
    #[test]
    fn el_mapa_ordenando_es_el_mapa_buscando() {
        const NUM_VALIDATORS: usize = 3;
        let mut semilla: u64 = 0x9E37_79B9_7F4A_7C15;
        for n in [0usize, 1, 2, 3, 5, 8, 17, 64, 257] {
            let mut raices: Vec<H256> = Vec::new();
            let mut votos = JustificationValidators::with_length(n * NUM_VALIDATORS).unwrap();
            for i in 0..n {
                semilla = semilla.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                // pocas raices distintas, para que haya repetidas
                let b = ((semilla >> 33) % 23) as u8 + 1;
                raices.push(H256([b; 32]));
                if (semilla >> 20) & 1 == 1 {
                    votos.set(i * NUM_VALIDATORS + (i % NUM_VALIDATORS), true).unwrap();
                }
            }
            let state = State {
                config: StateConfig { genesis_time: 0 },
                slot: 10,
                latest_block_header: BlockHeader {
                    slot: 9,
                    proposer_index: 0,
                    parent_root: H256::ZERO,
                    state_root: H256::ZERO,
                    body_root: BlockBody::default().hash_tree_root(),
                },
                latest_justified: Checkpoint { slot: 0, root: H256::ZERO },
                latest_finalized: Checkpoint { slot: 0, root: H256::ZERO },
                historical_block_hashes: SszList::try_from(vec![H256::ZERO; 10]).unwrap(),
                justified_slots: JustifiedSlots::new(),
                validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
                justifications_roots: SszList::try_from(raices).unwrap(),
                justifications_validators: votos,
            };
            let orden = ordenar_indices(&state.justifications_roots);
            assert!(orden_valido(&state.justifications_roots, &orden), "n = {n}");
            let rapido = construir_mapa_desde_orden(&state, NUM_VALIDATORS, &orden);
            let lento = construir_mapa_buscando(&state, NUM_VALIDATORS);
            assert_eq!(rapido.largo(), lento.largo(), "n = {n}");
            for p in 0..lento.largo() {
                let k = lento.clave(p);
                let q = rapido.posicion(&k).expect("la raiz esta");
                assert_eq!(rapido.votos(q), lento.votos(p), "n = {n}");
            }
            for p in 1..rapido.largo() {
                assert!(rapido.clave(p - 1) < rapido.clave(p), "n = {n}");
            }
        }
    }

    #[test]
    fn process_attestations_keeps_the_last_votes_of_a_repeated_justification_root() {
        const NUM_VALIDATORS: usize = 4;
        let r3 = H256([3u8; 32]);

        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 9).unwrap();

        // Dos tramos de cuatro votos: en el primero voto el validador 0, en el
        // segundo el validador 1.
        let mut votos = JustificationValidators::with_length(2 * NUM_VALIDATORS).unwrap();
        votos.set(0, true).unwrap();
        votos.set(NUM_VALIDATORS + 1, true).unwrap();

        let mut state = State {
            config: StateConfig { genesis_time: 0 },
            slot: 10,
            latest_block_header: BlockHeader {
                slot: 9,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(vec![H256::ZERO; 10]).unwrap(),
            justified_slots,
            validators: SszList::try_from(make_validators(NUM_VALIDATORS)).unwrap(),
            justifications_roots: SszList::try_from(vec![r3, r3]).unwrap(),
            justifications_validators: votos,
        };

        let sin_votos: AggregatedAttestations = Vec::new().try_into().unwrap();
        process_attestations(&mut state, &sin_votos).expect("process_attestations should succeed");

        assert_eq!(
            &state.justifications_roots[..],
            &[r3][..],
            "la raiz repetida queda una sola vez"
        );
        assert_eq!(state.justifications_validators.len(), NUM_VALIDATORS);
        assert_eq!(
            state.justifications_validators.get(1),
            Some(true),
            "quedan los votos de la ultima aparicion"
        );
        assert_eq!(
            state.justifications_validators.get(0),
            Some(false),
            "y no los de la primera"
        );
    }

    // ---------------------------------------------------------------------
    // NUEVOS, del 26 nov 2026. Cubren caminos de las funciones reescritas que
    // ningun test ejercitaba. Como en los anteriores, los valores esperados
    // salen de leer el original, no de correrlo.
    // ---------------------------------------------------------------------

    /// Estado de partida de los tests de abajo: cuatro validadores, finalizado
    /// en el slot 0, ventana de slots justificados hasta el 9 con el 3
    /// justificado, e historial de diez slots con `r3` en el 3 y las raices que
    /// se pasan en `raices`. `pendientes` y `votos` son las raices esperando
    /// justificacion y sus votos, cuatro por raiz.
    fn estado_con_el_slot_3_justificado(
        raices: &[(usize, H256)],
        pendientes: Vec<H256>,
        votos: JustificationValidators,
    ) -> State {
        let r3 = H256([3u8; 32]);
        let mut hashes: Vec<H256> = vec![H256::ZERO; 10];
        hashes[3] = r3;
        for &(slot, raiz) in raices {
            hashes[slot] = raiz;
        }

        let mut justified_slots = JustifiedSlots::new();
        justified_slots_ops::extend_to_slot(&mut justified_slots, 0, 9).unwrap();
        justified_slots_ops::set_justified(&mut justified_slots, 0, 3).unwrap();

        State {
            config: StateConfig { genesis_time: 0 },
            slot: 10,
            latest_block_header: BlockHeader {
                slot: 9,
                proposer_index: 0,
                parent_root: H256::ZERO,
                state_root: H256::ZERO,
                body_root: BlockBody::default().hash_tree_root(),
            },
            latest_justified: Checkpoint { slot: 3, root: r3 },
            latest_finalized: Checkpoint {
                slot: 0,
                root: H256::ZERO,
            },
            historical_block_hashes: SszList::try_from(hashes).unwrap(),
            justified_slots,
            validators: SszList::try_from(make_validators(4)).unwrap(),
            justifications_roots: SszList::try_from(pendientes).unwrap(),
            justifications_validators: votos,
        }
    }

    /// Una lista de votos de `largo` bits con los indices de `prendidos` en uno.
    fn votos_con(prendidos: &[usize], largo: usize) -> JustificationValidators {
        let mut v = JustificationValidators::with_length(largo).unwrap();
        for &i in prendidos {
            v.set(i, true).unwrap();
        }
        v
    }

    /// Los indices en uno de una lista de votos, en orden.
    fn prendidos_de(v: &JustificationValidators) -> Vec<usize> {
        (0..v.len()).filter(|&i| v.get(i) == Some(true)).collect()
    }

    /// El tercer error que vivia adentro del loop: el que propaga el `?` de
    /// `is_valid_vote` (leanSpec #1023). Los otros dos ya tenian test.
    ///
    /// La ventana cubre los slots 1 a 9, o sea nueve bits. Un voto con el
    /// target en el slot 10 pide el bit de indice 9, que no existe: el bloque
    /// entero se rechaza con `JustifiedSlotOutOfRange`, y el estado no cambia
    /// porque es la primera attestation.
    ///
    /// Con el source en el slot 10 pasa lo mismo, y el error nombra al source:
    /// se lo mira antes que al target.
    #[test]
    fn process_attestations_rejects_a_slot_past_the_justified_window() {
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let antes =
            estado_con_el_slot_3_justificado(&[(4, r4)], Vec::new(), JustificationValidators::new());

        // Target fuera de la ventana.
        let mut state = antes.clone();
        let atts: AggregatedAttestations =
            vec![make_attestation(3, (3, r3), (10, r4), (4, r4), &[0, 1, 2], 4)]
                .try_into()
                .unwrap();
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(
                err,
                Error::JustifiedSlotOutOfRange {
                    slot: 10,
                    finalized_slot: 0,
                    tracked_length: 9
                }
            ),
            "expected JustifiedSlotOutOfRange for the target, got {err:?}"
        );
        assert_eq!(state, antes, "el rechazo no puede tocar el estado");

        // Source fuera de la ventana, con el target todavia mas lejos.
        let mut state = antes.clone();
        let atts: AggregatedAttestations =
            vec![make_attestation(3, (10, r3), (11, r4), (4, r4), &[0, 1, 2], 4)]
                .try_into()
                .unwrap();
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(
                err,
                Error::JustifiedSlotOutOfRange {
                    slot: 10,
                    finalized_slot: 0,
                    tracked_length: 9
                }
            ),
            "expected JustifiedSlotOutOfRange for the source, got {err:?}"
        );
        assert_eq!(state, antes, "el rechazo no puede tocar el estado");
    }

    /// Un error en la segunda attestation NO deshace lo que hizo la primera.
    /// El original corta con `return Err` adentro del loop, sobre un `&mut
    /// State` que ya modifico; la reescritura junta el error en una bandera y
    /// tiene que dejar el estado exactamente igual.
    ///
    /// La primera attestation justifica el slot 4 desde el 3 con tres votos de
    /// cuatro. Entre el 3 y el 4 no hay slots, asi que tambien finaliza el 3:
    /// la ventana se corre tres lugares y queda de seis bits (slots 4 a 9).
    /// La segunda vota un target en el slot 10, que ahora pide el bit de
    /// indice 6 de una ventana de seis: `JustifiedSlotOutOfRange`, con el
    /// finalizado y el largo NUEVOS.
    ///
    /// Las raices pendientes del estado de partida estan a proposito
    /// desordenadas (`r9` antes que `r6`). Si la funcion llegara a serializar
    /// saldrian ordenadas; como el error corta antes, tienen que quedar como
    /// estaban.
    #[test]
    fn process_attestations_error_keeps_what_earlier_attestations_changed() {
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let r6 = H256([6u8; 32]);
        let r9 = H256([9u8; 32]);
        let antes = estado_con_el_slot_3_justificado(
            &[(4, r4), (6, r6), (9, r9)],
            vec![r9, r6],
            votos_con(&[0, 7], 8),
        );
        let mut state = antes.clone();

        let atts: AggregatedAttestations = vec![
            make_attestation(3, (3, r3), (4, r4), (4, r4), &[0, 1, 2], 4),
            make_attestation(3, (3, r3), (10, r4), (4, r4), &[0], 4),
        ]
        .try_into()
        .unwrap();

        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(
                err,
                Error::JustifiedSlotOutOfRange {
                    slot: 10,
                    finalized_slot: 3,
                    tracked_length: 6
                }
            ),
            "expected JustifiedSlotOutOfRange after the window moved, got {err:?}"
        );

        // Lo que hizo la primera attestation queda.
        assert_eq!(state.latest_justified, Checkpoint { slot: 4, root: r4 });
        assert_eq!(state.latest_finalized, Checkpoint { slot: 3, root: r3 });
        assert_eq!(state.justified_slots.len(), 6);
        assert_eq!(state.justified_slots.get(0), Some(true), "el slot 4 quedo justificado");
        assert_eq!(state.justified_slots.count_ones(), 1);

        // Y no se serializo: raices y votos son los del estado de partida.
        assert_eq!(&state.justifications_roots[..], &[r9, r6][..]);
        assert_eq!(state.justifications_validators, antes.justifications_validators);
    }

    /// El camino feliz de `try_finalize`, que no tenia test: la finalidad
    /// avanza, la ventana se corre y se podan las raices pendientes que
    /// quedaron en el slot finalizado o antes.
    ///
    /// Tres votos de cuatro justifican el slot 4 desde el 3, y con eso se
    /// finaliza el 3. De las cuatro raices pendientes:
    ///   - `r2` esta en el slot 2, que no supera al finalizado: se poda;
    ///   - `r6` y `r9` estan en los slots 6 y 9: quedan;
    ///   - `rx` no esta en el historial: se poda (es la rama del `warn!`).
    ///
    /// Lo que queda se escribe ordenado y con los votos de cada raiz en su
    /// tramo: el validador 1 para `r6` (bit 1) y los validadores 2 y 3 para
    /// `r9` (bits 4+2 y 4+3).
    #[test]
    fn process_attestations_finalizes_shifts_the_window_and_prunes() {
        let r2 = H256([2u8; 32]);
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let r6 = H256([6u8; 32]);
        let r9 = H256([9u8; 32]);
        let rx = H256([0xAAu8; 32]);
        let mut state = estado_con_el_slot_3_justificado(
            &[(2, r2), (4, r4), (6, r6), (9, r9)],
            vec![r2, r6, r9, rx],
            // r2: validador 0. r6: validador 1. r9: validadores 2 y 3. rx: validador 0.
            votos_con(&[0, 4 + 1, 8 + 2, 8 + 3, 12], 16),
        );

        let atts: AggregatedAttestations =
            vec![make_attestation(3, (3, r3), (4, r4), (4, r4), &[0, 1, 2], 4)]
                .try_into()
                .unwrap();
        process_attestations(&mut state, &atts).expect("process_attestations should succeed");

        assert_eq!(state.latest_justified, Checkpoint { slot: 4, root: r4 });
        assert_eq!(state.latest_finalized, Checkpoint { slot: 3, root: r3 });

        // La ventana paso de nueve bits (slots 1 a 9) a seis (slots 4 a 9), y
        // el unico justificado que queda adentro es el 4.
        assert_eq!(state.justified_slots.len(), 6);
        assert_eq!(state.justified_slots.get(0), Some(true));
        assert_eq!(state.justified_slots.count_ones(), 1);

        assert_eq!(&state.justifications_roots[..], &[r6, r9][..]);
        assert_eq!(state.justifications_validators.len(), 8);
        assert_eq!(prendidos_de(&state.justifications_validators), vec![1, 6, 7]);
    }

    /// `serialize_justifications` con mas de una raiz, que no tenia test:
    /// las raices salen ordenadas y cada una se lleva sus votos al tramo que
    /// le toca.
    ///
    /// El estado de partida trae `r9` antes que `r6`, con un voto cada una. El
    /// bloque agrega un voto solo para `r4`, que no alcanza la supermayoria
    /// (uno de cuatro) y por eso queda pendiente. Salen `r4`, `r6`, `r9`: la
    /// nueva va primera aunque entro ultima, y `r6` y `r9` cambian de lugar
    /// con sus votos.
    #[test]
    fn process_attestations_writes_pending_roots_sorted_with_their_votes() {
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let r6 = H256([6u8; 32]);
        let r9 = H256([9u8; 32]);
        let mut state = estado_con_el_slot_3_justificado(
            &[(4, r4), (6, r6), (9, r9)],
            vec![r9, r6],
            // r9: validador 0. r6: validador 3.
            votos_con(&[0, 4 + 3], 8),
        );

        let atts: AggregatedAttestations =
            vec![make_attestation(3, (3, r3), (4, r4), (4, r4), &[2], 4)]
                .try_into()
                .unwrap();
        process_attestations(&mut state, &atts).expect("process_attestations should succeed");

        // Nada se justifico ni se finalizo.
        assert_eq!(state.latest_justified, Checkpoint { slot: 3, root: r3 });
        assert_eq!(state.latest_finalized.slot, 0);

        assert_eq!(&state.justifications_roots[..], &[r4, r6, r9][..]);
        assert_eq!(state.justifications_validators.len(), 12);
        // r4: validador 2. r6: validador 3, ahora en el segundo tramo. r9:
        // validador 0, ahora en el tercero.
        assert_eq!(prendidos_de(&state.justifications_validators), vec![2, 4 + 3, 8]);
    }

    /// El tope de datos de attestation distintos por bloque (leanSpec #536).
    /// El original los cuenta con un `HashSet`; la reescritura, con dos loops.
    /// No habia test que mirara ese conteo.
    ///
    /// Los datos de abajo solo difieren en el campo `slot`, que alcanza para
    /// que sean distintos. Se cuentan los DISTINTOS, no las attestations:
    ///   - ocho datos distintos, cada uno dos veces (16 attestations): pasa;
    ///   - nueve distintos: se rechaza, con `count: 9`;
    ///   - nueve distintos y tres repetidos (12 attestations): `count` sigue
    ///     siendo 9.
    /// El chequeo es el primero de la funcion, asi que el rechazo no toca el
    /// estado.
    #[test]
    fn process_attestations_counts_distinct_attestation_data() {
        let r3 = H256([3u8; 32]);
        let r4 = H256([4u8; 32]);
        let antes =
            estado_con_el_slot_3_justificado(&[(4, r4)], Vec::new(), JustificationValidators::new());
        let voto = |slot: u64| make_attestation(slot, (3, r3), (4, r4), (4, r4), &[0], 4);

        // Ocho distintos, cada uno dos veces.
        let mut state = antes.clone();
        let mut atts: Vec<AggregatedAttestation> = (0..8).map(voto).collect();
        atts.extend((0..8).map(voto));
        assert_eq!(atts.len(), 16);
        let atts: AggregatedAttestations = atts.try_into().unwrap();
        process_attestations(&mut state, &atts).expect("ocho datos distintos entran");
        // Todos votan lo mismo con el validador 0: una raiz pendiente, un voto.
        assert_eq!(&state.justifications_roots[..], &[r4][..]);
        assert_eq!(prendidos_de(&state.justifications_validators), vec![0]);

        // Nueve distintos.
        let mut state = antes.clone();
        let atts: AggregatedAttestations =
            (0..9).map(voto).collect::<Vec<_>>().try_into().unwrap();
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(err, Error::TooManyAttestationData { count: 9, max: 8 }),
            "expected TooManyAttestationData with count 9, got {err:?}"
        );
        assert_eq!(state, antes, "el rechazo no puede tocar el estado");

        // Nueve distintos y tres repetidos.
        let mut state = antes.clone();
        let mut atts: Vec<AggregatedAttestation> = (0..9).map(voto).collect();
        atts.extend((0..3).map(voto));
        let atts: AggregatedAttestations = atts.try_into().unwrap();
        let err = process_attestations(&mut state, &atts).unwrap_err();
        assert!(
            matches!(err, Error::TooManyAttestationData { count: 9, max: 8 }),
            "expected TooManyAttestationData with count 9, got {err:?}"
        );
        assert_eq!(state, antes, "el rechazo no puede tocar el estado");
    }

    /// Con mas datos distintos que el tope, `contar_datos_distintos` ordena
    /// las attestations por su dato y cuenta los cambios entre vecinos. Tiene
    /// que dar lo mismo que contar buscando, y el chequeo del orden tiene que
    /// pasar: si no pasara, se contaria buscando y el costo volveria a ser
    /// cuadratico sin que ningun resultado cambie.
    ///
    /// Los datos se arman variando un campo por vez, para que el orden tenga
    /// que mirar los siete, con repetidos mezclados y en desorden.
    #[test]
    fn contar_datos_distintos_ordenando_da_lo_mismo_que_buscando() {
        let raiz = |x: u64| {
            let mut b = [0u8; 32];
            b[0] = (x % 251) as u8;
            b[31] = (x / 251) as u8;
            H256(b)
        };
        // Un generador congruencial: numeros fijos, sin dependencias.
        let mut semilla: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut azar = move |m: u64| {
            semilla = semilla.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (semilla >> 33) % m
        };
        for &(n, variedad) in
            &[(0usize, 1u64), (1, 1), (9, 1), (10, 2), (64, 2), (300, 3), (1000, 4), (4096, 2)]
        {
            let atts: Vec<AggregatedAttestation> = (0..n)
                .map(|_| {
                    let data = AttestationData {
                        slot: azar(variedad),
                        head: Checkpoint { root: raiz(azar(variedad)), slot: azar(variedad) },
                        target: Checkpoint { root: raiz(azar(variedad)), slot: azar(variedad) },
                        source: Checkpoint { root: raiz(azar(variedad)), slot: azar(variedad) },
                    };
                    AggregatedAttestation { aggregation_bits: AggregationBits::new(), data }
                })
                .collect();
            let atts: AggregatedAttestations = atts.try_into().unwrap();
            let orden = ordenar_datos(&atts);
            assert!(orden_de_datos_valido(&atts, &orden), "n = {n}");
            let esperado = contar_buscando(&atts);
            assert_eq!(contar_corridas(&atts, &orden), esperado, "n = {n}");
            assert_eq!(contar_datos_distintos(&atts), esperado, "n = {n}");
            assert_eq!(pasa_el_tope(&atts), esperado > MAX_ATTESTATIONS_DATA, "n = {n}");
        }

        // 4096 datos todos distintos, en orden decreciente.
        let atts: Vec<AggregatedAttestation> = (0..4096u64)
            .map(|i| AggregatedAttestation {
                aggregation_bits: AggregationBits::new(),
                data: AttestationData {
                    slot: 7,
                    head: Checkpoint { root: raiz(4095 - i), slot: 1 },
                    target: Checkpoint { root: raiz(3), slot: 2 },
                    source: Checkpoint { root: raiz(4), slot: 3 },
                },
            })
            .collect();
        let atts: AggregatedAttestations = atts.try_into().unwrap();
        let orden = ordenar_datos(&atts);
        assert!(orden_de_datos_valido(&atts, &orden));
        assert_eq!(contar_datos_distintos(&atts), 4096);

        // Un orden que no nombra todas las attestations, o que deja datos
        // iguales separados, no pasa el chequeo.
        let dato = |s: u64| AggregatedAttestation {
            aggregation_bits: AggregationBits::new(),
            data: AttestationData { slot: s, ..AttestationData::default() },
        };
        let atts: AggregatedAttestations = vec![dato(1), dato(2), dato(1)].try_into().unwrap();
        assert!(orden_de_datos_valido(&atts, &vec![0, 2, 1]));
        assert!(!orden_de_datos_valido(&atts, &vec![0, 1, 2]));
        assert!(!orden_de_datos_valido(&atts, &vec![0, 0, 1]));
        assert!(!orden_de_datos_valido(&atts, &vec![0, 2]));
        assert!(!orden_de_datos_valido(&atts, &vec![0, 2, 3]));
    }

    // ---------------------------------------------------------------------
    // DE ETHLAMBDA, del parche de dic 2026. Nueve tests que el parche agrega
    // a su modulo y que no teniamos, copiados. Los otros que agrega son los
    // nuestros de arriba, portados por ellos. Cambian los nombres de los
    // auxiliares y, en uno, el tipo del mapa de votos.
    // ---------------------------------------------------------------------

    fn block_at(state: &State, slot: u64) -> Block {
        Block {
            slot,
            proposer_index: slot % state.validators.len() as u64,
            parent_root: state.latest_block_header.hash_tree_root(),
            state_root: H256::ZERO,
            body: BlockBody::default(),
        }
    }

    #[test]
    fn same_slot_supermajority_preserves_the_current_justified_checkpoint() {
        let r4 = H256([4u8; 32]);
        let foreign = H256([0xAAu8; 32]);

        for current_root in [foreign, r4] {
            let mut state =
                estado_con_el_slot_3_justificado(&[(4, r4)], Vec::new(), JustificationValidators::new());
            state.latest_justified = Checkpoint {
                slot: 4,
                root: current_root,
            };
            let atts: AggregatedAttestations = vec![make_attestation(
                3,
                (3, H256([3u8; 32])),
                (4, r4),
                (4, r4),
                &[0, 1, 2],
                4,
            )]
            .try_into()
            .unwrap();

            process_attestations(&mut state, &atts).unwrap();
            assert_eq!(state.latest_justified.slot, 4);
            assert_eq!(state.latest_justified.root, current_root);
            assert_eq!(state.justified_slots.count_ones(), 1);
            assert!(state.justifications_roots.is_empty());
        }
    }

    #[test]
    fn first_block_anchors_both_checkpoint_roots_at_slot_zero() {
        let mut state = State::from_genesis(0, make_validators(4));
        state.slot = 1;
        state.latest_justified.slot = 9;
        state.latest_finalized.slot = 7;
        let block = block_at(&state, 1);
        let parent_root = block.parent_root;

        process_block_header(&mut state, &block).unwrap();

        let expected = Checkpoint {
            slot: 0,
            root: parent_root,
        };
        assert_eq!(state.latest_justified, expected);
        assert_eq!(state.latest_finalized, expected);
    }

    #[test]
    fn slot_gap_rejection_leaves_the_header_input_untouched() {
        let mut state = State::from_genesis(0, make_validators(4));
        state.latest_justified.slot = 9;
        state.latest_finalized.slot = 7;
        state.slot = HISTORICAL_ROOTS_LIMIT as u64 + 1;
        let block = block_at(&state, state.slot);
        let before = state.clone();

        let err = process_block_header(&mut state, &block).unwrap_err();
        assert!(matches!(
            err,
            Error::SlotGapTooLarge { gap, current: 0, .. }
                if gap == HISTORICAL_ROOTS_LIMIT as u64
        ));
        assert_eq!(state, before);
    }

    #[test]
    fn slot_gap_arithmetic_overflow_is_rejected_without_mutation() {
        let mut state = State::from_genesis(0, make_validators(4));
        state.historical_block_hashes = SszList::try_from(vec![H256::ZERO]).unwrap();
        state.slot = u64::MAX;
        let block = block_at(&state, state.slot);
        let before = state.clone();

        let err = process_block_header(&mut state, &block).unwrap_err();
        assert!(matches!(
            err,
            Error::SlotGapTooLarge { gap, current: 1, .. } if gap == u64::MAX - 1
        ));
        assert_eq!(state, before);
    }

    #[test]
    fn finalization_at_the_maximum_slot_does_not_overflow() {
        let mut state =
            estado_con_el_slot_3_justificado(&[], Vec::new(), JustificationValidators::new());
        let before = state.clone();
        let source = Checkpoint {
            slot: u64::MAX,
            root: H256([3u8; 32]),
        };
        let target = Checkpoint {
            slot: u64::MAX,
            root: H256([4u8; 32]),
        };
        // CAMBIADO: el mapa de votos es el de este crate.
        let mut justifications = MapaVotos::nuevo();
        let root_to_slot = HashMap::new();

        try_finalize(
            &mut state,
            source,
            target,
            &mut justifications,
            &root_to_slot,
        );
        assert_eq!(state, before);
    }

    #[test]
    fn pruning_uses_the_latest_occurrence_of_a_repeated_historical_root() {
        let root = |i| H256([i; 32]);
        let a = root(0x21);
        let b = root(0x22);
        let mut hashes: Vec<_> = (0..9u8).map(|i| root(0x10 + i)).collect();
        hashes[2] = a;
        hashes[5] = a;
        hashes[3] = b;
        hashes[7] = b;
        hashes.push(root(0x19));

        let mut justified_slots = JustifiedSlots::with_length(9).unwrap();
        justified_slots.set(5, true).unwrap();
        let mut state = estado_con_el_slot_3_justificado(
            &[],
            vec![hashes[6], hashes[8], a, b],
            votos_con(&[0, 5, 10, 12, 15], 16),
        );
        state.historical_block_hashes = SszList::try_from(hashes.clone()).unwrap();
        state.justified_slots = justified_slots;
        state.latest_justified = Checkpoint {
            slot: 6,
            root: hashes[6],
        };
        let atts: AggregatedAttestations = vec![make_attestation(
            9,
            (6, hashes[6]),
            (9, root(0x19)),
            (9, root(0x19)),
            &[0, 1, 2],
            4,
        )]
        .try_into()
        .unwrap();

        process_attestations(&mut state, &atts).unwrap();

        assert_eq!(state.latest_justified.slot, 9);
        assert_eq!(state.latest_finalized.slot, 6);
        assert_eq!(&state.justifications_roots[..], &[hashes[8], b]);
        assert_eq!(
            prendidos_de(&state.justifications_validators),
            vec![1, 4, 7]
        );
    }

    #[test]
    fn history_limit_accepts_the_exact_boundary_and_rejects_the_next_block() {
        let limit = HISTORICAL_ROOTS_LIMIT as u64;
        let mut state = State::from_genesis(0, make_validators(4));
        state.slot = limit;
        let block = block_at(&state, limit);
        process_block_header(&mut state, &block).unwrap();
        assert_eq!(state.historical_block_hashes.len(), HISTORICAL_ROOTS_LIMIT);

        state.slot = limit + 1;
        let block = block_at(&state, limit + 1);
        let before = state.clone();
        let err = process_block_header(&mut state, &block).unwrap_err();
        assert!(matches!(err, Error::SlotGapTooLarge { .. }));
        assert_eq!(state, before);
    }

    #[test]
    fn chain_matching_rejects_slots_that_do_not_fit_the_chain_index() {
        let root = H256([1u8; 32]);
        let data = AttestationData {
            slot: u64::MAX,
            source: Checkpoint {
                slot: u64::MAX,
                root,
            },
            target: Checkpoint { slot: 0, root },
            head: Checkpoint { slot: 0, root },
        };
        assert!(!attestation_data_matches_chain(&[root], &data));
    }

    #[test]
    fn justifiability_rejects_a_pronic_distance_when_four_delta_overflows() {
        let large = (1u64 << 31) * ((1u64 << 31) + 1);
        let previous = ((1u64 << 31) - 1) * (1u64 << 31);
        assert!(!slot_is_justifiable_after(large, 0));
        assert!(slot_is_justifiable_after(previous, 0));
    }
}
