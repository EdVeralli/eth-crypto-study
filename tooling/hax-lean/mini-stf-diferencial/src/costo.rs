//! Mediciones de costo: las dos versiones sobre entradas adversarias.
//!
//! No forman parte de la comparacion de todos los dias: estan con `#[ignore]`
//! y se corren con `medir.sh`, compiladas con optimizacion. Cada medicion
//! corre `process_block` de ethlambda y el de mini-stf sobre el mismo estado y
//! el mismo bloque, exige el mismo resultado y el mismo estado final, y anota
//! cuanto tardo cada una. Se mide `process_block` y no `state_transition`
//! para dejar afuera el hash del estado, que es el mismo en los dos lados.
//!
//! Los tiempos dependen de la maquina. Lo que importa es la razon entre las
//! dos columnas y como crece con el tamano.

use std::time::Instant;

use ethlambda_state_transition as et;
use ethlambda_types::{
    attestation::AggregatedAttestation,
    block::{Block, BlockBody},
    checkpoint::Checkpoint,
    primitives::{H256, HashTreeRoot as _},
    state::State,
};

use crate::azar::Azar;
use crate::generador::{validadores, voto};
use crate::puente::{bloque_n, estado_n, estado_s, ventana_de, votos_de};

/// La raiz del slot `i`: 32 bytes que salen de `i`, distintos de cero y
/// distintos entre si. Como un hash de verdad, dos raices difieren casi
/// siempre en el primer byte.
fn raiz_num(i: u64) -> H256 {
    let mut az = Azar::nuevo(i ^ 0xC057_0000);
    let mut b = [0u8; 32];
    for k in 0..4 {
        b[k * 8..k * 8 + 8].copy_from_slice(&az.u64().to_le_bytes());
    }
    b[31] |= 1;
    H256(b)
}

fn punto(slot: u64) -> Checkpoint {
    Checkpoint { slot, root: raiz_num(slot) }
}

/// Un estado con el historial de `largo_hist` slots, finalizado en el slot 0,
/// justificado en `justificado`, y con las raices de `pendientes` esperando
/// justificacion, cada una con el voto del validador 0. Las raices pendientes
/// van ordenadas, como las deja la STF; con `al_reves`, en el orden contrario
/// (un estado que la STF nunca escribe).
fn estado(largo_hist: usize, pendientes: &[u64], n_validadores: usize, justificado: u64, al_reves: bool) -> State {
    let hist: Vec<H256> = (0..largo_hist as u64).map(raiz_num).collect();
    let mut st = State::from_genesis(0, validadores(n_validadores));
    st.slot = largo_hist as u64;
    st.latest_block_header.slot = largo_hist as u64;
    st.latest_finalized = punto(0);
    st.latest_justified = punto(justificado);
    let mut ventana = vec![false; largo_hist - 1];
    if justificado > 0 {
        ventana[justificado as usize - 1] = true;
    }
    st.justified_slots = ventana_de(&ventana);
    let mut raices: Vec<H256> = pendientes.iter().map(|&s| hist[s as usize].clone()).collect();
    raices.sort();
    if al_reves {
        raices.reverse();
    }
    let mut votos = vec![false; raices.len() * n_validadores];
    for i in 0..raices.len() {
        votos[i * n_validadores] = true;
    }
    st.justifications_roots = raices.try_into().unwrap();
    st.justifications_validators = votos_de(&votos);
    st.historical_block_hashes = hist.try_into().unwrap();
    st
}

/// El menor de varios tiempos de `f`, en segundos, y su ultimo resultado.
/// Repite hasta juntar medio segundo o veinte corridas.
fn cronometrar<T>(mut f: impl FnMut() -> (f64, T)) -> (f64, T) {
    let (mut mejor, mut ultimo) = f();
    let mut total = mejor;
    let mut corridas = 1;
    while total < 0.5 && corridas < 20 {
        let (t, r) = f();
        mejor = mejor.min(t);
        total += t;
        corridas += 1;
        ultimo = r;
    }
    (mejor, ultimo)
}

fn en_ms(s: f64) -> String {
    let ms = s * 1000.0;
    if ms >= 100.0 {
        format!("{ms:.0} ms")
    } else if ms >= 1.0 {
        format!("{ms:.1} ms")
    } else {
        format!("{ms:.3} ms")
    }
}

/// Corre el bloque de `atts` sobre `pre` por las dos versiones y devuelve el
/// renglon de la tabla.
fn medir(nombre: &str, pre: &State, atts: Vec<AggregatedAttestation>) -> String {
    let slot = pre.slot + 1;
    let mut base = pre.clone();
    et::process_slots(&mut base, slot).unwrap();
    let n = base.validators.len() as u64;
    let bloque = Block {
        slot,
        proposer_index: (0..n).find(|&i| et::is_proposer(i, slot, n)).unwrap_or(0),
        parent_root: base.latest_block_header.hash_tree_root(),
        state_root: H256::ZERO,
        body: BlockBody { attestations: atts.try_into().unwrap() },
    };
    let base_n = estado_n(&base);
    let bloque_nuestro = bloque_n(&bloque);

    let (t_s, (res_s, fin_s)) = cronometrar(|| {
        let mut st = base.clone();
        let t = Instant::now();
        let r = et::process_block(&mut st, &bloque);
        let d = t.elapsed().as_secs_f64();
        (d, (r.map_err(|e| e.to_string()), st))
    });
    let (t_n, (res_n, fin_n)) = cronometrar(|| {
        let mut st = base_n.clone();
        let t = Instant::now();
        let r = crate::stf::process_block(&mut st, &bloque_nuestro);
        let d = t.elapsed().as_secs_f64();
        (d, (r.map_err(|e| e.to_string()), st))
    });

    assert_eq!(res_s, res_n, "{nombre}: resultado distinto");
    assert!(estado_s(&fin_n) == fin_s, "{nombre}: estado final distinto");
    let salida = match &res_s {
        Ok(()) => "acepta".to_string(),
        Err(e) => format!("rechaza: {}", e.chars().take(40).collect::<String>()),
    };
    format!(
        "| {nombre} | {} | {} | {:.1} | {salida} |",
        en_ms(t_s),
        en_ms(t_n),
        t_n / t_s.max(1e-9)
    )
}

fn imprimir(titulo: &str, renglones: &[String]) {
    println!("\n### {titulo}\n");
    println!("| Caso | ethlambda | mini-stf | veces | salida |");
    println!("|---|---|---|---|---|");
    for r in renglones {
        println!("{r}");
    }
}

/// Los tamanos de la lista de raices pendientes. El ultimo es el mayor que
/// entra con el historial lleno, y tarda minutos: va solo con COSTO_MAXIMO=1.
fn tamanos() -> Vec<usize> {
    let mut v = vec![1024, 4096, 16384, 65536];
    if std::env::var("COSTO_MAXIMO").is_ok() {
        v.push(262_100);
    }
    v
}

/// Los primeros slots justificables despues del finalizado en 0 que no estan
/// entre las pendientes de los estados de abajo (que arrancan en el slot 40).
const OBJETIVOS: [u64; 8] = [1, 2, 3, 4, 5, 6, 9, 12];

/// `r` raices pendientes en orden, y un bloque sin attestations: lo unico que
/// corre es armar el mapa de votos desde el estado y volver a escribirlo.
#[test]
#[ignore]
fn costo_de_las_raices_pendientes() {
    let mut t = Vec::new();
    for r in tamanos() {
        let pend: Vec<u64> = (40..40 + r as u64).collect();
        let st = estado(r + 41, &pend, 4, 0, false);
        t.push(medir(&format!("{r} raices, bloque vacio"), &st, vec![]));
    }
    imprimir("Raices pendientes, bloque vacio", &t);

    // Ocho votos, cada uno a una raiz nueva, sin llegar a justificar: ocho
    // busquedas que no encuentran, y ocho raices que ordenar.
    let mut t = Vec::new();
    for r in tamanos() {
        let pend: Vec<u64> = (40..40 + r as u64).collect();
        let st = estado(r + 41, &pend, 4, 0, false);
        let atts = OBJETIVOS.iter().map(|&s| voto(st.slot + 1, punto(0), punto(s), punto(s), &[1], 4)).collect();
        t.push(medir(&format!("{r} raices, 8 raices nuevas"), &st, atts));
    }
    imprimir("Raices pendientes, ocho votos a raices nuevas", &t);
}

/// Ocho votos que justifican cada uno su objetivo: ocho veces `sin`, que
/// reconstruye el mapa entero.
#[test]
#[ignore]
fn costo_de_justificar() {
    let mut t = Vec::new();
    for (r, v) in [(4096usize, 4usize), (16384, 4), (4096, 1024)] {
        let pend: Vec<u64> = (40..40 + r as u64).collect();
        let st = estado(r + 41, &pend, v, 0, false);
        let prendidos: Vec<usize> = (0..(2 * v).div_ceil(3)).collect();
        let atts = OBJETIVOS.iter().map(|&s| voto(st.slot + 1, punto(0), punto(s), punto(s), &prendidos, v)).collect();
        t.push(medir(&format!("{r} raices, {v} validadores, 8 justificaciones"), &st, atts));
    }
    imprimir("Justificar con raices pendientes", &t);
}

/// La fuente esta en el slot 1 y el objetivo lejos: entre los dos hay un slot
/// justificable enseguida. El original corta ahi; la reescritura recorre todo.
#[test]
#[ignore]
fn costo_de_buscar_un_slot_justificable() {
    let largo = 262_100usize;
    let st = estado(largo, &[], 4, 1, false);
    let mut t = Vec::new();
    for cuantos in [1u64, 8] {
        let atts = (0..cuantos)
            .map(|k| {
                let q = 511 - k;
                voto(st.slot + 1, punto(1), punto(q * q), punto(q * q), &[0, 1, 2], 4)
            })
            .collect();
        t.push(medir(&format!("historial de {largo}, {cuantos} justificaciones lejanas"), &st, atts));
    }
    imprimir("Buscar un slot justificable entre la fuente y el objetivo", &t);
}

/// 4096 attestations. Con todos los datos distintos el bloque se rechaza, pero
/// antes hay que contarlos. Con ocho datos el bloque es valido.
#[test]
#[ignore]
fn costo_de_contar_los_datos() {
    let st = estado(64, &[], 4, 0, false);
    let slot = st.slot + 1;
    let mut t = Vec::new();

    // Ningun voto cuenta: la fuente (slot 7) no esta justificada.
    let dato = |k: u64| voto(k, punto(7), punto(9), punto(9), &[0], 4);
    let distintos: Vec<AggregatedAttestation> = (0..4096u64).map(dato).collect();
    t.push(medir("4096 attestations, 4096 datos distintos", &st, distintos));

    let alternados: Vec<AggregatedAttestation> = (0..4096u64).map(|i| dato(slot + i % 8)).collect();
    t.push(medir("4096 attestations, 8 datos alternados", &st, alternados));

    // Siete datos al principio y el octavo recien por la mitad.
    let tardio: Vec<AggregatedAttestation> =
        (0..4096u64).map(|i| dato(slot + if i < 2048 { i % 7 } else { 7 })).collect();
    t.push(medir("4096 attestations, el octavo dato desde la mitad", &st, tardio));
    imprimir("Contar los datos distintos", &t);
}

/// Las dos busquedas que solo importan cuando el bloque o el estado estan mal.
#[test]
#[ignore]
fn costo_de_las_busquedas_que_terminan_en_error() {
    let mut t = Vec::new();

    // Un bit fuera de rango al principio de una lista de 4096 bits.
    let st = estado(64, &[], 1, 0, false);
    let v = voto(st.slot + 1, punto(0), punto(1), punto(1), &[0, 1], 4096);
    t.push(medir("bit fuera de rango en el lugar 1 de 4096", &st, vec![v]));

    // Una raiz pendiente en cero. Ordenadas, el cero queda primero.
    let r = 262_100usize;
    let pend: Vec<u64> = (40..40 + r as u64).collect();
    let mut st = estado(r + 41, &pend, 4, 0, false);
    let mut raices: Vec<H256> = st.justifications_roots.iter().cloned().collect();
    raices[0] = H256::ZERO;
    st.justifications_roots = raices.try_into().unwrap();
    t.push(medir(&format!("{r} raices, la primera en cero"), &st, vec![]));
    imprimir("Busquedas que terminan en error", &t);
}

/// Las raices pendientes en orden decreciente. La STF nunca escribe un estado
/// asi; es el peor caso del ordenamiento por insercion.
#[test]
#[ignore]
fn costo_con_las_raices_al_reves() {
    let mut t = Vec::new();
    for r in tamanos() {
        let pend: Vec<u64> = (40..40 + r as u64).collect();
        let st = estado(r + 41, &pend, 4, 0, true);
        t.push(medir(&format!("{r} raices al reves, bloque vacio"), &st, vec![]));
    }
    imprimir("Raices pendientes en orden decreciente (estado que la STF no escribe)", &t);
}
