//! Bloques y estados para comparar: validos, invalidos y mal formados.
//!
//! Todo se arma con los tipos y las funciones publicas de ethlambda. Las
//! raices las calcula su codigo.

use ethlambda_state_transition as et;
use ethlambda_types::{
    attestation::{AggregatedAttestation, AggregationBits, AttestationData},
    block::{Block, BlockBody},
    checkpoint::Checkpoint,
    primitives::{H256, HashTreeRoot as _},
    state::{State, Validator},
};

use crate::azar::Azar;
use crate::comparar::capturar;
use crate::puente::{bits_de_ventana, bits_de_votos, ventana_de, votos_de};

pub fn validadores(n: usize) -> Vec<Validator> {
    (0..n)
        .map(|i| Validator {
            attestation_pubkey: [i as u8; 32],
            proposal_pubkey: [(i as u8).wrapping_add(100); 32],
            index: i as u64,
        })
        .collect()
}

/// Una raiz que no sale de ningun bloque. Son pocas a proposito, para que se
/// repitan.
pub fn raiz_rara(az: &mut Azar) -> H256 {
    H256([0xA0 + az.hasta(4) as u8; 32])
}

pub fn voto(
    slot: u64,
    source: Checkpoint,
    target: Checkpoint,
    head: Checkpoint,
    prendidos: &[usize],
    largo: usize,
) -> AggregatedAttestation {
    let mut bits = AggregationBits::with_length(largo).unwrap();
    for &i in prendidos {
        bits.set(i, true).unwrap();
    }
    AggregatedAttestation { aggregation_bits: bits, data: AttestationData { slot, head, target, source } }
}

/// La raiz del padre que tiene que llevar un bloque en `slot` sobre `pre`: la
/// del ultimo header despues de `process_slots`. Si el estado no deja avanzar
/// (slot viejo, estado roto), la del header tal como esta.
pub fn raiz_del_padre(pre: &State, slot: u64) -> H256 {
    let mut st = pre.clone();
    let (_, r) = capturar(|| {
        et::process_slots(&mut st, slot).map_err(|e| e.to_string())?;
        Ok(st.latest_block_header.hash_tree_root())
    });
    r.unwrap_or_else(|| {
        let (_, r) = capturar(|| Ok(pre.latest_block_header.hash_tree_root()));
        r.unwrap_or(H256::ZERO)
    })
}

/// El historial que va a ver un bloque en `slot` despues de procesar su
/// header: lo que habia, la raiz del padre, y un cero por cada slot salteado.
/// El indice es el slot.
pub fn historial_visto(pre: &State, slot: u64, raiz_padre: H256) -> Vec<H256> {
    let mut v: Vec<H256> = pre.historical_block_hashes.iter().cloned().collect();
    v.push(raiz_padre);
    let mut faltan = slot.saturating_sub(v.len() as u64).min(64);
    while faltan > 0 {
        v.push(H256::ZERO);
        faltan -= 1;
    }
    v
}

/// Arma un bloque para `pre` en `slot` con las attestations dadas, usando el
/// codigo de ethlambda: proponente, raiz del padre y raiz del estado que
/// resulta. Si su `process_block` no acepta el cuerpo, la raiz del estado
/// queda en cero: ese bloque se va a rechazar igual, antes de mirarla.
pub fn armar(pre: &State, slot: u64, atts: Vec<AggregatedAttestation>) -> Block {
    let n = pre.validators.len() as u64;
    let proposer_index = (0..n).find(|&i| et::is_proposer(i, slot, n)).unwrap_or(0);
    let mut b = Block {
        slot,
        proposer_index,
        parent_root: raiz_del_padre(pre, slot),
        state_root: H256::ZERO,
        body: BlockBody { attestations: atts.try_into().unwrap() },
    };
    let mut st = pre.clone();
    let (_, raiz) = capturar(|| {
        et::process_slots(&mut st, slot).map_err(|e| e.to_string())?;
        et::process_block(&mut st, &b).map_err(|e| e.to_string())?;
        Ok(st.hash_tree_root())
    });
    if let Some(r) = raiz {
        b.state_root = r;
    }
    b
}

/// Una attestation al azar. La mayoria son votos que cuentan; el resto prueba
/// cada guarda: raiz en cero, raiz que no esta en el historial, slot fuera de
/// la ventana, target ya justificado o en empate con el justificado, cabeza
/// en otra parte, bits vacios, bits de mas, bits de menos.
pub fn attestation_al_azar(az: &mut Azar, pre: &State, hist: &[H256]) -> AggregatedAttestation {
    let n = pre.validators.len();
    let fin = pre.latest_finalized.slot;
    let jus = pre.latest_justified.slot;
    let padre = pre.latest_block_header.slot;
    let tope = hist.len() as u64;
    let raiz = |s: u64| hist.get(s as usize).cloned().unwrap_or(H256::ZERO);

    let s_slot = match az.hasta(16) {
        0..=10 => jus,
        11 => fin,
        12 => az.hasta(tope.max(1)),
        13 => az.hasta(fin + 1),
        14 => padre,
        _ => {
            if az.uno_en(3) {
                tope + az.hasta(3)
            } else {
                jus
            }
        }
    };
    let s_root = match az.hasta(14) {
        0 => H256::ZERO,
        1 => raiz_rara(az),
        _ => raiz(s_slot),
    };

    let t_slot = match az.hasta(16) {
        0..=8 => padre,
        // Un slot cualquiera entre el source y el final del historial.
        9 | 10 | 11 => {
            if s_slot + 1 < tope {
                s_slot + 1 + az.hasta(tope - s_slot - 1)
            } else {
                padre
            }
        }
        12 => jus,
        13 => az.hasta(tope.max(1)),
        14 => s_slot,
        _ => {
            if az.uno_en(3) {
                tope + az.hasta(3)
            } else {
                padre
            }
        }
    };
    let t_root = match az.hasta(14) {
        0 => H256::ZERO,
        1 => raiz_rara(az),
        _ => raiz(t_slot),
    };

    let (h_slot, h_root) = match az.hasta(16) {
        0 => {
            let s = az.hasta(tope.max(1));
            (s, raiz(s))
        }
        1 => (t_slot, raiz_rara(az)),
        2 => (tope + az.hasta(2), t_root),
        _ => (t_slot, t_root),
    };

    let largo = match az.hasta(12) {
        0 => n + 1 + az.indice(3),
        1 => n.saturating_sub(1),
        _ => n,
    };
    let mut prendidos: Vec<usize> = Vec::new();
    match az.hasta(12) {
        0 => {}
        1 => {
            if largo > 0 {
                prendidos.push(az.indice(largo.min(n.max(1))));
            }
        }
        2 | 3 => {
            for i in 0..largo.min(n) {
                if az.uno_en(2) {
                    prendidos.push(i);
                }
            }
        }
        _ => {
            for i in 0..largo.min(n) {
                if !az.uno_en(6) {
                    prendidos.push(i);
                }
            }
        }
    }
    // Bits prendidos mas alla de los validadores: ninguno, uno o varios. Con
    // varios importa cual informa el error, que tiene que ser el primero.
    if largo > n && az.uno_en(2) {
        for i in n..largo {
            if az.uno_en(2) {
                prendidos.push(i);
            }
        }
    }
    prendidos.retain(|&i| i < largo);

    voto(
        az.hasta(4),
        Checkpoint { slot: s_slot, root: s_root },
        Checkpoint { slot: t_slot, root: t_root },
        Checkpoint { slot: h_slot, root: h_root },
        &prendidos,
        largo,
    )
}

/// Un bloque al azar sobre `pre`. La mayoria tienen la cabecera bien armada, y
/// entran o no segun sus attestations. El resto prueba las guardas de la
/// cabecera: slot viejo, slots salteados, proponente, padre y raiz del estado
/// equivocados, y mas datos distintos que el tope.
pub fn bloque_al_azar(az: &mut Azar, pre: &State) -> Block {
    let slot = match az.hasta(24) {
        0 => pre.slot,
        1 => pre.slot.saturating_sub(1),
        2..=5 => pre.slot + 2 + az.hasta(4),
        _ => pre.slot + 1,
    };
    let hist = historial_visto(pre, slot, raiz_del_padre(pre, slot));

    let cuantas = match az.hasta(14) {
        0 => 0,
        1 => 9 + az.indice(4),
        _ => 1 + az.indice(5),
    };
    let mut atts: Vec<AggregatedAttestation> = Vec::new();
    for i in 0..cuantas {
        if !atts.is_empty() && az.uno_en(6) {
            // El mismo dato otra vez, con los mismos bits o con otros.
            let mut otra = atts[az.indice(atts.len())].clone();
            if az.uno_en(2) {
                otra.aggregation_bits = attestation_al_azar(az, pre, &hist).aggregation_bits;
            }
            atts.push(otra);
        } else {
            let mut a = attestation_al_azar(az, pre, &hist);
            if cuantas >= 9 {
                // Para pasar el tope hacen falta datos DISTINTOS.
                a.data.slot = 1000 + i as u64;
            }
            atts.push(a);
        }
    }

    let mut b = armar(pre, slot, atts);
    match az.hasta(30) {
        0 => b.proposer_index = b.proposer_index.wrapping_add(1),
        1 => b.parent_root = raiz_rara(az),
        2 => b.state_root = raiz_rara(az),
        _ => {}
    }
    b
}

/// Un bloque donde todos los validadores votan, desde el finalizado, al slot
/// del justificado con la raiz que el historial tiene ahi. Sobre un estado
/// sano no hace nada: ese slot ya esta justificado. Sobre uno roto con
/// "justificado fuera del historial" era, hasta dic 2026, el voto que
/// cambiaba la raiz del justificado sin moverlo de slot; con la comparacion
/// estricta ya no la cambia, y el test lo exige.
pub fn bloque_de_empate(pre: &State) -> Block {
    let slot = pre.slot + 1;
    let hist = historial_visto(pre, slot, raiz_del_padre(pre, slot));
    let en = |s: u64| Checkpoint { slot: s, root: hist.get(s as usize).cloned().unwrap_or(H256::ZERO) };
    let target = en(pre.latest_justified.slot);
    let n = pre.validators.len();
    let todos: Vec<usize> = (0..n).collect();
    let v = voto(slot, en(pre.latest_finalized.slot), target.clone(), target, &todos, n);
    armar(pre, slot, vec![v])
}

/// Rompe un invariante del estado. Devuelve el nombre de lo que rompio.
///
/// Son los estados que ethlambda trata como entrada posible: un ancla de
/// checkpoint-sync mal formada. Sobre un estado asi las dos versiones tienen
/// que seguir haciendo lo mismo, sea aceptar, rechazar o entrar en panico.
pub fn romper(az: &mut Azar, st: &mut State) -> &'static str {
    let n = st.validators.len();
    let mut raices: Vec<H256> = st.justifications_roots.iter().cloned().collect();
    let mut votos = bits_de_votos(&st.justifications_validators);
    let mut tramo = |az: &mut Azar| -> Vec<bool> { (0..n).map(|_| az.uno_en(3)).collect() };
    let del_historial = |az: &mut Azar, st: &State| -> H256 {
        let h = &st.historical_block_hashes;
        if h.is_empty() {
            H256([0x77; 32])
        } else {
            h[az.indice(h.len())].clone()
        }
    };

    let que = match az.hasta(13) {
        0 | 1 => {
            // El justificado apunta a una raiz que no es la del historial en
            // su slot, y ese slot figura como no justificado: el estado sobre
            // el que `ST-7` es falsa.
            st.latest_justified.root = raiz_rara(az);
            let mut v = bits_de_ventana(&st.justified_slots);
            let j = st.latest_justified.slot;
            let f = st.latest_finalized.slot;
            if j > f && ((j - f - 1) as usize) < v.len() {
                v[(j - f - 1) as usize] = false;
            }
            st.justified_slots = ventana_de(&v);
            "justificado fuera del historial"
        }
        2 => {
            let r = if raices.is_empty() { del_historial(az, st) } else { raices[az.indice(raices.len())].clone() };
            raices.push(r.clone());
            votos.extend(tramo(az));
            if raices.len() == 1 {
                raices.push(r);
                votos.extend(tramo(az));
            }
            "raiz pendiente repetida"
        }
        3 => {
            for _ in 0..2 {
                raices.push(del_historial(az, st));
                votos.extend(tramo(az));
            }
            raices.reverse();
            "raices pendientes desordenadas"
        }
        4 => {
            raices.push(H256::ZERO);
            votos.extend(tramo(az));
            "raiz pendiente en cero"
        }
        5 => {
            raices.push(raiz_rara(az));
            votos.extend(tramo(az));
            "raiz pendiente fuera del historial"
        }
        6 => {
            if az.uno_en(2) || votos.is_empty() {
                votos.push(true);
            } else {
                votos.pop();
            }
            "largo de votos que no cierra"
        }
        7 => {
            let mut v = bits_de_ventana(&st.justified_slots);
            match az.hasta(3) {
                0 => v.truncate(v.len() / 2),
                1 => v.extend([false, true, false]),
                _ => {
                    for x in v.iter_mut() {
                        if az.uno_en(3) {
                            *x = !*x;
                        }
                    }
                }
            }
            st.justified_slots = ventana_de(&v);
            "ventana de slots justificados cambiada"
        }
        8 => {
            st.validators = Vec::new().try_into().unwrap();
            "sin validadores"
        }
        9 => {
            if az.uno_en(2) {
                st.latest_finalized.slot = st.latest_justified.slot + 1 + az.hasta(3);
            } else {
                st.latest_finalized.root = raiz_rara(az);
            }
            "finalizado cambiado"
        }
        10 => {
            let mut h: Vec<H256> = st.historical_block_hashes.iter().cloned().collect();
            if az.uno_en(2) {
                h.pop();
            } else {
                h.push(raiz_rara(az));
            }
            st.historical_block_hashes = h.try_into().unwrap();
            "historial de otro largo"
        }
        11 => {
            st.latest_block_header.slot = st.slot + az.hasta(3);
            "header mas nuevo que el estado"
        }
        _ => {
            st.validators = validadores(n + 1 + az.indice(3)).try_into().unwrap();
            "validadores de mas"
        }
    };
    st.justifications_roots = raices.try_into().unwrap();
    st.justifications_validators = votos_de(&votos);
    que
}
