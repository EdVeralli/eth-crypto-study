
// Mide cuantos turnos de estados quedan guardados con cada forma de podar.
#[cfg(test)]
mod retencion {
    use super::*;
    use ethlambda_storage::backend::InMemoryBackend;
    use ethlambda_types::{
        attestation::{AggregatedAttestation, AggregationBits},
        block::{BlockBody, MultiMessageAggregate},
        constants::DEFAULT_MILLISECONDS_PER_SLOT,
        state::{State, Validator},
    };
    use std::sync::Arc;

    const TURNOS: u64 = 2200;

    /// Un bloque por turno. Trae votos de 3 de 4 cuando `vota(turno)`.
    /// Devuelve (maximo retenido, turnos en que se borro).
    fn correr(prudente: bool, vota: fn(u64) -> bool) -> (u64, Vec<u64>) {
        let vs = (0..4)
            .map(|index| Validator {
                attestation_pubkey: Default::default(),
                proposal_pubkey: Default::default(),
                index,
            })
            .collect();
        let mut store = Store::from_anchor_state(
            Arc::new(InMemoryBackend::new()),
            State::from_genesis(1000, vs),
            DEFAULT_MILLISECONDS_PER_SLOT,
        );
        let mut puntos = vec![Checkpoint { root: store.head().unwrap(), slot: 0 }];
        let (mut maximo, mut borrados) = (0, vec![]);
        for slot in 1..=TURNOS {
            let padre = puntos[slot as usize - 1];
            let mut estado = store.get_state(&padre.root).unwrap().unwrap().expect_lean().clone();
            let mut votos = vec![];
            if slot > 1 && vota(slot) {
                let mut fuente = estado.latest_justified;
                if fuente.root.is_zero() {
                    fuente = puntos[0];
                }
                let f = estado.latest_finalized.slot;
                // El destino mas nuevo que se pueda justificar.
                if let Some(t) = (fuente.slot + 1..slot).rev().find(|t| slot_is_justifiable_after(*t, f)) {
                    let mut b = AggregationBits::with_length(3).unwrap();
                    for i in 0..3 {
                        b.set(i, true).unwrap();
                    }
                    votos.push(AggregatedAttestation {
                        aggregation_bits: b,
                        data: AttestationData {
                            slot: slot - 1,
                            head: padre,
                            target: puntos[t as usize],
                            source: fuente,
                        },
                    });
                }
            }
            let mut bloque = Block {
                slot,
                proposer_index: slot % 4,
                parent_root: padre.root,
                state_root: H256::ZERO,
                body: BlockBody { attestations: votos.try_into().unwrap() },
            };
            ethlambda_state_transition::process_slots(&mut estado, slot).unwrap();
            ethlambda_state_transition::process_block(&mut estado, &bloque).unwrap();
            bloque.state_root = estado.hash_tree_root();
            puntos.push(Checkpoint { root: bloque.hash_tree_root(), slot });
            let c = store.config();
            let ms = c.genesis_time_ms() + slot * INTERVALS_PER_SLOT * c.milliseconds_per_interval();
            store.set_time_ms(ms).unwrap();
            let firmado = SignedBlock { message: bloque, proof: MultiMessageAggregate::default() };
            on_block_without_verification(&mut store, firmado).unwrap();
            let antes = store.states_pruned_below().unwrap();
            if prudente {
                store.prune_old_data().unwrap();
            } else {
                store.prune_finalized_states().unwrap();
            }
            let ahora = store.states_pruned_below().unwrap();
            if ahora > antes {
                borrados.push(slot);
            }
            maximo = maximo.max(slot - ahora + 1);
        }
        (maximo, borrados)
    }

    #[test]
    fn retencion_segun_la_poda() {
        let casos: [(&str, fn(u64) -> bool); 3] = [
            ("votos en todos los bloques", |_| true),
            ("votos en 1 de cada 4 bloques", |t| t % 4 == 0),
            ("votos en 8 de cada 64 turnos", |t| t % 64 < 8),
        ];
        for (nombre, vota) in casos {
            for prudente in [false, true] {
                let (maximo, borrados) = correr(prudente, vota);
                let poda = if prudente { "prudente" } else { "actual" };
                println!("{nombre}; poda {poda}: maximo {maximo}, borra al importar {borrados:?}");
            }
        }
    }
}
