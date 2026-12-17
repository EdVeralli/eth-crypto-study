
// Se agrega al final de crates/blockchain/src/store.rs (ver probar-en-ethlambda.sh).
// Reproduce con el codigo real el contraejemplo que encontro TLC.
#[cfg(test)]
mod finalidad_baja {
    use super::*;
    use ethlambda_storage::backend::InMemoryBackend;
    use ethlambda_types::{
        attestation::{AggregatedAttestation, AggregationBits},
        block::{BlockBody, MultiMessageAggregate},
        constants::DEFAULT_MILLISECONDS_PER_SLOT,
        state::{State, Validator},
    };
    use std::sync::Arc;

    const VALIDADORES: u64 = 4;

    fn bits(n: usize) -> AggregationBits {
        let mut b = AggregationBits::with_length(n).unwrap();
        for i in 0..n {
            b.set(i, true).unwrap();
        }
        b
    }

    fn punto(root: H256, slot: u64) -> Checkpoint {
        Checkpoint { root, slot }
    }

    /// Arma un bloque valido sobre `padre`, con un voto de 3 de 4 por dato.
    fn armar(store: &Store, padre: H256, slot: u64, votos: Vec<AttestationData>) -> (H256, SignedBlock) {
        let mut estado = store.get_state(&padre).unwrap().unwrap().expect_lean().clone();
        let lista: Vec<_> = votos
            .into_iter()
            .map(|data| AggregatedAttestation { aggregation_bits: bits(3), data })
            .collect();
        let mut bloque = Block {
            slot,
            proposer_index: slot % VALIDADORES,
            parent_root: padre,
            state_root: H256::ZERO,
            body: BlockBody { attestations: lista.try_into().unwrap() },
        };
        ethlambda_state_transition::process_slots(&mut estado, slot).unwrap();
        ethlambda_state_transition::process_block(&mut estado, &bloque).unwrap();
        bloque.state_root = estado.hash_tree_root();
        let root = bloque.hash_tree_root();
        (root, SignedBlock { message: bloque, proof: MultiMessageAggregate::default() })
    }

    fn reloj(store: &mut Store, slot: u64, intervalo: u64) {
        let c = store.config();
        let ms = c.genesis_time_ms()
            + (slot * INTERVALS_PER_SLOT + intervalo) * c.milliseconds_per_interval();
        on_tick(store, ms, false);
    }

    /// Lo que hace el actor: importar y, al terminar, podar.
    fn importar(store: &mut Store, b: &SignedBlock) {
        reloj(store, b.message.slot, 0);
        on_block_without_verification(store, b.clone()).unwrap();
        store.prune_old_data().unwrap();
    }

    fn nodo() -> (Arc<InMemoryBackend>, Store) {
        let vs = (0..VALIDADORES)
            .map(|index| Validator {
                attestation_pubkey: [0u8; 32],
                proposal_pubkey: [0u8; 32],
                index,
            })
            .collect();
        let disco = Arc::new(InMemoryBackend::new());
        let store = Store::from_anchor_state(
            disco.clone(),
            State::from_genesis(1000, vs),
            DEFAULT_MILLISECONDS_PER_SLOT,
        );
        (disco, store)
    }

    fn voto(slot: u64, fuente: Checkpoint, destino: Checkpoint) -> AttestationData {
        AttestationData { slot, head: destino, target: destino, source: fuente }
    }

    #[test]
    fn el_estado_finalizado_puede_quedar_borrado() {
        let (disco, mut nodo_a) = nodo();
        // El nodo B no llega a ver el bloque 1029: es quien propone y vota el 1030.
        let (_, mut nodo_b) = nodo();
        let g = nodo_a.head().unwrap();

        let (r992, b992) = armar(&nodo_a, g, 992, vec![]);
        let c0 = punto(g, 0);
        let c992 = punto(r992, 992);
        importar(&mut nodo_a, &b992);
        importar(&mut nodo_b, &b992);

        let (r1024, b1024) = armar(&nodo_a, r992, 1024, vec![voto(992, c0, c992)]);
        let c1024 = punto(r1024, 1024);
        importar(&mut nodo_a, &b1024);
        importar(&mut nodo_b, &b1024);

        let (r1028, b1028) = armar(&nodo_a, r1024, 1028, vec![voto(1024, c992, c1024)]);
        let c1028 = punto(r1028, 1028);
        importar(&mut nodo_a, &b1028);
        importar(&mut nodo_b, &b1028);
        assert_eq!(nodo_a.latest_finalized().unwrap(), c992);

        // El 1029 finaliza 1024: el nodo A borra los estados de turnos < 1024.
        let (r1029, b1029) = armar(&nodo_a, r1028, 1029, vec![voto(1028, c1024, c1028)]);
        importar(&mut nodo_a, &b1029);
        assert_eq!(nodo_a.head().unwrap(), r1029);
        assert_eq!(nodo_a.latest_finalized().unwrap(), c1024);
        println!("antes:   finalizado {}", nodo_a.latest_finalized().unwrap().slot);

        // Llega el 1030, hermano del 1029, y los votos honestos de quienes lo vieron.
        let (r1030, b1030) = armar(&nodo_b, r1028, 1030, vec![]);
        importar(&mut nodo_b, &b1030);
        let honesto = produce_attestation_data(&nodo_b, 1030);
        assert_eq!(honesto.head.root, r1030);
        importar(&mut nodo_a, &b1030);
        validate_attestation_data(&nodo_a, &honesto).unwrap();
        nodo_a.insert_new_aggregated_payload(
            HashedAttestationData::new(honesto),
            SingleMessageAggregate::empty(bits(3)),
        );
        reloj(&mut nodo_a, 1030, INTERVALS_PER_SLOT - 1);

        // La cabeza cambia y el finalizado retrocede a 992.
        assert_eq!(nodo_a.head().unwrap(), r1030);
        assert_eq!(nodo_a.latest_justified().unwrap(), c1028);
        assert_eq!(nodo_a.latest_finalized().unwrap(), c992);
        println!("despues: finalizado {}", nodo_a.latest_finalized().unwrap().slot);
        println!(
            "en memoria, el nodo en marcha tiene el estado: {}",
            nodo_a.get_state(&r992).unwrap().is_some()
        );

        // Reinicio sobre el mismo disco.
        drop(nodo_a);
        let reiniciado = Store::from_db_state(disco).unwrap().unwrap();
        assert_eq!(reiniciado.latest_finalized().unwrap(), c992);
        assert!(reiniciado.get_state(&r992).unwrap().is_none());
        let r = reiniciado.verify_anchor_states();
        println!("al reiniciar: {}", r.as_ref().err().unwrap());
        assert!(matches!(
            r,
            Err(ethlambda_storage::Error::AnchorStateLost { checkpoint }) if checkpoint == c992
        ));
    }
}
