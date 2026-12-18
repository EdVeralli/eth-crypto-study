
// Se agrega al final de crates/blockchain/src/store.rs, con poda-prudente.patch
// ya aplicado (ver probar-correccion.sh). Reproduce con el codigo real el caso
// de CambioDeJustificado.tla: el que la correccion no cubre.
#[cfg(test)]
mod cambio_de_justificado {
    use super::*;
    use ethlambda_storage::backend::InMemoryBackend;
    use ethlambda_types::{
        attestation::{AggregatedAttestation, AggregationBits},
        block::{BlockBody, MultiMessageAggregate},
        constants::DEFAULT_MILLISECONDS_PER_SLOT,
        state::{State, Validator},
    };
    use std::sync::Arc;

    /// Arma un bloque valido sobre `padre`; cada voto lo firman 3 de 4.
    /// Devuelve el bloque y lo que su estado deja justificado y finalizado.
    fn armar(
        store: &Store,
        padre: Checkpoint,
        slot: u64,
        votos: &[AttestationData],
    ) -> (SignedBlock, Checkpoint, u64, u64) {
        let mut estado = store.get_state(&padre.root).unwrap().unwrap().expect_lean().clone();
        let lista: Vec<_> = votos
            .iter()
            .map(|data| {
                let mut b = AggregationBits::with_length(3).unwrap();
                for i in 0..3 {
                    b.set(i, true).unwrap();
                }
                AggregatedAttestation { aggregation_bits: b, data: data.clone() }
            })
            .collect();
        let mut bloque = Block {
            slot,
            proposer_index: slot % 4,
            parent_root: padre.root,
            state_root: H256::ZERO,
            body: BlockBody { attestations: lista.try_into().unwrap() },
        };
        ethlambda_state_transition::process_slots(&mut estado, slot).unwrap();
        ethlambda_state_transition::process_block(&mut estado, &bloque).unwrap();
        bloque.state_root = estado.hash_tree_root();
        let punto = Checkpoint { root: bloque.hash_tree_root(), slot };
        let firmado = SignedBlock { message: bloque, proof: MultiMessageAggregate::default() };
        (firmado, punto, estado.latest_justified.slot, estado.latest_finalized.slot)
    }

    /// Lo que hace el actor: importar y, al terminar, podar.
    fn importar(store: &mut Store, b: &SignedBlock) {
        let c = store.config();
        let ms = c.genesis_time_ms()
            + b.message.slot * INTERVALS_PER_SLOT * c.milliseconds_per_interval();
        on_tick(store, ms, false);
        on_block_without_verification(store, b.clone()).unwrap();
        store.prune_old_data().unwrap();
    }

    /// Un voto emitido en el turno de su destino, con ese bloque como cabeza.
    fn voto(fuente: Checkpoint, destino: Checkpoint) -> AttestationData {
        AttestationData { slot: destino.slot, head: destino, target: destino, source: fuente }
    }

    #[test]
    fn la_poda_prudente_no_cubre_el_cambio_de_justificado() {
        let vs = (0..4)
            .map(|index| Validator {
                attestation_pubkey: [0u8; 32],
                proposal_pubkey: [0u8; 32],
                index,
            })
            .collect();
        let disco = Arc::new(InMemoryBackend::new());
        let mut nodo = Store::from_anchor_state(
            disco.clone(),
            State::from_genesis(1000, vs),
            DEFAULT_MILLISECONDS_PER_SLOT,
        );
        let c0 = Checkpoint { root: nodo.head().unwrap(), slot: 0 };

        // Tronco comun: queda justificado el 1024 y finalizado el 992.
        let (b, c992, ..) = armar(&nodo, c0, 992, &[]);
        importar(&mut nodo, &b);
        let (b, c1024, ..) = armar(&nodo, c992, 1024, &[voto(c0, c992)]);
        importar(&mut nodo, &b);
        let (b, c1028, j, f) = armar(&nodo, c1024, 1028, &[voto(c992, c1024)]);
        importar(&mut nodo, &b);
        assert_eq!((j, f), (1024, 992));

        // Rama X: el voto 1024 -> 1028 finaliza el 1024.
        let (b, x1029, j, f) = armar(&nodo, c1028, 1029, &[voto(c1024, c1028)]);
        importar(&mut nodo, &b);
        assert_eq!((j, f), (1028, 1024));

        // Rama Y: sale del 1028 sin haber visto ese voto.
        let (b, y1034, j, f) = armar(&nodo, c1028, 1034, &[]);
        importar(&mut nodo, &b);
        assert_eq!((j, f), (1024, 992));

        // Rama X: se justifica el 1036. No finaliza nada mas.
        let (b, x1036, ..) = armar(&nodo, x1029, 1036, &[]);
        importar(&mut nodo, &b);
        let (b, _, j, f) = armar(&nodo, x1036, 1037, &[voto(c1028, x1036)]);
        importar(&mut nodo, &b);
        assert_eq!((j, f), (1036, 1024));

        // El justificado es el 1036, y su estado tiene finalizado el 1024:
        // la poda prudente borra los estados anteriores al 1024.
        assert_eq!(nodo.latest_justified().unwrap(), x1036);
        assert_eq!(nodo.latest_finalized().unwrap(), c1024);
        assert_eq!(nodo.states_pruned_below().unwrap(), 1024);
        println!("antes:   justificado 1036, finalizado 1024, borrado lo anterior a 1024");

        // Rama Y: se justifican el 1034 y el 1048. Entre la fuente y el destino
        // de cada voto queda un turno justificable (1028, 1041): no finalizan.
        let (b, y1048, j, f) = armar(&nodo, y1034, 1048, &[voto(c1024, y1034)]);
        importar(&mut nodo, &b);
        assert_eq!((j, f), (1034, 992));
        let (b, y1049, j, f) = armar(&nodo, y1048, 1049, &[voto(y1034, y1048)]);
        importar(&mut nodo, &b);
        assert_eq!((j, f), (1048, 992));

        // El justificado pasa a la rama Y, la cabeza lo sigue y el finalizado
        // vuelve al 992, cuyo estado ya no esta.
        assert_eq!(nodo.latest_justified().unwrap(), y1048);
        assert_eq!(nodo.head().unwrap(), y1049.root);
        assert_eq!(nodo.latest_finalized().unwrap(), c992);
        println!("despues: justificado 1048, finalizado 992");

        // Reinicio sobre el mismo disco.
        drop(nodo);
        let reiniciado = Store::from_db_state(disco).unwrap().unwrap();
        let r = reiniciado.verify_anchor_states();
        println!("al reiniciar: {}", r.as_ref().err().unwrap());
        assert!(matches!(
            r,
            Err(ethlambda_storage::Error::AnchorStateLost { checkpoint }) if checkpoint == c992
        ));
    }
}
