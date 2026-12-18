
// Se agrega al final de crates/blockchain/src/store.rs (ver generar-trazas.sh).
// Arma historias al azar, se las entrega a un nodo real y anota, despues de
// cada entrega, si la acepto, que cabeza, justificado y finalizado tiene y
// hasta donde borro. Cada historia sale como un registro de TLA+ en una linea
// que empieza con "TRAZA". TrazaEleccionDeRama.tla comprueba que el modelo de
// los mismos pasos (ver validar-trazas.sh).
#[cfg(test)]
mod trazas {
    use super::*;
    use ethlambda_storage::backend::InMemoryBackend;
    use ethlambda_types::{
        attestation::{AggregatedAttestation, AggregationBits, HashedAttestationData},
        block::{BlockBody, MultiMessageAggregate, SingleMessageAggregate},
        constants::DEFAULT_MILLISECONDS_PER_SLOT,
        state::{State, Validator},
    };
    use std::{collections::HashMap, sync::Arc};

    const VALIDADORES: u64 = 4;

    /// Numeros al azar que se repiten igual con la misma semilla.
    struct Azar(u64);

    impl Azar {
        fn sig(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn hasta(&mut self, n: usize) -> usize {
            (self.sig() % n as u64) as usize
        }
        fn prob(&mut self, de_cien: u64) -> bool {
            self.sig() % 100 < de_cien
        }
    }

    struct Bloque {
        firmado: Option<SignedBlock>,
        punto: Checkpoint,
        padre: usize,
        justificado: H256,
        finalizado: H256,
        finalizado_slot: u64,
        cuerpo: Vec<usize>,
    }

    struct Voto {
        data: AttestationData,
        quienes: Vec<u64>,
    }

    #[derive(Clone, Copy)]
    enum Entrega {
        Bloque(usize),
        Voto(usize, u64),
    }

    /// Lo que se compara con el modelo: cabeza, justificado, finalizado y
    /// el turno por debajo del cual el nodo ya borro los estados.
    type Vista = (H256, H256, H256, u64);

    struct Evento {
        entrega: Entrega,
        ok: bool,
        vista: Vista,
    }

    fn nodo_nuevo() -> Store {
        let vs = (0..VALIDADORES)
            .map(|index| Validator {
                attestation_pubkey: [0u8; 32],
                proposal_pubkey: [0u8; 32],
                index,
            })
            .collect();
        Store::from_anchor_state(
            Arc::new(InMemoryBackend::new()),
            State::from_genesis(1000, vs),
            DEFAULT_MILLISECONDS_PER_SLOT,
        )
    }

    fn reloj(store: &mut Store, slot: u64, intervalo: u64) {
        let c = store.config();
        let ms = c.genesis_time_ms()
            + (slot * INTERVALS_PER_SLOT + intervalo) * c.milliseconds_per_interval();
        on_tick(store, ms, false);
    }

    fn bits(quienes: &[u64]) -> AggregationBits {
        let largo = *quienes.iter().max().unwrap() as usize + 1;
        let mut b = AggregationBits::with_length(largo).unwrap();
        for q in quienes {
            b.set(*q as usize, true).unwrap();
        }
        b
    }

    /// Una historia: la red (todos los bloques y votos que existen) y un nodo
    /// que recibe una parte, en algun orden.
    struct Historia {
        azar: Azar,
        // Guarda todos los bloques y nunca borra: de aca salen los estados
        // sobre los que se arma cada bloque nuevo.
        red: Store,
        nodo: Store,
        bloques: Vec<Bloque>,
        votos: Vec<Voto>,
        indice: HashMap<H256, usize>,
        cola: Vec<Entrega>,
        // Bloques que la red demora: el nodo los recibe recien al final,
        // cuando ya siguio otras ramas, finalizo y quiza borro.
        demorados: Vec<Entrega>,
        eventos: Vec<Evento>,
        slot: u64,
    }

    impl Historia {
        fn nueva(semilla: u64) -> Self {
            let red = nodo_nuevo();
            let nodo = nodo_nuevo();
            let raiz = red.head().unwrap();
            assert_eq!(raiz, nodo.head().unwrap());
            let genesis = Bloque {
                firmado: None,
                punto: Checkpoint { root: raiz, slot: 0 },
                padre: 0,
                justificado: raiz,
                finalizado: raiz,
                finalizado_slot: 0,
                cuerpo: vec![],
            };
            Historia {
                azar: Azar(semilla.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1),
                red,
                nodo,
                bloques: vec![genesis],
                votos: vec![],
                indice: HashMap::from([(raiz, 0), (H256::ZERO, 0)]),
                cola: vec![],
                demorados: vec![],
                eventos: vec![],
                slot: 0,
            }
        }

        /// El bloque y sus ancestros, del mas nuevo al genesis.
        fn rama(&self, b: usize) -> Vec<usize> {
            let mut r = vec![b];
            while *r.last().unwrap() != 0 {
                r.push(self.bloques[*r.last().unwrap()].padre);
            }
            r
        }

        /// Arma un bloque valido sobre `padre` y lo suma a la red.
        fn proponer(&mut self, padre: usize, slot: u64, cuerpo: Vec<usize>) -> Option<usize> {
            let raiz_padre = self.bloques[padre].punto.root;
            let mut estado = self.red.get_state(&raiz_padre).unwrap()?.expect_lean().clone();
            let lista: Vec<_> = cuerpo
                .iter()
                .map(|v| AggregatedAttestation {
                    aggregation_bits: bits(&self.votos[*v].quienes),
                    data: self.votos[*v].data.clone(),
                })
                .collect();
            let mut bloque = Block {
                slot,
                proposer_index: slot % VALIDADORES,
                parent_root: raiz_padre,
                state_root: H256::ZERO,
                body: BlockBody { attestations: lista.try_into().ok()? },
            };
            ethlambda_state_transition::process_slots(&mut estado, slot).ok()?;
            ethlambda_state_transition::process_block(&mut estado, &bloque).ok()?;
            bloque.state_root = estado.hash_tree_root();
            let punto = Checkpoint { root: bloque.hash_tree_root(), slot };
            let firmado = SignedBlock { message: bloque, proof: MultiMessageAggregate::default() };
            reloj(&mut self.red, slot, 0);
            on_block_without_verification(&mut self.red, firmado.clone()).ok()?;
            self.indice.insert(punto.root, self.bloques.len());
            self.bloques.push(Bloque {
                firmado: Some(firmado),
                punto,
                padre,
                justificado: estado.latest_justified.root,
                finalizado: estado.latest_finalized.root,
                finalizado_slot: estado.latest_finalized.slot,
                cuerpo,
            });
            Some(self.bloques.len() - 1)
        }

        /// Un voto con `cabeza` como cabeza, como lo arma un validador
        /// honesto: la fuente es el justificado del estado de esa cabeza.
        fn votar(&mut self, cabeza: usize, destino: Option<usize>, quienes: Vec<u64>) -> Option<usize> {
            let fuente = self.indice[&self.bloques[cabeza].justificado];
            let fuente_slot = self.bloques[fuente].punto.slot;
            let destino = match destino {
                Some(d) => d,
                None => {
                    let posibles: Vec<usize> = self
                        .rama(cabeza)
                        .into_iter()
                        .filter(|d| self.bloques[*d].punto.slot > fuente_slot)
                        .collect();
                    let f = self.bloques[cabeza].finalizado_slot;
                    let buenos: Vec<usize> = posibles
                        .iter()
                        .copied()
                        .filter(|d| slot_is_justifiable_after(self.bloques[*d].punto.slot, f))
                        .collect();
                    let de = if !buenos.is_empty() && self.azar.prob(85) { buenos } else { posibles };
                    if de.is_empty() {
                        return None;
                    }
                    de[self.azar.hasta(de.len())]
                }
            };
            self.votos.push(Voto {
                data: AttestationData {
                    slot: self.slot,
                    head: self.bloques[cabeza].punto,
                    target: self.bloques[destino].punto,
                    source: self.bloques[fuente].punto,
                },
                quienes,
            });
            Some(self.votos.len() - 1)
        }

        fn vista(&self) -> Vista {
            (
                self.nodo.head().unwrap(),
                self.nodo.latest_justified().unwrap().root,
                self.nodo.latest_finalized().unwrap().root,
                self.nodo.states_pruned_below().unwrap(),
            )
        }

        /// Le entrega algo al nodo. Devuelve si lo acepto.
        fn entregar(&mut self, entrega: Entrega) -> bool {
            // El reloj solo no tiene que cambiar nada de lo que se compara:
            // si lo cambiara, el cambio quedaria anotado en la entrega
            // equivocada.
            let antes = self.vista();
            reloj(&mut self.nodo, self.slot, 0);
            assert_eq!(antes, self.vista(), "el reloj cambio la vista del nodo");
            let ok = match entrega {
                Entrega::Bloque(b) => {
                    let firmado = self.bloques[b].firmado.clone().unwrap();
                    // El actor descarta, antes de llamar a on_block, los
                    // bloques de turnos que ya estan finalizados (lib.rs).
                    let viejo = firmado.message.slot <= self.nodo.latest_finalized().unwrap().slot;
                    let ok = !viejo && on_block_without_verification(&mut self.nodo, firmado).is_ok();
                    if ok {
                        // Lo que hace el actor al terminar de importar.
                        self.nodo.prune_old_data().unwrap();
                    }
                    ok
                }
                Entrega::Voto(v, quien) => {
                    let data = self.votos[v].data.clone();
                    // Los dos controles de on_gossip_aggregated_attestation
                    // que no dependen de las firmas.
                    let ok = validate_attestation_data(&self.nodo, &data).is_ok()
                        && self.nodo.get_state(&data.target.root).unwrap().is_some();
                    if ok {
                        self.nodo.insert_new_aggregated_payload(
                            HashedAttestationData::new(data),
                            SingleMessageAggregate::empty(bits(&[quien])),
                        );
                        // Lo que hace on_tick al final de cada turno: los
                        // votos nuevos entran en la cuenta y se elige cabeza.
                        accept_new_attestations(&mut self.nodo);
                    }
                    ok
                }
            };
            let vista = self.vista();
            self.eventos.push(Evento { entrega, ok, vista });
            ok
        }

        /// Entrega lo que hay en la cola, cada cosa con probabilidad `p`.
        /// Un bloque cuyo padre el nodo todavia no tiene vuelve a la cola.
        /// Devuelve cuantas cosas acepto el nodo.
        fn repartir(&mut self, p: u64) -> usize {
            let cola = std::mem::take(&mut self.cola);
            let mut aceptadas = 0;
            for entrega in cola {
                // A un bloque sin padre el nodo lo rechaza siempre igual: se
                // prueba cada tanto y, si no, espera en la cola.
                let falta_padre = match entrega {
                    Entrega::Bloque(b) => {
                        let padre = self.bloques[self.bloques[b].padre].punto.root;
                        self.nodo.get_block_header(&padre).unwrap().is_none()
                    }
                    Entrega::Voto(..) => false,
                };
                if !self.azar.prob(p) || (falta_padre && !self.azar.prob(10)) {
                    self.cola.push(entrega);
                    continue;
                }
                aceptadas += self.entregar(entrega) as usize;
                if falta_padre {
                    self.cola.push(entrega);
                }
            }
            aceptadas
        }

        /// Un bloque de la red: casi siempre de los ultimos, a veces cualquiera.
        fn reciente(&mut self) -> usize {
            let n = self.bloques.len();
            if self.azar.prob(60) {
                n - 1
            } else if self.azar.prob(75) {
                n - 1 - self.azar.hasta(n.min(4))
            } else {
                self.azar.hasta(n)
            }
        }

        /// Un turno: quiza un bloque, quiza un voto, y el nodo recibe parte.
        fn turno(&mut self) {
            self.slot += 1 + if self.azar.prob(25) { self.azar.hasta(3) as u64 } else { 0 };
            if self.azar.prob(85) {
                let padre = self.reciente();
                let rama = self.rama(padre);
                let posibles: Vec<usize> = (0..self.votos.len())
                    .filter(|v| rama.contains(&self.indice[&self.votos[*v].data.head.root]))
                    .rev()
                    .take(4)
                    .collect();
                let cuerpo: Vec<usize> =
                    posibles.into_iter().rev().filter(|_| self.azar.prob(60)).take(2).collect();
                if let Some(b) = self.proponer(padre, self.slot, cuerpo) {
                    if self.azar.prob(12) {
                        self.demorados.push(Entrega::Bloque(b));
                    } else {
                        self.cola.push(Entrega::Bloque(b));
                    }
                }
            }
            if self.azar.prob(80) {
                let cabeza = self.reciente();
                let mut quienes: Vec<u64> = (0..VALIDADORES).collect();
                if self.azar.prob(70) {
                    quienes.remove(self.azar.hasta(quienes.len()));
                }
                if let Some(v) = self.votar(cabeza, None, quienes.clone()) {
                    for q in quienes {
                        if self.azar.prob(50) {
                            self.cola.push(Entrega::Voto(v, q));
                        }
                    }
                }
            }
            self.repartir(75);
        }

        /// Tronco de las otras pruebas: 992 y 1024 se justifican desde el
        /// genesis, y a partir de ahi el nodo puede cruzar el 1024 y borrar.
        /// Con `rama_tardia` sale ademas una rama desde antes del 1024 que
        /// el nodo recibe recien al final.
        fn tronco_en_la_frontera(&mut self, rama_tardia: bool) {
            let todos = vec![0, 1, 2];
            self.slot = 992;
            let b992 = self.proponer(0, 992, vec![]).unwrap();
            let v = self.votar(b992, Some(b992), todos.clone()).unwrap();
            self.slot = 1024;
            let b1024 = self.proponer(b992, 1024, vec![v]).unwrap();
            let v = self.votar(b1024, Some(b1024), todos).unwrap();
            self.slot = 1028;
            let b1028 = self.proponer(b1024, 1028, vec![v]).unwrap();
            for b in [b992, b1024, b1028] {
                self.slot = self.bloques[b].punto.slot;
                self.entregar(Entrega::Bloque(b));
            }
            if rama_tardia {
                self.slot = 1029;
                let padre = if self.azar.prob(50) { b992 } else { 0 };
                let b = self.proponer(padre, 1029, vec![]).unwrap();
                self.demorados.push(Entrega::Bloque(b));
            }
        }

        /// La historia como un registro de TLA+. Los bloques se numeran por
        /// raiz, de menor a mayor: asi el desempate "mayor" del modelo es el
        /// del codigo, que entre hijos de igual peso elige la raiz mas alta.
        fn a_tla(&self) -> String {
            let mut orden: Vec<usize> = (1..self.bloques.len()).collect();
            orden.sort_by_key(|b| self.bloques[*b].punto.root);
            let mut numero = vec![0usize; self.bloques.len()];
            for (k, b) in orden.iter().enumerate() {
                numero[*b] = k + 1;
            }
            let id = |raiz: &H256| numero[self.indice[raiz]];
            let bloques: Vec<String> = orden
                .iter()
                .map(|b| {
                    let x = &self.bloques[*b];
                    let cuerpo: Vec<String> = x
                        .cuerpo
                        .iter()
                        .map(|v| {
                            let v = &self.votos[*v];
                            let q: Vec<String> = v.quienes.iter().map(u64::to_string).collect();
                            format!(
                                "[fuente |-> {}, destino |-> {}, cabeza |-> {}, turno |-> {}, quienes |-> {{{}}}]",
                                id(&v.data.source.root),
                                id(&v.data.target.root),
                                id(&v.data.head.root),
                                v.data.slot,
                                q.join(", ")
                            )
                        })
                        .collect();
                    format!(
                        "[turno |-> {}, padre |-> {}, j |-> {}, f |-> {}, cuerpo |-> <<{}>>]",
                        x.punto.slot,
                        numero[x.padre],
                        id(&x.justificado),
                        id(&x.finalizado),
                        cuerpo.join(", ")
                    )
                })
                .collect();
            let eventos: Vec<String> = self
                .eventos
                .iter()
                .map(|e| {
                    let que = match e.entrega {
                        Entrega::Bloque(b) => format!("tipo |-> \"bloque\", b |-> {}", numero[b]),
                        Entrega::Voto(v, q) => format!(
                            "tipo |-> \"voto\", quien |-> {}, turno |-> {}, cabeza |-> {}, destino |-> {}",
                            q,
                            self.votos[v].data.slot,
                            id(&self.votos[v].data.head.root),
                            id(&self.votos[v].data.target.root)
                        ),
                    };
                    format!(
                        "[{}, ok |-> {}, cab |-> {}, jus |-> {}, fin |-> {}, corte |-> {}]",
                        que,
                        if e.ok { "TRUE" } else { "FALSE" },
                        id(&e.vista.0),
                        id(&e.vista.1),
                        id(&e.vista.2),
                        e.vista.3
                    )
                })
                .collect();
            format!("[bloques |-> <<{}>>, eventos |-> <<{}>>]", bloques.join(", "), eventos.join(", "))
        }
    }

    #[test]
    fn trazas_del_nodo() {
        let cuantas: u64 = std::env::var("TRAZAS").ok().and_then(|s| s.parse().ok()).unwrap_or(100);
        let turnos: usize = std::env::var("TURNOS").ok().and_then(|s| s.parse().ok()).unwrap_or(12);
        // Para el resumen: que tan variadas salieron.
        let (mut eventos, mut baja, mut borra, mut sin_estado) = (0, 0, 0, 0);
        let (mut rechazos_bloque, mut rechazos_voto, mut cambia_cabeza) = (0, 0, 0);
        for semilla in 0..cuantas {
            let mut h = Historia::nueva(semilla);
            match semilla % 3 {
                1 => h.tronco_en_la_frontera(false),
                2 => h.tronco_en_la_frontera(true),
                _ => {}
            }
            for _ in 0..turnos {
                h.turno();
            }
            // Al final llega todo lo que faltaba, tambien lo demorado.
            let mut demorados = std::mem::take(&mut h.demorados);
            h.cola.append(&mut demorados);
            while h.repartir(100) > 0 {}

            println!("TRAZA {}", h.a_tla());
            eventos += h.eventos.len();
            let slot = |raiz: &H256| h.bloques[h.indice[raiz]].punto.slot;
            let mut antes = (h.bloques[0].punto.root, h.bloques[0].punto.root);
            let (mut bajo, mut cambio) = (false, false);
            for e in &h.eventos {
                let (cabeza, _, finalizado, _) = e.vista;
                bajo |= slot(&finalizado) < slot(&antes.0);
                cambio |= !h.rama(h.indice[&cabeza]).contains(&h.indice[&antes.1]);
                antes = (finalizado, cabeza);
                match (e.entrega, e.ok) {
                    (Entrega::Bloque(_), false) => rechazos_bloque += 1,
                    (Entrega::Voto(..), false) => rechazos_voto += 1,
                    _ => {}
                }
            }
            baja += bajo as u32;
            cambia_cabeza += cambio as u32;
            borra += (h.eventos.last().unwrap().vista.3 > 0) as u32;
            sin_estado += h.eventos.iter().any(|e| slot(&e.vista.2) < e.vista.3) as u32;
        }
        println!(
            "RESUMEN trazas={cuantas} eventos={eventos} estados={} cambia_cabeza={cambia_cabeza} \
             finalizado_baja={baja} borra={borra} finalizado_sin_estado={sin_estado} \
             bloques_rechazados={rechazos_bloque} votos_rechazados={rechazos_voto}",
            eventos as u64 + cuantas
        );
    }
}
