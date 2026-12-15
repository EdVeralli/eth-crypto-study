//! Los tests. Cada uno imprime cuantos casos comparo y de que clase, y exige
//! haber pasado por lo que dice cubrir: un test que no llega a ejercitar un
//! error no cuenta como que lo comparo.

use std::collections::BTreeMap;

use ethlambda_state_transition as et;
use ethlambda_types::{
    attestation::AttestationData,
    block::Block,
    checkpoint::Checkpoint,
    primitives::H256,
    state::{JustifiedSlots, State},
};

use crate::azar::Azar;
use crate::comparar::{capturar, clase, coinciden, comparar, Salida};
use crate::generador::*;
use crate::puente::*;

/// Cuantas veces repetir los casos al azar. `ARNES_CASOS=10` corre diez veces
/// mas semillas.
fn factor() -> u64 {
    std::env::var("ARNES_CASOS").ok().and_then(|v| v.parse().ok()).unwrap_or(1)
}

#[derive(Default)]
struct Cuenta {
    comparaciones: usize,
    aceptados: usize,
    rechazos: BTreeMap<String, usize>,
    panicos: BTreeMap<String, usize>,
    justificaciones: usize,
    finalizaciones: usize,
    /// El justificado cambio de raiz sin cambiar de slot: lo que `ST-7` prohibe
    /// y el empate con `>=` permite.
    cambios_de_raiz_en_empate: usize,
    max_pendientes: usize,
    /// Bloques rechazados que igual dejaron el estado distinto de como estaba.
    rechazos_que_modifican: usize,
}

impl Cuenta {
    fn comparar(&mut self, pre: &State, b: &Block) -> (Salida, State) {
        let (s, post) = comparar(pre, b);
        self.comparaciones += 1;
        match &s {
            Salida::Acepta => {
                self.aceptados += 1;
                if post.latest_justified.slot > pre.latest_justified.slot {
                    self.justificaciones += 1;
                }
                if post.latest_finalized.slot > pre.latest_finalized.slot {
                    self.finalizaciones += 1;
                }
                if post.latest_justified.slot == pre.latest_justified.slot
                    && post.latest_justified.root != pre.latest_justified.root
                    && pre.latest_block_header.slot != 0
                {
                    self.cambios_de_raiz_en_empate += 1;
                }
                self.max_pendientes = self.max_pendientes.max(post.justifications_roots.len());
            }
            Salida::Rechaza(m) => {
                *self.rechazos.entry(clase(m)).or_default() += 1;
                if post != *pre {
                    self.rechazos_que_modifican += 1;
                }
            }
            Salida::Aborta(m) => *self.panicos.entry(clase(m)).or_default() += 1,
        }
        (s, post)
    }

    fn imprimir(&self, titulo: &str) {
        let mut t = format!(
            "\n== {titulo}\n   comparaciones: {}   aceptados: {}   rechazados: {}   panicos: {}\n",
            self.comparaciones,
            self.aceptados,
            self.rechazos.values().sum::<usize>(),
            self.panicos.values().sum::<usize>()
        );
        t += &format!(
            "   justificaciones: {}   finalizaciones: {}   mas raices pendientes a la vez: {}\n",
            self.justificaciones, self.finalizaciones, self.max_pendientes
        );
        t += &format!(
            "   rechazos que igual modifican el estado: {}   cambios de raiz en empate: {}\n",
            self.rechazos_que_modifican, self.cambios_de_raiz_en_empate
        );
        for (k, v) in &self.rechazos {
            t += &format!("   rechazo  {v:>6}  {k}\n");
        }
        for (k, v) in &self.panicos {
            t += &format!("   panico   {v:>6}  {k}\n");
        }
        eprint!("{t}");
    }

    fn exigir_rechazos(&self, esperados: &[&str]) {
        for e in esperados {
            assert!(
                self.rechazos.keys().any(|k| k.starts_with(e)),
                "ningun caso llego al error \"{e}\"; vistos: {:?}",
                self.rechazos.keys().collect::<Vec<_>>()
            );
        }
    }
}

/// `State::from_genesis` es una copia; tiene que dar lo mismo.
#[test]
fn el_genesis_es_el_mismo() {
    for n in [1usize, 2, 4, 7, 64] {
        let suyo = State::from_genesis(1234 + n as u64, validadores(n));
        let nuestros: Vec<crate::tipos::Validator> = validadores(n)
            .iter()
            .map(|v| crate::tipos::Validator {
                attestation_pubkey: v.attestation_pubkey,
                proposal_pubkey: v.proposal_pubkey,
                index: v.index,
            })
            .collect();
        let nuestro = crate::tipos::State::from_genesis(1234 + n as u64, nuestros);
        assert_eq!(estado_s(&nuestro), suyo);
    }
}

/// Una cadena de bloques armada a mano desde el genesis, con slots salteados, donde cada
/// bloque justifica al padre y la finalidad avanza. Sobre cada estado se
/// prueban ademas ocho bloques que tienen que rechazarse, uno por cada guarda.
#[test]
fn guion_desde_el_genesis() {
    const N: usize = 4;
    let mut c = Cuenta::default();
    let mut st = State::from_genesis(0, validadores(N));

    for slot in (1u64..=60).filter(|s| ![7, 19, 20, 33, 34, 35].contains(s)) {
        let padre = st.latest_block_header.slot;
        let raiz_padre = raiz_del_padre(&st, slot);
        let hist = historial_visto(&st, slot, raiz_padre.clone());
        let en = |s: u64| Checkpoint { slot: s, root: hist[s as usize].clone() };
        let source = en(st.latest_justified.slot);
        let target = en(padre);
        let v = |bits: &[usize], largo: usize| voto(slot, source.clone(), target.clone(), target.clone(), bits, largo);
        let bueno = v(&[0, 1, 2], N);

        let b = armar(&st, slot, vec![bueno.clone()]);
        let malos = vec![
            Block { proposer_index: (b.proposer_index + 1) % N as u64, ..b.clone() },
            Block { parent_root: H256([0xEE; 32]), ..b.clone() },
            Block { state_root: H256([0xDD; 32]), ..b.clone() },
            Block { slot: st.slot, ..b.clone() },
            armar(&st, slot, vec![v(&[], N)]),
            armar(&st, slot, vec![v(&[0, 1, 5], 6)]),
            armar(
                &st,
                slot,
                vec![voto(slot, source.clone(), Checkpoint { slot: slot + 3, root: raiz_padre.clone() }, target.clone(), &[0], N)],
            ),
            armar(&st, slot, (0..9).map(|i| voto(100 + i, source.clone(), target.clone(), target.clone(), &[0], N)).collect()),
        ];
        for malo in &malos {
            c.comparar(&st, malo);
        }

        // El que entra. Segun el slot: un voto solo; el mismo voto partido en
        // tres attestations con una repetida; o un voto a una raiz que no esta
        // en el historial mas uno que no alcanza la supermayoria.
        let atts = match slot % 3 {
            0 => vec![bueno],
            1 => vec![v(&[0], N), voto(slot + 50, source.clone(), target.clone(), target.clone(), &[1, 3], N), v(&[0], N)],
            _ => vec![
                voto(slot, source.clone(), Checkpoint { slot: padre, root: H256([0xAB; 32]) }, target.clone(), &[0, 1, 2], N),
                v(&[2], N),
            ],
        };
        let (s, post) = c.comparar(&st, &armar(&st, slot, atts));
        assert_eq!(s, Salida::Acepta, "el bloque del slot {slot} tenia que entrar");
        st = post;
    }

    c.imprimir("guion desde el genesis");
    assert!(c.finalizaciones >= 10, "el guion tenia que finalizar varias veces");
    c.exigir_rechazos(&[
        "invalid proposer",
        "parent root mismatch",
        "state root mismatch",
        "target slot",
        "aggregated attestation has no participants",
        "aggregation bit set at index",
        "justified slot",
        "block carries",
    ]);
}

/// Avanza `pasos` bloques al azar desde `st`. Cada bloque se compara; con los
/// que entran se sigue.
fn avanzar(c: &mut Cuenta, az: &mut Azar, mut st: State, pasos: u64) -> State {
    for _ in 0..pasos {
        let b = bloque_al_azar(az, &st);
        let (s, post) = c.comparar(&st, &b);
        if s == Salida::Acepta {
            st = post;
        }
    }
    st
}

/// Bloques al azar encadenados desde el genesis: todos los estados son
/// alcanzables.
#[test]
fn bloques_al_azar_desde_el_genesis() {
    let mut c = Cuenta::default();
    for semilla in 0..300 * factor() {
        let mut az = Azar::nuevo(semilla);
        let n = 1 + az.indice(9);
        let st = State::from_genesis(az.hasta(1000), validadores(n));
        let pasos = 20 + az.hasta(40);
        avanzar(&mut c, &mut az, st, pasos);
    }
    c.imprimir("bloques al azar desde el genesis");
    assert!(c.aceptados > 3000 && c.finalizaciones > 300 && c.max_pendientes >= 3);
    assert_eq!(c.cambios_de_raiz_en_empate, 0, "en estados alcanzables `ST-7` vale: la raiz no cambia en empate");
    c.exigir_rechazos(&[
        "invalid proposer",
        "parent root mismatch",
        "state root mismatch",
        "target slot",
        "aggregated attestation has no participants",
        "aggregation bit set at index",
        "justified slot",
        "block carries",
    ]);
}

/// Estados con un invariante roto, como los de un ancla de checkpoint-sync mal
/// formada. Se llega a un estado alcanzable, se lo rompe, y se le aplican
/// bloques al azar.
#[test]
fn estados_mal_formados() {
    let mut c = Cuenta::default();
    let mut roturas: BTreeMap<&'static str, usize> = BTreeMap::new();
    for semilla in 0..600 * factor() {
        let mut az = Azar::nuevo(0xBAD0_0000 + semilla);
        let n = 1 + az.indice(7);
        let st = State::from_genesis(0, validadores(n));
        let pasos = 5 + az.hasta(25);
        let mut st = avanzar(&mut Cuenta::default(), &mut az, st, pasos);
        let mut empate = false;
        for _ in 0..1 + az.hasta(2) {
            let que = romper(&mut az, &mut st);
            empate = empate || que == "justificado fuera del historial";
            *roturas.entry(que).or_default() += 1;
        }
        if empate {
            // El voto que aprovecha esa rotura, antes de los bloques al azar.
            let (s, post) = c.comparar(&st, &bloque_de_empate(&st));
            if s == Salida::Acepta {
                st = post;
            }
        }
        avanzar(&mut c, &mut az, st, 6);
    }
    c.imprimir("estados mal formados");
    eprintln!("   roturas aplicadas: {roturas:?}");
    assert!(roturas.len() == 12, "tenian que aplicarse las doce clases de rotura");
    // Hasta dic 2026 este test pedia que el cambio apareciera: un voto al
    // slot del justificado con otra raiz la reemplazaba. Desde que la
    // comparacion es estricta (`target.slot > latest_justified.slot`) no pasa
    // ni sobre estados rotos.
    assert_eq!(c.cambios_de_raiz_en_empate, 0, "la raiz del justificado no cambia en empate, tampoco sobre estados rotos");
    c.exigir_rechazos(&[
        "no validators in state",
        "zero hash found in justifications_roots",
        "justification vote list length",
        "parent slot",
        "justified slot",
    ]);
}

/// El tope del historial. Un bloque que lo llena justo entra; uno que lo
/// pasaria se rechaza con `SlotGapTooLarge`, antes de reservar memoria.
#[test]
fn el_limite_del_historial() {
    const LIMITE: u64 = 262_144;
    let mut c = Cuenta::default();
    let st = State::from_genesis(0, validadores(3));

    let (s, lleno) = c.comparar(&st, &armar(&st, LIMITE, vec![]));
    assert_eq!(s, Salida::Acepta);
    assert_eq!(lleno.historical_block_hashes.len() as u64, LIMITE);

    let (s, _) = c.comparar(&st, &armar(&st, LIMITE + 1, vec![]));
    assert!(matches!(&s, Salida::Rechaza(m) if m.starts_with("slot gap")), "{s:?}");

    let (s, _) = c.comparar(&lleno, &armar(&lleno, LIMITE + 1, vec![]));
    assert!(matches!(&s, Salida::Rechaza(m) if m.starts_with("slot gap")), "{s:?}");
    c.imprimir("el limite del historial");
}

/// La poda justo en el borde. Cuando la finalidad avanza se sacan las raices
/// pendientes que quedaron en el slot finalizado o antes; la del slot
/// siguiente tiene que quedar.
///
/// Los bloques al azar casi nunca llegan aca: hace falta finalizar un slot
/// teniendo pendiente la raiz del siguiente, y eso pide que el siguiente no sea
/// justificable. Por eso el estado esta armado a mano, como en los tests de
/// ethlambda. Finalizado en 0 y justificado en 6; un voto del 6 al 9 finaliza
/// el 6, porque el 7 y el 8 no son justificables a esa distancia. Las raices
/// de los slots 6 y 7 estan pendientes: la del 6 se poda, la del 7 queda.
#[test]
fn la_poda_en_el_borde() {
    const N: usize = 4;
    let mut c = Cuenta::default();
    let r = |i: u8| H256([i; 32]);
    let hist: Vec<H256> = (0..9u8).map(|i| r(0x10 + i)).collect();

    let mut ventana = vec![false; 8];
    ventana[5] = true; // el slot 6, contado desde el finalizado en 0
    let mut st = State::from_genesis(0, validadores(N));
    st.slot = 9;
    st.latest_block_header.slot = 9;
    st.latest_justified = Checkpoint { slot: 6, root: hist[6].clone() };
    st.latest_finalized = Checkpoint { slot: 0, root: hist[0].clone() };
    st.historical_block_hashes = hist.clone().try_into().unwrap();
    st.justified_slots = ventana_de(&ventana);
    st.justifications_roots = vec![hist[6].clone(), hist[7].clone()].try_into().unwrap();
    st.justifications_validators = votos_de(&[true, false, false, false, false, true, false, false]);

    let slot = 10;
    let padre = Checkpoint { slot: 9, root: raiz_del_padre(&st, slot) };
    let v = voto(slot, st.latest_justified.clone(), padre.clone(), padre.clone(), &[0, 1, 2], N);
    let (s, post) = c.comparar(&st, &armar(&st, slot, vec![v]));

    assert_eq!(s, Salida::Acepta);
    assert_eq!(post.latest_justified.slot, 9);
    assert_eq!(post.latest_finalized.slot, 6, "tenia que finalizar el slot 6");
    assert!(post.justifications_roots.iter().eq([hist[7].clone()].iter()), "queda solo la raiz del slot 7");
    assert_eq!(bits_de_votos(&post.justifications_validators), vec![false, true, false, false]);
    c.imprimir("la poda en el borde");
}

/// La poda con raices repetidas en el historial. Al finalizar, de cada raiz
/// pendiente cuenta el slot MAS RECIENTE donde aparece en el historial: se
/// queda si ese slot es posterior al finalizado nuevo.
///
/// Con el hash real el historial de un estado alcanzable no repite ninguna
/// raiz salvo la cero, asi que el estado esta armado a mano. Es el de
/// `la_poda_en_el_borde`, con la misma transicion: finalizado en 0,
/// justificado en 6, y un voto del 6 al 9 que finaliza el 6. Cambia el
/// historial, que repite dos raices:
///
///   A en los slots 2 y 5: las dos veces en el finalizado nuevo o antes.
///   B en los slots 3 y 7: una vez antes y otra despues.
///
/// Pendientes: la raiz del slot 6, la del slot 8, A y B. Se podan la del 6 y
/// A; quedan la del 8 y B. Si de una raiz repetida contara la primera
/// aparicion, B se podaria.
#[test]
fn la_poda_con_raices_repetidas_en_el_historial() {
    const N: usize = 4;
    let mut c = Cuenta::default();
    let r = |i: u8| H256([i; 32]);
    let (a, b) = (r(0x21), r(0x22));
    let mut hist: Vec<H256> = (0..9u8).map(|i| r(0x10 + i)).collect();
    hist[2] = a.clone();
    hist[5] = a.clone();
    hist[3] = b.clone();
    hist[7] = b.clone();

    let mut ventana = vec![false; 8];
    ventana[5] = true; // el slot 6, contado desde el finalizado en 0
    let mut st = State::from_genesis(0, validadores(N));
    st.slot = 9;
    st.latest_block_header.slot = 9;
    st.latest_justified = Checkpoint { slot: 6, root: hist[6].clone() };
    st.latest_finalized = Checkpoint { slot: 0, root: hist[0].clone() };
    st.historical_block_hashes = hist.clone().try_into().unwrap();
    st.justified_slots = ventana_de(&ventana);
    // En orden creciente, como las escribe la STF: 0x16, 0x18, 0x21, 0x22.
    st.justifications_roots =
        vec![hist[6].clone(), hist[8].clone(), a.clone(), b.clone()].try_into().unwrap();
    st.justifications_validators = votos_de(&[
        true, false, false, false, // la del slot 6
        false, true, false, false, // la del slot 8
        false, false, true, false, // A
        true, false, false, true, // B
    ]);

    let slot = 10;
    let padre = Checkpoint { slot: 9, root: raiz_del_padre(&st, slot) };
    let v = voto(slot, st.latest_justified.clone(), padre.clone(), padre.clone(), &[0, 1, 2], N);
    let (s, post) = c.comparar(&st, &armar(&st, slot, vec![v]));

    assert_eq!(s, Salida::Acepta);
    assert_eq!(post.latest_justified.slot, 9);
    assert_eq!(post.latest_finalized.slot, 6, "tenia que finalizar el slot 6");
    assert!(
        post.justifications_roots.iter().eq([hist[8].clone(), b.clone()].iter()),
        "quedan la raiz del slot 8 y B, que vuelve a aparecer en el slot 7"
    );
    assert_eq!(
        bits_de_votos(&post.justifications_validators),
        vec![false, true, false, false, true, false, false, true]
    );
    c.imprimir("la poda con raices repetidas en el historial");
}

/// Las tres funciones publicas que estan sin cambios, llamadas directo.
#[test]
fn funciones_publicas_sin_cambios() {
    let mut az = Azar::nuevo(7);
    let (mut justificables, mut votos_ok) = (0, 0);
    for _ in 0..200_000 * factor() {
        let fin = match az.hasta(8) {
            0 => az.u64(),
            _ => az.hasta(5000),
        };
        let slot = match az.hasta(8) {
            0 => az.u64(),
            1 => fin.wrapping_sub(az.hasta(4)),
            2 => fin.wrapping_add(az.hasta(1 << 40)),
            _ => fin.wrapping_add(az.hasta(400)),
        };
        let (a, ra) = capturar(|| Ok(et::slot_is_justifiable_after(slot, fin)));
        let (b, rb) = capturar(|| Ok(crate::stf::slot_is_justifiable_after(slot, fin)));
        assert!(coinciden(&a, &b) && ra == rb, "slot_is_justifiable_after({slot}, {fin}): {a:?}/{ra:?} contra {b:?}/{rb:?}");
        if ra == Some(true) {
            justificables += 1;
        }

        let (i, s, n) = (az.hasta(12), az.hasta(1000), az.hasta(12));
        assert_eq!(et::is_proposer(i, s, n), crate::stf::is_proposer(i, s, n), "is_proposer({i}, {s}, {n})");
    }

    for _ in 0..50_000 * factor() {
        let largo = az.indice(12);
        let hist: Vec<H256> = (0..largo).map(|i| if az.uno_en(5) { H256::ZERO } else { H256([i as u8 + 1; 32]) }).collect();
        let mut cp = |az: &mut Azar| {
            let s = az.hasta(largo as u64 + 2);
            let root = match az.hasta(6) {
                0 => H256::ZERO,
                1 => raiz_rara(az),
                _ => hist.get(s as usize).cloned().unwrap_or(H256::ZERO),
            };
            Checkpoint { slot: s, root }
        };
        let d = AttestationData { slot: az.hasta(20), head: cp(&mut az), target: cp(&mut az), source: cp(&mut az) };
        let suyo = et::attestation_data_matches_chain(&hist, &d);
        let nuestro_hist: Vec<crate::tipos::H256> = hist.iter().map(raiz_n).collect();
        let nuestro = crate::stf::attestation_data_matches_chain(&nuestro_hist, &datos_n(&d));
        assert_eq!(suyo, nuestro, "attestation_data_matches_chain: {d:?} sobre {hist:?}");
        if suyo {
            votos_ok += 1;
        }
    }
    // El unico punto donde `slot_is_justifiable_after` se aparta de la regla:
    // una distancia pronic de 2^62 o mas. `4 * delta` ya no entra en 64 bits y
    // responde `false`. Esta demostrado en Lean
    // (`EX.slot_is_justifiable_pronic_grande`); aca se mira que el Rust de los
    // dos lados hace eso, y que el pronic anterior, que si entra, da `true`.
    let pronic_grande: u64 = (1u64 << 31) * ((1u64 << 31) + 1);
    assert!(!et::slot_is_justifiable_after(pronic_grande, 0));
    assert!(!crate::stf::slot_is_justifiable_after(pronic_grande, 0));
    let pronic_chico: u64 = ((1u64 << 31) - 1) * (1u64 << 31);
    assert!(et::slot_is_justifiable_after(pronic_chico, 0));
    assert!(crate::stf::slot_is_justifiable_after(pronic_chico, 0));

    eprintln!("\n== funciones publicas sin cambios\n   slots justificables: {justificables}   votos que coinciden con el historial: {votos_ok}");
    assert!(justificables > 1000 && votos_ok > 1000);
}

/// Las cuatro operaciones de la ventana de slots justificados, en secuencias
/// al azar sobre la misma ventana. Incluye los pedidos que no caben: hasta
/// dic 2026 `extend_to_slot` y `set_justified` entraban en panico con ellos,
/// ahora devuelven un error, y se compara tambien el mensaje.
#[test]
fn ventana_de_slots_justificados() {
    let (mut operaciones, mut panicos, mut no_caben, mut fuera_de_rango) = (0, 0, 0, 0);
    for semilla in 0..2000 * factor() {
        let mut az = Azar::nuevo(0x5107 + semilla);
        let mut suya = JustifiedSlots::new();
        let mut nuestra = crate::tipos::JustifiedSlots::new();
        for _ in 0..40 {
            let fin = az.hasta(60);
            let obj = match az.hasta(12) {
                0 => az.u64(),
                1 => fin.wrapping_sub(az.hasta(4)),
                _ => fin + az.hasta(60),
            };
            let (a, b) = match az.hasta(4) {
                0 => {
                    let a = capturar(|| et::justified_slots_ops::extend_to_slot(&mut suya, fin, obj).map_err(|e| e.to_string())).0;
                    let b = capturar(|| crate::justified_slots_ops::extend_to_slot(&mut nuestra, fin, obj).map_err(|e| e.to_string())).0;
                    if matches!(a, Salida::Rechaza(_)) {
                        no_caben += 1;
                    }
                    (a, b)
                }
                1 => {
                    let a = capturar(|| et::justified_slots_ops::set_justified(&mut suya, fin, obj).map_err(|e| e.to_string())).0;
                    let b = capturar(|| crate::justified_slots_ops::set_justified(&mut nuestra, fin, obj).map_err(|e| e.to_string())).0;
                    if matches!(a, Salida::Rechaza(_)) {
                        no_caben += 1;
                    }
                    (a, b)
                }
                2 => {
                    let delta = az.indice(suya.len() + 3);
                    (
                        capturar(|| Ok(et::justified_slots_ops::shift_window(&mut suya, delta))).0,
                        capturar(|| Ok(crate::justified_slots_ops::shift_window(&mut nuestra, delta))).0,
                    )
                }
                _ => {
                    let (a, ra) = capturar(|| et::justified_slots_ops::is_slot_justified(&suya, fin, obj).map_err(|e| e.to_string()));
                    let (b, rb) = capturar(|| crate::justified_slots_ops::is_slot_justified(&nuestra, fin, obj).map_err(|e| e.to_string()));
                    assert_eq!(ra, rb, "is_slot_justified({fin}, {obj})");
                    if matches!(a, Salida::Rechaza(_)) {
                        fuera_de_rango += 1;
                    }
                    (a, b)
                }
            };
            assert!(coinciden(&a, &b), "ventana: {a:?} contra {b:?} (finalizado {fin}, objetivo {obj})");
            assert!(ventana_s(&nuestra) == suya, "la ventana quedo distinta (finalizado {fin}, objetivo {obj})");
            operaciones += 1;
            if matches!(a, Salida::Aborta(_)) {
                panicos += 1;
            }
        }
    }
    eprintln!("\n== ventana de slots justificados\n   operaciones: {operaciones}   pedidos que no caben: {no_caben}   lecturas fuera de rango: {fuera_de_rango}   panicos: {panicos}");
    assert!(no_caben > 100 && fuera_de_rango > 100);
    assert_eq!(panicos, 0, "ninguna de las cuatro operaciones tiene que entrar en panico");
}
