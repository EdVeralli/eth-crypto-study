//! Volcado de los casos comparados, para correrlos tambien por el modelo en
//! Lean de la especificacion (`formal-leanSpec`).
//!
//! No hace nada salvo que la variable `VOLCAR_CASOS` nombre un archivo. Con
//! ella, cada caso que pasa por `comparar` se escribe en ese archivo, que se
//! pisa en cada corrida: el estado
//! de entrada, el bloque, como termino ethlambda y, si acepto, el estado
//! final. El formato es de texto, un renglon por pieza, y lo lee
//! `../mini-stf/teoremas/Oraculo.lean`.
//!
//! ```text
//! CASO <nombre del test>
//! E <estado>
//! B <slot> <proponente> <raiz del padre> <raiz del estado> <attestations>
//! A <bits> <slot> <head> <target> <source>      (una por attestation)
//! S A <raiz del estado final> | S R <clase del error> | S P
//! E <estado final>                              (solo despues de `S A`)
//! ```
//!
//! Un estado es: tiempo del genesis, slot, ultimo header (slot, proponente,
//! raiz del padre, raiz del estado, raiz del cuerpo), justificado,
//! finalizado, validadores (cuantos y, de cada uno, las dos claves y el
//! indice), historial (largo y raices), ventana de justificados, raices
//! pendientes (largo y raices) y votos. Un checkpoint es raiz y slot. Las
//! raices y las claves van en hexadecimal; los bits, como una tira de `0` y
//! `1`, o `-` si no hay ninguno.
//!
//! La raiz del estado final es el `hash_tree_root` de ethlambda. El modelo en
//! Lean no la mira, porque no calcula hashes; la especificacion en Python si.

use std::fmt::Write as _;
use std::fs::{File, OpenOptions};
use std::io::Write as _;
use std::sync::{Mutex, OnceLock};

use ethlambda_types::{
    block::Block,
    checkpoint::Checkpoint,
    primitives::{H256, HashTreeRoot as _},
    state::State,
};

use crate::comparar::Salida;

/// Un estado con el historial mas largo que esto no se vuelca: el caso se
/// anota como salteado. Son los del test del limite del historial, que pesan
/// decenas de megas cada uno.
const HISTORIAL_MAXIMO: usize = 20_000;

static ARCHIVO: OnceLock<Option<Mutex<File>>> = OnceLock::new();

fn archivo() -> Option<&'static Mutex<File>> {
    ARCHIVO
        .get_or_init(|| {
            let ruta = std::env::var("VOLCAR_CASOS").ok()?;
            // Se abre una sola vez por corrida, y empieza vacio.
            let f = OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(true)
                .open(&ruta)
                .unwrap_or_else(|e| panic!("no se pudo abrir {ruta}: {e}"));
            Some(Mutex::new(f))
        })
        .as_ref()
}

fn hexa(t: &mut String, bytes: &[u8]) {
    t.push(' ');
    for b in bytes {
        write!(t, "{b:02x}").unwrap();
    }
}

fn raiz(t: &mut String, r: &H256) {
    hexa(t, &r.0);
}

fn punto(t: &mut String, c: &Checkpoint) {
    raiz(t, &c.root);
    write!(t, " {}", c.slot).unwrap();
}

fn bits(t: &mut String, largo: usize, bit: impl Fn(usize) -> bool) {
    t.push(' ');
    if largo == 0 {
        t.push('-');
    }
    for i in 0..largo {
        t.push(if bit(i) { '1' } else { '0' });
    }
}

fn estado(t: &mut String, s: &State) {
    let h = &s.latest_block_header;
    write!(t, "E {} {} {} {}", s.config.genesis_time, s.slot, h.slot, h.proposer_index).unwrap();
    raiz(t, &h.parent_root);
    raiz(t, &h.state_root);
    raiz(t, &h.body_root);
    punto(t, &s.latest_justified);
    punto(t, &s.latest_finalized);
    write!(t, " {}", s.validators.len()).unwrap();
    for v in s.validators.iter() {
        hexa(t, &v.attestation_pubkey);
        hexa(t, &v.proposal_pubkey);
        write!(t, " {}", v.index).unwrap();
    }
    write!(t, " {}", s.historical_block_hashes.len()).unwrap();
    for r in s.historical_block_hashes.iter() {
        raiz(t, r);
    }
    let js = &s.justified_slots;
    bits(t, js.len(), |i| js.get(i) == Some(true));
    write!(t, " {}", s.justifications_roots.len()).unwrap();
    for r in s.justifications_roots.iter() {
        raiz(t, r);
    }
    let jv = &s.justifications_validators;
    bits(t, jv.len(), |i| jv.get(i) == Some(true));
    t.push('\n');
}

/// Agrega un caso al archivo de `VOLCAR_CASOS`, si esta puesta.
pub fn volcar(pre: &State, bloque: &Block, salida: &Salida, post: &State) {
    let Some(arch) = archivo() else { return };
    let hilo = std::thread::current();
    let nombre = hilo.name().unwrap_or("sin_nombre").rsplit("::").next().unwrap().to_string();

    let mut t = String::new();
    if pre.historical_block_hashes.len() > HISTORIAL_MAXIMO
        || post.historical_block_hashes.len() > HISTORIAL_MAXIMO
    {
        writeln!(t, "SALTEADO {nombre}").unwrap();
    } else {
        writeln!(t, "CASO {nombre}").unwrap();
        estado(&mut t, pre);
        write!(t, "B {} {}", bloque.slot, bloque.proposer_index).unwrap();
        raiz(&mut t, &bloque.parent_root);
        raiz(&mut t, &bloque.state_root);
        writeln!(t, " {}", bloque.body.attestations.len()).unwrap();
        for a in bloque.body.attestations.iter() {
            t.push('A');
            let b = &a.aggregation_bits;
            bits(&mut t, b.len(), |i| b.get(i) == Some(true));
            write!(t, " {}", a.data.slot).unwrap();
            punto(&mut t, &a.data.head);
            punto(&mut t, &a.data.target);
            punto(&mut t, &a.data.source);
            t.push('\n');
        }
        match salida {
            Salida::Acepta => {
                t.push_str("S A");
                raiz(&mut t, &post.hash_tree_root());
                t.push('\n');
                estado(&mut t, post);
            }
            Salida::Rechaza(m) => {
                let clase: String = crate::comparar::clase(m).replace(' ', "_");
                writeln!(t, "S R {clase}").unwrap();
            }
            Salida::Aborta(_) => t.push_str("S P\n"),
        }
    }
    // Un solo `write_all` por caso, con el archivo tomado: los tests corren en
    // paralelo y los renglones de un caso tienen que quedar juntos.
    let mut f = arch.lock().unwrap_or_else(|e| e.into_inner());
    f.write_all(t.as_bytes()).expect("no se pudo escribir el caso");
}
