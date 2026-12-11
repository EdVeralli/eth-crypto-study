//! Comparacion ejecutada entre `mini-stf` y el crate de ethlambda.
//!
//! Los fuentes de `../mini-stf/src` se compilan aca tal cual, sin copiarlos,
//! con una sola diferencia: el hash. En lugar del sustituto polinomico usan el
//! `hash_tree_root` de ethlambda (ver `puente`). Con el mismo hash en los dos
//! lados, `state_transition` da las mismas raices, y se puede pedir que el
//! resultado y el estado final sean IGUALES, no parecidos.
//!
//! Este crate no se traduce a Lean y no forma parte de `regenerar.sh`.
#![allow(dead_code, unused_imports, unused_macros)]

#[path = "../../mini-stf/src/justified_slots_ops.rs"]
pub mod justified_slots_ops;
#[path = "../../mini-stf/src/mapa.rs"]
pub mod mapa;
#[path = "../../mini-stf/src/ssz.rs"]
pub mod ssz;
#[path = "../../mini-stf/src/stf.rs"]
pub mod stf;
#[path = "../../mini-stf/src/stubs.rs"]
pub mod stubs;
#[path = "../../mini-stf/src/tipos.rs"]
pub mod tipos;

pub mod azar;
pub mod comparar;
pub mod generador;
pub mod puente;
pub mod volcar;

#[cfg(test)]
mod costo;
#[cfg(test)]
mod pruebas;
