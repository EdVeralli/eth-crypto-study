//! Mini crate para pasar la STF de ethlambda por la cadena de herramientas
//! Rust -> Lean (hax + Charon + Aeneas).
//!
//! Por que existe: Charon compila el crate Y TODAS SUS DEPENDENCIAS, pero
//! Aeneas solo EMITE definiciones del crate local. Los tipos que vienen de
//! una dependencia salen nombrados y sin definir, y el Lean generado no tipa.
//! Para que `State` y `Block` existan del otro lado tienen que estar adentro
//! del crate que se extrae. De ahi este crate.
//!
//! Que hay adentro:
//!
//! | modulo                  | de donde sale                                |
//! |-------------------------|----------------------------------------------|
//! | `stf`                   | de ethlambda; 7 de 12 funciones sin tocar    |
//! | `justified_slots_ops`   | de ethlambda; 3 de 6 funciones sin tocar     |
//! | `tipos`                 | definiciones de ethlambda, sin los derives   |
//! | `ssz`                   | NUESTRO: sustitutos de los contenedores SSZ  |
//! | `mapa`                  | NUESTRO: el mapa de votos como lista de pares|
//! | `stubs`                 | NUESTRO: tracing y metrics sin efecto        |
//!
//! Lo copiado viene de lambdaclass/ethlambda (MIT):
//!   crates/blockchain/state_transition/src/lib.rs
//!   crates/blockchain/state_transition/src/justified_slots_ops.rs
//!   crates/common/types/src/{primitives,checkpoint,state,block,attestation}.rs
//! en el commit db13562, con el parche que mandaron en dic 2026 aplicado
//! (../mini-stf-diferencial/parche/).
//!
//! CUANTO SE TOCO DEL CODIGO DE ELLOS, medido contra el original
//! (ignorando comentarios; las cifras son las de PROPUESTA.md):
//!
//!   IDENTICAS, 7 de 12:  state_transition, process_slots, process_block,
//!                        is_valid_vote, slot_is_justifiable_after,
//!                        is_proposer, current_proposer
//!
//!   CAMBIADAS, 5:        attestation_data_matches_chain
//!                                                   5 quitadas,  7 agregadas
//!                        process_block_header      13 quitadas, 37 agregadas
//!                        try_finalize              17 quitadas, 24 agregadas
//!                        serialize_justifications  16 quitadas,  9 agregadas
//!                        process_attestations      83 quitadas, 72 agregadas
//!
//!   Mas 41 funciones auxiliares nuevas, que son nuestras.
//!
//!   En justified_slots_ops, 3 de 6: 15 quitadas, 26 agregadas, y una
//!   auxiliar (`a_usize`).
//!
//! Ver README.md por lo que se pierde al sustituir.

pub mod justified_slots_ops;
pub mod mapa;
pub mod ssz;
pub mod stf;
pub mod stubs;
pub mod tipos;
