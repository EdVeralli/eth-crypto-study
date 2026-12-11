//! La comparacion: el mismo estado y el mismo bloque por las dos versiones.

use std::cell::Cell;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Once;

use ethlambda_state_transition as et;
use ethlambda_types::{block::Block, state::State};

use crate::puente::{bloque_n, bloque_s, estado_n, estado_s};

thread_local! {
    static CALLADO: Cell<bool> = const { Cell::new(false) };
}
static GANCHO: Once = Once::new();

/// Mientras se captura un panico a proposito no se imprime nada. Los demas
/// panicos (una comparacion que falla) se imprimen como siempre.
fn instalar_gancho() {
    GANCHO.call_once(|| {
        let anterior = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if !CALLADO.with(|c| c.get()) {
                anterior(info);
            }
        }));
    });
}

/// Como termina una llamada.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Salida {
    Acepta,
    /// Devolvio `Err`, con el mensaje del error.
    Rechaza(String),
    /// Entro en panico, con el mensaje del panico.
    Aborta(String),
}

/// Corre `f` y dice como termino, panico incluido.
pub fn capturar<T, F: FnOnce() -> Result<T, String>>(f: F) -> (Salida, Option<T>) {
    instalar_gancho();
    CALLADO.with(|c| c.set(true));
    let r = panic::catch_unwind(AssertUnwindSafe(f));
    CALLADO.with(|c| c.set(false));
    match r {
        Ok(Ok(v)) => (Salida::Acepta, Some(v)),
        Ok(Err(e)) => (Salida::Rechaza(e), None),
        Err(p) => {
            let m = if let Some(s) = p.downcast_ref::<&str>() {
                s.to_string()
            } else if let Some(s) = p.downcast_ref::<String>() {
                s.clone()
            } else {
                "panico sin mensaje".to_string()
            };
            (Salida::Aborta(m), None)
        }
    }
}

/// El mensaje de un error sin sus numeros: alcanza para saber que error es.
pub fn clase(m: &str) -> String {
    let fin = m
        .char_indices()
        .find(|(i, c)| c.is_ascii_digit() || *c == ':' || m[*i..].starts_with("0x"))
        .map(|(i, _)| i)
        .unwrap_or(m.len());
    m[..fin].trim().to_string()
}

/// Dos salidas coinciden si son la misma, o si las dos son panicos. De un
/// panico no se compara el mensaje: lleva adentro el `Debug` del error de
/// cada biblioteca de listas, que no tiene por que decir lo mismo.
pub fn coinciden(a: &Salida, b: &Salida) -> bool {
    matches!((a, b), (Salida::Aborta(_), Salida::Aborta(_))) || a == b
}

/// Corre `state_transition` de ethlambda y la de mini-stf sobre el mismo
/// estado y el mismo bloque.
///
/// Exige el mismo resultado: las dos aceptan, o las dos rechazan con el mismo
/// error (mismo mensaje, que incluye los campos), o las dos entran en panico.
/// Y exige el mismo estado final, campo por campo, tambien cuando rechazan: un
/// bloque rechazado deja el estado a medio modificar, y tiene que quedar a
/// medio modificar igual. Despues de un panico el estado no se compara.
///
/// Devuelve la salida y el estado final de ethlambda.
pub fn comparar(pre: &State, bloque: &Block) -> (Salida, State) {
    let mut suyo = pre.clone();
    let (s, _) = capturar(|| et::state_transition(&mut suyo, bloque).map_err(|e| e.to_string()));

    let mut nuestro = estado_n(pre);
    assert_eq!(estado_s(&nuestro), *pre, "convertir el estado de ida y vuelta lo cambia");
    let nuestro_bloque = bloque_n(bloque);
    assert_eq!(bloque_s(&nuestro_bloque), *bloque, "convertir el bloque de ida y vuelta lo cambia");
    let (n, _) = capturar(|| {
        crate::stf::state_transition(&mut nuestro, &nuestro_bloque).map_err(|e| e.to_string())
    });

    assert!(
        coinciden(&s, &n),
        "RESULTADO DISTINTO\n  ethlambda: {s:?}\n  mini-stf:  {n:?}\n  bloque: {bloque:?}\n  estado: {pre:?}"
    );
    if !matches!(s, Salida::Aborta(_)) {
        let nuestro_final = estado_s(&nuestro);
        assert!(
            nuestro_final == suyo,
            "ESTADO FINAL DISTINTO (salida {s:?})\n  ethlambda: {suyo:?}\n  mini-stf:  {nuestro_final:?}\n  bloque: {bloque:?}\n  estado: {pre:?}"
        );
    }
    crate::volcar::volcar(pre, bloque, &s, &suyo);
    (s, suyo)
}
