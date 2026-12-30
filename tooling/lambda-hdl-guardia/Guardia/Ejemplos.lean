import Guardia.TeoremasCircuito

/-!
# Casos con numeros

Los teoremas de `TeoremasRegla.lean` y `TeoremasCircuito.lean` valen para
cualquier pedido, pero no dicen si la regla quedo bien pasada de Rust a Lean:
eso se hizo a mano. Este archivo ayuda con esa duda. Repite los casos con que
ethlambda prueba su propia regla, con los mismos numeros, y pide que el nucleo
de Lean confirme cada respuesta.

Los casos salen de las pruebas del archivo

    crates/validator/src/slashing_protection/mod.rs
    commit 0fa4bbf6ec3a856dde73589c7509c1a185d2e57d (29 dic 2026)

De sus pruebas de la regla quedan afuera dos, porque necesitan mas de una
llave y esta guardia cuida una sola: "una llave no frena a otra" y "la misma
llave dos veces en una tanda".

Cada caso esta dos veces: sobre la regla (primera parte) y sobre el circuito
simulado (segunda parte).
-/

namespace Guardia

/-! ## La regla, en los casos de ethlambda

`despues [...]` es el registro que queda despues de atender esos pedidos.
`voto 2 3` es "un voto que parte de la epoca 2 y apunta a la 3".
-/

/-- El primer voto se firma. -/
theorem el_primer_voto_se_firma : inicial.revisarVoto 2 3 = .firmar := by decide

/-- Un voto que avanza se firma. -/
theorem un_voto_que_avanza_se_firma :
    (despues [.voto 2 3]).revisarVoto 3 4 = .firmar := by decide

/-- El mismo destino otra vez se rechaza: seria un voto doble. En ethlambda
    son dos pruebas (otro contenido, otro turno); para la guardia son el mismo
    caso, porque solo ve las epocas. -/
theorem repetir_el_destino_se_rechaza :
    (despues [.voto 2 3]).revisarVoto 2 3 = .rechazar .destinoNoAvanza := by decide

/-- Un destino que retrocede se rechaza. -/
theorem un_destino_que_retrocede_se_rechaza :
    (despues [.voto 3 4]).revisarVoto 2 3 = .rechazar .destinoNoAvanza := by decide

/-- Un origen que retrocede con un destino que avanza se rechaza: es la forma
    del voto que rodea a otro. -/
theorem un_origen_que_retrocede_se_rechaza :
    (despues [.voto 3 4]).revisarVoto 1 5 = .rechazar .origenRetrocede := by decide

/-- Un origen posterior a su destino se rechaza. -/
theorem un_origen_despues_del_destino_se_rechaza :
    inicial.revisarVoto 4 3 = .rechazar .origenPasado := by decide

/-- Un rechazo no anota nada: despues del voto rechazado (1 a 5), el voto
    (3 a 5) se firma. -/
theorem un_rechazo_no_mueve_las_marcas :
    (despues [.voto 3 4, .voto 1 5]).revisarVoto 3 5 = .firmar := by decide

/-- El mismo turno dos veces se rechaza. -/
theorem el_mismo_turno_dos_veces_se_rechaza :
    (despues [.bloque 96]).revisarBloque 96 = .rechazar .turnoNoAvanza := by decide

/-- Un turno que retrocede se rechaza. -/
theorem un_turno_que_retrocede_se_rechaza :
    (despues [.bloque 128]).revisarBloque 96 = .rechazar .turnoNoAvanza := by decide

/-- El turno 0 es un turno como cualquiera: se firma una vez y no dos.
    "Nunca firmo" no se escribe con un cero. -/
theorem el_turno_cero_se_firma_una_sola_vez :
    inicial.revisarBloque 0 = .firmar ∧
    (despues [.bloque 0]).revisarBloque 0 = .rechazar .turnoNoAvanza := by decide

/-- Un bloque no frena un voto: van por marcas separadas. -/
theorem un_bloque_no_frena_un_voto :
    (despues [.bloque 100]).revisarVoto 2 3 = .firmar := by decide

/-! ## Casos propios -/

/-- El voto del arranque de la cadena de bloques va de la epoca 0 a la 0. Es
    el unico con origen igual al destino que se firma, y una sola vez. -/
theorem el_voto_del_arranque_se_firma_una_sola_vez :
    inicial.revisarVoto 0 0 = .firmar ∧
    (despues [.voto 0 0]).revisarVoto 0 0 = .rechazar .destinoNoAvanza := by decide

/-- Un voto con origen igual al destino, que no sea el del arranque, se
    rechaza. -/
theorem origen_igual_al_destino_se_rechaza :
    inicial.revisarVoto 5 5 = .rechazar .origenPasado := by decide

/-- Los numeros se comparan sin signo. `0x8000000000000000` tiene en 1 el bit
    mas alto: leido con signo seria negativo, y la respuesta saldria al
    reves. -/
theorem los_numeros_grandes_se_comparan_sin_signo :
    (despues [.voto 1 0x7FFFFFFFFFFFFFFF]).revisarVoto 2 0x8000000000000000 = .firmar ∧
    (despues [.voto 1 0x8000000000000000]).revisarVoto 2 0x7FFFFFFFFFFFFFFF =
      .rechazar .destinoNoAvanza ∧
    (despues [.bloque 0x7FFFFFFFFFFFFFFF]).revisarBloque 0x8000000000000000 = .firmar ∧
    (despues [.bloque 0x8000000000000000]).revisarBloque 0x7FFFFFFFFFFFFFFF =
      .rechazar .turnoNoAvanza := by decide

/-! ## Un limite de la regla, dicho como teorema

Las marcas solo suben. Si alguna vez se firma algo con el numero mas grande
que entra en 64 bits, esa llave no firma nunca mas. No es una multa, pero el
validador queda parado. Pasa igual en la regla de ethlambda: viene de la
regla, no del circuito. Quien pide las firmas tiene que cuidar que no le
llegue a la guardia un numero disparatado.
-/

/-- El numero mas grande que entra en 64 bits. -/
def tope : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- Con el turno en el tope, no se firma ningun bloque mas. -/
theorem con_el_turno_en_el_tope_no_firma_mas_bloques (r : Registro) (h : r.turno = some tope)
    (t : BitVec 64) : (r.revisarBloque t).firma = false := by
  have ht : t ≤ tope := by
    unfold tope
    bv_omega
  simp [Registro.revisarBloque, h, ht, Veredicto.firma]

/-- Con el destino en el tope, no se firma ningun voto mas. -/
theorem con_el_destino_en_el_tope_no_firma_mas_votos (r : Registro) (f : Firmado)
    (h : r.voto = some f) (hf : f.destino = tope) (o d : BitVec 64) :
    (r.revisarVoto o d).firma = false := by
  have hd : d ≤ f.destino := by
    rw [hf]
    unfold tope
    bv_omega
  unfold Registro.revisarVoto
  split
  · rfl
  · simp [h, hd, Veredicto.firma]

/-! ## El circuito simulado, en los mismos casos

`respuestas [...]` simula el circuito con esos pedidos, uno por tic, y
devuelve por cada tic el par (`firmar_voto`, `firmar_bloque`). La cuenta la
hace el nucleo de Lean sobre la semantica de referencia de lambda-hdl, sin
pasar por los teoremas de `TeoremasCircuito.lean`.
-/

/-- El circuito contesta bien los casos de ethlambda. -/
theorem el_circuito_en_los_casos_de_ethlambda :
    respuestas [.voto 2 3, .voto 3 4] = [(true, false), (true, false)] ∧
    respuestas [.voto 2 3, .voto 2 3] = [(true, false), (false, false)] ∧
    respuestas [.voto 3 4, .voto 2 3] = [(true, false), (false, false)] ∧
    respuestas [.voto 3 4, .voto 1 5] = [(true, false), (false, false)] ∧
    respuestas [.voto 4 3] = [(false, false)] ∧
    respuestas [.voto 3 4, .voto 1 5, .voto 3 5] =
      [(true, false), (false, false), (true, false)] ∧
    respuestas [.bloque 96, .bloque 96] = [(false, true), (false, false)] ∧
    respuestas [.bloque 128, .bloque 96] = [(false, true), (false, false)] ∧
    respuestas [.bloque 0, .bloque 0] = [(false, true), (false, false)] ∧
    respuestas [.bloque 100, .voto 2 3] = [(false, true), (true, false)] := by
  decide +kernel

/-- El circuito contesta bien los casos propios, incluidos los numeros con el
    bit mas alto en 1 y un tic con voto y bloque a la vez. -/
theorem el_circuito_en_los_casos_propios :
    respuestas [.voto 0 0, .voto 0 0] = [(true, false), (false, false)] ∧
    respuestas [.voto 5 5] = [(false, false)] ∧
    respuestas [.voto 1 0x7FFFFFFFFFFFFFFF, .voto 2 0x8000000000000000] =
      [(true, false), (true, false)] ∧
    respuestas [.voto 1 0x8000000000000000, .voto 2 0x7FFFFFFFFFFFFFFF] =
      [(true, false), (false, false)] ∧
    respuestas [.bloque 0x7FFFFFFFFFFFFFFF, .bloque 0x8000000000000000] =
      [(false, true), (false, true)] ∧
    respuestas [.bloque 0x8000000000000000, .bloque 0x7FFFFFFFFFFFFFFF] =
      [(false, true), (false, false)] ∧
    respuestas [.ambos 2 3 96, .ambos 2 3 97, .ambos 3 4 96, .nada, .ambos 3 4 98] =
      [(true, true), (false, true), (true, false), (false, false), (false, true)] ∧
    respuestas [.bloque tope, .bloque 0, .bloque tope, .voto 1 tope, .voto 2 tope] =
      [(false, true), (false, false), (false, false), (true, false), (false, false)] := by
  decide +kernel

end Guardia
