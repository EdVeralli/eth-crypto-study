import Serie

/-!
Para cada teorema, de que axiomas depende. Lo esperado: los tres de siempre de
Lean (`propext`, `Classical.choice`, `Quot.sound`) o menos. Si apareciera
`sorryAx` habria una demostracion sin terminar, y si apareciera
`Lean.ofReduceBool` se habria confiado en codigo compilado en vez de en el
nucleo.
-/

-- Los disenos pasan el chequeador estatico de lambda-hdl.
#print axioms Serie.pasan_el_chequeador
-- El viaje de un byte, revisado para los 256.
#print axioms Serie.viaje_revisado
-- Sobre las reglas: lo que llega es lo que se mando.
#print axioms Serie.recibidos_eq_tomados
-- Cada circuito hace en un tic lo que dicen sus reglas.
#print axioms Serie.paso_tx
#print axioms Serie.paso_rx
-- La caja hace en un tic lo que hacen los dos conectados.
#print axioms Serie.paso_enlace
-- Sobre el diseno completo.
#print axioms Serie.enlace_lo_tomado_llega
#print axioms Serie.enlace_no_inventa
#print axioms Serie.enlace_trama
#print axioms Serie.enlace_recibidos_eq_tomados
-- El ruido corto se descarta, en el circuito del receptor.
#print axioms Serie.circuito_ruido_corto
-- La simulacion (runDesign) y los teoremas (outN) hablan de lo mismo.
#print axioms Serie.simulacion_eq
