import Ejemplo.Blake2s.Teoremas

/-!
Lista de que axiomas depende cada teorema de BLAKE2s. Lo esperado: solo los tres
axiomas normales de Lean (`propext`, `Classical.choice`, `Quot.sound`) o
ninguno. Si apareciera `sorryAx` habria una prueba sin terminar, y si
apareciera `Lean.ofReduceBool` la prueba confiaria en el compilador.
-/

#print axioms Ejemplo.Blake2s.pasa_el_chequeador
#print axioms Ejemplo.Blake2s.circuito_calcula_G
#print axioms Ejemplo.Blake2s.mezclaDelCircuito_eq
#print axioms Ejemplo.Blake2s.abc_oficial
#print axioms Ejemplo.Blake2s.vacio_oficial
#print axioms Ejemplo.Blake2s.abc_con_el_circuito
