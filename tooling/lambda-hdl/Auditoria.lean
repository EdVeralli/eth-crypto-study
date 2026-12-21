import Ejemplo

/-!
Lista de que axiomas depende cada teorema, primero los del contador y
despues los de BLAKE2s. Lo esperado: solo los tres axiomas normales de Lean
(`propext`, `Classical.choice`, `Quot.sound`) o ninguno. Si apareciera `sorryAx` habria una prueba sin terminar, y si
apareciera `Lean.ofReduceBool` la prueba confiaria en el compilador.
-/

#print axioms Ejemplo.pasa_el_chequeador
#print axioms Ejemplo.contador_eq
#print axioms Ejemplo.paso
#print axioms Ejemplo.siempre_en_rango
#print axioms Ejemplo.cuenta_es_n_mod_5
#print axioms Ejemplo.pulso_cada_cinco

#print axioms Ejemplo.Blake2s.pasa_el_chequeador
#print axioms Ejemplo.Blake2s.circuito_calcula_G
#print axioms Ejemplo.Blake2s.mezclaDelCircuito_eq
#print axioms Ejemplo.Blake2s.abc_oficial
#print axioms Ejemplo.Blake2s.vacio_oficial
#print axioms Ejemplo.Blake2s.abc_con_el_circuito
