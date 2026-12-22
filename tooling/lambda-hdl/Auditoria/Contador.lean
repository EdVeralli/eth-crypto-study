import Ejemplo.Contador.Teoremas

/-!
Lista de que axiomas depende cada teorema de el contador. Lo esperado: solo los tres
axiomas normales de Lean (`propext`, `Classical.choice`, `Quot.sound`) o
ninguno. Si apareciera `sorryAx` habria una prueba sin terminar, y si
apareciera `Lean.ofReduceBool` la prueba confiaria en el compilador.
-/

#print axioms Ejemplo.pasa_el_chequeador
#print axioms Ejemplo.contador_eq
#print axioms Ejemplo.paso
#print axioms Ejemplo.siempre_en_rango
#print axioms Ejemplo.cuenta_es_n_mod_5
#print axioms Ejemplo.pulso_cada_cinco
