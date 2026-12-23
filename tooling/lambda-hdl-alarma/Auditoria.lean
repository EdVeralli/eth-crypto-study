import Alarma.Teoremas

/-!
Lista de que axiomas depende cada teorema de la alarma de gas. Lo esperado: solo los tres
axiomas normales de Lean (`propext`, `Classical.choice`, `Quot.sound`) o
ninguno. Si apareciera `sorryAx` habria una prueba sin terminar, y si
apareciera `Lean.ofReduceBool` la prueba confiaria en el compilador.
-/

#print axioms Alarma.pasa_el_chequeador
#print axioms Alarma.paso
#print axioms Alarma.estado_tras
#print axioms Alarma.sin_luz_con_el_sensor_frio
#print axioms Alarma.listo_desde_el_ciclo_8
#print axioms Alarma.sin_luz_durante_el_calentamiento
#print axioms Alarma.no_se_apaga_sola
#print axioms Alarma.el_boton_apaga
#print axioms Alarma.aviso_corto_no_prende
#print axioms Alarma.gas_sostenido_prende
