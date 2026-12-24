import Wifi

/-!
Para cada teorema, de que axiomas depende. Lo esperado: los tres de siempre de
Lean (`propext`, `Classical.choice`, `Quot.sound`) o menos. Si apareciera
`sorryAx` habria una demostracion sin terminar, y si apareciera
`Lean.ofReduceBool` se habria confiado en codigo compilado en vez de en el
nucleo.
-/

-- Los disenos pasan el chequeador estatico de lambda-hdl.
#print axioms Wifi.pasan_el_chequeador
-- Las cuentas del control de errores, para cualquier trama de cualquier largo.
#print axioms Wifi.trama_entera_da_el_residuo
#print axioms Wifi.un_bit_cambiado_no_da_el_residuo
-- Sobre las reglas: la trama, tic por tic.
#print axioms Wifi.aire_en_la_trama
#print axioms Wifi.rx_semilla
#print axioms Wifi.entrega_en_la_trama
-- Cada circuito hace en un tic lo que dicen sus reglas.
#print axioms Wifi.paso_emisor
#print axioms Wifi.paso_receptor
-- La caja hace en un tic lo que hacen los tres conectados.
#print axioms Wifi.paso_caja
-- El veredicto sale del teorema de lambda-hdl sobre su verificador.
#print axioms Wifi.veredicto
-- Sobre el diseno completo.
#print axioms Wifi.salidaTrama_eq
#print axioms Wifi.trama_en_el_aire
#print axioms Wifi.trama_llega
#print axioms Wifi.sin_ruido_llega_lo_mandado
#print axioms Wifi.veredicto_de_la_trama
#print axioms Wifi.trama_sin_ruido_es_buena
#print axioms Wifi.trama_con_un_bit_cambiado_es_mala
#print axioms Wifi.aire_libre_al_terminar
-- La simulacion (runDesign) y los teoremas (outN) hablan de lo mismo.
#print axioms Wifi.simulacion_eq
-- Los ejemplos, contra numeros que vienen de afuera.
#print axioms Wifi.secuencia_de_la_norma
#print axioms Wifi.control_del_ack
#print axioms Wifi.control_de_los_nueve_digitos
#print axioms Wifi.control_del_mensaje_de_la_norma
