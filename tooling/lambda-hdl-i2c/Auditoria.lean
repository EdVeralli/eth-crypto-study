import I2C

/-!
Para cada teorema, de que axiomas depende. Lo esperado: los tres de siempre de
Lean (`propext`, `Classical.choice`, `Quot.sound`) o menos. Si apareciera
`sorryAx` habria una demostracion sin terminar, y si apareciera
`Lean.ofReduceBool` se habria confiado en codigo compilado en vez de en el
nucleo.
-/

-- Los disenos pasan el chequeador estatico de lambda-hdl.
#print axioms I2C.pasan_el_chequeador
-- Una conversacion entera, seguida tic por tic con los datos sin fijar.
#print axioms I2C.revisada
-- Sobre las reglas: el bus se comporta como una variable de un byte.
#print axioms I2C.como_una_variable
-- Cada circuito hace en un tic lo que dicen sus reglas.
#print axioms I2C.paso_ctrl
#print axioms I2C.paso_per
-- La caja, con sus dos circuitos unidos en los dos sentidos, tambien.
#print axioms I2C.paso_bus
-- Sobre el diseno completo.
#print axioms I2C.bus_escritura_guarda
#print axioms I2C.bus_lectura_devuelve
#print axioms I2C.bus_sin_respuesta
#print axioms I2C.bus_lo_escrito_se_lee
#print axioms I2C.bus_aviso_fue_pedido
#print axioms I2C.bus_habla_uno_solo
#print axioms I2C.bus_cables_en_conversacion
#print axioms I2C.bus_cables_en_reposo
#print axioms I2C.bus_como_una_variable
-- La simulacion (runDesign) y los teoremas (outN) hablan de lo mismo.
#print axioms I2C.simulacion_eq
