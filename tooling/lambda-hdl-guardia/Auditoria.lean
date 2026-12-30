import Guardia

/-!
Para cada teorema, de que axiomas depende. Lo esperado: los tres de siempre de
Lean (`propext`, `Classical.choice`, `Quot.sound`) o menos. Si apareciera
`sorryAx` habria una demostracion sin terminar, y si apareciera
`Lean.ofReduceBool` se habria confiado en codigo compilado en vez de en el
nucleo.
-/

-- Los disenos pasan el chequeador estatico de lambda-hdl.
#print axioms Guardia.pasan_el_chequeador
-- Sobre la regla: lo que se firma avanza, y por eso nunca se contradice.
#print axioms Guardia.votos_firmados_avanzan
#print axioms Guardia.votos_firmados_no_se_contradicen
#print axioms Guardia.bloques_firmados_avanzan
-- Sobre la regla: firma exactamente lo que avanza (no rechaza de mas).
#print axioms Guardia.firma_voto_sii
#print axioms Guardia.firma_bloque_sii
-- Sobre la regla: un rechazo no anota, y el registro queda sano.
#print axioms Guardia.rechazo_no_anota
#print axioms Guardia.registro_sano
-- Sobre la regla: al anotar, copiar lo nuevo da lo mismo que guardar el mas alto.
#print axioms Guardia.conVoto_firmado
#print axioms Guardia.conBloque_firmado
-- El circuito hace en un tic lo que dice la regla.
#print axioms Guardia.firmar_voto_eval
#print axioms Guardia.firmar_bloque_eval
#print axioms Guardia.paso
-- Y en todos los tics.
#print axioms Guardia.registro_tras
#print axioms Guardia.firmarVoto_eq
#print axioms Guardia.firmarBloque_eq
-- Por lo tanto, sobre las salidas del circuito:
#print axioms Guardia.los_votos_firmados_avanzan
#print axioms Guardia.nunca_firma_dos_votos_que_se_contradigan
#print axioms Guardia.los_bloques_firmados_avanzan
#print axioms Guardia.nunca_firma_dos_bloques_del_mismo_turno
#print axioms Guardia.firma_el_voto_sii
#print axioms Guardia.firma_el_bloque_sii
#print axioms Guardia.un_rechazo_no_anota
#print axioms Guardia.el_registro_queda_sano
#print axioms Guardia.la_afirmacion_vale_siempre
-- La copia con testigo lleva adentro la misma guardia.
#print axioms Guardia.la_copia_lleva_la_misma_guardia
#print axioms Guardia.el_testigo_no_toca_la_guardia
-- La simulacion (runDesign) y los teoremas (outN) hablan de lo mismo.
#print axioms Guardia.runDesign_eq_outN
#print axioms Guardia.simulacion_eq
#print axioms Guardia.respuestas_eq_contestar
-- Los casos con numeros: los de ethlambda y los propios.
#print axioms Guardia.el_primer_voto_se_firma
#print axioms Guardia.un_voto_que_avanza_se_firma
#print axioms Guardia.repetir_el_destino_se_rechaza
#print axioms Guardia.un_destino_que_retrocede_se_rechaza
#print axioms Guardia.un_origen_que_retrocede_se_rechaza
#print axioms Guardia.un_origen_despues_del_destino_se_rechaza
#print axioms Guardia.un_rechazo_no_mueve_las_marcas
#print axioms Guardia.el_mismo_turno_dos_veces_se_rechaza
#print axioms Guardia.un_turno_que_retrocede_se_rechaza
#print axioms Guardia.el_turno_cero_se_firma_una_sola_vez
#print axioms Guardia.un_bloque_no_frena_un_voto
#print axioms Guardia.el_voto_del_arranque_se_firma_una_sola_vez
#print axioms Guardia.origen_igual_al_destino_se_rechaza
#print axioms Guardia.los_numeros_grandes_se_comparan_sin_signo
#print axioms Guardia.con_el_turno_en_el_tope_no_firma_mas_bloques
#print axioms Guardia.con_el_destino_en_el_tope_no_firma_mas_votos
#print axioms Guardia.el_circuito_en_los_casos_de_ethlambda
#print axioms Guardia.el_circuito_en_los_casos_propios
