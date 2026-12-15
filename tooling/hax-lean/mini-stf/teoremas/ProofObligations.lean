/- Teoremas escritos a mano sobre las definiciones extraidas.

   hax crea este archivo una vez y despues no lo toca. Es donde van los
   enunciados: la traduccion da las definiciones, los teoremas los pone
   una persona.

   Los teoremas estan repartidos en modulos por tema, en la carpeta
   `ProofObligations/`. Este archivo los importa a
   todos y pide de que axiomas depende cada resultado. Cada modulo importa
   solo los que usa.

   Copia de trabajo: este archivo y la carpeta `ProofObligations/` viven en
   `teoremas/` del crate (que si se commitea) y se copian a
   `proofs/lean/MiniStf/Verification/` (que no).
-/
import MiniStf.Verification.ProofObligations.Base
import MiniStf.Verification.ProofObligations.Checkpoints
import MiniStf.Verification.ProofObligations.Ventana
import MiniStf.Verification.ProofObligations.TerminacionPiezas
import MiniStf.Verification.ProofObligations.MapaDeVotos
import MiniStf.Verification.ProofObligations.Terminacion
import MiniStf.Verification.ProofObligations.Genesis
import MiniStf.Verification.ProofObligations.Ordenamiento
import MiniStf.Verification.ProofObligations.Raices
import MiniStf.Verification.ProofObligations.Exactas
import MiniStf.Verification.ProofObligations.Lazo
import MiniStf.Verification.ProofObligations.Especificacion
import MiniStf.Verification.ProofObligations.OrdenamientoPorMezcla
import MiniStf.Verification.ProofObligations.RaicesRepetidas

/- ===========================================================================
   De que dependen los teoremas. Si sale solo los tres estandar de Lean,
   estan limpios: nada de native axioms, nada de agujeros nuestros.
   =========================================================================== -/

#print axioms pronic_iff_cuadrado
#print axioms chequeo_de_paridad_redundante
#print axioms bind_da_ok
#print axioms try_finalize_no_retrocede
#print axioms try_finalize_no_toca_justified
#print axioms ST3.process_attestations_loop_no_retrocede
#print axioms ST3.process_attestations_no_retrocede
#print axioms ST3.process_slots_no_toca_checkpoints
#print axioms ST3F.process_attestations_fin_no_retrocede
#print axioms ST3H.process_block_header_no_mueve_slots
#print axioms ST3T.process_block_no_retrocede
#print axioms ST3.state_transition_no_retrocede
#print axioms ST7.h256_eq_true
#print axioms ST7.process_attestations_adelante
#print axioms ST7.process_block_header_no_toca_checkpoints
#print axioms ST7.state_transition_adelante
#print axioms ST1.process_slots_avanza
#print axioms ST1.process_slots_rechaza
#print axioms ST2.process_block_header_slot
#print axioms ST2.state_transition_conserva_no_genesis
#print axioms ST4.state_transition_justificado_ge_finalizado
#print axioms ST6.finalizacion_irreversible
#print axioms JS.set_luego_is_justified
#print axioms JS.extend_to_slot_no_pierde_bits
#print axioms JS.shift_window_corre
#print axioms JS.extend_to_slot_conserva_respuestas
#print axioms JS.finalizar_conserva_justificados
#print axioms NP.is_slot_justified_total
#print axioms NP.set_justified_total
#print axioms NP.set_justified_rechaza
#print axioms NP.set_justified_devuelve
#print axioms VC.extend_to_slot_error
#print axioms NP.set_justified_tras_voto_valido
#print axioms NP.extend_to_slot_devuelve
#print axioms NP.shift_window_devuelve
#print axioms NP.finalizar_conserva_justificados_total
#print axioms VC.tras_header_cubre
#print axioms VC.tras_header_rechaza
#print axioms VI.state_transition_conserva_ventana
#print axioms VI.state_transition_ventana_justa
#print axioms VI.tras_header_rechaza_inv
#print axioms HC.header_acepta_slot_acotado
#print axioms HC.state_transition_conserva_acotado
#print axioms HC.shift_window_no_falla
#print axioms NP2.current_proposer_eq
#print axioms NP2.is_proposer_total
#print axioms NP2.slot_is_justifiable_total
#print axioms NP2.matches_chain_total
#print axioms NP2.is_valid_vote_total
#print axioms NP3.process_slots_devuelve
#print axioms NP3.process_block_header_devuelve
#print axioms NP4.claves_ordenadas_devuelve
#print axioms NP4.serialize_justifications_devuelve
#print axioms MV.construir_mapa_acotado
#print axioms MV.loop_conserva_acotado
#print axioms MV.serialize_tras_attestations_devuelve
#print axioms NP5.filtrado_devuelve
#print axioms NP5.try_finalize_devuelve
#print axioms NP5.try_finalize_devuelve_inv
#print axioms NP6.contar_datos_devuelve
#print axioms NP6.hay_raiz_cero_devuelve
#print axioms NP6.primer_bit_devuelve
#print axioms NP6.votos_vacios_devuelve
#print axioms NP6.poner_si_falta_devuelve
#print axioms NP6.marcar_votos_devuelve
#print axioms NP6.cuenta_votos_devuelve
#print axioms NP6.sin_devuelve
#print axioms NP6.construir_mapa_devuelve
#print axioms NP6.construir_rts_devuelve
#print axioms NP7.process_attestations_devuelve
#print axioms NP7.process_attestations_devuelve_inv
#print axioms NP8.process_block_devuelve
#print axioms NP8.state_transition_devuelve
#print axioms NP4.h256_cmp_devuelve
#print axioms NP6.hashmap_devuelve
#print axioms RV.state_transition_no_toca_validadores
#print axioms RV.state_transition_conserva_hipotesis
#print axioms GEN.genesis_devuelve
#print axioms GEN.genesis_exige_validadores
#print axioms GEN.genesis_cumple_hipotesis
#print axioms GEN.alcanzable_cumple
#print axioms GEN.st4_alcanzable
#print axioms GEN.state_transition_devuelve_alcanzable
#print axioms G7.aceptar_saca_del_genesis
#print axioms G7.state_transition_conserva_inv7
#print axioms G7.alcanzable_inv7
#print axioms G7.justificado_en_el_historial
#print axioms G7.st7_alcanzable
#print axioms ORD.comparacion_es_lexicografica
#print axioms ORD.claves_ordenadas_ordena
#print axioms ORD.claves_ordenadas_canonica
#print axioms ORD.serialize_escribe_ordenado
#print axioms ORD.serialize_raices_canonicas
#print axioms RZ.h256_eq_iff
#print axioms RZ.poner_si_falta_no_repite
#print axioms RZ.state_transition_conserva_raices
#print axioms RZ.alcanzable_raices
#print axioms RZ.raices_pendientes_acotadas
#print axioms RZ.process_attestations_devuelve_con_invariante
#print axioms RZ.state_transition_devuelve_con_invariante
#print axioms RZ.state_transition_devuelve_desde_genesis
#print axioms CAN.volcar_votos_mismas
#print axioms CAN.serialize_no_depende_del_orden
#print axioms CAN.serialize_canonica
#print axioms EX.slot_is_justifiable_exacta
#print axioms EX.slot_is_justifiable_regla
#print axioms EX.slot_is_justifiable_pronic_grande
#print axioms EX.matches_chain_exacta
#print axioms EX.coincide_64
#print axioms EX.is_valid_vote_guardas
#print axioms EX.is_slot_justified_exacta
#print axioms EX.is_valid_vote_acepta_iff
#print axioms EX.is_valid_vote_error_iff
#print axioms EX.is_valid_vote_rechaza_iff
#print axioms EX.is_valid_vote_descarta_iff
#print axioms FIN.hay_slot_justificable_exacta
#print axioms FIN.quedaB_iff
#print axioms FIN.try_finalize_no_finaliza
#print axioms FIN.try_finalize_finaliza
#print axioms FIN.try_finalize_raices
#print axioms FIN.try_finalize_exacta
#print axioms PS.process_slots_exacta
#print axioms PS.process_slots_es_el_lazo
#print axioms PS.process_slots_no_es_el_lazo
#print axioms SER.voto_exacta
#print axioms SER.serialize_exacta
#print axioms VOT.cuenta_votos_exacta
#print axioms VOT.marcar_votos_exacta
#print axioms VOT.agregar_bit
#print axioms VOT.agregar_y_contar
#print axioms VOT.vuelta_sin_supermayoria
#print axioms VOT.vuelta_con_supermayoria
#print axioms ATA.poner_es_agregar
#print axioms ATA.construir_mapa_directo_es_buscando
#print axioms ATA.posiciones_de_es_posicion
#print axioms MVX.ne_h256_exacta
#print axioms MVX.poner_si_falta_exacta
#print axioms MVX.sin_exacta
#print axioms HDR.process_block_header_exacta
#print axioms HDR.process_block_header_acepta_iff
#print axioms HDR.process_block_header_deja
#print axioms HDR.process_block_header_rechaza
#print axioms CMP.vuelta_fin
#print axioms CMP.vuelta_ya_fallo
#print axioms CMP.vuelta_voto_descartado
#print axioms CMP.vuelta_voto_invalida
#print axioms CMP.vuelta_bits_vacios
#print axioms CMP.vuelta_bit_fuera
#print axioms CMP.lazo_tras_error
#print axioms CMP.hay_raiz_cero_exacta
#print axioms CMP.process_attestations_exacta
#print axioms DAT.attdata_eq_iff
#print axioms DAT.dato_es_exacta
#print axioms DAT.dato_visto_exacta
#print axioms DAT.contar_datos_exacta
#print axioms DAT.contar_datos_cualquiera
#print axioms SEG.votos_del_segmento_exacta
#print axioms SEG.construir_mapa_exacta
#print axioms SEG.construir_mapa_votos
#print axioms SEG.construir_mapa_alcanzable
#print axioms IDA.state_transition_conserva_orden
#print axioms IDA.alcanzable_orden
#print axioms IDA.ida_y_vuelta
#print axioms IDA.ida_y_vuelta_alcanzable
#print axioms IDA.sin_attestations_no_cambia
#print axioms ESP.votos_vacios_exacta
#print axioms ESP.bits_en_uno_exacta
#print axioms ESP.primer_bit_exacta
#print axioms ESP.bit_del_target
#print axioms ESP.vuelta_es_paso
#print axioms ESP.lazo_corre
#print axioms ESP.process_attestations_acepta_es_correr
#print axioms ESP.poner_si_falta_primera
#print axioms UNI.paso_unico
#print axioms UNI.corre_unico
#print axioms UNI.deja_unico
#print axioms UNI.acepta_deja
#print axioms DIC.dic_voto
#print axioms DIC.dic_sacada
#print axioms DIC.dic_finalizado
#print axioms DIC.paso_a_dic
#print axioms DIC.corre_a_dic
#print axioms DIC.dic_inicial
#print axioms DIC.serializa_dic
#print axioms DIC.acepta_deja_dic
#print axioms DIC.acepta_deja_dic_alcanzable
#print axioms RTS.hm_buscar_exacta
#print axioms RTS.hm_poner_exacta
#print axioms RTS.construir_rts_exacta
#print axioms RTS.queda_pura
#print axioms RTS.acepta_deja_puro
#print axioms RTS.acepta_deja_puro_alcanzable
#print axioms JB.paso_conserva
#print axioms JB.corre_conserva
#print axioms JB.state_transition_conserva_just
#print axioms JB.alcanzable_just
#print axioms JB.sin_empate_alcanzable
#print axioms ABS.pasoD_a_abstracto
#print axioms ABS.pasoA_unico
#print axioms ABS.correA_unico
#print axioms ABS.escribeD_unico
#print axioms ABS.dejaA_unico
#print axioms ABS.acepta_dejaA
#print axioms ABS.acepta_dejaA_alcanzable
#print axioms RAP.raices_en_orden_exacta
#print axioms RAP.camino_rapido
#print axioms RAP.camino_rapido_alcanzable
#print axioms RAP.camino_lento_no_alcanzable
#print axioms GZ.h256_default_cero
#print axioms GZ.checkpoint_default_cero
#print axioms GZ.genesis_raiz
#print axioms ABS.cumple_haceA
#print axioms ABS.haceA_unico
#print axioms ABS.process_attestations_haceA
#print axioms ABS.process_attestations_haceA_alcanzable
#print axioms MV.poner_al_final_formas_spec
#print axioms MV.construir_mapa_desde_orden_acotados_spec
#print axioms NP6.ordenar_indices_total
#print axioms NP6.orden_valido_total
#print axioms NP6.construir_mapa_desde_orden_total
#print axioms RZ.construir_mapa_desde_orden_buenas
#print axioms SEG.construir_mapa_desde_orden_exacta
#print axioms SEG.construir_mapa_entradas
#print axioms MZ.mezcla_ordenada
#print axioms MZ.mezclar_exacta
#print axioms MZ.pasada_exacta
#print axioms MZ.ordenar_indices_ordena
#print axioms MZ.orden_valido_si
#print axioms MZ.orden_valido_de_ordenar
#print axioms MZ.construir_mapa_sin_buscar
#print axioms TRA.extiende_pura
#print axioms TRA.extiende_no_cabe
#print axioms TRA.extiende_cabe
#print axioms TRA.header_haceA
#print axioms TRA.headerHaceA_unico
#print axioms TRA.process_block_exacta
#print axioms TRA.state_transition_exacta
#print axioms TRA.cumple_transicionA
#print axioms TRA.transicionA_unico
#print axioms TRA.state_transition_transicionA
#print axioms TRA.state_transition_transicionA_alcanzable
#print axioms NP6.ordenar_datos_total
#print axioms NP6.orden_de_datos_valido_total
#print axioms NP6.pasa_el_tope_total
#print axioms NP6.contar_corridas_total
#print axioms DAT.contar_buscando_exacta
#print axioms DAT.dato_antes_da
#print axioms DAT.datoAntes_estricto
#print axioms DAT.corridas_nodup
#print axioms DAT.contar_corridas_exacta
-- Teorema 70: el mapa de votos con raices pendientes repetidas.
#print axioms REP.poner_al_final_exacta_spec
#print axioms REP.construir_mapa_desde_orden_loop_ultima
#print axioms REP.entradas_de_ultima
#print axioms REP.construir_mapa_desde_orden_ultima
#print axioms REP.construir_mapa_ultima
