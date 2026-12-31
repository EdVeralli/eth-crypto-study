import Filtro

/-!
Para cada teorema, de que axiomas depende. Lo esperado: los tres de siempre de
Lean (`propext`, `Classical.choice`, `Quot.sound`) o menos. Si apareciera
`sorryAx` habria una demostracion sin terminar, y si apareciera
`Lean.ofReduceBool` se habria confiado en codigo compilado en vez de en el
nucleo.
-/

-- Los disenos pasan el chequeador estatico de lambda-hdl.
#print axioms Filtro.pasan_el_chequeador
#print axioms Filtro.pasan_el_chequeador_los_de_partes
-- Lo que armo solo la pieza automatica de lambda-hdl.
#print axioms Filtro.lo_que_armo_lambda_hdl
-- Sobre la cuenta: la mediana es la del medio, y un pico no sale.
#print axioms Filtro.mediana_es_una_de_las_tres
#print axioms Filtro.mediana_es_la_del_medio
#print axioms Filtro.mediana_al_reves
#print axioms Filtro.un_pico_no_sale
#print axioms Filtro.mediana_en_subida
#print axioms Filtro.mediana_en_bajada
-- Un tic de cada circuito.
#print axioms Filtro.paso_simple
#print axioms Filtro.paso_etapas
#print axioms Filtro.paso_roto
#print axioms Filtro.paso_con_espera
-- De un tic a todos: el paso que lambda-hdl no trae.
#print axioms Filtro.sigue_a_la_tuberia
-- El filtro simple saca lo que tiene que salir.
#print axioms Filtro.el_simple_saca_lo_que_debe
#print axioms Filtro.el_simple_saca_la_mediana
-- EL PRINCIPAL: el filtro en etapas saca lo mismo, 2 tics despues.
#print axioms Filtro.mantiene_el_comportamiento
#print axioms Filtro.en_etapas_arranca_en_cero
#print axioms Filtro.en_etapas_saca_la_mediana
#print axioms Filtro.un_pico_no_sale_del_filtro
-- Lo mismo, dicho tic a tic (es lo que se les pregunta a Z3 y a ABC).
#print axioms Filtro.tic_a_tic
-- El filtro roto no filtra, y con una rampa no se nota.
#print axioms Filtro.el_roto_no_filtra
#print axioms Filtro.en_subida_el_roto_no_se_nota
#print axioms Filtro.en_bajada_el_roto_no_se_nota
-- La pieza que partio lambda-hdl sola: tambien mantiene el comportamiento.
#print axioms Filtro.nucleo_partido_forma
#print axioms Filtro.paso_nucleo
#print axioms Filtro.el_nucleo_partido_saca_la_mediana
#print axioms Filtro.la_pieza_automatica_mantiene_el_comportamiento
-- La simulacion y los teoremas hablan de lo mismo.
#print axioms Filtro.runDesign_eq_outN
#print axioms Filtro.simular_el_simple
#print axioms Filtro.simular_en_etapas
#print axioms Filtro.simular_el_roto
-- Casos con numeros.
#print axioms Filtro.el_pico_en_cualquier_lugar
#print axioms Filtro.dos_picos_seguidos_salen
#print axioms Filtro.ejemplo_simple
#print axioms Filtro.ejemplo_en_etapas
#print axioms Filtro.ejemplo_roto
#print axioms Filtro.con_la_rampa_el_roto_no_se_nota
-- Los dos teoremas de lambda-hdl que se usan (Core/Pipeline.lean).
#print axioms LambdaHDL.Pipeline.pipe4_refines_spec
#print axioms LambdaHDL.Pipeline.delaySpec_eq
