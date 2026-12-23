FIRRTL version 4.0.0
circuit BusI2C :
  public module BusI2C :
    input clock : Clock
    input reset : UInt<1>
    input pedir : UInt<1>
    input leer : UInt<1>
    input direccion : UInt<7>
    input dato : UInt<8>
    output listo : UInt<1>
    output termino : UInt<1>
    output contesto : UInt<1>
    output leido : UInt<8>
    output scl : UInt<1>
    output sda : UInt<1>
    output suelta_c : UInt<1>
    output suelta_p : UInt<1>
    output guardado : UInt<8>

    regreset anotado : UInt<8>, clock, reset, UInt<8>(0)
    regreset era_lectura : UInt<1>, clock, reset, UInt<1>(0)
    inst u_c of ControladorI2C
    connect u_c.clock, clock
    connect u_c.reset, reset
    node u_c_listo = u_c.listo
    node u_c_termino = u_c.termino
    node u_c_contesto = u_c.contesto
    node u_c_leido = u_c.leido
    node u_c_scl = u_c.scl
    node u_c_sda_suelta = u_c.sda_suelta
    inst u_p of PerifericoI2C
    connect u_p.clock, clock
    connect u_p.reset, reset
    node u_p_sda_suelta = u_p.sda_suelta
    node u_p_guardado = u_p.guardado
    node u_p_atendiendo = u_p.atendiendo
    connect u_c.pedir, pedir
    connect u_c.leer, leer
    connect u_c.direccion, direccion
    connect u_c.dato, dato
    connect u_c.sda_in, and(u_c_sda_suelta, u_p_sda_suelta)
    connect u_p.scl, u_c_scl
    connect u_p.sda_in, and(u_c_sda_suelta, u_p_sda_suelta)
    ; rule: anotar_sentido
    when and(pedir, u_c_listo) :
      connect era_lectura, leer
    ; rule: anotar_dato
    when and(and(and(pedir, u_c_listo), not(leer)), eq(direccion, UInt<7>(80))) :
      connect anotado, dato
    assert(clock, or(u_c_sda_suelta, u_p_sda_suelta), not(reset), "las dos puntas tiraron del cable de datos a la vez") : habla_uno_solo
    assert(clock, or(not(and(and(u_c_termino, u_c_contesto), era_lectura)), eq(u_c_leido, anotado)), not(reset), "una lectura devolvio algo distinto de lo ultimo que se escribio") : se_lee_lo_escrito
    connect listo, u_c_listo
    connect termino, u_c_termino
    connect contesto, u_c_contesto
    connect leido, u_c_leido
    connect scl, u_c_scl
    connect sda, and(u_c_sda_suelta, u_p_sda_suelta)
    connect suelta_c, u_c_sda_suelta
    connect suelta_p, u_p_sda_suelta
    connect guardado, u_p_guardado

  module ControladorI2C :
    input clock : Clock
    input reset : UInt<1>
    input pedir : UInt<1>
    input leer : UInt<1>
    input direccion : UInt<7>
    input dato : UInt<8>
    input sda_in : UInt<1>
    output listo : UInt<1>
    output termino : UInt<1>
    output contesto : UInt<1>
    output leido : UInt<8>
    output scl : UInt<1>
    output sda_suelta : UInt<1>

    regreset ocupado : UInt<1>, clock, reset, UInt<1>(0)
    regreset indice : UInt<5>, clock, reset, UInt<5>(0)
    regreset cuenta : UInt<2>, clock, reset, UInt<2>(0)
    regreset scl_r : UInt<1>, clock, reset, UInt<1>(1)
    regreset sda_r : UInt<1>, clock, reset, UInt<1>(1)
    regreset saliente : UInt<8>, clock, reset, UInt<8>(0)
    regreset pendiente : UInt<8>, clock, reset, UInt<8>(0)
    regreset leyendo : UInt<1>, clock, reset, UInt<1>(0)
    regreset entrante : UInt<8>, clock, reset, UInt<8>(0)
    regreset contesto_r : UInt<1>, clock, reset, UInt<1>(0)
    ; rule: tomar
    when and(not(ocupado), pedir) :
      connect ocupado, UInt<1>(1)
      connect indice, UInt<5>(0)
      connect cuenta, UInt<2>(0)
      connect saliente, cat(direccion, mux(leer, UInt<1>(1), UInt<1>(0)))
      connect pendiente, dato
      connect leyendo, leer
      connect entrante, UInt<8>(0)
      connect contesto_r, UInt<1>(0)
    ; rule: contar
    when ocupado :
      connect cuenta, bits(add(cuenta, UInt<2>(1)), 1, 0)
    ; rule: bajar_dato
    when and(and(ocupado, eq(cuenta, UInt<2>(0))), or(eq(indice, UInt<5>(0)), eq(indice, UInt<5>(19)))) :
      connect sda_r, UInt<1>(0)
    ; rule: soltar_dato
    when and(and(ocupado, eq(cuenta, UInt<2>(0))), or(eq(indice, UInt<5>(9)), eq(indice, UInt<5>(18)))) :
      connect sda_r, UInt<1>(1)
      connect saliente, pendiente
    ; rule: poner_bit
    when and(and(and(ocupado, eq(cuenta, UInt<2>(0))), not(or(eq(indice, UInt<5>(0)), eq(indice, UInt<5>(19))))), not(or(eq(indice, UInt<5>(9)), eq(indice, UInt<5>(18))))) :
      connect sda_r, or(and(leyendo, and(lt(UInt<5>(9), indice), lt(indice, UInt<5>(18)))), eq(bits(saliente, 7, 7), UInt<1>(1)))
      connect saliente, cat(bits(saliente, 6, 0), UInt<1>(0))
    ; rule: subir_reloj
    when and(ocupado, eq(cuenta, UInt<2>(1))) :
      connect scl_r, UInt<1>(1)
    ; rule: empezar
    when and(and(ocupado, eq(cuenta, UInt<2>(2))), eq(indice, UInt<5>(0))) :
      connect scl_r, UInt<1>(0)
    ; rule: mirar_respuesta
    when and(and(ocupado, eq(cuenta, UInt<2>(2))), eq(indice, UInt<5>(9))) :
      connect contesto_r, not(sda_in)
    ; rule: subir_dato
    when and(and(ocupado, eq(cuenta, UInt<2>(2))), eq(indice, UInt<5>(19))) :
      connect sda_r, UInt<1>(1)
    ; rule: mirar_bit
    when and(and(and(ocupado, eq(cuenta, UInt<2>(2))), leyendo), and(lt(UInt<5>(9), indice), lt(indice, UInt<5>(18)))) :
      connect entrante, cat(bits(entrante, 6, 0), mux(sda_in, UInt<1>(1), UInt<1>(0)))
    ; rule: terminar
    when and(and(ocupado, eq(cuenta, UInt<2>(3))), eq(indice, UInt<5>(19))) :
      connect ocupado, UInt<1>(0)
    ; rule: cortar
    when and(and(and(ocupado, eq(cuenta, UInt<2>(3))), not(eq(indice, UInt<5>(19)))), and(eq(indice, UInt<5>(9)), not(contesto_r))) :
      connect indice, UInt<5>(19)
      connect scl_r, UInt<1>(0)
    ; rule: avanzar
    when and(and(and(ocupado, eq(cuenta, UInt<2>(3))), not(eq(indice, UInt<5>(19)))), not(and(eq(indice, UInt<5>(9)), not(contesto_r)))) :
      connect indice, bits(add(indice, UInt<5>(1)), 4, 0)
      connect scl_r, UInt<1>(0)
    assert(clock, not(lt(UInt<5>(19), indice)), not(reset), "el controlador se paso de los 20 lugares de una conversacion") : indice_en_rango
    assert(clock, or(ocupado, and(scl_r, sda_r)), not(reset), "el controlador esta libre y no solto los dos cables") : libre_suelta_todo
    assert(clock, or(not(and(and(ocupado, eq(indice, UInt<5>(19))), not(lt(cuenta, UInt<2>(2))))), scl_r), not(reset), "en la parada, pasado el segundo tic, el reloj no esta alto") : parada_con_reloj_alto
    assert(clock, or(not(and(and(ocupado, eq(cuenta, UInt<2>(3))), eq(indice, UInt<5>(19)))), sda_r), not(reset), "en el ultimo tic de la parada el dato no esta suelto") : parada_con_dato_suelto
    connect listo, not(ocupado)
    connect termino, and(and(ocupado, eq(cuenta, UInt<2>(3))), eq(indice, UInt<5>(19)))
    connect contesto, contesto_r
    connect leido, entrante
    connect scl, scl_r
    connect sda_suelta, sda_r

  module PerifericoI2C :
    input clock : Clock
    input reset : UInt<1>
    input scl : UInt<1>
    input sda_in : UInt<1>
    output sda_suelta : UInt<1>
    output guardado : UInt<8>
    output atendiendo : UInt<1>

    regreset scl_antes : UInt<1>, clock, reset, UInt<1>(1)
    regreset sda_antes : UInt<1>, clock, reset, UInt<1>(1)
    regreset fase : UInt<3>, clock, reset, UInt<3>(0)
    regreset cuenta : UInt<4>, clock, reset, UInt<4>(0)
    regreset armado : UInt<8>, clock, reset, UInt<8>(0)
    regreset guardado_r : UInt<8>, clock, reset, UInt<8>(0)
    regreset sda_r : UInt<1>, clock, reset, UInt<1>(1)
    connect scl_antes, scl
    connect sda_antes, sda_in
    ; rule: arranque
    when and(and(and(scl_antes, scl), sda_antes), not(sda_in)) :
      connect fase, UInt<3>(1)
      connect cuenta, UInt<4>(0)
      connect armado, UInt<8>(0)
      connect sda_r, UInt<1>(1)
    ; rule: parada
    when and(and(and(scl_antes, scl), not(sda_antes)), sda_in) :
      connect fase, UInt<3>(0)
      connect sda_r, UInt<1>(1)
    ; rule: tomar_bit
    when and(and(not(scl_antes), scl), or(eq(fase, UInt<3>(1)), eq(fase, UInt<3>(3)))) :
      connect armado, cat(bits(armado, 6, 0), mux(sda_in, UInt<1>(1), UInt<1>(0)))
      connect cuenta, bits(add(cuenta, UInt<4>(1)), 3, 0)
    ; rule: contestar
    when and(and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(1))), eq(cuenta, UInt<4>(8))), eq(bits(armado, 7, 1), UInt<7>(80))) :
      connect fase, UInt<3>(2)
      connect sda_r, UInt<1>(0)
    ; rule: ignorar
    when and(and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(1))), eq(cuenta, UInt<4>(8))), not(eq(bits(armado, 7, 1), UInt<7>(80)))) :
      connect fase, UInt<3>(0)
    ; rule: empezar_a_mandar
    when and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(2))), eq(bits(armado, 0, 0), UInt<1>(1))) :
      connect fase, UInt<3>(5)
      connect cuenta, UInt<4>(1)
      connect sda_r, eq(bits(guardado_r, 7, 7), UInt<1>(1))
      connect armado, cat(bits(guardado_r, 6, 0), UInt<1>(0))
    ; rule: empezar_a_recibir
    when and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(2))), not(eq(bits(armado, 0, 0), UInt<1>(1)))) :
      connect fase, UInt<3>(3)
      connect cuenta, UInt<4>(0)
      connect armado, UInt<8>(0)
      connect sda_r, UInt<1>(1)
    ; rule: guardar
    when and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(3))), eq(cuenta, UInt<4>(8))) :
      connect fase, UInt<3>(4)
      connect guardado_r, armado
      connect sda_r, UInt<1>(0)
    ; rule: soltar
    when and(and(scl_antes, not(scl)), eq(fase, UInt<3>(4))) :
      connect fase, UInt<3>(0)
      connect sda_r, UInt<1>(1)
    ; rule: terminar_de_mandar
    when and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(5))), eq(cuenta, UInt<4>(8))) :
      connect fase, UInt<3>(0)
      connect sda_r, UInt<1>(1)
    ; rule: mandar_bit
    when and(and(and(scl_antes, not(scl)), eq(fase, UInt<3>(5))), not(eq(cuenta, UInt<4>(8)))) :
      connect cuenta, bits(add(cuenta, UInt<4>(1)), 3, 0)
      connect sda_r, eq(bits(armado, 7, 7), UInt<1>(1))
      connect armado, cat(bits(armado, 6, 0), UInt<1>(0))
    assert(clock, not(lt(UInt<3>(5), fase)), not(reset), "el periferico quedo en una fase que no existe") : fase_en_rango
    assert(clock, not(lt(UInt<4>(8), cuenta)), not(reset), "el periferico conto mas de 8 bits en un byte") : cuenta_en_rango
    assert(clock, or(not(or(or(eq(fase, UInt<3>(0)), eq(fase, UInt<3>(1))), eq(fase, UInt<3>(3)))), sda_r), not(reset), "el periferico tira del cable de datos cuando no le toca") : solo_tira_cuando_le_toca
    assert(clock, or(not(and(or(eq(fase, UInt<3>(1)), eq(fase, UInt<3>(3))), eq(cuenta, UInt<4>(8)))), scl_antes), not(reset), "el periferico ya recibio 8 bits y el reloj no esta alto") : ocho_con_reloj_alto
    connect sda_suelta, sda_r
    connect guardado, guardado_r
    connect atendiendo, not(eq(fase, UInt<3>(0)))
