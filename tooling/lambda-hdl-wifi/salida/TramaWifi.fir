FIRRTL version 4.0.0
circuit TramaWifi :
  public module TramaWifi :
    input clock : Clock
    input reset : UInt<1>
    input enviar : UInt<1>
    input semilla : UInt<7>
    input dato : UInt<1>
    input ruido : UInt<1>
    output pide : UInt<1>
    output aire_activo : UInt<1>
    output aire_bit : UInt<1>
    output sale : UInt<1>
    output recibido : UInt<1>
    output termino : UInt<1>
    output buena : UInt<1>
    output mala : UInt<1>

    regreset sucio : UInt<1>, clock, reset, UInt<1>(0)
    regreset golpes : UInt<2>, clock, reset, UInt<2>(0)
    inst u_tx of EmisorWifi
    connect u_tx.clock, clock
    connect u_tx.reset, reset
    node u_tx_activo = u_tx.activo
    node u_tx_mezclado = u_tx.mezclado
    node u_tx_pide = u_tx.pide
    node u_tx_claro = u_tx.claro
    inst u_rx of ReceptorWifi
    connect u_rx.clock, clock
    connect u_rx.reset, reset
    node u_rx_sale = u_rx.sale
    node u_rx_claro = u_rx.claro
    node u_rx_termino = u_rx.termino
    node u_rx_limpiar = u_rx.limpiar
    inst u_fcs of FoldChecker1x32
    connect u_fcs.clock, clock
    connect u_fcs.reset, reset
    node u_fcs_acc_out = u_fcs.acc_out
    node u_fcs_ok = u_fcs.ok
    connect u_tx.enviar, enviar
    connect u_tx.semilla, semilla
    connect u_tx.dato, dato
    connect u_rx.activo, u_tx_activo
    connect u_rx.llega, xor(u_tx_mezclado, ruido)
    connect u_fcs.clear, u_rx_limpiar
    connect u_fcs.valid, u_rx_sale
    connect u_fcs.word, mux(u_rx_claro, UInt<1>(1), UInt<1>(0))
    connect u_fcs.expected, UInt<32>(3736805603)
    ; rule: sin_senal
    when not(u_tx_activo) :
      connect sucio, UInt<1>(0)
      connect golpes, UInt<2>(0)
    ; rule: ruido_en_el_arranque
    when and(and(u_tx_activo, ruido), not(u_rx_sale)) :
      connect sucio, UInt<1>(1)
    ; rule: ruido_en_la_trama
    when and(and(and(u_tx_activo, u_rx_sale), ruido), lt(golpes, UInt<2>(2))) :
      connect golpes, bits(add(golpes, UInt<2>(1)), 1, 0)
    assert(clock, or(or(or(not(u_rx_sale), sucio), ruido), not(xor(u_rx_claro, u_tx_claro))), not(reset), "sin ruido, el receptor entrego un bit distinto del que se mando") : sin_ruido_llega_igual
    assert(clock, or(or(or(not(u_rx_termino), sucio), not(eq(golpes, UInt<2>(0)))), u_fcs_ok), not(reset), "sin ruido, la trama se dio por mala") : sin_ruido_es_buena
    assert(clock, or(or(or(not(u_rx_termino), sucio), not(eq(golpes, UInt<2>(1)))), not(u_fcs_ok)), not(reset), "con un solo bit cambiado, la trama se dio por buena") : un_bit_cambiado_es_mala
    connect pide, u_tx_pide
    connect aire_activo, u_tx_activo
    connect aire_bit, u_tx_mezclado
    connect sale, u_rx_sale
    connect recibido, u_rx_claro
    connect termino, u_rx_termino
    connect buena, and(u_rx_termino, u_fcs_ok)
    connect mala, and(u_rx_termino, not(u_fcs_ok))

  module EmisorWifi :
    input clock : Clock
    input reset : UInt<1>
    input enviar : UInt<1>
    input semilla : UInt<7>
    input dato : UInt<1>
    output activo : UInt<1>
    output mezclado : UInt<1>
    output pide : UInt<1>
    output claro : UInt<1>

    regreset fase : UInt<2>, clock, reset, UInt<2>(0)
    regreset cuenta : UInt<5>, clock, reset, UInt<5>(0)
    regreset mezcla : UInt<7>, clock, reset, UInt<7>(0)
    regreset crc : UInt<32>, clock, reset, UInt<32>(4294967295)
    ; rule: empezar
    when and(eq(fase, UInt<2>(0)), enviar) :
      connect fase, UInt<2>(1)
      connect cuenta, UInt<5>(0)
      connect mezcla, semilla
      connect crc, UInt<32>(4294967295)
    ; rule: mezclar
    when not(eq(fase, UInt<2>(0))) :
      connect mezcla, or(mux(geq(UInt<1>(1), UInt<3>(7)), UInt<7>(0), bits(dshl(mezcla, UInt<1>(1)), 6, 0)), mux(xor(eq(bits(mezcla, 6, 6), UInt<1>(1)), eq(bits(mezcla, 3, 3), UInt<1>(1))), UInt<7>(1), UInt<7>(0)))
    ; rule: contar
    when or(eq(fase, UInt<2>(1)), eq(fase, UInt<2>(3))) :
      connect cuenta, bits(add(cuenta, UInt<5>(1)), 4, 0)
    ; rule: fin_arranque
    when and(eq(fase, UInt<2>(1)), eq(cuenta, UInt<5>(15))) :
      connect fase, UInt<2>(2)
    ; rule: tomar_dato
    when and(eq(fase, UInt<2>(2)), enviar) :
      connect crc, xor(mux(geq(UInt<1>(1), UInt<6>(32)), UInt<32>(0), dshr(crc, UInt<1>(1))), mux(xor(eq(bits(crc, 0, 0), UInt<1>(1)), dato), UInt<32>(3988292384), UInt<32>(0)))
    ; rule: empezar_control
    when and(eq(fase, UInt<2>(2)), not(enviar)) :
      connect fase, UInt<2>(3)
      connect cuenta, UInt<5>(1)
    ; rule: sacar_control
    when or(and(eq(fase, UInt<2>(2)), not(enviar)), eq(fase, UInt<2>(3))) :
      connect crc, mux(geq(UInt<1>(1), UInt<6>(32)), UInt<32>(0), dshr(crc, UInt<1>(1)))
    ; rule: terminar
    when and(eq(fase, UInt<2>(3)), eq(cuenta, UInt<5>(31))) :
      connect fase, UInt<2>(0)
    assert(clock, or(not(eq(fase, UInt<2>(1))), not(lt(UInt<5>(15), cuenta))), not(reset), "el emisor mando mas de 16 bits de arranque") : arranque_de_16
    assert(clock, or(not(eq(fase, UInt<2>(2))), eq(cuenta, UInt<5>(16))), not(reset), "el emisor paso a la trama sin haber mandado los 16 bits de arranque") : trama_despues_del_arranque
    connect activo, not(eq(fase, UInt<2>(0)))
    connect mezclado, and(not(eq(fase, UInt<2>(0))), xor(mux(eq(fase, UInt<2>(1)), UInt<1>(0), mux(and(eq(fase, UInt<2>(2)), enviar), dato, not(eq(bits(crc, 0, 0), UInt<1>(1))))), xor(eq(bits(mezcla, 6, 6), UInt<1>(1)), eq(bits(mezcla, 3, 3), UInt<1>(1)))))
    connect pide, eq(fase, UInt<2>(2))
    connect claro, mux(eq(fase, UInt<2>(1)), UInt<1>(0), mux(and(eq(fase, UInt<2>(2)), enviar), dato, not(eq(bits(crc, 0, 0), UInt<1>(1)))))

  module ReceptorWifi :
    input clock : Clock
    input reset : UInt<1>
    input activo : UInt<1>
    input llega : UInt<1>
    output sale : UInt<1>
    output claro : UInt<1>
    output termino : UInt<1>
    output limpiar : UInt<1>

    regreset cuenta : UInt<5>, clock, reset, UInt<5>(0)
    regreset mezcla : UInt<7>, clock, reset, UInt<7>(0)
    ; rule: soltar
    when not(activo) :
      connect cuenta, UInt<5>(0)
    ; rule: aprender_semilla
    when and(activo, lt(cuenta, UInt<5>(7))) :
      connect cuenta, bits(add(cuenta, UInt<5>(1)), 4, 0)
      connect mezcla, or(mux(geq(UInt<1>(1), UInt<3>(7)), UInt<7>(0), bits(dshl(mezcla, UInt<1>(1)), 6, 0)), mux(llega, UInt<7>(1), UInt<7>(0)))
    ; rule: pasar_reservados
    when and(and(activo, not(lt(cuenta, UInt<5>(7)))), lt(cuenta, UInt<5>(16))) :
      connect cuenta, bits(add(cuenta, UInt<5>(1)), 4, 0)
      connect mezcla, or(mux(geq(UInt<1>(1), UInt<3>(7)), UInt<7>(0), bits(dshl(mezcla, UInt<1>(1)), 6, 0)), mux(xor(eq(bits(mezcla, 6, 6), UInt<1>(1)), eq(bits(mezcla, 3, 3), UInt<1>(1))), UInt<7>(1), UInt<7>(0)))
    ; rule: desmezclar
    when and(activo, not(lt(cuenta, UInt<5>(16)))) :
      connect mezcla, or(mux(geq(UInt<1>(1), UInt<3>(7)), UInt<7>(0), bits(dshl(mezcla, UInt<1>(1)), 6, 0)), mux(xor(eq(bits(mezcla, 6, 6), UInt<1>(1)), eq(bits(mezcla, 3, 3), UInt<1>(1))), UInt<7>(1), UInt<7>(0)))
    assert(clock, not(lt(UInt<5>(16), cuenta)), not(reset), "el receptor conto mas de 16 bits de arranque") : cuenta_hasta_16
    connect sale, and(activo, not(lt(cuenta, UInt<5>(16))))
    connect claro, xor(llega, xor(eq(bits(mezcla, 6, 6), UInt<1>(1)), eq(bits(mezcla, 3, 3), UInt<1>(1))))
    connect termino, and(not(activo), not(lt(cuenta, UInt<5>(16))))
    connect limpiar, lt(cuenta, UInt<5>(16))

  module FoldChecker1x32 :
    input clock : Clock
    input reset : UInt<1>
    input clear : UInt<1>
    input valid : UInt<1>
    input word : UInt<1>
    input expected : UInt<32>
    output acc_out : UInt<32>
    output ok : UInt<1>

    regreset acc : UInt<32>, clock, reset, UInt<32>(4294967295)
    ; rule: clear
    when clear :
      connect acc, UInt<32>(4294967295)
    ; rule: feed
    when and(valid, not(clear)) :
      connect acc, xor(mux(geq(UInt<1>(1), UInt<6>(32)), UInt<32>(0), dshr(acc, UInt<1>(1))), mux(xor(eq(bits(acc, 0, 0), UInt<1>(1)), eq(word, UInt<1>(1))), UInt<32>(3988292384), UInt<32>(0)))
    connect acc_out, acc
    connect ok, eq(acc, expected)
