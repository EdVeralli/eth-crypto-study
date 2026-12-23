FIRRTL version 4.0.0
circuit AlarmaGas :
  public module AlarmaGas :
    input clock : Clock
    input reset : UInt<1>
    input gas : UInt<1>
    input boton : UInt<1>
    output led : UInt<1>
    output listo : UInt<1>

    regreset espera : UInt<4>, clock, reset, UInt<4>(0)
    regreset seguidas : UInt<2>, clock, reset, UInt<2>(0)
    regreset alarma : UInt<1>, clock, reset, UInt<1>(0)
    ; rule: calentar
    when lt(espera, UInt<4>(8)) :
      connect espera, bits(add(espera, UInt<4>(1)), 3, 0)
    ; rule: contar
    when and(and(not(lt(espera, UInt<4>(8))), gas), lt(seguidas, UInt<2>(2))) :
      connect seguidas, bits(add(seguidas, UInt<2>(1)), 1, 0)
    ; rule: olvidar
    when not(gas) :
      connect seguidas, UInt<2>(0)
    ; rule: disparar
    when and(and(not(lt(espera, UInt<4>(8))), gas), not(lt(seguidas, UInt<2>(2)))) :
      connect alarma, UInt<1>(1)
    ; rule: apagar
    when and(boton, not(and(and(not(lt(espera, UInt<4>(8))), gas), not(lt(seguidas, UInt<2>(2)))))) :
      connect alarma, UInt<1>(0)
    assert(clock, or(not(alarma), not(lt(espera, UInt<4>(8)))), not(reset), "la luz se prendio con el sensor frio") : sin_alarma_en_frio
    connect led, alarma
    connect listo, not(lt(espera, UInt<4>(8)))
