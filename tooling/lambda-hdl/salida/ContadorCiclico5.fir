FIRRTL version 4.0.0
circuit ContadorCiclico5 :
  public module ContadorCiclico5 :
    input clock : Clock
    input reset : UInt<1>
    input habilitar : UInt<1>
    output cuenta_o : UInt<3>
    output pulso : UInt<1>

    regreset cuenta : UInt<3>, clock, reset, UInt<3>(0)
    ; rule: avanzar
    when and(habilitar, not(eq(cuenta, UInt<3>(4)))) :
      connect cuenta, bits(add(cuenta, UInt<3>(1)), 2, 0)
    ; rule: volver
    when and(habilitar, eq(cuenta, UInt<3>(4))) :
      connect cuenta, UInt<3>(0)
    assert(clock, not(lt(UInt<3>(4), cuenta)), not(reset), "la cuenta paso de 4") : cuenta_en_rango
    connect cuenta_o, cuenta
    connect pulso, and(habilitar, eq(cuenta, UInt<3>(4)))
