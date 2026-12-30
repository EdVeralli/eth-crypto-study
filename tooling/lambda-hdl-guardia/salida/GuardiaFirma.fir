FIRRTL version 4.0.0
circuit GuardiaFirma :
  public module GuardiaFirma :
    input clock : Clock
    input reset : UInt<1>
    input pide_voto : UInt<1>
    input origen : UInt<64>
    input destino : UInt<64>
    input pide_bloque : UInt<1>
    input turno : UInt<64>
    output firmar_voto : UInt<1>
    output firmar_bloque : UInt<1>

    regreset firmo_voto : UInt<1>, clock, reset, UInt<1>(0)
    regreset origen_firmado : UInt<64>, clock, reset, UInt<64>(0)
    regreset destino_firmado : UInt<64>, clock, reset, UInt<64>(0)
    regreset firmo_bloque : UInt<1>, clock, reset, UInt<1>(0)
    regreset turno_firmado : UInt<64>, clock, reset, UInt<64>(0)
    ; rule: anotar_voto
    when and(and(pide_voto, not(and(not(lt(origen, destino)), not(eq(origen, UInt<64>(0)))))), or(not(firmo_voto), and(lt(destino_firmado, destino), not(lt(origen, origen_firmado))))) :
      connect firmo_voto, UInt<1>(1)
      connect origen_firmado, origen
      connect destino_firmado, destino
    ; rule: anotar_bloque
    when and(pide_bloque, or(not(firmo_bloque), lt(turno_firmado, turno))) :
      connect firmo_bloque, UInt<1>(1)
      connect turno_firmado, turno
    assert(clock, or(not(firmo_voto), not(lt(destino_firmado, origen_firmado))), not(reset), "en el registro quedo un origen despues de su destino") : registro_sano
    connect firmar_voto, and(and(pide_voto, not(and(not(lt(origen, destino)), not(eq(origen, UInt<64>(0)))))), or(not(firmo_voto), and(lt(destino_firmado, destino), not(lt(origen, origen_firmado)))))
    connect firmar_bloque, and(pide_bloque, or(not(firmo_bloque), lt(turno_firmado, turno)))
