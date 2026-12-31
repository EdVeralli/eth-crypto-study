FIRRTL version 4.0.0
circuit FiltroAutomatico :
  public module FiltroAutomatico :
    input clock : Clock
    input reset : UInt<1>
    input dato : UInt<8>
    output salida : UInt<8>

    regreset m0 : UInt<8>, clock, reset, UInt<8>(0)
    regreset m1 : UInt<8>, clock, reset, UInt<8>(0)
    regreset m2 : UInt<8>, clock, reset, UInt<8>(0)
    regreset sal : UInt<8>, clock, reset, UInt<8>(0)
    inst nucleo of NucleoMediana_Pipe2
    connect nucleo.clock, clock
    connect nucleo.reset, reset
    node nucleo_mediana = nucleo.mediana
    connect nucleo.a, m0
    connect nucleo.b, m1
    connect nucleo.c, m2
    connect m0, dato
    connect m1, m0
    connect m2, m1
    connect sal, nucleo_mediana
    connect salida, sal

  module NucleoMediana_Pipe2 :
    input clock : Clock
    input reset : UInt<1>
    input a : UInt<8>
    input b : UInt<8>
    input c : UInt<8>
    output mediana : UInt<8>

    regreset _ap_s1_c : UInt<8>, clock, reset, UInt<8>(0)
    regreset _ap_s1_lo : UInt<8>, clock, reset, UInt<8>(0)
    regreset _ap_s2_lo : UInt<8>, clock, reset, UInt<8>(0)
    regreset _ap_s1_hi : UInt<8>, clock, reset, UInt<8>(0)
    regreset _ap_s2_mid : UInt<8>, clock, reset, UInt<8>(0)
    wire lo : UInt<8>
    wire hi : UInt<8>
    wire mid : UInt<8>
    wire med : UInt<8>
    connect lo, mux(lt(a, b), a, b)
    connect hi, mux(lt(a, b), b, a)
    connect mid, mux(lt(_ap_s1_hi, _ap_s1_c), _ap_s1_hi, _ap_s1_c)
    connect med, mux(lt(_ap_s2_lo, _ap_s2_mid), _ap_s2_mid, _ap_s2_lo)
    connect _ap_s1_c, c
    connect _ap_s1_lo, lo
    connect _ap_s2_lo, _ap_s1_lo
    connect _ap_s1_hi, hi
    connect _ap_s2_mid, mid
    connect mediana, med
