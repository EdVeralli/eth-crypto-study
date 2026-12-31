FIRRTL version 4.0.0
circuit FiltroEnEtapas :
  public module FiltroEnEtapas :
    input clock : Clock
    input reset : UInt<1>
    input dato : UInt<8>
    output salida : UInt<8>

    regreset m0 : UInt<8>, clock, reset, UInt<8>(0)
    regreset m1 : UInt<8>, clock, reset, UInt<8>(0)
    regreset m2 : UInt<8>, clock, reset, UInt<8>(0)
    regreset lo1 : UInt<8>, clock, reset, UInt<8>(0)
    regreset hi1 : UInt<8>, clock, reset, UInt<8>(0)
    regreset espera_c_d0 : UInt<8>, clock, reset, UInt<8>(0)
    regreset mid2 : UInt<8>, clock, reset, UInt<8>(0)
    regreset espera_lo_d0 : UInt<8>, clock, reset, UInt<8>(0)
    regreset sal : UInt<8>, clock, reset, UInt<8>(0)
    connect m0, dato
    connect m1, m0
    connect m2, m1
    connect lo1, mux(lt(m0, m1), m0, m1)
    connect hi1, mux(lt(m0, m1), m1, m0)
    connect espera_c_d0, m2
    connect mid2, mux(lt(hi1, espera_c_d0), hi1, espera_c_d0)
    connect espera_lo_d0, lo1
    connect sal, mux(lt(espera_lo_d0, mid2), mid2, espera_lo_d0)
    connect salida, sal
