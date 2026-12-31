FIRRTL version 4.0.0
circuit FiltroSimple :
  public module FiltroSimple :
    input clock : Clock
    input reset : UInt<1>
    input dato : UInt<8>
    output salida : UInt<8>

    regreset m0 : UInt<8>, clock, reset, UInt<8>(0)
    regreset m1 : UInt<8>, clock, reset, UInt<8>(0)
    regreset m2 : UInt<8>, clock, reset, UInt<8>(0)
    regreset sal : UInt<8>, clock, reset, UInt<8>(0)
    connect m0, dato
    connect m1, m0
    connect m2, m1
    connect sal, mux(lt(mux(lt(m0, m1), m0, m1), mux(lt(mux(lt(m0, m1), m1, m0), m2), mux(lt(m0, m1), m1, m0), m2)), mux(lt(mux(lt(m0, m1), m1, m0), m2), mux(lt(m0, m1), m1, m0), m2), mux(lt(m0, m1), m0, m1))
    connect salida, sal
