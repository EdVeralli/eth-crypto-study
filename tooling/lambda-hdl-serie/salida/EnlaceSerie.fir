FIRRTL version 4.0.0
circuit EnlaceSerie :
  public module EnlaceSerie :
    input clock : Clock
    input reset : UInt<1>
    input enviar : UInt<1>
    input dato : UInt<8>
    output listo : UInt<1>
    output linea : UInt<1>
    output llego : UInt<1>
    output recibido : UInt<8>

    regreset anotado : UInt<8>, clock, reset, UInt<8>(0)
    inst u_tx of UARTTx
    connect u_tx.clock, clock
    connect u_tx.reset, reset
    node u_tx_tx_ready = u_tx.tx_ready
    node u_tx_tx_busy = u_tx.tx_busy
    node u_tx_tx_out = u_tx.tx_out
    inst u_rx of ReceptorSerie
    connect u_rx.clock, clock
    connect u_rx.reset, reset
    node u_rx_llego = u_rx.llego
    node u_rx_dato = u_rx.dato
    node u_rx_ocupado = u_rx.ocupado
    connect u_tx.tx_valid, enviar
    connect u_tx.tx_data, dato
    connect u_rx.rx, u_tx_tx_out
    ; rule: anotar
    when and(enviar, u_tx_tx_ready) :
      connect anotado, dato
    assert(clock, or(not(u_rx_llego), eq(u_rx_dato, anotado)), not(reset), "llego un byte distinto del que se mando") : llega_lo_que_se_mando
    connect listo, u_tx_tx_ready
    connect linea, u_tx_tx_out
    connect llego, u_rx_llego
    connect recibido, u_rx_dato

  module UARTTx :
    input clock : Clock
    input reset : UInt<1>
    input tx_valid : UInt<1>
    input tx_data : UInt<8>
    output tx_ready : UInt<1>
    output tx_busy : UInt<1>
    output tx_out : UInt<1>

    regreset busy_r : UInt<1>, clock, reset, UInt<1>(0)
    regreset shift_r : UInt<10>, clock, reset, UInt<10>(1023)
    regreset bit_idx_r : UInt<4>, clock, reset, UInt<4>(0)
    regreset baud_cnt_r : UInt<16>, clock, reset, UInt<16>(0)
    wire tx_ready_w : UInt<1>
    wire start_fire : UInt<1>
    wire baud_tick : UInt<1>
    wire last_bit : UInt<1>
    wire tx_out_w : UInt<1>
    connect tx_ready_w, not(busy_r)
    connect start_fire, and(tx_valid, tx_ready_w)
    connect baud_tick, eq(baud_cnt_r, UInt<16>(3))
    connect last_bit, eq(bit_idx_r, UInt<4>(9))
    connect tx_out_w, mux(busy_r, eq(bits(shift_r, 0, 0), UInt<1>(1)), UInt<1>(1))
    ; rule: rule_uart_start
    when start_fire :
      connect busy_r, UInt<1>(1)
      connect shift_r, cat(UInt<1>(1), cat(tx_data, UInt<1>(0)))
      connect bit_idx_r, UInt<4>(0)
      connect baud_cnt_r, UInt<16>(0)
    ; rule: rule_uart_baud_inc
    when and(busy_r, not(baud_tick)) :
      connect baud_cnt_r, bits(add(baud_cnt_r, UInt<16>(1)), 15, 0)
    ; rule: rule_uart_shift
    when and(and(busy_r, baud_tick), not(last_bit)) :
      connect baud_cnt_r, UInt<16>(0)
      connect bit_idx_r, bits(add(bit_idx_r, UInt<4>(1)), 3, 0)
      connect shift_r, cat(UInt<1>(1), bits(shift_r, 9, 1))
    ; rule: rule_uart_done
    when and(and(busy_r, baud_tick), last_bit) :
      connect busy_r, UInt<1>(0)
      connect baud_cnt_r, UInt<16>(0)
      connect bit_idx_r, UInt<4>(0)
      connect shift_r, UInt<10>(1023)
    assert(clock, or(busy_r, tx_out_w), not(reset), "UARTTx violation: TX line must idle HIGH (mark) when !busy") : uart_idle_line_high
    assert(clock, not(lt(UInt<4>(9), bit_idx_r)), not(reset), "UARTTx violation: bit_idx exceeded 9") : uart_bit_idx_bounded
    assert(clock, lt(baud_cnt_r, UInt<16>(4)), not(reset), "UARTTx violation: baud counter exceeded clksPerBit - 1") : uart_baud_bounded
    connect tx_ready, tx_ready_w
    connect tx_busy, busy_r
    connect tx_out, tx_out_w

  module ReceptorSerie :
    input clock : Clock
    input reset : UInt<1>
    input rx : UInt<1>
    output llego : UInt<1>
    output dato : UInt<8>
    output ocupado : UInt<1>

    regreset recibiendo : UInt<1>, clock, reset, UInt<1>(0)
    regreset cuenta : UInt<2>, clock, reset, UInt<2>(0)
    regreset indice : UInt<4>, clock, reset, UInt<4>(0)
    regreset armado : UInt<8>, clock, reset, UInt<8>(0)
    regreset aviso : UInt<1>, clock, reset, UInt<1>(0)
    ; rule: arrancar
    when and(not(recibiendo), not(rx)) :
      connect recibiendo, UInt<1>(1)
      connect cuenta, UInt<2>(2)
      connect indice, UInt<4>(0)
    ; rule: contar
    when recibiendo :
      connect cuenta, bits(add(cuenta, UInt<2>(1)), 1, 0)
    ; rule: descartar
    when and(and(and(recibiendo, eq(cuenta, UInt<2>(3))), eq(indice, UInt<4>(0))), rx) :
      connect recibiendo, UInt<1>(0)
    ; rule: confirmar
    when and(and(and(recibiendo, eq(cuenta, UInt<2>(3))), eq(indice, UInt<4>(0))), not(rx)) :
      connect indice, UInt<4>(1)
    ; rule: tomar_bit
    when and(and(and(recibiendo, eq(cuenta, UInt<2>(3))), not(eq(indice, UInt<4>(0)))), lt(indice, UInt<4>(9))) :
      connect armado, cat(mux(rx, UInt<1>(1), UInt<1>(0)), bits(armado, 7, 1))
      connect indice, bits(add(indice, UInt<4>(1)), 3, 0)
    ; rule: entregar
    when and(and(and(recibiendo, eq(cuenta, UInt<2>(3))), not(lt(indice, UInt<4>(9)))), rx) :
      connect aviso, UInt<1>(1)
      connect recibiendo, UInt<1>(0)
      connect indice, UInt<4>(0)
    ; rule: abandonar
    when and(and(and(recibiendo, eq(cuenta, UInt<2>(3))), not(lt(indice, UInt<4>(9)))), not(rx)) :
      connect recibiendo, UInt<1>(0)
      connect indice, UInt<4>(0)
      connect armado, UInt<8>(0)
    ; rule: bajar
    when and(not(recibiendo), aviso) :
      connect aviso, UInt<1>(0)
      connect armado, UInt<8>(0)
    assert(clock, not(lt(UInt<4>(9), indice)), not(reset), "el receptor conto mas de 10 bits en una trama") : indice_en_rango
    assert(clock, or(not(aviso), not(recibiendo)), not(reset), "el receptor aviso un byte mientras recibia otro") : aviso_en_reposo
    connect llego, aviso
    connect dato, armado
    connect ocupado, recibiendo
