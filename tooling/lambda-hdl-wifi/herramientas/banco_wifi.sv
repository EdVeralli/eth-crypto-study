// Banco de prueba: le da a la caja TramaWifi las mismas entradas que uso Lean
// y compara, tic por tic, con lo que dio Lean (salida/traza_tramas_lean.txt).
// Cada linea de la traza es:
//   enviar semilla dato ruido pide aire_activo aire_bit sale recibido termino buena mala
// (la semilla va en hexadecimal).
`timescale 1ns/1ps
module banco_wifi;
  reg clock = 0;
  reg reset = 1;
  reg enviar = 0;
  reg [6:0] semilla = 0;
  reg dato = 0;
  reg ruido = 0;
  wire pide, aire_activo, aire_bit, sale, recibido, termino, buena, mala;
  integer f, e, s, d, r, lp, la, lb, ls, lr, lt, lbu, lm;
  integer tic = 0;
  integer fallas = 0;
  integer bits = 0;
  integer enviaba = 0;

  TramaWifi dut (
    .clock(clock), .reset(reset), .enviar(enviar), .semilla(semilla), .dato(dato),
    .ruido(ruido), .pide(pide), .aire_activo(aire_activo), .aire_bit(aire_bit),
    .sale(sale), .recibido(recibido), .termino(termino), .buena(buena), .mala(mala));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_tramas_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_tramas_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    while ($fscanf(f, "%d %h %d %d %d %d %d %d %d %d %d %d\n",
                   e, s, d, r, lp, la, lb, ls, lr, lt, lbu, lm) == 12) begin
      enviar = e; semilla = s; dato = d; ruido = r; #1;
      if (pide !== lp || aire_activo !== la || aire_bit !== lb || sale !== ls ||
          recibido !== lr || termino !== lt || buena !== lbu || mala !== lm) begin
        fallas = fallas + 1;
        $display("  tic %0d: DISTINTO. Verilog: pide=%0d aire=%0d%0d sale=%0d recibido=%0d termino=%0d buena=%0d mala=%0d. Lean: pide=%0d aire=%0d%0d sale=%0d recibido=%0d termino=%0d buena=%0d mala=%0d",
          tic, pide, aire_activo, aire_bit, sale, recibido, termino, buena, mala,
          lp, la, lb, ls, lr, lt, lbu, lm);
      end
      if (ruido)
        $display("  tic %0d: ruido en el aire, se da vuelta un bit", tic);
      if (sale) bits = bits + 1;
      if (termino) begin
        $display("  tic %0d: el receptor avisa que la trama termino: %0d bits, %0s",
          tic, bits, buena ? "BUENA" : (mala ? "MALA" : "sin veredicto"));
        bits = 0;
      end
      if (enviar && !enviaba)
        $display("  tic %0d: se pide enviar una trama (semilla %07b)", tic, semilla);
      enviaba = enviar;
      @(posedge clock); #1;
      tic = tic + 1;
    end
    if (tic == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d tics iguales a Lean)", tic);
    else $display("RESULTADO: FALLO (%0d tics distintos)", fallas);
    $finish;
  end
endmodule
