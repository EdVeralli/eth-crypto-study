// Banco de prueba: le cuenta a la alarma la misma historia que uso Lean y
// compara, ciclo por ciclo, con lo que dio Lean (salida/traza_alarma_lean.txt).
// Cada linea de la traza es: gas boton listo led.
`timescale 1ns/1ps
module banco_alarma;
  reg clock = 0;
  reg reset = 1;
  reg gas = 0;
  reg boton = 0;
  wire led;
  wire listo;
  integer f, g, b, l, d;
  integer ciclo = 0;
  integer fallas = 0;

  AlarmaGas dut (
    .clock(clock), .reset(reset), .gas(gas), .boton(boton),
    .led(led), .listo(listo));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_alarma_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_alarma_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    while ($fscanf(f, "%d %d %d %d\n", g, b, l, d) == 4) begin
      gas = g; boton = b; #1;
      if (listo !== l || led !== d) begin
        fallas = fallas + 1;
        $display("  ciclo %0d: gas=%0d boton=%0d -> Verilog listo=%0d led=%0d, Lean listo=%0d led=%0d  DISTINTO",
          ciclo, g, b, listo, led, l, d);
      end else
        $display("  ciclo %0d: gas=%0d boton=%0d -> listo=%0d led=%0d  igual que Lean",
          ciclo, g, b, listo, led);
      @(posedge clock); #1;
      ciclo = ciclo + 1;
    end
    if (ciclo == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d ciclos iguales)", ciclo);
    else $display("RESULTADO: FALLO (%0d ciclos distintos)", fallas);
    $finish;
  end
endmodule
