// Banco de prueba: maneja el contador con las mismas entradas que uso Lean
// y compara, ciclo por ciclo, con lo que dio Lean (salida/traza_lean.txt).
// Cada linea de la traza es: habilitar cuenta pulso.
`timescale 1ns/1ps
module banco;
  reg clock = 0;
  reg reset = 1;
  reg habilitar = 0;
  wire [2:0] cuenta_o;
  wire pulso;
  integer f, h, c, p;
  integer ciclo = 0;
  integer fallas = 0;

  ContadorCiclico5 dut (
    .clock(clock), .reset(reset), .habilitar(habilitar),
    .cuenta_o(cuenta_o), .pulso(pulso));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    while ($fscanf(f, "%d %d %d\n", h, c, p) == 3) begin
      habilitar = h; #1;
      if (cuenta_o !== c || pulso !== p) begin
        fallas = fallas + 1;
        $display("  ciclo %0d: Verilog cuenta=%0d pulso=%0d, Lean cuenta=%0d pulso=%0d  DISTINTO",
          ciclo, cuenta_o, pulso, c, p);
      end else
        $display("  ciclo %0d: cuenta=%0d pulso=%0d  igual que Lean", ciclo, cuenta_o, pulso);
      @(posedge clock); #1;
      ciclo = ciclo + 1;
    end
    if (ciclo == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d ciclos iguales)", ciclo);
    else $display("RESULTADO: FALLO (%0d ciclos distintos)", fallas);
    $finish;
  end
endmodule
