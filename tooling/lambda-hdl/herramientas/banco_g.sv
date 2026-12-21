// Banco de prueba de la mezcla G: le da al circuito las mismas entradas que
// uso Lean y compara las cuatro salidas (salida/traza_g_lean.txt).
// Cada linea de la traza, en hexadecimal: a b c d x y a_o b_o c_o d_o.
`timescale 1ns/1ps
module banco_g;
  reg clock = 0;
  reg reset = 0;
  reg [31:0] a, b, c, d, x, y;
  reg [31:0] ea, eb, ec, ed;
  wire [31:0] a_o, b_o, c_o, d_o;
  integer f;
  integer casos = 0;
  integer fallas = 0;

  Blake2sG dut (
    .clock(clock), .reset(reset),
    .a(a), .b(b), .c(c), .d(d), .x(x), .y(y),
    .a_o(a_o), .b_o(b_o), .c_o(c_o), .d_o(d_o));

  initial begin
    f = $fopen("salida/traza_g_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_g_lean.txt)");
      $finish;
    end
    while ($fscanf(f, "%h %h %h %h %h %h %h %h %h %h\n",
                   a, b, c, d, x, y, ea, eb, ec, ed) == 10) begin
      #1;
      if (a_o !== ea || b_o !== eb || c_o !== ec || d_o !== ed) begin
        fallas = fallas + 1;
        $display("  mezcla %0d: Verilog %h %h %h %h, Lean %h %h %h %h  DISTINTO",
          casos, a_o, b_o, c_o, d_o, ea, eb, ec, ed);
      end
      casos = casos + 1;
    end
    if (casos == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d mezclas iguales)", casos);
    else $display("RESULTADO: FALLO (%0d mezclas distintas de %0d)", fallas, casos);
    $finish;
  end
endmodule
