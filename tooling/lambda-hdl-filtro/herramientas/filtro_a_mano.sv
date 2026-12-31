// El filtro simple, escrito a mano en Verilog, sin lambda-hdl. Sirve de
// patron: el comparador demuestra que el Verilog que genera lambda-hdl saca
// siempre lo mismo que este.
//
// La cuenta esta hecha de otra manera que en Filtro/Circuito.lean. Alla es
// "la mayor entre la menor de las dos primeras y ...". Aca se pregunta en
// que orden estan las tres lecturas y se elige la del medio.
//
// Hay dos modulos:
//   FiltroAMano           el filtro simple.
//   FiltroAManoConEspera  el mismo filtro, con la salida 2 tics despues.
//                         Es el patron para el filtro en etapas.
module FiltroAMano (
  input  logic clock,
  input  logic reset,
  input  logic [7:0] dato,
  output logic [7:0] salida
);
  // Las ultimas tres lecturas. "a" es la mas nueva.
  logic [7:0] a, b, c;
  logic [7:0] del_medio;
  logic [7:0] guardada;

  always_comb begin
    if (a < b) begin
      if (b < c)      del_medio = b;   // a < b < c
      else if (a < c) del_medio = c;   // a < c <= b
      else            del_medio = a;   // c <= a < b
    end else begin
      if (a < c)      del_medio = a;   // b <= a < c
      else if (b < c) del_medio = c;   // b < c <= a
      else            del_medio = b;   // c <= b <= a
    end
  end

  always_ff @(posedge clock) begin
    if (reset) begin
      a <= 8'd0;
      b <= 8'd0;
      c <= 8'd0;
      guardada <= 8'd0;
    end else begin
      a <= dato;
      b <= a;
      c <= b;
      guardada <= del_medio;
    end
  end

  assign salida = guardada;
endmodule

module FiltroAManoConEspera (
  input  logic clock,
  input  logic reset,
  input  logic [7:0] dato,
  output logic [7:0] salida
);
  logic [7:0] del_filtro;
  logic [7:0] espera_1, espera_2;

  FiltroAMano filtro (.clock(clock), .reset(reset), .dato(dato), .salida(del_filtro));

  always_ff @(posedge clock) begin
    if (reset) begin
      espera_1 <= 8'd0;
      espera_2 <= 8'd0;
    end else begin
      espera_1 <= del_filtro;
      espera_2 <= espera_1;
    end
  end

  assign salida = espera_2;
endmodule
