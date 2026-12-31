// Banco de prueba: les da a los cuatro filtros las mismas lecturas que uso
// Lean y compara, tic por tic, con lo que saco Lean
// (salida/traza_filtro_lean.txt). Cada linea de la traza, en decimal, es:
//   entra  simple  en_etapas  roto
// El filtro automatico tiene que sacar lo mismo que el filtro en etapas.
// Los primeros 17 tics son la historia y se muestran uno por uno. Del resto
// se muestra solo lo que salga distinto, y el total.
`timescale 1ns/1ps
module banco_filtro;
  reg clock = 0;
  reg reset = 1;
  reg [7:0] dato = 0;
  wire [7:0] del_simple, de_etapas, del_auto, del_roto;
  integer f, entra, lean_simple, lean_etapas, lean_roto;
  integer tic = 0;
  integer fallas = 0;

  FiltroSimple simple (.clock(clock), .reset(reset), .dato(dato), .salida(del_simple));
  FiltroEnEtapas etapas (.clock(clock), .reset(reset), .dato(dato), .salida(de_etapas));
  FiltroAutomatico automatico (.clock(clock), .reset(reset), .dato(dato), .salida(del_auto));
  FiltroRoto roto (.clock(clock), .reset(reset), .dato(dato), .salida(del_roto));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_filtro_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_filtro_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    $display("  tic  entra  simple  en etapas  automatico  roto");
    while ($fscanf(f, "%d %d %d %d\n", entra, lean_simple, lean_etapas, lean_roto) == 4) begin
      dato = entra; #1;
      if (del_simple !== lean_simple || de_etapas !== lean_etapas ||
          del_auto !== lean_etapas || del_roto !== lean_roto) begin
        fallas = fallas + 1;
        $display("  tic %0d: DISTINTO. entra %0d. Verilog: simple=%0d etapas=%0d automatico=%0d roto=%0d. Lean: simple=%0d etapas=%0d roto=%0d",
          tic, entra, del_simple, de_etapas, del_auto, del_roto,
          lean_simple, lean_etapas, lean_roto);
      end else if (tic < 17) begin
        $display("  %3d  %5d  %6d  %9d  %10d  %4d   igual que Lean",
          tic, entra, del_simple, de_etapas, del_auto, del_roto);
      end
      @(posedge clock); #1;
      tic = tic + 1;
    end
    $display("  (los demas tics no se muestran uno por uno)");
    if (tic == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0)
      $display("RESULTADO: BIEN (%0d tics iguales a Lean, en los cuatro filtros)", tic);
    else $display("RESULTADO: FALLO (%0d tics distintos)", fallas);
    $finish;
  end
endmodule
