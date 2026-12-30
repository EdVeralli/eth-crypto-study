// Banco de prueba: le hace a la guardia los mismos pedidos que uso Lean y
// compara, tic por tic, con lo que contesto Lean (salida/traza_guardia_lean.txt).
// Cada linea de la traza es:
//   pide_voto origen destino pide_bloque turno firmar_voto firmar_bloque
// (origen, destino y turno van en hexadecimal, 16 cifras).
// Los primeros 11 tics son la historia y se muestran uno por uno. Del resto
// se muestra solo lo que salga distinto, y el total.
`timescale 1ns/1ps
module banco_guardia;
  reg clock = 0;
  reg reset = 1;
  reg pide_voto = 0;
  reg [63:0] origen = 0;
  reg [63:0] destino = 0;
  reg pide_bloque = 0;
  reg [63:0] turno = 0;
  wire firmar_voto, firmar_bloque;
  integer f, pv, pb, lv, lb;
  reg [63:0] o, d, t;
  integer tic = 0;
  integer fallas = 0;
  integer votos = 0;
  integer bloques = 0;

  GuardiaFirma dut (
    .clock(clock), .reset(reset), .pide_voto(pide_voto), .origen(origen),
    .destino(destino), .pide_bloque(pide_bloque), .turno(turno),
    .firmar_voto(firmar_voto), .firmar_bloque(firmar_bloque));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_guardia_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_guardia_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    while ($fscanf(f, "%d %h %h %d %h %d %d\n", pv, o, d, pb, t, lv, lb) == 7) begin
      pide_voto = pv; origen = o; destino = d; pide_bloque = pb; turno = t; #1;
      if (firmar_voto !== lv || firmar_bloque !== lb) begin
        fallas = fallas + 1;
        $display("  tic %0d: DISTINTO. voto=%0d (%h -> %h) bloque=%0d (%h). Verilog: firmar_voto=%0d firmar_bloque=%0d. Lean: firmar_voto=%0d firmar_bloque=%0d",
          tic, pv, o, d, pb, t, firmar_voto, firmar_bloque, lv, lb);
      end else if (tic < 11) begin
        if (pv && pb)
          $display("  tic %0d: voto %0d -> %0d y bloque %0d: firmar_voto=%0d firmar_bloque=%0d  igual que Lean",
            tic, o, d, t, firmar_voto, firmar_bloque);
        else if (pv)
          $display("  tic %0d: voto %0d -> %0d: firmar_voto=%0d  igual que Lean",
            tic, o, d, firmar_voto);
        else if (pb)
          $display("  tic %0d: bloque %0d: firmar_bloque=%0d  igual que Lean",
            tic, t, firmar_bloque);
      end
      if (firmar_voto) votos = votos + 1;
      if (firmar_bloque) bloques = bloques + 1;
      @(posedge clock); #1;
      tic = tic + 1;
    end
    $display("  (los demas tics no se muestran uno por uno)");
    $display("  firmo %0d votos y %0d bloques", votos, bloques);
    if (tic == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d tics iguales a Lean)", tic);
    else $display("RESULTADO: FALLO (%0d tics distintos)", fallas);
    $finish;
  end
endmodule
