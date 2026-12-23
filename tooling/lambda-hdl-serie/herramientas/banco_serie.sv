// Banco de prueba: le manda al enlace el mismo texto que uso Lean y compara,
// tic por tic, con lo que dio Lean (salida/traza_hola_lean.txt).
// Cada linea de la traza es: enviar dato listo linea llego recibido
// (dato y recibido van en hexadecimal).
`timescale 1ns/1ps
module banco_serie;
  reg clock = 0;
  reg reset = 1;
  reg enviar = 0;
  reg [7:0] dato = 0;
  wire listo;
  wire linea;
  wire llego;
  wire [7:0] recibido;
  integer f, e, d, li, ln, ll, r;
  integer tic = 0;
  integer fallas = 0;
  integer letras = 0;
  reg [8*16-1:0] texto = 0;

  EnlaceSerie dut (
    .clock(clock), .reset(reset), .enviar(enviar), .dato(dato),
    .listo(listo), .linea(linea), .llego(llego), .recibido(recibido));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_hola_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_hola_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    while ($fscanf(f, "%d %h %d %d %d %h\n", e, d, li, ln, ll, r) == 6) begin
      enviar = e; dato = d; #1;
      if (listo !== li || linea !== ln || llego !== ll || recibido !== r) begin
        fallas = fallas + 1;
        $display("  tic %0d: DISTINTO. Verilog: listo=%0d linea=%0d llego=%0d recibido=%02h. Lean: listo=%0d linea=%0d llego=%0d recibido=%02h",
          tic, listo, linea, llego, recibido, li, ln, ll, r);
      end
      if (enviar && listo)
        $display("  tic %0d: el transmisor toma '%c' (0x%02h)", tic, dato, dato);
      if (llego) begin
        $display("  tic %0d: el receptor avisa que llego '%c' (0x%02h)", tic, recibido, recibido);
        texto = {texto[8*15-1:0], recibido};
        letras = letras + 1;
      end
      @(posedge clock); #1;
      tic = tic + 1;
    end
    $display("  texto que recibio el Verilog: \"%0s\" (%0d letras)", texto, letras);
    if (tic == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d tics iguales a Lean)", tic);
    else $display("RESULTADO: FALLO (%0d tics distintos)", fallas);
    $finish;
  end
endmodule
