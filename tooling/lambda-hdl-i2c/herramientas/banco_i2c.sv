// Banco de prueba: le hace al bus los mismos pedidos que uso Lean y compara,
// tic por tic, las 9 salidas con las que dio Lean (salida/traza_lean.txt).
// Cada linea de la traza es:
//   pedir leer direccion dato listo termino contesto leido scl sda suelta_c suelta_p guardado
// (direccion, dato, leido y guardado van en hexadecimal).
//
// Sirve para dos circuitos:
//   - sin nada: la caja BusI2C, tal como la genero lambda-hdl;
//   - con -DCON_CABLE: BusConCable (bus_con_cable.sv), las mismas dos puntas
//     unidas por un cable de simulacion en lugar de una cuenta.
`timescale 1ns/1ps
module banco_i2c;
  reg clock = 0;
  reg reset = 1;
  reg pedir = 0;
  reg leer = 0;
  reg [6:0] direccion = 0;
  reg [7:0] dato = 0;
  wire listo, termino, contesto, scl, sda, suelta_c, suelta_p;
  wire [7:0] leido, guardado;
  integer f, p, l, d, x, li, t, c, r, sc, sd, s1, s2, g;
  integer tic = 0;
  integer fallas = 0;
  integer avisos = 0;
  reg era_lectura = 0;

`ifdef CON_CABLE
  BusConCable dut (
`else
  BusI2C dut (
`endif
    .clock(clock), .reset(reset), .pedir(pedir), .leer(leer),
    .direccion(direccion), .dato(dato),
    .listo(listo), .termino(termino), .contesto(contesto), .leido(leido),
    .scl(scl), .sda(sda), .suelta_c(suelta_c), .suelta_p(suelta_p),
    .guardado(guardado));

  always #5 clock = ~clock;

  initial begin
    f = $fopen("salida/traza_lean.txt", "r");
    if (f == 0) begin
      $display("RESULTADO: FALLO (no se pudo abrir salida/traza_lean.txt)");
      $finish;
    end
    // Un flanco con reset, y despues se suelta.
    @(posedge clock); #1 reset = 0;
    while ($fscanf(f, "%d %d %h %h %d %d %d %h %d %d %d %d %h\n",
                   p, l, d, x, li, t, c, r, sc, sd, s1, s2, g) == 13) begin
      pedir = p; leer = l; direccion = d; dato = x; #1;
      if (listo !== li || termino !== t || contesto !== c || leido !== r ||
          scl !== sc || sda !== sd || suelta_c !== s1 || suelta_p !== s2 ||
          guardado !== g) begin
        fallas = fallas + 1;
        $display("  tic %0d: DISTINTO. Verilog: listo=%0d termino=%0d contesto=%0d leido=%02h scl=%0d sda=%0d suelta_c=%0d suelta_p=%0d guardado=%02h",
          tic, listo, termino, contesto, leido, scl, sda, suelta_c, suelta_p, guardado);
        $display("           Lean:    listo=%0d termino=%0d contesto=%0d leido=%02h scl=%0d sda=%0d suelta_c=%0d suelta_p=%0d guardado=%02h",
          li, t, c, r, sc, sd, s1, s2, g);
      end
      if (pedir && listo) begin
        era_lectura = leer;
        if (leer)
          $display("  tic %0d: el controlador toma el pedido: leer de la direccion 0x%02h",
            tic, direccion);
        else
          $display("  tic %0d: el controlador toma el pedido: escribir 0x%02h en la direccion 0x%02h",
            tic, dato, direccion);
      end
      if (termino) begin
        avisos = avisos + 1;
        if (!contesto)
          $display("  tic %0d: el controlador avisa que termino: nadie contesto", tic);
        else if (era_lectura)
          $display("  tic %0d: el controlador avisa que termino: contestaron, y leyo 0x%02h",
            tic, leido);
        else
          $display("  tic %0d: el controlador avisa que termino: contestaron", tic);
      end
      @(posedge clock); #1;
      tic = tic + 1;
    end
    $display("  al final el periferico tiene guardado 0x%02h; hubo %0d avisos", guardado, avisos);
    if (tic == 0) $display("RESULTADO: FALLO (la traza esta vacia)");
    else if (fallas == 0) $display("RESULTADO: BIEN (%0d tics iguales a Lean)", tic);
    else $display("RESULTADO: FALLO (%0d tics distintos)", fallas);
    $finish;
  end
endmodule
