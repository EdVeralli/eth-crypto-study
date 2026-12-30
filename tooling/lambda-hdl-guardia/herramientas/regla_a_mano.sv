// La regla de la guardia, escrita a mano en Verilog, sin lambda-hdl.
//
// Sirve para dos cosas:
//   - Comparar. El comparador de lambda-hdl demuestra que el Verilog generado
//     (salida/GuardiaFirma.sv) contesta siempre lo mismo que este modulo,
//     despues de un reset y con cualquier entrada (paso 10 del recorrido).
//   - Demostrar sobre un Verilog, con Yosys y Z3, que nunca manda firmar dos
//     cosas que se contradigan (paso 11). Para eso esta el bloque FORMAL del
//     final.
//
// Esta escrito como la regla de ethlambda: al anotar, guarda el mas alto
// entre la marca y el valor nuevo. El circuito generado copia el valor nuevo
// y nada mas. Que las dos formas dan lo mismo es parte de lo que se compara.
//
// Los numeros son sin signo: en Verilog, un 'logic [63:0]' se compara sin
// signo.
module ReglaAMano (
  input  logic clock,
  input  logic reset,
  input  logic pide_voto,
  input  logic [63:0] origen,
  input  logic [63:0] destino,
  input  logic pide_bloque,
  input  logic [63:0] turno,
  output logic firmar_voto,
  output logic firmar_bloque
);
  logic firmo_voto;
  logic [63:0] origen_firmado;
  logic [63:0] destino_firmado;
  logic firmo_bloque;
  logic [63:0] turno_firmado;

  // Un origen en su destino o mas alla no vale, salvo el voto del arranque.
  wire origen_pasado = (origen >= destino) && (origen != 64'd0);
  // Si nunca firmo, alcanza con que el voto este bien formado.
  wire voto_avanza =
    !firmo_voto || (destino > destino_firmado && origen >= origen_firmado);
  wire bloque_avanza = !firmo_bloque || (turno > turno_firmado);

  assign firmar_voto = pide_voto && !origen_pasado && voto_avanza;
  assign firmar_bloque = pide_bloque && bloque_avanza;

  always_ff @(posedge clock) begin
    if (reset) begin
      firmo_voto <= 1'b0;
      origen_firmado <= 64'd0;
      destino_firmado <= 64'd0;
      firmo_bloque <= 1'b0;
      turno_firmado <= 64'd0;
    end else begin
      if (firmar_voto) begin
        firmo_voto <= 1'b1;
        origen_firmado <=
          (firmo_voto && origen_firmado > origen) ? origen_firmado : origen;
        destino_firmado <=
          (firmo_voto && destino_firmado > destino) ? destino_firmado : destino;
      end
      if (firmar_bloque) begin
        firmo_bloque <= 1'b1;
        turno_firmado <=
          (firmo_bloque && turno_firmado > turno) ? turno_firmado : turno;
      end
    end
  end

`ifdef FORMAL
  // ---------------------------------------------------------------------
  // Solo para la demostracion con Yosys y Z3 (paso 11). No es parte de la
  // guardia: sin FORMAL, todo este bloque no existe.
  //
  // El testigo: registros que se acuerdan de un voto y de un bloque ya
  // firmados. Cual recuerdan lo decide 'recordar', un cable que el
  // demostrador maneja como quiere en cada tic: asi prueba con todos.
  // ---------------------------------------------------------------------
  (* anyseq *) wire recordar;
  logic testigo_hay_voto;
  logic [63:0] testigo_origen;
  logic [63:0] testigo_destino;
  logic testigo_hay_bloque;
  logic [63:0] testigo_turno;

  always_ff @(posedge clock) begin
    if (reset) begin
      testigo_hay_voto <= 1'b0;
      testigo_origen <= 64'd0;
      testigo_destino <= 64'd0;
      testigo_hay_bloque <= 1'b0;
      testigo_turno <= 64'd0;
    end else begin
      if (recordar && firmar_voto) begin
        testigo_hay_voto <= 1'b1;
        testigo_origen <= origen;
        testigo_destino <= destino;
      end
      if (recordar && firmar_bloque) begin
        testigo_hay_bloque <= 1'b1;
        testigo_turno <= turno;
      end
    end
  end

  // Las tres formas de contradecir al voto recordado.
  wire mismo_destino = (destino == testigo_destino);
  wire el_viejo_rodea = (testigo_origen < origen) && (destino < testigo_destino);
  wire el_nuevo_rodea = (origen < testigo_origen) && (testigo_destino < destino);

  // Al encender hay un tic de reset.
  initial assume (reset);

  always @* begin
    if (!reset) begin
      // Lo que se quiere demostrar.
      votos_sin_contradiccion: assert (!(firmar_voto && testigo_hay_voto &&
        (mismo_destino || el_viejo_rodea || el_nuevo_rodea)));
      bloques_sin_repetir: assert (!(firmar_bloque && testigo_hay_bloque &&
        turno == testigo_turno));
      // Las dos ayudas para la induccion: lo que recuerda el testigo esta
      // cubierto por las marcas.
      testigo_voto_cubierto: assert (!testigo_hay_voto || (firmo_voto &&
        origen_firmado >= testigo_origen && destino_firmado >= testigo_destino));
      testigo_bloque_cubierto: assert (!testigo_hay_bloque || (firmo_bloque &&
        turno_firmado >= testigo_turno));
    end
  end
`endif
endmodule
