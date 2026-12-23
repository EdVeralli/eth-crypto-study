// El mismo bus, con las dos puntas unidas por un cable de simulacion.
// Este archivo esta escrito a mano; no lo genera lambda-hdl.
//
// En la caja que genera lambda-hdl (BusI2C), el cable de datos es una cuenta:
//     sda = suelta_c & suelta_p      "vale 1 solo si las dos puntas lo sueltan"
// En un bus I2C de verdad ahi no hay ninguna compuerta. Hay UN cable, una
// resistencia que lo lleva a 1, y dos puntas que pueden tirarlo a 0 o soltarlo.
// Verilog sabe simular eso:
//     tri1 cable_sda;                       un cable que vale 1 cuando nadie
//                                           lo maneja (hace de resistencia)
//     assign cable_sda = suelta ? 1'bz : 1'b0;
//                                           una punta: lo suelta (z) o tira a 0
// Aca se usan las dos puntas tal como las genero lambda-hdl (ControladorI2C y
// PerifericoI2C, en salida/BusI2C.sv) y se las une con ese cable. El banco de
// prueba comprueba que da lo mismo que la caja, tic por tic.
//
// Esto sigue siendo una simulacion con ceros y unos (mas "z", suelto). No hay
// voltajes: de cuanto tiene que ser la resistencia, por ejemplo, no dice nada.
`timescale 1ns/1ps
module BusConCable (
  input  logic clock,
  input  logic reset,
  input  logic pedir,
  input  logic leer,
  input  logic [6:0] direccion,
  input  logic [7:0] dato,
  output logic listo,
  output logic termino,
  output logic contesto,
  output logic [7:0] leido,
  output logic scl,
  output logic sda,
  output logic suelta_c,
  output logic suelta_p,
  output logic [7:0] guardado
);
  tri1 cable_sda;
  logic atendiendo;

  assign cable_sda = suelta_c ? 1'bz : 1'b0;   // la punta del controlador
  assign cable_sda = suelta_p ? 1'bz : 1'b0;   // la punta del periferico
  assign sda = cable_sda;

  ControladorI2C u_c (
    .clock(clock), .reset(reset), .pedir(pedir), .leer(leer),
    .direccion(direccion), .dato(dato), .sda_in(cable_sda),
    .listo(listo), .termino(termino), .contesto(contesto), .leido(leido),
    .scl(scl), .sda_suelta(suelta_c));

  PerifericoI2C u_p (
    .clock(clock), .reset(reset), .scl(scl), .sda_in(cable_sda),
    .sda_suelta(suelta_p), .guardado(guardado), .atendiendo(atendiendo));
endmodule
