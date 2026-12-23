/-!
# El enlace serie, dicho en Lean puro

Aca no hay circuitos todavia. Son las reglas del juego, escritas como funciones
comunes de Lean: que hace el transmisor en cada tic del reloj, que hace el
receptor, y que pasa cuando se los conecta con un cable.

Sirve para dos cosas. Primero, para leer las reglas sin saber de circuitos.
Segundo, para demostrar: los teoremas sobre "lo que se manda es lo que llega"
se prueban sobre estas funciones (`TeoremasReglas.lean`), y aparte se prueba que
los circuitos hacen, tic por tic, exactamente lo que dicen estas funciones
(`TeoremasCircuito.lean`).

## Como viaja un byte

Hay un solo cable, la **linea**. En reposo vale 1. Para mandar un byte se manda
una **trama** de 10 bits, uno detras del otro:

    arranque (un 0) | los 8 bits del byte, del menos pesado al mas pesado | parada (un 1)

Cada bit se mantiene en la linea durante 4 tics del reloj (`ticsPorBit`). Es el
formato que se conoce como 8N1: 8 bits de datos, sin paridad, 1 bit de parada.
-/

namespace Serie

/-- Cuantos tics del reloj dura cada bit en la linea. -/
def ticsPorBit : Nat := 4

/-- Cuantos bits tiene una trama: el de arranque, 8 de datos y el de parada. -/
def bitsPorTrama : Nat := 10

/-- Tics que pasan desde que el transmisor toma un byte hasta que el receptor
    avisa que llego: los 10 bits de la trama, a 4 tics cada uno. -/
def demora : Nat := 40

/-- Lo que se le pide al transmisor en un tic: si hay algo para enviar, y que. -/
structure Pedido where
  enviar : Bool
  byte : BitVec 8
  deriving DecidableEq

/-- Un tic en el que no se pide nada. -/
def nada : Pedido := { enviar := false, byte := 0#8 }

/-! ## El transmisor

Estas reglas describen el transmisor que ya trae lambda-hdl (`uartTx`), con 4
tics por bit. No lo escribimos nosotros: lo leimos y lo pasamos a funciones.
Que la traduccion es fiel lo demuestra `paso_tx` en `TeoremasCircuito.lean`.
-/

namespace Transmisor

/-- La memoria del transmisor. -/
structure Estado where
  /-- Esta mandando una trama. -/
  ocupado : Bool
  /-- Lo que falta mandar de la trama. El bit que esta en la linea es el 0. -/
  trama : BitVec 10
  /-- Por cual de los 10 bits va: de 0 (arranque) a 9 (parada). -/
  indice : BitVec 4
  /-- Cuantos tics lleva el bit de ahora: de 0 a 3. -/
  cuenta : BitVec 16
  deriving DecidableEq

/-- Recien encendido: libre, con la linea en reposo. -/
def inicial : Estado :=
  { ocupado := false, trama := 0x3FF#10, indice := 0#4, cuenta := 0#16 }

/-- Lo que el transmisor pone en la linea: el bit 0 de la trama si esta
    mandando, y un 1 si esta en reposo. -/
def linea (s : Estado) : Bool :=
  if s.ocupado then s.trama.extractLsb' 0 1 == 1#1 else true

/-- El transmisor avisa que puede tomar un byte nuevo. -/
def listo (s : Estado) : Bool := !s.ocupado

/-- Un tic del transmisor. -/
def siguiente (s : Estado) (p : Pedido) : Estado :=
  if !s.ocupado then
    -- Libre. Si le piden enviar, arma la trama: parada, el byte, arranque.
    -- Queda con el bit de arranque en la posicion 0, que es la que sale.
    if p.enviar then
      { ocupado := true, trama := 1#1 ++ (p.byte ++ 0#1), indice := 0#4, cuenta := 0#16 }
    else s
  else if s.cuenta != 3#16 then
    -- Mandando, y el bit de ahora todavia no cumplio sus 4 tics.
    { s with cuenta := s.cuenta + 1#16 }
  else if s.indice != 9#4 then
    -- El bit cumplio sus 4 tics y no era el ultimo: pasa al siguiente.
    { s with trama := 1#1 ++ s.trama.extractLsb' 1 9, indice := s.indice + 1#4, cuenta := 0#16 }
  else
    -- Termino el bit de parada: vuelve al reposo, igual que recien encendido.
    inicial

end Transmisor

/-! ## El receptor

Este es el que faltaba: lambda-hdl no trae receptor. Las reglas son nuestras.

El receptor no sabe cuando va a llegar una trama. Espera a que la linea baje a
0, que puede ser un bit de arranque, y desde ahi cuenta tics. Mira la linea en
el **tercer tic de cada bit**, lejos de los bordes, que es donde el valor es
mas confiable. Si en el tercer tic del arranque la linea ya volvio a 1, era
ruido y lo descarta.
-/

namespace Receptor

/-- La memoria del receptor. -/
structure Estado where
  /-- Esta recibiendo una trama. -/
  recibiendo : Bool
  /-- Cuenta tics dentro de cada bit. Cuando vale 3 toca mirar la linea. -/
  cuenta : BitVec 2
  /-- Que bit de la trama espera: 0 (arranque), 1 a 8 (datos), 9 (parada). -/
  indice : BitVec 4
  /-- El byte que se va armando con los bits que llegan. -/
  armado : BitVec 8
  /-- Aviso de que llego un byte. Dura un solo tic. -/
  aviso : Bool
  deriving DecidableEq

/-- Recien encendido: en reposo y sin nada armado. -/
def inicial : Estado :=
  { recibiendo := false, cuenta := 0#2, indice := 0#4, armado := 0#8, aviso := false }

/-- Un tic del receptor. `linea` es lo que hay en el cable en este tic. -/
def siguiente (s : Estado) (linea : Bool) : Estado :=
  if !s.recibiendo then
    -- En reposo. El aviso dura un solo tic: si estaba, se baja y se limpia
    -- el byte, y el receptor queda igual que recien encendido.
    let s := if s.aviso then { s with aviso := false, armado := 0#8 } else s
    -- Si la linea bajo, puede ser un bit de arranque: empieza a contar tics.
    if linea then s else { s with recibiendo := true, cuenta := 2#2, indice := 0#4 }
  else
    -- Recibiendo. El contador de tics avanza siempre (de 3 vuelve a 0).
    let s' := { s with cuenta := s.cuenta + 1#2 }
    if s.cuenta != 3#2 then
      -- Todavia no es el tercer tic del bit: no se mira la linea.
      s'
    else if s.indice == 0#4 then
      -- Tercer tic del bit de arranque.
      if linea then { s' with recibiendo := false }  -- ya volvio a 1: era ruido
      else { s' with indice := 1#4 }                 -- sigue en 0: arranque de verdad
    else if s.indice.ult 9#4 then
      -- Tercer tic de un bit de datos: entra por arriba, los demas bajan un lugar.
      { s' with
        armado := (if linea then 1#1 else 0#1) ++ s.armado.extractLsb' 1 7
        indice := s.indice + 1#4 }
    else if linea then
      -- Tercer tic del bit de parada y vale 1: la trama esta bien. Avisa.
      { s' with aviso := true, recibiendo := false, indice := 0#4 }
    else
      -- El bit de parada vale 0: la trama esta mal. Se tira lo armado.
      { s' with recibiendo := false, indice := 0#4, armado := 0#8 }

end Receptor

/-! ## Los dos conectados -/

/-- La memoria del enlace completo: la del transmisor y la del receptor. -/
structure Estado where
  tx : Transmisor.Estado
  rx : Receptor.Estado
  deriving DecidableEq

/-- Los dos recien encendidos. -/
def inicial : Estado := { tx := Transmisor.inicial, rx := Receptor.inicial }

/-- Un tic del enlace. El transmisor atiende el pedido. El receptor mira lo que
    el transmisor esta poniendo en la linea en ese mismo tic. -/
def siguiente (s : Estado) (p : Pedido) : Estado :=
  { tx := Transmisor.siguiente s.tx p
    rx := Receptor.siguiente s.rx (Transmisor.linea s.tx) }

/-- El enlace despues de `n` tics, si en el tic `i` se le pide `ps i`. -/
def correr (ps : Nat → Pedido) : Nat → Estado
  | 0 => inicial
  | n + 1 => siguiente (correr ps n) (ps n)

/-- En el tic `n` el transmisor **toma** un byte: se lo piden y esta libre.
    Si se lo piden estando ocupado, ese pedido se pierde. -/
def toma (ps : Nat → Pedido) (n : Nat) : Bool :=
  (ps n).enviar && Transmisor.listo (correr ps n).tx

/-- Lo que hay en la linea en el tic `n`. -/
def lineaEn (ps : Nat → Pedido) (n : Nat) : Bool :=
  Transmisor.linea (correr ps n).tx

/-- En el tic `n` el receptor avisa que llego un byte. -/
def llega (ps : Nat → Pedido) (n : Nat) : Bool :=
  (correr ps n).rx.aviso

/-- El byte que muestra el receptor en el tic `n`. Vale cuando hay aviso. -/
def recibido (ps : Nat → Pedido) (n : Nat) : BitVec 8 :=
  (correr ps n).rx.armado

/-- Los bytes que el transmisor tomo antes del tic `n`, en orden. -/
def tomados (ps : Nat → Pedido) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => if toma ps n then tomados ps n ++ [(ps n).byte] else tomados ps n

/-- Los bytes que el receptor aviso antes del tic `n`, en orden. -/
def recibidos (ps : Nat → Pedido) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => if llega ps n then recibidos ps n ++ [recibido ps n] else recibidos ps n

/-- El bit que tiene que haber en la linea para el lugar `i` de la trama del
    byte `b`: un 0 de arranque, los 8 bits de `b` empezando por el menos pesado,
    y un 1 de parada. -/
def bitDeTrama (b : BitVec 8) (i : Nat) : Bool :=
  if i = 0 then false else if i ≤ 8 then b.getLsbD (i - 1) else true

end Serie
