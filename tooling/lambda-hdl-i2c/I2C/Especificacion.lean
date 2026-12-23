/-!
# El bus I2C, dicho en Lean puro

Aca no hay circuitos todavia. Son las reglas del juego, escritas como funciones
comunes de Lean: que hace el controlador en cada tic del reloj, que hace el
periferico, y que pasa cuando se los conecta con los dos cables.

Sirve para dos cosas. Primero, para leer las reglas sin saber de circuitos.
Segundo, para demostrar: los teoremas se prueban sobre estas funciones
(`TeoremasReglas.lean`), y aparte se prueba que los circuitos hacen, tic por
tic, exactamente lo que dicen estas funciones (`TeoremasCircuito.lean`).

## Como es I2C

Hay dos cables. El **reloj** (SCL) marca el ritmo. El de **datos** (SDA) lleva
los bits, de a uno. En cada punta hay un aparato:

- el **controlador** es el que manda: empieza cada conversacion y maneja el
  reloj;
- el **periferico** es el que responde. Tiene una **direccion**, un numero de 7
  bits, y solo contesta cuando lo llaman por ese numero.

Lo distinto de I2C es que **por el cable de datos hablan los dos**, por turnos.
Para que eso no rompa nada, ninguna punta pone un 1 en el cable: cada una solo
puede **tirar** del cable a 0 o **soltarlo**. Si las dos lo sueltan, el cable
queda en 1. Si cualquiera tira, queda en 0.

## Como es una conversacion

Con los dos cables en reposo (en 1), el controlador manda, en este orden:

    arranque | direccion (7 bits) | sentido (1 bit) | respuesta | dato (8 bits) | respuesta | parada

- **Arranque:** el dato baja mientras el reloj esta alto. Es la senal de
  "empieza una conversacion".
- **Direccion y sentido:** a quien le habla, y para que. Sentido 0 es
  "te escribo un dato"; sentido 1 es "pasame tu dato".
- **Respuesta:** el controlador suelta el cable y el periferico, si la direccion
  es la suya, tira a 0. Si nadie tira, el cable queda en 1: no hay nadie con
  esa direccion.
- **Dato:** 8 bits, primero el mas pesado. Si es una escritura los pone el
  controlador. Si es una lectura los pone el periferico.
- **Parada:** el dato sube mientras el reloj esta alto. Fin.

Fuera del arranque y la parada, el dato cambia solo con el reloj bajo, y se lo
mira con el reloj alto.

Cada uno de esos 20 lugares dura 4 tics del reloj del circuito
(`ticsPorLugar`): dos con el reloj del bus bajo y dos con el reloj alto.
-/

namespace I2C

/-- La direccion de nuestro periferico en el bus. -/
def direccionPropia : BitVec 7 := 0x50#7

/-- Cuantos tics dura cada lugar de la conversacion. -/
def ticsPorLugar : Nat := 4

/-- Tics que pasan desde que el controlador toma un pedido hasta que avisa que
    termino, cuando el periferico contesta: 20 lugares de 4 tics. -/
def demora : Nat := 80

/-- Lo mismo cuando nadie contesta a la direccion: el controlador corta
    despues de la primera respuesta y manda la parada. Son 11 lugares. -/
def demoraSinRespuesta : Nat := 44

/-! ## Tres operaciones con bytes que usan las dos puntas -/

/-- Un bit suelto, como vector de un bit. -/
def unBit (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

/-- Entra un bit por abajo. Los demas suben un lugar y el de arriba se pierde.
    Asi arma un byte el que recibe: los bits llegan del mas pesado al menos. -/
def empujar (a : BitVec 8) (b : Bool) : BitVec 8 := a.extractLsb' 0 7 ++ unBit b

/-- El bit de mas arriba, el mas pesado. Es el proximo que sale. -/
def primero (a : BitVec 8) : Bool := a.extractLsb' 7 1 == 1#1

/-- Sale el bit de arriba: los demas suben un lugar y por abajo entra un 0. -/
def correr1 (a : BitVec 8) : BitVec 8 := a.extractLsb' 0 7 ++ 0#1

/-! ## El controlador -/

/-- Lo que se le pide al controlador en un tic. -/
structure Pedido where
  /-- Hay un pedido. -/
  pedir : Bool
  /-- El sentido: `true` es leer el dato del periferico, `false` es escribirle. -/
  leer : Bool
  /-- A que direccion del bus. -/
  direccion : BitVec 7
  /-- El dato a escribir. En una lectura no se usa. -/
  dato : BitVec 8
  deriving DecidableEq

/-- Un tic en el que no se pide nada. -/
def nada : Pedido := { pedir := false, leer := false, direccion := 0#7, dato := 0#8 }

namespace Controlador

/-- La memoria del controlador. -/
structure Estado where
  /-- Esta en medio de una conversacion. -/
  ocupado : Bool
  /-- Por cual de los 20 lugares va: 0 es el arranque, 1 a 8 la direccion y el
      sentido, 9 la primera respuesta, 10 a 17 el dato, 18 la segunda respuesta
      y 19 la parada. -/
  indice : BitVec 5
  /-- Cuantos tics lleva el lugar de ahora: de 0 a 3. -/
  cuenta : BitVec 2
  /-- Lo que pone en el cable de reloj. -/
  scl : Bool
  /-- Lo que hace con el cable de datos: `true` lo suelta, `false` tira a 0. -/
  sda : Bool
  /-- El byte que esta mandando. Sale primero el bit de arriba. -/
  saliente : BitVec 8
  /-- El dato a escribir, guardado hasta que le toque salir. -/
  pendiente : BitVec 8
  /-- El sentido del pedido: `true` si es una lectura. -/
  leyendo : Bool
  /-- El byte que se va armando con lo que manda el periferico. -/
  entrante : BitVec 8
  /-- El periferico contesto a la direccion. -/
  contesto : Bool
  deriving DecidableEq

/-- Recien encendido: libre, con los dos cables sueltos. -/
def inicial : Estado :=
  { ocupado := false, indice := 0#5, cuenta := 0#2, scl := true, sda := true,
    saliente := 0#8, pendiente := 0#8, leyendo := false, entrante := 0#8, contesto := false }

/-- El controlador avisa que puede tomar un pedido. -/
def listo (s : Estado) : Bool := !s.ocupado

/-- El controlador avisa que termino: es el ultimo tic de la parada. En ese
    tic valen `contesto` y `entrante`. -/
def termino (s : Estado) : Bool := s.ocupado && s.cuenta == 3#2 && s.indice == 19#5

/-- El lugar del arranque. -/
def esArranque (i : BitVec 5) : Bool := i == 0#5

/-- Los dos lugares de respuesta. -/
def esRespuesta (i : BitVec 5) : Bool := i == 9#5 || i == 18#5

/-- El lugar de la parada. -/
def esParada (i : BitVec 5) : Bool := i == 19#5

/-- Los 8 lugares del dato: del 10 al 17. -/
def esDato (i : BitVec 5) : Bool := (9#5).ult i && i.ult 18#5

/-- Un tic del controlador. `sdaIn` es lo que hay en el cable de datos en este
    tic, que no es solo lo que pone el: tambien cuenta lo que hace el
    periferico. -/
def siguiente (s : Estado) (p : Pedido) (sdaIn : Bool) : Estado :=
  if !s.ocupado then
    -- Libre. Si hay un pedido lo toma: anota a quien, para que y con que dato.
    if p.pedir then
      { s with
        ocupado := true, indice := 0#5, cuenta := 0#2
        saliente := p.direccion ++ unBit p.leer, pendiente := p.dato
        leyendo := p.leer, entrante := 0#8, contesto := false }
    else s
  else if s.cuenta == 0#2 then
    -- Primer tic del lugar, con el reloj bajo: se decide que hacer con el dato.
    if esArranque s.indice || esParada s.indice then
      -- Arranque: baja el dato con el reloj alto. Parada: lo baja para subirlo
      -- despues, tambien con el reloj alto.
      { s with cuenta := 1#2, sda := false }
    else if esRespuesta s.indice then
      -- Respuesta: suelta el cable para que conteste el otro. De paso prepara
      -- el byte que sigue.
      { s with cuenta := 1#2, sda := true, saliente := s.pendiente }
    else
      -- Un bit. Si esta leyendo el dato, suelta el cable. Si no, pone el bit
      -- de arriba de lo que esta mandando.
      { s with
        cuenta := 1#2
        sda := (s.leyendo && esDato s.indice) || primero s.saliente
        saliente := correr1 s.saliente }
  else if s.cuenta == 1#2 then
    -- Segundo tic: sube el reloj. El dato ya esta quieto.
    { s with cuenta := 2#2, scl := true }
  else if s.cuenta == 2#2 then
    -- Tercer tic, con el reloj alto: es el momento de mirar el cable.
    if esArranque s.indice then
      -- En el arranque no hay nada que mirar: se baja el reloj para empezar.
      { s with cuenta := 3#2, scl := false }
    else if s.indice == 9#5 then
      -- Primera respuesta: si el cable esta en 0, alguien contesto.
      { s with cuenta := 3#2, contesto := !sdaIn }
    else if esParada s.indice then
      -- Parada: sube el dato con el reloj alto.
      { s with cuenta := 3#2, sda := true }
    else if s.leyendo && esDato s.indice then
      -- Leyendo el dato: guarda el bit que puso el periferico.
      { s with cuenta := 3#2, entrante := empujar s.entrante sdaIn }
    else
      { s with cuenta := 3#2 }
  else
    -- Cuarto tic: se pasa al lugar que sigue, bajando el reloj.
    if esParada s.indice then
      -- Termino la parada: queda libre, con los dos cables sueltos.
      { s with cuenta := 0#2, ocupado := false }
    else if s.indice == 9#5 && !s.contesto then
      -- Nadie contesto a la direccion: no tiene sentido seguir. A la parada.
      { s with cuenta := 0#2, indice := 19#5, scl := false }
    else
      { s with cuenta := 0#2, indice := s.indice + 1#5, scl := false }

end Controlador

/-! ## El periferico

No tiene reloj propio para el bus: mira los dos cables en cada tic y los
compara con lo que habia en el tic anterior. Asi se entera de cuatro cosas:

- **arranque:** el dato bajo con el reloj alto;
- **parada:** el dato subio con el reloj alto;
- **subio el reloj:** es el momento de mirar el dato;
- **bajo el reloj:** es el momento de cambiar lo que el pone en el cable.

Adentro tiene un solo byte, `guardado`. Una escritura lo cambia. Una lectura lo
devuelve.
-/

namespace Periferico

/-- La memoria del periferico. -/
structure Estado where
  /-- Lo que habia en el cable de reloj en el tic anterior. -/
  sclAntes : Bool
  /-- Lo que habia en el cable de datos en el tic anterior. -/
  sdaAntes : Bool
  /-- En que anda: 0 en reposo, 1 recibiendo la direccion, 2 contestando a la
      direccion, 3 recibiendo el dato, 4 contestando al dato, 5 mandando su
      dato. -/
  fase : BitVec 3
  /-- Cuantos bits lleva del byte de ahora: de 0 a 8. -/
  cuenta : BitVec 4
  /-- El byte que se va armando con lo que llega, o lo que falta mandar. -/
  armado : BitVec 8
  /-- El byte que guarda el periferico. -/
  guardado : BitVec 8
  /-- Lo que hace con el cable de datos: `true` lo suelta, `false` tira a 0. -/
  sda : Bool
  deriving DecidableEq

/-- Recien encendido: en reposo, con el cable suelto y un 0 guardado. -/
def inicial : Estado :=
  { sclAntes := true, sdaAntes := true, fase := 0#3, cuenta := 0#4,
    armado := 0#8, guardado := 0#8, sda := true }

/-- Esta atendiendo una conversacion. -/
def atendiendo (s : Estado) : Bool := s.fase != 0#3

/-- Un tic del periferico. `scl` y `sdaIn` son lo que hay en los dos cables en
    este tic. -/
def siguiente (s : Estado) (scl sdaIn : Bool) : Estado :=
  if s.sclAntes && scl && s.sdaAntes && !sdaIn then
    -- Arranque. Pase lo que pase antes, empieza a escuchar una direccion.
    { s with
      sclAntes := scl, sdaAntes := sdaIn
      fase := 1#3, cuenta := 0#4, armado := 0#8, sda := true }
  else if s.sclAntes && scl && !s.sdaAntes && sdaIn then
    -- Parada. Vuelve al reposo.
    { s with sclAntes := scl, sdaAntes := sdaIn, fase := 0#3, sda := true }
  else if !s.sclAntes && scl then
    -- Subio el reloj. Si esta recibiendo, toma el bit que hay en el cable.
    if s.fase == 1#3 || s.fase == 3#3 then
      { s with
        sclAntes := scl, sdaAntes := sdaIn
        armado := empujar s.armado sdaIn, cuenta := s.cuenta + 1#4 }
    else { s with sclAntes := scl, sdaAntes := sdaIn }
  else if s.sclAntes && !scl then
    -- Bajo el reloj. Segun en que anda, cambia lo que pone en el cable.
    if s.fase == 1#3 && s.cuenta == 8#4 then
      -- Ya llegaron los 8 bits de direccion y sentido.
      if s.armado.extractLsb' 1 7 == direccionPropia then
        -- Es para el: contesta tirando el cable a 0.
        { s with sclAntes := scl, sdaAntes := sdaIn, fase := 2#3, sda := false }
      else
        -- No es para el: vuelve al reposo sin tocar el cable.
        { s with sclAntes := scl, sdaAntes := sdaIn, fase := 0#3 }
    else if s.fase == 2#3 then
      -- Termino su respuesta. El ultimo bit que llego dice el sentido.
      if s.armado.extractLsb' 0 1 == 1#1 then
        -- Le piden su dato: pone el primer bit y prepara los otros siete.
        { s with
          sclAntes := scl, sdaAntes := sdaIn
          fase := 5#3, cuenta := 1#4, sda := primero s.guardado, armado := correr1 s.guardado }
      else
        -- Le van a escribir: suelta el cable y se pone a escuchar el dato.
        { s with
          sclAntes := scl, sdaAntes := sdaIn
          fase := 3#3, cuenta := 0#4, armado := 0#8, sda := true }
    else if s.fase == 3#3 && s.cuenta == 8#4 then
      -- Llegaron los 8 bits del dato: lo guarda y contesta.
      { s with
        sclAntes := scl, sdaAntes := sdaIn
        fase := 4#3, guardado := s.armado, sda := false }
    else if s.fase == 4#3 then
      -- Termino su segunda respuesta: suelta el cable y vuelve al reposo.
      { s with sclAntes := scl, sdaAntes := sdaIn, fase := 0#3, sda := true }
    else if s.fase == 5#3 && s.cuenta == 8#4 then
      -- Ya mando sus 8 bits: suelta el cable y vuelve al reposo.
      { s with sclAntes := scl, sdaAntes := sdaIn, fase := 0#3, sda := true }
    else if s.fase == 5#3 then
      -- Mandando su dato: pone el bit que sigue.
      { s with
        sclAntes := scl, sdaAntes := sdaIn
        cuenta := s.cuenta + 1#4, sda := primero s.armado, armado := correr1 s.armado }
    else { s with sclAntes := scl, sdaAntes := sdaIn }
  else { s with sclAntes := scl, sdaAntes := sdaIn }

end Periferico

/-! ## Los dos conectados -/

/-- La memoria del bus completo: la del controlador y la del periferico. -/
structure Estado where
  c : Controlador.Estado
  p : Periferico.Estado
  deriving DecidableEq

/-- Los dos recien encendidos. -/
def inicial : Estado := { c := Controlador.inicial, p := Periferico.inicial }

/-- **El cable de datos.** Vale 1 solo si las dos puntas lo sueltan. Si
    cualquiera de las dos tira, vale 0. -/
def sdaDe (s : Estado) : Bool := s.c.sda && s.p.sda

/-- El cable de reloj. Lo maneja solo el controlador. -/
def sclDe (s : Estado) : Bool := s.c.scl

/-- Las dos puntas tiran del cable de datos a la vez. No tiene que pasar
    nunca: en cada momento habla una sola. -/
def tiranLosDos (s : Estado) : Bool := !s.c.sda && !s.p.sda

/-- Un tic del bus. Cada punta ve el mismo cable de datos, que depende de lo
    que hacen las dos. El periferico ve ademas el reloj que pone el
    controlador. -/
def siguiente (s : Estado) (ped : Pedido) : Estado :=
  { c := Controlador.siguiente s.c ped (sdaDe s)
    p := Periferico.siguiente s.p (sclDe s) (sdaDe s) }

/-- El bus despues de `n` tics, si en el tic `i` se le pide `ps i`. -/
def correr (ps : Nat → Pedido) : Nat → Estado
  | 0 => inicial
  | n + 1 => siguiente (correr ps n) (ps n)

/-- En el tic `n` el controlador **toma** un pedido: se lo piden y esta libre.
    Si se lo piden estando ocupado, ese pedido se pierde. -/
def toma (ps : Nat → Pedido) (n : Nat) : Bool :=
  (ps n).pedir && Controlador.listo (correr ps n).c

/-- En el tic `n` el controlador avisa que termino una conversacion. -/
def termina (ps : Nat → Pedido) (n : Nat) : Bool :=
  Controlador.termino (correr ps n).c

/-- Si el periferico contesto a la direccion. Vale cuando hay aviso. -/
def contestoEn (ps : Nat → Pedido) (n : Nat) : Bool := (correr ps n).c.contesto

/-- El byte que leyo el controlador. Vale cuando hay aviso de una lectura. -/
def leidoEn (ps : Nat → Pedido) (n : Nat) : BitVec 8 := (correr ps n).c.entrante

/-- El byte que tiene guardado el periferico en el tic `n`. -/
def guardadoEn (ps : Nat → Pedido) (n : Nat) : BitVec 8 := (correr ps n).p.guardado

/-- Lo que hay en el cable de reloj en el tic `n`. -/
def sclEn (ps : Nat → Pedido) (n : Nat) : Bool := sclDe (correr ps n)

/-- Lo que hay en el cable de datos en el tic `n`. -/
def sdaEn (ps : Nat → Pedido) (n : Nat) : Bool := sdaDe (correr ps n)

/-! ## Lo que tiene que pasar

Hasta aca estan las reglas: que hace cada punta en cada tic. Lo que sigue es
otra cosa. Dice **que se espera** del bus, sin mirar las reglas: que tiene que
contestar a cada pedido y que se tiene que ver en los dos cables. Es la vara
contra la que se miden las reglas (`TeoremasReglas.lean`) y la simulacion
(`Generar.lean`).
-/

/-- Lo que contesta el bus a un pedido. -/
structure Respuesta where
  /-- Alguien contesto a esa direccion. -/
  contesto : Bool
  /-- El byte leido. Vale 0 si no era una lectura o si nadie contesto. -/
  leido : BitVec 8
  deriving DecidableEq

/-- **El modelo.** Lo que tiene que pasar con un pedido si el periferico tiene
    guardado el byte `g`. Devuelve la respuesta y el byte que queda guardado.

    - Direccion equivocada: nadie contesta y no cambia nada.
    - Lectura: contesta, devuelve `g` y no cambia nada.
    - Escritura: contesta y queda guardado el dato del pedido. -/
def modelo (g : BitVec 8) (p : Pedido) : Respuesta × BitVec 8 :=
  if p.direccion == direccionPropia then
    if p.leer then ({ contesto := true, leido := g }, g)
    else ({ contesto := true, leido := 0#8 }, p.dato)
  else ({ contesto := false, leido := 0#8 }, g)

/-- Cuantos tics dura la conversacion de un pedido: 80 si la direccion es la
    del periferico, 44 si no hay nadie. -/
def duracion (p : Pedido) : Nat :=
  if p.direccion == direccionPropia then demora else demoraSinRespuesta

/-! ### Lo que se tiene que ver en los cables -/

/-- El bit numero `j` de un byte, contando desde el mas pesado: el 0 es el
    primero que viaja. -/
def nesimo (x : BitVec 8) : Nat → Bool
  | 0 => primero x
  | j + 1 => nesimo (correr1 x) j

/-- Lo que viaja por el cable de datos en una conversacion. -/
structure Mensaje where
  /-- Los primeros 8 bits: la direccion y el sentido. -/
  cabeza : BitVec 8
  /-- Si el periferico contesta a esa direccion. -/
  contesta : Bool
  /-- Los 8 bits del dato. En una lectura los pone el periferico. -/
  cuerpo : BitVec 8
  /-- Lo que vale el cable en la segunda respuesta: 0 en una escritura (contesta
      el periferico) y 1 en una lectura (el controlador avisa que no quiere
      mas). -/
  cierre : Bool

/-- El mensaje que corresponde a un pedido, si el periferico tiene guardado `g`. -/
def mensajeDe (p : Pedido) (g : BitVec 8) : Mensaje :=
  { cabeza := p.direccion ++ unBit p.leer
    contesta := p.direccion == direccionPropia
    cuerpo := if p.leer then g else p.dato
    cierre := p.leer }

/-- Lo que vale el cable de datos en el lugar `j` de la conversacion: el 0 es
    el arranque, del 1 al 8 la direccion y el sentido, el 9 la primera
    respuesta (0 si contestan), del 10 al 17 el dato y el 18 la segunda
    respuesta. -/
def valorDe (m : Mensaje) (j : Nat) : Bool :=
  if j = 0 then false
  else if j ≤ 8 then nesimo m.cabeza (j - 1)
  else if j = 9 then !m.contesta
  else if j ≤ 17 then nesimo m.cuerpo (j - 10)
  else m.cierre

/-- **El cable de reloj** en el paso `k` de una conversacion. Al principio
    esta alto tres tics (ahi pasa el arranque) y baja. Despues, en cada lugar
    de 4 tics, esta dos tics bajo y dos alto. -/
def relojEn (k : Nat) : Bool :=
  if k < 4 then k != 3 else (k % 4 == 2 || k % 4 == 3)

/-- **El cable de datos** en el paso `k` de una conversacion que dura `dur`
    tics. Arranca en 1. Cambia un tic despues de que baja el reloj y se queda
    4 tics en el valor de cada lugar. Los tres ultimos pasos son la parada:
    0, 0 y 1. -/
def datoEn (m : Mensaje) (dur k : Nat) : Bool :=
  if k = 0 then true
  else if dur ≤ k + 3 then k + 1 == dur
  else valorDe m ((k - 1) / 4)

end I2C
