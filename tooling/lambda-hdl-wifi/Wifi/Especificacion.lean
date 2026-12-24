/-!
# Una trama WiFi: las reglas, en Lean puro

Aca no hay circuitos. Estan las reglas de la parte digital de mandar una trama
por WiFi (norma IEEE 802.11, la variante OFDM: 802.11a/g), escritas como
funciones comunes de Lean. Son la vara contra la que se miden los circuitos.

Una palabra antes: un **tic** es un golpe del reloj del circuito. Aca viaja un
bit por tic.

## Que hace el WiFi con una trama antes de mandarla

Una **trama** es el paquete de datos que se manda de una vez. Antes de salir
al aire se le hacen dos cosas:

1. **Se le agrega un control de errores.** Son 32 bits que se calculan a
   partir de todos los bits de la trama y viajan al final. La norma los llama
   FCS y la cuenta es un CRC-32. El que recibe repite la cuenta: si no le da,
   algun bit llego cambiado y la trama se tira.

2. **Se mezclan los bits.** Cada bit se da vuelta o no segun una secuencia que
   parece al azar. Sirve para que no salgan largas tiras de ceros o de unos,
   que a la radio le hacen mal. La secuencia la produce un registro de 7 bits
   (el "mezclador"; en ingles, scrambler). Su valor de arranque es la
   **semilla** y cambia en cada trama.

El que recibe tiene que desmezclar, y para eso necesita la semilla. No se la
mandan aparte: la deduce. Antes de la trama van 16 bits en cero (la norma los
llama campo SERVICE; aca, "el arranque"). Un cero mezclado deja a la vista el
bit de la secuencia, asi que con los primeros 7 el receptor arma la semilla.
Los otros 9 estan reservados y no se usan.

Lo que sale al aire, en orden:

    arranque (16 bits en cero) | la trama (n bits) | el control (32 bits)
    \____________________ todo mezclado ________________________________/

## Que queda afuera

La radio (antena, modulacion, frecuencias), el preambulo y el encabezado que
dice el largo y la velocidad, y el codigo que corrige errores. Tambien las
reglas de la conversacion (quien habla, cuando se contesta, cuando se repite).
Esta todo dicho en el README.
-/

namespace Wifi

/-! ## El mezclador

Un registro de 7 bits. La norma los llama x1 a x7; aca x1 es el bit 0 y x7 el
bit 6. En cada tic sale `x7 xor x4`, y ese mismo bit vuelve a entrar por x1
mientras los demas se corren un lugar. -/

/-- El bit `i` de un registro de 7 bits. -/
def bitEn (m : BitVec 7) (i : Nat) : Bool := BitVec.extractLsb' i 1 m == 1#1

/-- Lo que sale del mezclador en este tic: `x7 xor x4`. Con este bit se da
    vuelta (o no) el bit que se esta mandando. -/
def saleMezcla (m : BitVec 7) : Bool := bitEn m 6 != bitEn m 3

/-- Entra un bit por abajo: los demas suben un lugar y el de arriba se pierde. -/
def entra (m : BitVec 7) (b : Bool) : BitVec 7 := (m <<< 1) ||| (if b then 1#7 else 0#7)

/-- Un tic del mezclador andando solo: entra el mismo bit que sale. -/
def avanza (m : BitVec 7) : BitVec 7 := entra m (saleMezcla m)

/-- El mezclador despues de `k` tics. -/
def avanzaN : Nat → BitVec 7 → BitVec 7
  | 0, m => m
  | k + 1, m => avanza (avanzaN k m)

/-- El bit numero `j` de la secuencia que produce la semilla `sem`. -/
def secuencia (sem : BitVec 7) (j : Nat) : Bool := saleMezcla (avanzaN j sem)

/-! ## El control de errores (FCS)

Es el CRC-32 de siempre (el mismo de Ethernet y de los archivos zip). Se lleva
un registro de 32 bits que arranca con todos unos. Por cada bit de la trama se
corre un lugar y, segun el bit, se le aplica o no un numero fijo, el
"polinomio". Al final se mandan los 32 bits del registro, negados. -/

/-- El numero fijo del CRC-32, en el orden de bits en que se usa aca. Es el
    polinomio de la norma, 0x04C11DB7, leido al reves. -/
def polinomio : BitVec 32 := 0xEDB88320#32

/-- Lo que queda en el registro del que recibe cuando la trama y su control
    llegaron bien. Es siempre este numero, sea cual sea la trama. (La norma lo
    da leido al reves: 0xC704DD7B.) -/
def residuo : BitVec 32 := 0xDEBB20E3#32

/-- El bit de mas abajo del registro. -/
def impar (a : BitVec 32) : Bool := BitVec.extractLsb' 0 1 a == 1#1

/-- Un paso del CRC-32: pasa un bit `b` por el registro `a`. -/
def pasoCrc (a : BitVec 32) (b : Bool) : BitVec 32 :=
  (a >>> 1) ^^^ (if (impar a != b) then polinomio else 0#32)

/-- El registro del CRC despues de pasar los primeros `k` bits de `g`. -/
def crcHasta (g : Nat → Bool) : Nat → BitVec 32
  | 0 => 0xFFFFFFFF#32
  | k + 1 => pasoCrc (crcHasta g k) (g k)

/-- El bit `i` del control, si el registro quedo en `c`: su bit `i`, negado. -/
def bitFcs (c : BitVec 32) (i : Nat) : Bool := !(impar (c >>> i))

/-- La trama con su control: los `n` bits de `d` y despues los 32 del control. -/
def conFcs (d : Nat → Bool) (n : Nat) : Nat → Bool :=
  fun k => if k < n then d k else bitFcs (crcHasta d n) (k - n)

/-- Todo lo que el emisor quiere mandar, antes de mezclar: 16 ceros de
    arranque, la trama y el control. -/
def campo (d : Nat → Bool) (n : Nat) : Nat → Bool :=
  fun j => if j < 16 then false else conFcs d n (j - 16)

/-! ## El emisor -/

namespace Emisor

/-- La memoria del emisor.
    - `fase`: 0 = en reposo, 1 = mandando el arranque, 2 = mandando la trama,
      3 = mandando el control.
    - `cuenta`: cuenta los 16 bits del arranque y los 32 del control.
    - `mezcla`: el registro del mezclador.
    - `crc`: el registro del control de errores. -/
structure Estado where
  fase : BitVec 2
  cuenta : BitVec 5
  mezcla : BitVec 7
  crc : BitVec 32
deriving DecidableEq

/-- Recien encendido: en reposo. -/
def inicial : Estado := { fase := 0#2, cuenta := 0#5, mezcla := 0#7, crc := 0xFFFFFFFF#32 }

/-- Hay senal en el aire: el emisor esta mandando. -/
def activo (s : Estado) : Bool := !(s.fase == 0#2)

/-- Esta en la parte de la trama: en este tic toma un bit de `dato`, o termina
    si `enviar` bajo. -/
def pide (s : Estado) : Bool := s.fase == 2#2

/-- El bit que quiere mandar en este tic, antes de mezclarlo: un cero del
    arranque, un bit de la trama o un bit del control. -/
def claro (s : Estado) (enviar dato : Bool) : Bool :=
  if s.fase == 1#2 then false
  else if (s.fase == 2#2 && enviar) then dato
  else !(impar s.crc)

/-- Lo que pone en el aire: el bit de arriba, mezclado. En reposo, nada (0). -/
def mezclado (s : Estado) (enviar dato : Bool) : Bool :=
  activo s && (claro s enviar dato != saleMezcla s.mezcla)

/-- Como queda el emisor despues de un tic.
    - En reposo, si le piden `enviar`: carga la semilla, pone el control en
      todos unos y pasa al arranque.
    - En el arranque: manda 16 ceros (mezclados) y pasa a la trama.
    - En la trama: mientras `enviar` siga en 1, toma un bit de `dato` por tic
      y lo pasa por el control. Cuando `enviar` baja, en ese mismo tic manda
      el primer bit del control.
    - En el control: manda los 32 bits y vuelve al reposo.
    El mezclador avanza en todos los tics en que hay senal. -/
def siguiente (s : Estado) (enviar : Bool) (semilla : BitVec 7) (dato : Bool) : Estado :=
  if s.fase = 0#2 then
    if enviar then { fase := 1#2, cuenta := 0#5, mezcla := semilla, crc := 0xFFFFFFFF#32 }
    else s
  else if s.fase = 1#2 then
    { s with fase := if s.cuenta = 15#5 then 2#2 else 1#2,
             cuenta := s.cuenta + 1#5, mezcla := avanza s.mezcla }
  else if s.fase = 2#2 then
    if enviar then { s with mezcla := avanza s.mezcla, crc := pasoCrc s.crc dato }
    else { fase := 3#2, cuenta := 1#5, mezcla := avanza s.mezcla, crc := s.crc >>> 1 }
  else
    { fase := if s.cuenta = 31#5 then 0#2 else 3#2, cuenta := s.cuenta + 1#5,
      mezcla := avanza s.mezcla, crc := s.crc >>> 1 }

end Emisor

/-! ## El receptor -/

namespace Receptor

/-- La memoria del receptor.
    - `cuenta`: cuantos bits lleva recibidos de esta trama, hasta 16.
    - `mezcla`: su propio registro del mezclador. -/
structure Estado where
  cuenta : BitVec 5
  mezcla : BitVec 7
deriving DecidableEq

/-- Recien encendido. -/
def inicial : Estado := { cuenta := 0#5, mezcla := 0#7 }

/-- Todavia no llego a la trama: le pide al verificador que se ponga en cero. -/
def limpiar (s : Estado) : Bool := s.cuenta.ult 16#5

/-- En este tic entrega un bit de la trama (o del control). -/
def sale (s : Estado) (activo : Bool) : Bool := activo && !(s.cuenta.ult 16#5)

/-- El bit que entrega: el que llego por el aire, desmezclado. -/
def claro (s : Estado) (llega : Bool) : Bool := llega != saleMezcla s.mezcla

/-- La senal se corto despues de una trama: es el momento del veredicto. -/
def termino (s : Estado) (activo : Bool) : Bool := !activo && !(s.cuenta.ult 16#5)

/-- Como queda el receptor despues de un tic.
    - Sin senal: vuelve a cero la cuenta.
    - Los primeros 7 bits: los guarda tal cual en su mezclador. Como lo que se
      mando son ceros mezclados, esos 7 bits son la semilla ya avanzada.
    - Los 9 siguientes (reservados): solo deja avanzar su mezclador.
    - Desde ahi: entrega cada bit desmezclado y deja avanzar su mezclador. -/
def siguiente (s : Estado) (activo llega : Bool) : Estado :=
  if activo then
    if s.cuenta.ult 7#5 then { cuenta := s.cuenta + 1#5, mezcla := entra s.mezcla llega }
    else if s.cuenta.ult 16#5 then { cuenta := s.cuenta + 1#5, mezcla := avanza s.mezcla }
    else { s with mezcla := avanza s.mezcla }
  else { s with cuenta := 0#5 }

end Receptor

/-! ## Los dos, con el aire en el medio -/

/-- Lo que se le da de afuera al aparato en un tic.
    - `enviar`: en 1 mientras dure la trama.
    - `semilla`: la semilla del mezclador para esta trama. Se lee al empezar.
    - `dato`: el bit de la trama de este tic.
    - `ruido`: si esta en 1, el aire da vuelta el bit de este tic. -/
structure Entrada where
  enviar : Bool
  semilla : BitVec 7
  dato : Bool
  ruido : Bool

/-- No se pide nada y no hay ruido. -/
def nada : Entrada := { enviar := false, semilla := 0#7, dato := false, ruido := false }

/-- La memoria del emisor y la del receptor. -/
structure Estado where
  tx : Emisor.Estado
  rx : Receptor.Estado
deriving DecidableEq

/-- Recien encendidos. -/
def inicial : Estado := { tx := Emisor.inicial, rx := Receptor.inicial }

/-- **El aire.** Lo que le llega al receptor: el bit que puso el emisor, dado
    vuelta si en este tic hay ruido. -/
def bitRecibido (s : Estado) (e : Entrada) : Bool :=
  Emisor.mezclado s.tx e.enviar e.dato != e.ruido

/-- Un tic de los dos juntos. -/
def siguiente (s : Estado) (e : Entrada) : Estado :=
  { tx := Emisor.siguiente s.tx e.enviar e.semilla e.dato,
    rx := Receptor.siguiente s.rx (Emisor.activo s.tx) (bitRecibido s e) }

/-- Los dos despues de `n` tics, si en el tic `i` se les da `es i`. -/
def correr (es : Nat → Entrada) : Nat → Estado
  | 0 => inicial
  | n + 1 => siguiente (correr es n) (es n)

/-! ### Lo que se ve desde afuera en el tic `n` -/

/-- Hay senal en el aire. -/
def activoEn (es : Nat → Entrada) (n : Nat) : Bool := Emisor.activo (correr es n).tx

/-- El emisor esta tomando bits de la trama. -/
def pideEn (es : Nat → Entrada) (n : Nat) : Bool := Emisor.pide (correr es n).tx

/-- El bit que el emisor quiere mandar, antes de mezclarlo. -/
def claroEn (es : Nat → Entrada) (n : Nat) : Bool :=
  Emisor.claro (correr es n).tx (es n).enviar (es n).dato

/-- El bit que el emisor pone en el aire (ya mezclado, antes del ruido). -/
def aireEn (es : Nat → Entrada) (n : Nat) : Bool :=
  Emisor.mezclado (correr es n).tx (es n).enviar (es n).dato

/-- El receptor entrega un bit. -/
def saleEn (es : Nat → Entrada) (n : Nat) : Bool :=
  Receptor.sale (correr es n).rx (activoEn es n)

/-- El bit que entrega el receptor. -/
def recibidoEn (es : Nat → Entrada) (n : Nat) : Bool :=
  Receptor.claro (correr es n).rx (bitRecibido (correr es n) (es n))

/-- El receptor avisa que la trama termino. -/
def terminoEn (es : Nat → Entrada) (n : Nat) : Bool :=
  Receptor.termino (correr es n).rx (activoEn es n)

/-- El receptor le pide al verificador que se ponga en cero. -/
def limpiarEn (es : Nat → Entrada) (n : Nat) : Bool := Receptor.limpiar (correr es n).rx

/-! ## Bytes y bits

En WiFi cada byte (la norma dice "octeto") viaja empezando por su bit menos
pesado. -/

/-- El bit numero `k` de una lista de bytes, en el orden en que viaja. -/
def bitsDe (bytes : List (BitVec 8)) : Nat → Bool :=
  fun k => (bytes.getD (k / 8) 0#8).getLsbD (k % 8)

/-- El control de una lista de bytes, como un numero de 32 bits. Sus 4 bytes
    viajan del menos pesado al mas pesado. Es el mismo numero que da la
    funcion `crc32` de cualquier biblioteca. -/
def fcsDe (bytes : List (BitVec 8)) : BitVec 32 :=
  ~~~(crcHasta (bitsDe bytes) (8 * bytes.length))

end Wifi
