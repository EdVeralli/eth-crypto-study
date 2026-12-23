import I2C.Especificacion
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check

/-!
# Los circuitos del bus I2C

Son tres, y los tres son nuestros: lambda-hdl no trae nada de I2C.

- `controlador`: el que manda. Recibe pedidos ("escribi este dato en tal
  direccion", "lee el dato de tal direccion") y maneja los dos cables.
- `periferico`: el que responde. Mira los dos cables, y si lo llaman por su
  direccion guarda el dato que le escriben o devuelve el que tiene.
- `bus`: una caja con los dos adentro, unidos por los dos cables.

## Como se parte un cable de dos sentidos

Por el cable de datos hablan las dos puntas. En un chip eso se hace con una
pata de dos sentidos, y lambda-hdl todavia no las tiene (lo anota como
pendiente en su hoja de ruta). Entonces cada punta tiene dos patas en lugar de
una:

- `sda_suelta`, de salida: 1 si suelta el cable, 0 si tira de el;
- `sda_in`, de entrada: lo que hay en el cable.

Y la caja hace de cable: calcula el Y de las dos `sda_suelta` y se lo da a las
dos puntas por `sda_in`. Es la regla de I2C: el cable vale 1 solo si todos lo
sueltan.

Que queda afuera: los voltajes, las resistencias que mantienen los cables en 1
y las patas de dos sentidos del chip. Tambien queda afuera que en la vida real
cada punta tiene su propio reloj: aca los dos circuitos comparten uno solo.
-/

namespace I2C

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-- El controlador.

Entradas: `pedir`, `leer`, `direccion` (7 bits), `dato` (8 bits) y `sda_in`
(lo que hay en el cable de datos).
Salidas: `listo`, `termino` (dura un tic), `contesto`, `leido` (8 bits), `scl`
(el reloj del bus) y `sda_suelta`. -/
def controlador : HModule := buildModule "ControladorI2C" do
  let pedir ← inputBit "pedir"
  let leer ← inputBit "leer"
  let direccion ← inputBV "direccion" 7
  let dato ← inputBV "dato" 8
  let sdaIn ← inputBit "sda_in"
  let ocupado ← reg (ty := .bit) "ocupado" false
  let indice ← reg (ty := .bv 5) "indice" (0#5)
  let cuenta ← reg (ty := .bv 2) "cuenta" (0#2)
  let scl ← reg (ty := .bit) "scl_r" true
  let sda ← reg (ty := .bit) "sda_r" true
  let saliente ← reg (ty := .bv 8) "saliente" (0#8)
  let pendiente ← reg (ty := .bv 8) "pendiente" (0#8)
  let leyendo ← reg (ty := .bit) "leyendo" false
  let entrante ← reg (ty := .bv 8) "entrante" (0#8)
  let contesto ← reg (ty := .bit) "contesto_r" false
  -- En que tic del lugar esta: del primero (0) al cuarto (3).
  let tic0 : HExpr .bit := ocupado.val &&& (cuenta.val === .litBV (0#2))
  let tic1 : HExpr .bit := ocupado.val &&& (cuenta.val === .litBV (1#2))
  let tic2 : HExpr .bit := ocupado.val &&& (cuenta.val === .litBV (2#2))
  let tic3 : HExpr .bit := ocupado.val &&& (cuenta.val === .litBV (3#2))
  -- En que lugar de la conversacion esta.
  let esArranque : HExpr .bit := indice.val === .litBV (0#5)
  let enNueve : HExpr .bit := indice.val === .litBV (9#5)
  let esRespuesta : HExpr .bit := enNueve ||| (indice.val === .litBV (18#5))
  let esParada : HExpr .bit := indice.val === .litBV (19#5)
  let esDato : HExpr .bit :=
    HExpr.bvUlt (.litBV (9#5)) indice.val &&& HExpr.bvUlt indice.val (.litBV (18#5))
  -- El bit de arriba de lo que esta mandando.
  let primerBit : HExpr .bit := HExpr.bvSlice saliente.val 7 1 === .litBV (1#1)
  -- Regla 1: libre y con un pedido. Lo toma.
  whenRule "tomar" (~~~ocupado.val &&& pedir) do
    ocupado <== .litBit true
    indice <== .litBV (0#5)
    cuenta <== .litBV (0#2)
    saliente <== HExpr.bvCat direccion (HExpr.bitToBV1 leer)
    pendiente <== dato
    leyendo <== leer
    entrante <== .litBV (0#8)
    contesto <== .litBit false
  -- Regla 2: mientras esta ocupado, cuenta los tics de cada lugar.
  whenRule "contar" ocupado.val do
    cuenta <== cuenta.val + .litBV (1#2)
  -- Primer tic del lugar: que hacer con el cable de datos.
  whenRule "bajar_dato" (tic0 &&& (esArranque ||| esParada)) do
    sda <== .litBit false
  whenRule "soltar_dato" (tic0 &&& esRespuesta) do
    sda <== .litBit true
    saliente <== pendiente.val
  whenRule "poner_bit" (tic0 &&& ~~~(esArranque ||| esParada) &&& ~~~esRespuesta) do
    sda <== (leyendo.val &&& esDato) ||| primerBit
    saliente <== HExpr.bvCat (HExpr.bvSlice saliente.val 0 7) (.litBV (0#1))
  -- Segundo tic: sube el reloj.
  whenRule "subir_reloj" tic1 do
    scl <== .litBit true
  -- Tercer tic, con el reloj alto: mirar el cable.
  whenRule "empezar" (tic2 &&& esArranque) do
    scl <== .litBit false
  whenRule "mirar_respuesta" (tic2 &&& enNueve) do
    contesto <== ~~~sdaIn
  whenRule "subir_dato" (tic2 &&& esParada) do
    sda <== .litBit true
  whenRule "mirar_bit" (tic2 &&& leyendo.val &&& esDato) do
    entrante <== HExpr.bvCat (HExpr.bvSlice entrante.val 0 7) (HExpr.bitToBV1 sdaIn)
  -- Cuarto tic: pasar al lugar que sigue.
  whenRule "terminar" (tic3 &&& esParada) do
    ocupado <== .litBit false
  whenRule "cortar" (tic3 &&& ~~~esParada &&& (enNueve &&& ~~~contesto.val)) do
    indice <== .litBV (19#5)
    scl <== .litBit false
  whenRule "avanzar" (tic3 &&& ~~~esParada &&& ~~~(enNueve &&& ~~~contesto.val)) do
    indice <== indice.val + .litBV (1#5)
    scl <== .litBit false
  output "listo" (~~~ocupado.val)
  output "termino" (tic3 &&& esParada)
  output "contesto" contesto.val
  output "leido" entrante.val
  output "scl" scl.val
  output "sda_suelta" sda.val
  -- Dos cosas que le pedimos al controlador solo, para revisar con Z3.
  assertProp "indice_en_rango" (HExpr.bvUle indice.val (.litBV (19#5)))
    "el controlador se paso de los 20 lugares de una conversacion"
  assertProp "libre_suelta_todo" (ocupado.val ||| (scl.val &&& sda.val))
    "el controlador esta libre y no solto los dos cables"
  -- Dos afirmaciones de apoyo. Solas no interesan. Estan porque sin ellas Z3
  -- no puede mostrar que la de arriba vale para siempre: dicen que, cuando
  -- llega al final de la parada, el controlador ya solto los dos cables.
  assertProp "parada_con_reloj_alto"
    (~~~(ocupado.val &&& esParada &&& HExpr.bvUle (.litBV (2#2)) cuenta.val) ||| scl.val)
    "en la parada, pasado el segundo tic, el reloj no esta alto"
  assertProp "parada_con_dato_suelto" (~~~(tic3 &&& esParada) ||| sda.val)
    "en el ultimo tic de la parada el dato no esta suelto"
  -- Y que el caso interesante se alcanza de verdad: llega a terminar.
  coverProp "termina" (tic3 &&& esParada) "el controlador llega a terminar una conversacion"

/-- El periferico. Su direccion es `direccionPropia` (0x50).

Entradas: `scl` y `sda_in`, lo que hay en los dos cables.
Salidas: `sda_suelta`, `guardado` (el byte que tiene) y `atendiendo`. -/
def periferico : HModule := buildModule "PerifericoI2C" do
  let scl ← inputBit "scl"
  let sdaIn ← inputBit "sda_in"
  let sclAntes ← reg (ty := .bit) "scl_antes" true
  let sdaAntes ← reg (ty := .bit) "sda_antes" true
  let fase ← reg (ty := .bv 3) "fase" (0#3)
  let cuenta ← reg (ty := .bv 4) "cuenta" (0#4)
  let armado ← reg (ty := .bv 8) "armado" (0#8)
  let guardado ← reg (ty := .bv 8) "guardado_r" (0#8)
  let sda ← reg (ty := .bit) "sda_r" true
  -- Las cuatro cosas de las que se entera comparando con el tic anterior.
  let arranque : HExpr .bit := sclAntes.val &&& scl &&& sdaAntes.val &&& ~~~sdaIn
  let parada : HExpr .bit := sclAntes.val &&& scl &&& ~~~sdaAntes.val &&& sdaIn
  let sube : HExpr .bit := ~~~sclAntes.val &&& scl
  let baja : HExpr .bit := sclAntes.val &&& ~~~scl
  -- En que anda.
  let enFase (k : BitVec 3) : HExpr .bit := fase.val === .litBV k
  let ocho : HExpr .bit := cuenta.val === .litBV (8#4)
  let esParaMi : HExpr .bit := HExpr.bvSlice armado.val 1 7 === .litBV direccionPropia
  let pidenLeer : HExpr .bit := HExpr.bvSlice armado.val 0 1 === .litBV (1#1)
  -- Regla 1: en cada tic anota lo que hay en los dos cables, para comparar.
  alwaysRule "recordar" do
    sclAntes <== scl
    sdaAntes <== sdaIn
  -- Regla 2: arranque. Empieza a escuchar una direccion.
  whenRule "arranque" arranque do
    fase <== .litBV (1#3)
    cuenta <== .litBV (0#4)
    armado <== .litBV (0#8)
    sda <== .litBit true
  -- Regla 3: parada. Vuelve al reposo.
  whenRule "parada" parada do
    fase <== .litBV (0#3)
    sda <== .litBit true
  -- Regla 4: subio el reloj y esta recibiendo. Toma el bit del cable.
  whenRule "tomar_bit" (sube &&& (enFase (1#3) ||| enFase (3#3))) do
    armado <== HExpr.bvCat (HExpr.bvSlice armado.val 0 7) (HExpr.bitToBV1 sdaIn)
    cuenta <== cuenta.val + .litBV (1#4)
  -- Las demas reglas son para cuando baja el reloj.
  -- Regla 5: llegaron los 8 bits de direccion y es para el. Contesta.
  whenRule "contestar" (baja &&& enFase (1#3) &&& ocho &&& esParaMi) do
    fase <== .litBV (2#3)
    sda <== .litBit false
  -- Regla 6: llegaron y no es para el. Al reposo, sin tocar el cable.
  whenRule "ignorar" (baja &&& enFase (1#3) &&& ocho &&& ~~~esParaMi) do
    fase <== .litBV (0#3)
  -- Regla 7: termino su respuesta y le piden su dato. Pone el primer bit.
  whenRule "empezar_a_mandar" (baja &&& enFase (2#3) &&& pidenLeer) do
    fase <== .litBV (5#3)
    cuenta <== .litBV (1#4)
    sda <== HExpr.bvSlice guardado.val 7 1 === .litBV (1#1)
    armado <== HExpr.bvCat (HExpr.bvSlice guardado.val 0 7) (.litBV (0#1))
  -- Regla 8: termino su respuesta y le van a escribir. Suelta y escucha.
  whenRule "empezar_a_recibir" (baja &&& enFase (2#3) &&& ~~~pidenLeer) do
    fase <== .litBV (3#3)
    cuenta <== .litBV (0#4)
    armado <== .litBV (0#8)
    sda <== .litBit true
  -- Regla 9: llegaron los 8 bits del dato. Lo guarda y contesta.
  whenRule "guardar" (baja &&& enFase (3#3) &&& ocho) do
    fase <== .litBV (4#3)
    guardado <== armado.val
    sda <== .litBit false
  -- Regla 10: termino su segunda respuesta. Suelta y vuelve al reposo.
  whenRule "soltar" (baja &&& enFase (4#3)) do
    fase <== .litBV (0#3)
    sda <== .litBit true
  -- Regla 11: ya mando sus 8 bits. Suelta y vuelve al reposo.
  whenRule "terminar_de_mandar" (baja &&& enFase (5#3) &&& ocho) do
    fase <== .litBV (0#3)
    sda <== .litBit true
  -- Regla 12: mandando su dato. Pone el bit que sigue.
  whenRule "mandar_bit" (baja &&& enFase (5#3) &&& ~~~ocho) do
    cuenta <== cuenta.val + .litBV (1#4)
    sda <== HExpr.bvSlice armado.val 7 1 === .litBV (1#1)
    armado <== HExpr.bvCat (HExpr.bvSlice armado.val 0 7) (.litBV (0#1))
  output "sda_suelta" sda.val
  output "guardado" guardado.val
  output "atendiendo" (~~~(fase.val === .litBV (0#3)))
  -- Tres cosas que le pedimos al periferico solo, para revisar con Z3.
  assertProp "fase_en_rango" (HExpr.bvUle fase.val (.litBV (5#3)))
    "el periferico quedo en una fase que no existe"
  assertProp "cuenta_en_rango" (HExpr.bvUle cuenta.val (.litBV (8#4)))
    "el periferico conto mas de 8 bits en un byte"
  -- Solo tira del cable de datos cuando le toca: al contestar (fases 2 y 4) y
  -- al mandar su dato (fase 5). En reposo y mientras recibe, lo suelta.
  assertProp "solo_tira_cuando_le_toca"
    (~~~(enFase (0#3) ||| enFase (1#3) ||| enFase (3#3)) ||| sda.val)
    "el periferico tira del cable de datos cuando no le toca"
  -- Una afirmacion de apoyo, para que Z3 pueda mostrar que la cuenta no se
  -- pasa: con los 8 bits ya recibidos, el reloj esta alto.
  assertProp "ocho_con_reloj_alto"
    (~~~((enFase (1#3) ||| enFase (3#3)) &&& ocho) ||| sclAntes.val)
    "el periferico ya recibio 8 bits y el reloj no esta alto"
  -- Y que el caso interesante se alcanza de verdad: llega a guardar un dato.
  coverProp "guarda_un_dato" (enFase (4#3)) "el periferico llega a guardar un dato"

/-- El bus: un controlador y un periferico unidos por los dos cables.

Entradas: `pedir`, `leer`, `direccion` y `dato`, que van al controlador.
Salidas: `listo`, `termino`, `contesto` y `leido`, que vienen del controlador;
`scl` y `sda`, los dos cables, para mirarlos; `suelta_c` y `suelta_p`, lo que
hace cada punta con el cable de datos; y `guardado`, el byte del periferico.

Tiene ademas dos registros testigo. No hacen falta para que el bus funcione:
estan para poder escribir adentro del circuito lo que le pedimos, "una lectura
devuelve lo ultimo que se escribio", y que lo revise Z3.

- `anotado` guarda el ultimo dato que se mando a escribir a la direccion del
  periferico.
- `era_lectura` guarda el sentido del ultimo pedido tomado. -/
def bus : HModule := buildModule "BusI2C" do
  let pedir ← inputBit "pedir"
  let leer ← inputBit "leer"
  let direccion ← inputBV "direccion" 7
  let dato ← inputBV "dato" 8
  let anotado ← reg (ty := .bv 8) "anotado" (0#8)
  let eraLectura ← reg (ty := .bit) "era_lectura" false
  -- El cable de datos. Es el Y de lo que hace cada punta: vale 1 solo si las
  -- dos lo sueltan. Los dos nombres estan escritos a mano porque el cable va
  -- y viene: cuando se declara el controlador, el periferico todavia no
  -- existe. `Check.checkDesign` revisa despues que los nombres sean reales.
  let sueltaC : HExpr .bit := .ref .bit "u_c_sda_suelta"
  let sueltaP : HExpr .bit := .ref .bit "u_p_sda_suelta"
  let sda : HExpr .bit := sueltaC &&& sueltaP
  let uC ← submodTyped "u_c" controlador [
    SubInputWire.bind controlador "pedir" pedir,
    SubInputWire.bind controlador "leer" leer,
    SubInputWire.bind controlador "direccion" direccion,
    SubInputWire.bind controlador "dato" dato,
    SubInputWire.bind controlador "sda_in" sda ]
  let listo := uC.out "listo" .bit
  let termino := uC.out "termino" .bit
  let contesto := uC.out "contesto" .bit
  let leido := uC.out "leido" (.bv 8)
  let scl := uC.out "scl" .bit
  let uP ← submodTyped "u_p" periferico [
    SubInputWire.bind periferico "scl" scl,
    SubInputWire.bind periferico "sda_in" sda ]
  let guardado := uP.out "guardado" (.bv 8)
  -- Los testigos: que se pidio la ultima vez.
  whenRule "anotar_sentido" (pedir &&& listo) do
    eraLectura <== leer
  whenRule "anotar_dato" (pedir &&& listo &&& ~~~leer &&& (direccion === .litBV direccionPropia)) do
    anotado <== dato
  output "listo" listo
  output "termino" termino
  output "contesto" contesto
  output "leido" leido
  output "scl" scl
  output "sda" sda
  output "suelta_c" (uC.out "sda_suelta" .bit)
  output "suelta_p" (uP.out "sda_suelta" .bit)
  output "guardado" guardado
  assertProp "habla_uno_solo" (sueltaC ||| sueltaP)
    "las dos puntas tiraron del cable de datos a la vez"
  assertProp "se_lee_lo_escrito"
    (~~~(termino &&& contesto &&& eraLectura.val) ||| (leido === anotado.val))
    "una lectura devolvio algo distinto de lo ultimo que se escribio"
  coverProp "termina_una_lectura" (termino &&& contesto &&& eraLectura.val)
    "el bus llega a terminar una lectura contestada"

/-- El bus completo como diseno: la caja y los dos circuitos de adentro. -/
def disenioBus : HDesign :=
  { top := "BusI2C", modules := [bus, controlador, periferico] }

/-- El controlador solo. -/
def disenioControlador : HDesign := { top := "ControladorI2C", modules := [controlador] }

/-- El periferico solo. -/
def disenioPeriferico : HDesign := { top := "PerifericoI2C", modules := [periferico] }

end I2C
