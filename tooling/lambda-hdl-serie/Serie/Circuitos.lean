import Serie.Especificacion
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check
import LambdaHDL.Protocols.Peripherals

/-!
# Los circuitos del enlace serie

Son tres:

- `transmisor`: el que ya trae lambda-hdl (`Protocols.Peripherals.uartTx`), tal
  cual, con 4 tics por bit. No le cambiamos nada.
- `receptor`: el que faltaba. Lo escribimos aca con las mismas piezas de
  lambda-hdl: registros y reglas atomicas con guarda.
- `enlace`: una caja que tiene adentro un transmisor y un receptor, con la
  salida `tx_out` del primero enchufada a la entrada `rx` del segundo.

Que queda afuera: los voltajes del cable, el conector y el cristal del reloj.
Eso es electricidad, y lambda-hdl describe solo la logica, en ceros y unos.
Tambien queda afuera que en la vida real cada punta tiene su propio reloj:
aca los dos circuitos comparten uno solo.
-/

namespace Serie

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-- El transmisor de lambda-hdl, sin tocar: modulo `UARTTx`, 4 tics por bit. -/
def transmisor : HModule := LambdaHDL.Protocols.Peripherals.uartTx "UARTTx" 4

/-- El receptor. Una entrada de un bit (`rx`, la linea) y tres salidas:
    `llego` (un bit, dura un tic), `dato` (el byte) y `ocupado`. -/
def receptor : HModule := buildModule "ReceptorSerie" do
  let rx ← inputBit "rx"
  let recibiendo ← reg (ty := .bit) "recibiendo" false
  let cuenta ← reg (ty := .bv 2) "cuenta" (0#2)
  let indice ← reg (ty := .bv 4) "indice" (0#4)
  let armado ← reg (ty := .bv 8) "armado" (0#8)
  let aviso ← reg (ty := .bit) "aviso" false
  -- Tres preguntas que se repiten en las reglas.
  -- "Toca mirar la linea": recibiendo, y es el tercer tic del bit.
  let mirar : HExpr .bit := recibiendo.val &&& (cuenta.val === .litBV (3#2))
  let enArranque : HExpr .bit := indice.val === .litBV (0#4)
  let faltanDatos : HExpr .bit := .bvUlt indice.val (.litBV (9#4))
  -- Regla 1: en reposo, si la linea baja puede ser un arranque: a contar tics.
  whenRule "arrancar" (~~~recibiendo.val &&& ~~~rx) do
    recibiendo <== .litBit true
    cuenta <== .litBV (2#2)
    indice <== .litBV (0#4)
  -- Regla 2: mientras recibe, el contador de tics avanza (de 3 vuelve a 0).
  whenRule "contar" recibiendo.val do
    cuenta <== cuenta.val + .litBV (1#2)
  -- Regla 3: tercer tic del arranque y la linea ya esta en 1: era ruido.
  whenRule "descartar" (mirar &&& enArranque &&& rx) do
    recibiendo <== .litBit false
  -- Regla 4: tercer tic del arranque y la linea sigue en 0: es una trama.
  whenRule "confirmar" (mirar &&& enArranque &&& ~~~rx) do
    indice <== .litBV (1#4)
  -- Regla 5: tercer tic de un bit de datos: entra por arriba y los demas bajan.
  whenRule "tomar_bit" (mirar &&& ~~~enArranque &&& faltanDatos) do
    armado <== HExpr.bvCat (HExpr.bitToBV1 rx) (HExpr.bvSlice armado.val 1 7)
    indice <== indice.val + .litBV (1#4)
  -- Regla 6: tercer tic de la parada y vale 1: trama buena. Avisa.
  whenRule "entregar" (mirar &&& ~~~faltanDatos &&& rx) do
    aviso <== .litBit true
    recibiendo <== .litBit false
    indice <== .litBV (0#4)
  -- Regla 7: la parada vale 0: trama mala. Se tira lo armado.
  whenRule "abandonar" (mirar &&& ~~~faltanDatos &&& ~~~rx) do
    recibiendo <== .litBit false
    indice <== .litBV (0#4)
    armado <== .litBV (0#8)
  -- Regla 8: el aviso dura un tic. Al bajarlo se limpia el byte.
  whenRule "bajar" (~~~recibiendo.val &&& aviso.val) do
    aviso <== .litBit false
    armado <== .litBV (0#8)
  output "llego" aviso.val
  output "dato" armado.val
  output "ocupado" recibiendo.val
  -- Dos cosas que le pedimos al receptor solo, para revisar con Z3.
  assertProp "indice_en_rango" (HExpr.bvUle indice.val (.litBV (9#4)))
    "el receptor conto mas de 10 bits en una trama"
  assertProp "aviso_en_reposo" (~~~aviso.val ||| ~~~recibiendo.val)
    "el receptor aviso un byte mientras recibia otro"
  -- Y que el caso interesante se alcanza de verdad: llega a avisar.
  coverProp "llega_un_byte" aviso.val "el receptor llega a avisar un byte"

/-- El enlace: un transmisor y un receptor conectados por la linea.

Entradas: `enviar` (un bit) y `dato` (el byte a mandar).
Salidas: `listo` (el transmisor puede tomar otro byte), `linea` (el cable, para
mirarlo), `llego` (un bit, dura un tic) y `recibido` (el byte que llego).

Tiene ademas un registro testigo, `anotado`, que guarda el ultimo byte que el
transmisor tomo. No hace falta para que el enlace funcione: esta para poder
escribir adentro del circuito lo que le pedimos, "si llega algo, es lo que se
mando", y que lo revise Z3. -/
def enlace : HModule := buildModule "EnlaceSerie" do
  let enviar ← inputBit "enviar"
  let dato ← inputBV "dato" 8
  let anotado ← reg (ty := .bv 8) "anotado" (0#8)
  let uTx ← submodTyped "u_tx" transmisor [
    SubInputWire.bind transmisor "tx_valid" enviar,
    SubInputWire.bind transmisor "tx_data" dato ]
  let listo := uTx.out "tx_ready" .bit
  let linea := uTx.out "tx_out" .bit
  let uRx ← submodTyped "u_rx" receptor [
    SubInputWire.bind receptor "rx" linea ]
  let llego := uRx.out "llego" .bit
  let recibido := uRx.out "dato" (.bv 8)
  -- Cuando el transmisor toma un byte, el testigo lo anota.
  whenRule "anotar" (enviar &&& listo) do
    anotado <== dato
  output "listo" listo
  output "linea" linea
  output "llego" llego
  output "recibido" recibido
  assertProp "llega_lo_que_se_mando" (~~~llego ||| (recibido === anotado.val))
    "llego un byte distinto del que se mando"
  coverProp "llega_un_byte" llego "al enlace le llega a llegar un byte"

/-- El enlace completo como diseno: la caja y los dos circuitos de adentro. -/
def disenioEnlace : HDesign :=
  { top := "EnlaceSerie", modules := [enlace, transmisor, receptor] }

/-- El transmisor solo. -/
def disenioTransmisor : HDesign := { top := "UARTTx", modules := [transmisor] }

/-- El receptor solo. -/
def disenioReceptor : HDesign := { top := "ReceptorSerie", modules := [receptor] }

end Serie
