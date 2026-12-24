import Wifi.Especificacion
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check
import LambdaHDL.Protocols.Streaming

/-!
# Los circuitos de la trama WiFi

Son cuatro:

- `emisor`: nuestro. Le agrega a la trama el arranque y el control de errores,
  y mezcla todo antes de ponerlo en el aire.
- `receptor`: nuestro. Deduce la semilla, desmezcla y entrega los bits.
- `verificador`: el de lambda-hdl (`Protocols.Streaming.foldChecker`), tal
  cual. Es una pieza generica: va acumulando una cuenta sobre los bits que le
  pasan y dice si el resultado es el esperado. Aca la cuenta es el CRC-32, y
  con eso revisa el control de errores de lo que llego.
- `caja`: tiene adentro a los tres, con el aire entre el emisor y el receptor.
  El aire tiene una entrada, `ruido`, para dar vuelta bits a proposito.

Que queda afuera: la radio. lambda-hdl describe solo la logica, en ceros y
unos. No hay antena, ni modulacion, ni dos aparatos: los circuitos comparten
un solo reloj.
-/

namespace Wifi

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-! ## Las cuentas de las reglas, escritas como circuito

Cada una es la version "circuito" de una funcion de `Especificacion.lean`. Al
lado esta el lema que lo dice: evaluar el circuito da la funcion. -/

/-- El bit `i` de un registro de 7 bits. -/
def bitEnE (m : HExpr (.bv 7)) (i : Nat) : HExpr .bit := .bvEq (.bvSlice m i 1) (.litBV (1#1))

/-- Lo que sale del mezclador: `x7 xor x4`. -/
def saleMezclaE (m : HExpr (.bv 7)) : HExpr .bit := .bXor (bitEnE m 6) (bitEnE m 3)

/-- Entra un bit por abajo y los demas suben un lugar. -/
def entraE (m : HExpr (.bv 7)) (b : HExpr .bit) : HExpr (.bv 7) :=
  .bvOr (.bvShl m (.litBV (1#1))) (.mux b (.litBV (1#7)) (.litBV (0#7)))

/-- Un tic del mezclador andando solo. -/
def avanzaE (m : HExpr (.bv 7)) : HExpr (.bv 7) := entraE m (saleMezclaE m)

/-- El bit de mas abajo de un registro de 32 bits. -/
def imparE (a : HExpr (.bv 32)) : HExpr .bit := .bvEq (.bvSlice a 0 1) (.litBV (1#1))

/-- Un paso del CRC-32, con el bit que entra como un cable de un bit. -/
def pasoCrcB (a : HExpr (.bv 32)) (b : HExpr .bit) : HExpr (.bv 32) :=
  .bvXor (.bvShr a (.litBV (1#1))) (.mux (.bXor (imparE a) b) (.litBV polinomio) (.litBV (0#32)))

/-- Lo mismo, con el bit que entra como una palabra de 1 bit. Es la forma que
    pide el verificador de lambda-hdl. -/
def pasoCrcE (a : HExpr (.bv 32)) (d : HExpr (.bv 1)) : HExpr (.bv 32) :=
  pasoCrcB a (.bvEq d (.litBV (1#1)))

theorem saleMezclaE_eval (env : HEnv) (m : HExpr (.bv 7)) :
    (saleMezclaE m).eval env = saleMezcla (m.eval env) := rfl

theorem entraE_eval (env : HEnv) (m : HExpr (.bv 7)) (b : HExpr .bit) :
    (entraE m b).eval env = entra (m.eval env) (b.eval env) := rfl

theorem avanzaE_eval (env : HEnv) (m : HExpr (.bv 7)) :
    (avanzaE m).eval env = avanza (m.eval env) := rfl

theorem imparE_eval (env : HEnv) (a : HExpr (.bv 32)) :
    (imparE a).eval env = impar (a.eval env) := rfl

theorem pasoCrcB_eval (env : HEnv) (a : HExpr (.bv 32)) (b : HExpr .bit) :
    (pasoCrcB a b).eval env = pasoCrc (a.eval env) (b.eval env) := rfl

/-- La cuenta del verificador, como funcion de Lean: un paso del CRC-32 con
    una palabra de 1 bit. -/
def pasoPalabra (a : BitVec 32) (d : BitVec 1) : BitVec 32 := pasoCrc a (d == 1#1)

/-- Lo que lambda-hdl pide para usar su verificador: que el circuito de la
    cuenta calcule la funcion. -/
theorem pasoCrcE_impl : LambdaHDL.Streaming.StepImpl pasoCrcE pasoPalabra :=
  fun _ _ _ => rfl

/-! ## El emisor -/

/-- El emisor.

Entradas: `enviar` (en 1 mientras dure la trama), `semilla` (7 bits, se lee al
empezar) y `dato` (el bit de la trama de este tic).

Salidas: `activo` (hay senal en el aire), `mezclado` (lo que va al aire, ya
mezclado), `pide` (esta tomando bits de la trama) y `claro` (el mismo bit antes
de mezclar; esta para poder mirarlo y compararlo). -/
def emisor : HModule := buildModule "EmisorWifi" do
  let enviar ← inputBit "enviar"
  let semilla ← inputBV "semilla" 7
  let dato ← inputBit "dato"
  let fase ← reg (ty := .bv 2) "fase" (0#2)
  let cuenta ← reg (ty := .bv 5) "cuenta" (0#5)
  let mezcla ← reg (ty := .bv 7) "mezcla" (0#7)
  let crc ← reg (ty := .bv 32) "crc" (0xFFFFFFFF#32)
  -- En que parte esta.
  let enReposo : HExpr .bit := fase.val === .litBV (0#2)
  let enArranque : HExpr .bit := fase.val === .litBV (1#2)
  let enTrama : HExpr .bit := fase.val === .litBV (2#2)
  let enControl : HExpr .bit := fase.val === .litBV (3#2)
  -- Regla 1: en reposo y le piden enviar. Carga la semilla y prepara todo.
  whenRule "empezar" (enReposo &&& enviar) do
    fase <== .litBV (1#2)
    cuenta <== .litBV (0#5)
    mezcla <== semilla
    crc <== .litBV (0xFFFFFFFF#32)
  -- Regla 2: mientras hay senal, el mezclador avanza un lugar por tic.
  whenRule "mezclar" (~~~enReposo) do
    mezcla <== avanzaE mezcla.val
  -- Regla 3: cuenta los 16 bits del arranque y los 32 del control.
  whenRule "contar" (enArranque ||| enControl) do
    cuenta <== cuenta.val + .litBV (1#5)
  -- Regla 4: salio el bit 16 del arranque. Sigue la trama.
  whenRule "fin_arranque" (enArranque &&& (cuenta.val === .litBV (15#5))) do
    fase <== .litBV (2#2)
  -- Regla 5: un bit de la trama. Pasa por el control de errores.
  whenRule "tomar_dato" (enTrama &&& enviar) do
    crc <== pasoCrcB crc.val dato
  -- Regla 6: `enviar` bajo, la trama termino. Empieza a salir el control.
  whenRule "empezar_control" (enTrama &&& ~~~enviar) do
    fase <== .litBV (3#2)
    cuenta <== .litBV (1#5)
  -- Regla 7: cada bit del control que sale corre el registro un lugar.
  whenRule "sacar_control" ((enTrama &&& ~~~enviar) ||| enControl) do
    crc <== .bvShr crc.val (.litBV (1#1))
  -- Regla 8: salio el bit 32 del control. Vuelve al reposo.
  whenRule "terminar" (enControl &&& (cuenta.val === .litBV (31#5))) do
    fase <== .litBV (0#2)
  -- El bit que toca mandar, antes de mezclar: un cero del arranque, un bit de
  -- la trama, o un bit del control (el de mas abajo del registro, negado).
  let claro : HExpr .bit :=
    .mux enArranque (.litBit false) (.mux (enTrama &&& enviar) dato (~~~(imparE crc.val)))
  output "activo" (~~~enReposo)
  output "mezclado" (~~~enReposo &&& (HExpr.bXor claro (saleMezclaE mezcla.val)))
  output "pide" enTrama
  output "claro" claro
  -- Lo que le pedimos al emisor solo, para revisar con Z3.
  assertProp "arranque_de_16" (~~~enArranque ||| HExpr.bvUle cuenta.val (.litBV (15#5)))
    "el emisor mando mas de 16 bits de arranque"
  assertProp "trama_despues_del_arranque" (~~~enTrama ||| (cuenta.val === .litBV (16#5)))
    "el emisor paso a la trama sin haber mandado los 16 bits de arranque"
  -- Y que llega a mandar una trama entera.
  coverProp "termina_una_trama" (enControl &&& (cuenta.val === .litBV (31#5)))
    "el emisor llega a mandar el ultimo bit del control"

/-! ## El receptor -/

/-- El receptor.

Entradas: `activo` (hay senal en el aire) y `llega` (el bit que llega).

Salidas: `sale` (en este tic entrega un bit), `claro` (el bit, ya
desmezclado), `termino` (la senal se corto despues de una trama) y `limpiar`
(todavia no llego a la trama; con esto el verificador se pone en cero). -/
def receptor : HModule := buildModule "ReceptorWifi" do
  let activo ← inputBit "activo"
  let llega ← inputBit "llega"
  let cuenta ← reg (ty := .bv 5) "cuenta" (0#5)
  let mezcla ← reg (ty := .bv 7) "mezcla" (0#7)
  let faltaSemilla : HExpr .bit := .bvUlt cuenta.val (.litBV (7#5))
  let faltaArranque : HExpr .bit := .bvUlt cuenta.val (.litBV (16#5))
  -- Regla 1: sin senal, la cuenta vuelve a cero.
  whenRule "soltar" (~~~activo) do
    cuenta <== .litBV (0#5)
  -- Regla 2: los primeros 7 bits. Como se mandaron ceros mezclados, lo que
  -- llega es la secuencia misma: se guarda y queda armada la semilla.
  whenRule "aprender_semilla" (activo &&& faltaSemilla) do
    cuenta <== cuenta.val + .litBV (1#5)
    mezcla <== entraE mezcla.val llega
  -- Regla 3: los 9 bits reservados. El mezclador avanza solo.
  whenRule "pasar_reservados" (activo &&& ~~~faltaSemilla &&& faltaArranque) do
    cuenta <== cuenta.val + .litBV (1#5)
    mezcla <== avanzaE mezcla.val
  -- Regla 4: la trama y su control. Se desmezcla y el mezclador avanza.
  whenRule "desmezclar" (activo &&& ~~~faltaArranque) do
    mezcla <== avanzaE mezcla.val
  output "sale" (activo &&& ~~~faltaArranque)
  output "claro" (HExpr.bXor llega (saleMezclaE mezcla.val))
  output "termino" (~~~activo &&& ~~~faltaArranque)
  output "limpiar" faltaArranque
  assertProp "cuenta_hasta_16" (HExpr.bvUle cuenta.val (.litBV (16#5)))
    "el receptor conto mas de 16 bits de arranque"
  coverProp "llega_a_la_trama" (activo &&& ~~~faltaArranque)
    "el receptor llega a entregar un bit de la trama"

/-! ## El verificador de lambda-hdl -/

/-- El verificador de lambda-hdl, sin tocar. Se le dan tres cosas: de cuantos
    bits es cada palabra que le llega (1), con que valor arranca la cuenta
    (todos unos, 32 bits) y el circuito de la cuenta (un paso del CRC-32).
    Su modulo se llama `FoldChecker1x32`. -/
def verificador : HModule :=
  LambdaHDL.Streaming.foldChecker 1 32 (0xFFFFFFFF#32) pasoCrcE

/-! ## La caja -/

/-- La caja: el emisor, el aire, el receptor y el verificador.

Entradas: `enviar`, `semilla` y `dato` (van al emisor) y `ruido` (si esta en
1, el aire da vuelta el bit de este tic).

Salidas: `pide` (el emisor esta tomando bits de la trama), `aire_activo` (hay
senal), `aire_bit` (lo que puso el emisor, ya mezclado), `sale` y `recibido`
(el receptor entrega un bit), `termino` (la trama termino) y el veredicto, que
vale en el tic en que `termino` esta en 1: `buena` o `mala`.

Tiene ademas dos registros testigo, `sucio` y `golpes`. No hacen falta para
que funcione: anotan si hubo ruido, para poder escribir adentro del circuito
lo que le pedimos y que lo revise Z3. -/
def caja : HModule := buildModule "TramaWifi" do
  let enviar ← inputBit "enviar"
  let semilla ← inputBV "semilla" 7
  let dato ← inputBit "dato"
  let ruido ← inputBit "ruido"
  -- Testigos. `sucio`: hubo ruido antes de llegar a la trama. `golpes`:
  -- cuantos bits de la trama (o de su control) dio vuelta el ruido; se queda
  -- en 2 si fueron mas.
  let sucio ← reg (ty := .bit) "sucio" false
  let golpes ← reg (ty := .bv 2) "golpes" (0#2)
  let uTx ← submodTyped "u_tx" emisor [
    SubInputWire.bind emisor "enviar" enviar,
    SubInputWire.bind emisor "semilla" semilla,
    SubInputWire.bind emisor "dato" dato ]
  let aireActivo := uTx.out "activo" .bit
  let aireBit := uTx.out "mezclado" .bit
  let pide := uTx.out "pide" .bit
  let claroTx := uTx.out "claro" .bit
  -- El aire: al receptor le llega el bit del emisor, dado vuelta si hay ruido.
  let uRx ← submodTyped "u_rx" receptor [
    SubInputWire.bind receptor "activo" aireActivo,
    SubInputWire.bind receptor "llega" (HExpr.bXor aireBit ruido) ]
  let sale := uRx.out "sale" .bit
  let recibido := uRx.out "claro" .bit
  let termino := uRx.out "termino" .bit
  let limpiar := uRx.out "limpiar" .bit
  -- El verificador de lambda-hdl recibe cada bit que entrega el receptor. Lo
  -- que se espera al final es siempre el mismo numero, `residuo`.
  let uFcs ← submodTyped "u_fcs" verificador [
    SubInputWire.bind verificador "clear" limpiar,
    SubInputWire.bind verificador "valid" sale,
    SubInputWire.bind verificador "word" (HExpr.bitToBV1 recibido),
    SubInputWire.bind verificador "expected" (.litBV residuo) ]
  let ok := uFcs.out "ok" .bit
  -- Los testigos se ponen en cero cuando no hay senal.
  whenRule "sin_senal" (~~~aireActivo) do
    sucio <== .litBit false
    golpes <== .litBV (0#2)
  whenRule "ruido_en_el_arranque" (aireActivo &&& ruido &&& ~~~sale) do
    sucio <== .litBit true
  whenRule "ruido_en_la_trama"
      (aireActivo &&& sale &&& ruido &&& HExpr.bvUlt golpes.val (.litBV (2#2))) do
    golpes <== golpes.val + .litBV (1#2)
  output "pide" pide
  output "aire_activo" aireActivo
  output "aire_bit" aireBit
  output "sale" sale
  output "recibido" recibido
  output "termino" termino
  output "buena" (termino &&& ok)
  output "mala" (termino &&& ~~~ok)
  -- Lo que le pedimos al aparato completo, para revisar con Z3.
  assertProp "sin_ruido_llega_igual"
    (~~~sale ||| sucio.val ||| ruido ||| ~~~(HExpr.bXor recibido claroTx))
    "sin ruido, el receptor entrego un bit distinto del que se mando"
  assertProp "sin_ruido_es_buena"
    (~~~termino ||| sucio.val ||| ~~~(golpes.val === .litBV (0#2)) ||| ok)
    "sin ruido, la trama se dio por mala"
  assertProp "un_bit_cambiado_es_mala"
    (~~~termino ||| sucio.val ||| ~~~(golpes.val === .litBV (1#2)) ||| ~~~ok)
    "con un solo bit cambiado, la trama se dio por buena"
  -- Y que los dos veredictos se alcanzan de verdad.
  coverProp "llega_una_buena" (termino &&& ok) "llega a darse una trama por buena"
  coverProp "llega_una_mala" (termino &&& ~~~ok) "llega a darse una trama por mala"

/-- El aparato completo como diseno: la caja y los tres circuitos de adentro. -/
def disenioTrama : HDesign :=
  { top := "TramaWifi", modules := [caja, emisor, receptor, verificador] }

/-- El emisor solo. -/
def disenioEmisor : HDesign := { top := "EmisorWifi", modules := [emisor] }

/-- El receptor solo. -/
def disenioReceptor : HDesign := { top := "ReceptorWifi", modules := [receptor] }

/-- El verificador de lambda-hdl solo. -/
def disenioVerificador : HDesign := { top := verificador.name, modules := [verificador] }

end Wifi
