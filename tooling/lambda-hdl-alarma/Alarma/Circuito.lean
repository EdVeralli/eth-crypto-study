import Alarma.Especificacion
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check

/-!
# La alarma de gas, como circuito

Dos entradas de un bit (`gas`, del sensor, y `boton`), dos salidas de un bit
(`led` y `listo`) y tres registros, que son la memoria del aparato:

- `espera`, de 4 bits: cuenta los ciclos de calentamiento.
- `seguidas`, de 2 bits: cuenta los avisos de gas seguidos.
- `alarma`, de 1 bit: si la luz esta prendida.

Son cinco **reglas atomicas con guarda**: cada una dice "cuando pasa tal cosa,
cambia este registro". Las guardas estan armadas para que nunca dos reglas
quieran escribir el mismo registro en el mismo ciclo.

Que queda afuera: la resistencia del LED y la parte analogica del sensor. Eso
es electricidad (voltajes y corrientes), y lambda-hdl describe solo la logica,
en ceros y unos. El porque, mas largo, esta en el README.
-/

namespace Alarma

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-- El circuito. -/
def alarmaGas : HModule := buildModule "AlarmaGas" do
  let gas ← inputBit "gas"
  let boton ← inputBit "boton"
  let espera ← reg (ty := .bv 4) "espera" (0#4)
  let seguidas ← reg (ty := .bv 2) "seguidas" (0#2)
  let alarma ← reg (ty := .bit) "alarma" false
  -- Tres preguntas que se repiten en las reglas.
  let frio : HExpr .bit := .bvUlt espera.val (.litBV calentamiento)
  let pocos : HExpr .bit := .bvUlt seguidas.val (.litBV avisosPrevios)
  let dispara : HExpr .bit := ~~~frio &&& gas &&& ~~~pocos
  -- Regla 1: mientras el sensor esta frio, se cuenta un ciclo mas de espera.
  whenRule "calentar" frio do
    espera <== espera.val + .litBV (1#4)
  -- Regla 2: con el sensor listo, cada aviso de gas se cuenta, hasta el tope.
  whenRule "contar" (~~~frio &&& gas &&& pocos) do
    seguidas <== seguidas.val + .litBV (1#2)
  -- Regla 3: un ciclo sin gas borra la cuenta de avisos.
  whenRule "olvidar" (~~~gas) do
    seguidas <== .litBV (0#2)
  -- Regla 4: gas sostenido prende la luz.
  whenRule "disparar" dispara do
    alarma <== .litBit true
  -- Regla 5: el boton la apaga, salvo que justo haya gas sostenido.
  whenRule "apagar" (boton &&& ~~~dispara) do
    alarma <== .litBit false
  output "led" alarma.val
  output "listo" (~~~frio)
  -- Lo que le pedimos al circuito: la luz nunca esta prendida con el sensor frio.
  assertProp "sin_alarma_en_frio" (~~~alarma.val ||| ~~~frio)
    "la luz se prendio con el sensor frio"
  -- Y que el caso interesante se alcanza de verdad: la luz llega a prenderse.
  coverProp "se_prende" alarma.val "la luz llega a prenderse"

/-- El circuito, envuelto como diseno completo (un solo modulo). -/
def disenioAlarma : HDesign := { top := "AlarmaGas", modules := [alarmaGas] }

end Alarma
