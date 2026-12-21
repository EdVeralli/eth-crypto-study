import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check

/-!
# Un contador que da una vuelta cada 5 pasos

El circuito tiene un solo registro, `cuenta`, de 3 bits. Con 3 bits se pueden
guardar los valores 0 a 7, pero el circuito solo usa 0 a 4: cuando llega a 4,
vuelve a 0 y avisa con la salida `pulso`.

Esta escrito con **reglas atomicas con guarda**: cada regla dice "cuando pasa
tal cosa, cambia estos registros, todos juntos". Aca hay dos reglas, y nunca
valen las dos a la vez.
-/

namespace Ejemplo

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-- El valor mas alto que alcanza la cuenta. -/
def tope : BitVec 3 := 4#3

/-- El circuito. -/
def contador : HModule := buildModule "ContadorCiclico5" do
  let habilitar ← inputBit "habilitar"
  let cuenta ← reg (ty := .bv 3) "cuenta" (0#3)
  let enTope : HExpr .bit := cuenta.val === .litBV tope
  -- Regla 1: si esta habilitado y no llego al tope, suma uno.
  whenRule "avanzar" (habilitar &&& ~~~enTope) do
    cuenta <== cuenta.val + .litBV (1#3)
  -- Regla 2: si esta habilitado y llego al tope, vuelve a cero.
  whenRule "volver" (habilitar &&& enTope) do
    cuenta <== .litBV (0#3)
  output "cuenta_o" cuenta.val
  output "pulso" (habilitar &&& enTope)
  -- Lo que le pedimos al circuito: la cuenta nunca pasa de 4.
  assertProp "cuenta_en_rango" (HExpr.bvUle cuenta.val (.litBV tope))
    "la cuenta paso de 4"
  -- Y que el caso interesante se alcanza de verdad.
  coverProp "llega_al_tope" enTope "la cuenta llega a 4"

/-- El circuito, envuelto como diseno completo (un solo modulo). -/
def disenio : HDesign := { top := "ContadorCiclico5", modules := [contador] }

end Ejemplo
