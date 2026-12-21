import Ejemplo.Contador.Circuito
import LambdaHDL.Protocols.Streaming
import LambdaHDL.Tactics.BitBlast

/-!
# Lo que demostramos del contador

Todo se demuestra contra `stepModule`, que es la definicion de lambda-hdl de
"que hace el circuito en un ciclo de reloj". Son pruebas que revisa el nucleo
de Lean: valen para **todas** las entradas y **todos** los ciclos, no para
algunos casos de prueba.

Ojo con el alcance: hablan del circuito tal como lo entiende Lean. Que el
Verilog generado se comporte igual no esta demostrado en lambda-hdl (ver el
README).
-/

namespace Ejemplo

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming

/-- El chequeador estatico acepta el diseno. Lo evalua el nucleo de Lean. -/
theorem pasa_el_chequeador : Check.checkDesign disenio = .ok () := rfl

/-- El mismo circuito escrito a mano, sin el constructor: una lista de
    entradas, registros, reglas y salidas. -/
def contadorPlano : HModule where
  name := "ContadorCiclico5"
  inputs := [{ name := "habilitar", ty := .bit }]
  regs := [{ name := "cuenta", ty := .bv 3, init := (0#3 : BitVec 3) }]
  rules := [
    { name := "avanzar"
      guard := .bAnd (.ref .bit "habilitar")
        (.bNot (.bvEq (.ref (.bv 3) "cuenta") (.litBV tope)))
      updates := [.setReg "cuenta" (.bv 3)
        (.bvAdd (.ref (.bv 3) "cuenta") (.litBV (1#3)))] },
    { name := "volver"
      guard := .bAnd (.ref .bit "habilitar")
        (.bvEq (.ref (.bv 3) "cuenta") (.litBV tope))
      updates := [.setReg "cuenta" (.bv 3) (.litBV (0#3))] } ]
  outputs := [
    { name := "cuenta_o", ty := .bv 3, expr := .ref (.bv 3) "cuenta" },
    { name := "pulso", ty := .bit
      expr := .bAnd (.ref .bit "habilitar")
        (.bvEq (.ref (.bv 3) "cuenta") (.litBV tope)) } ]
  asserts := [
    { name := "cuenta_en_rango"
      cond := HExpr.bvUle (.ref (.bv 3) "cuenta") (.litBV tope)
      msg := "la cuenta paso de 4" } ]
  covers := [
    { name := "llega_al_tope"
      cond := .bvEq (.ref (.bv 3) "cuenta") (.litBV tope)
      msg := "la cuenta llega a 4" } ]

/-- El constructor (`buildModule`) arma exactamente esa lista. -/
theorem contador_eq : contador = contadorPlano := rfl

/-- La cuenta que guarda un estado del circuito. -/
def cuentaDe (st : ModState) : BitVec 3 := st.regs.bvs 3 "cuenta"

/-- La especificacion, en una linea: que cuenta sigue a cada cuenta. -/
def siguiente (habilitar : Bool) (c : BitVec 3) : BitVec 3 :=
  if habilitar then (if c == tope then 0#3 else c + 1#3) else c

/-- **Un ciclo del circuito hace lo que dice la especificacion.**
    Vale para cualquier estado y cualquier entrada. -/
theorem paso (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    let r := stepModule fuel lookupMod contador st inEnv
    cuentaDe r.1 = siguiente (inEnv.bits "habilitar") (cuentaDe st) ∧
    r.2.bvs 3 "cuenta_o" = cuentaDe st ∧
    r.2.bits "pulso" = (inEnv.bits "habilitar" && cuentaDe st == tope) := by
  obtain ⟨hout, hregs⟩ :=
    stepModule_plain fuel lookupMod contador rfl rfl rfl st inEnv
  intro r
  refine ⟨?_, ?_, ?_⟩
  · show (stepModule fuel lookupMod contador st inEnv).1.regs.bvs 3 "cuenta" = _
    rw [hregs, contador_eq]
    cases hh : inEnv.bits "habilitar" <;>
      cases ht : (st.regs.bvs 3 "cuenta" == tope) <;>
      simp [contadorPlano, cuentaDe, siguiente, env0Of, stepRule, RegUpdate.apply,
        HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, hh, ht]
  · show (stepModule fuel lookupMod contador st inEnv).2.bvs 3 "cuenta_o" = _
    rw [hout, contador_eq]
    simp [contadorPlano, cuentaDe, outFold, env0Of, HExpr.eval, HEnv.setVal,
      HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · show (stepModule fuel lookupMod contador st inEnv).2.bits "pulso" = _
    rw [hout, contador_eq]
    simp [contadorPlano, cuentaDe, outFold, env0Of, HExpr.eval, HEnv.setVal,
      HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]

/-- Si la cuenta esta en rango, la siguiente tambien. -/
theorem siguiente_en_rango (h : Bool) (c : BitVec 3) (hc : c ≤ tope) :
    siguiente h c ≤ tope := by
  revert hc
  cases h <;> bv_cases c <;> decide

/-- El circuito arranca con la cuenta en cero. -/
theorem arranca_en_cero (fuel : Nat) (lookupMod : String → Option HModule) :
    cuentaDe (initModState fuel lookupMod contador) = 0#3 := by
  cases fuel <;> rfl

/-- **La cuenta nunca pasa de 4.** Para cualquier secuencia de entradas y
    cualquier cantidad de ciclos. Es la misma propiedad que el circuito
    declara con `assertProp "cuenta_en_rango"`. -/
theorem siempre_en_rango (fuel : Nat) (lookupMod : String → Option HModule)
    (ins : Nat → HEnv) (n : Nat) :
    cuentaDe (stepN fuel lookupMod contador ins
      (initModState fuel lookupMod contador) n) ≤ tope := by
  induction n with
  | zero =>
    show cuentaDe (initModState fuel lookupMod contador) ≤ tope
    rw [arranca_en_cero]; decide
  | succ n ih =>
    show cuentaDe (stepModule fuel lookupMod contador _ (ins n)).1 ≤ tope
    rw [(paso fuel lookupMod _ (ins n)).1]
    exact siguiente_en_rango _ _ ih

/-- Con el circuito habilitado, a `m` le sigue `m + 1`, y a 4 le sigue 0. -/
theorem siguiente_mod (m : Nat) (hm : m < 5) :
    siguiente true (BitVec.ofNat 3 m) = BitVec.ofNat 3 ((m + 1) % 5) := by
  obtain rfl | rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
    omega
  all_goals decide

/-- **Si esta siempre habilitado, en el ciclo `n` la cuenta vale `n mod 5`.** -/
theorem cuenta_es_n_mod_5 (fuel : Nat) (lookupMod : String → Option HModule)
    (ins : Nat → HEnv) (hh : ∀ k, (ins k).bits "habilitar" = true) (n : Nat) :
    cuentaDe (stepN fuel lookupMod contador ins
      (initModState fuel lookupMod contador) n) = BitVec.ofNat 3 (n % 5) := by
  induction n with
  | zero => exact arranca_en_cero fuel lookupMod
  | succ n ih =>
    show cuentaDe (stepModule fuel lookupMod contador _ (ins n)).1 = _
    rw [(paso fuel lookupMod _ (ins n)).1, hh n, ih,
      siguiente_mod _ (Nat.mod_lt _ (by decide))]
    congr 1
    omega

/-- **Y el pulso sale exactamente una vez cada 5 ciclos**: en los ciclos
    4, 9, 14, ... y en ningun otro. -/
theorem pulso_cada_cinco (fuel : Nat) (lookupMod : String → Option HModule)
    (ins : Nat → HEnv) (hh : ∀ k, (ins k).bits "habilitar" = true) (n : Nat) :
    (outN fuel lookupMod contador ins
      (initModState fuel lookupMod contador) n).bits "pulso" = (n % 5 == 4) := by
  unfold outN
  rw [(paso fuel lookupMod _ (ins n)).2.2, hh n,
    cuenta_es_n_mod_5 fuel lookupMod ins hh n]
  have h5 : n % 5 < 5 := Nat.mod_lt _ (by decide)
  obtain h | h | h | h | h :
      n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  all_goals (rw [h]; decide)

end Ejemplo
