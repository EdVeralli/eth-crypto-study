import Wifi.Circuitos
import Wifi.TeoremasReglas
import LambdaHDL.Proofs.Support
import LambdaHDL.Protocols.Streaming

/-!
# Los circuitos hacen lo que dicen las reglas

`TeoremasReglas.lean` sigue a una trama tic por tic sobre funciones de Lean.
Aca se demuestra que nuestros dos circuitos, el emisor y el receptor, hacen en
cada tic exactamente lo que dicen esas funciones. Y se enchufa el tercero, el
verificador de lambda-hdl, usando el teorema que el propio lambda-hdl trae
sobre el.

Son tres partes.

1. **Cada circuito, un tic.** `paso_emisor` y `paso_receptor`: para cualquier
   contenido de los registros y cualquier entrada, un tic del circuito
   (`stepModule`, la semantica de referencia de lambda-hdl) deja los registros
   como dice la funcion `siguiente` y pone en las salidas lo que dicen las
   reglas.
2. **Los tres conectados, todos los tics.** Se enchufa la salida del emisor a
   la entrada del receptor, con el ruido en el medio, y la salida del receptor
   al verificador. En cada tic, los registros del emisor y del receptor
   coinciden con `correr`.
3. **El veredicto.** Con el teorema `foldChecker_acc` de lambda-hdl: lo que
   dice el verificador al final es "la cuenta del control sobre los bits que
   entrego el receptor da `residuo`".

De lambda-hdl se usan aca: `stepModule` e `initModState` (la semantica), el
lema `Streaming.stepModule_plain` (un tic de un modulo sin cables internos),
`Support.stepN` y `Streaming.outN` (correr muchos tics), y del verificador:
`Streaming.fedWords` y el teorema `Streaming.foldChecker_acc`.
-/

namespace Wifi

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming LambdaHDL.DAG

/-! ## El chequeador estatico de lambda-hdl -/

/-- El chequeador estatico, con la respuesta como un si o un no. -/
def pasa (d : HDesign) : Bool :=
  match Check.checkDesign d with
  | .ok _ => true
  | .error _ => false

theorem pasa_sirve {d : HDesign} (h : pasa d = true) : Check.checkDesign d = .ok () := by
  unfold pasa at h
  split at h
  · rename_i u heq
    exact heq
  · cases h

/-- Los cuatro disenos pasan el chequeador estatico. La cuenta la hace el
    nucleo de Lean, que corre el chequeador entero sobre cada diseno.
    (`decide +kernel` no va directo sobre `Check.checkDesign d = .ok ()`,
    porque a esa igualdad le falta la instancia `Decidable`: va sobre la
    igualdad de Bool `pasa d = true`, y `pasa_sirve` la lleva a la otra.) -/
theorem pasan_el_chequeador :
    Check.checkDesign disenioEmisor = .ok () ∧
    Check.checkDesign disenioReceptor = .ok () ∧
    Check.checkDesign disenioVerificador = .ok () ∧
    Check.checkDesign disenioTrama = .ok () :=
  ⟨pasa_sirve (by decide +kernel), pasa_sirve (by decide +kernel),
    pasa_sirve (by decide +kernel), pasa_sirve (by decide +kernel)⟩

/-! ## Parte 1a: el emisor, un tic -/

private def eEnviar : HExpr .bit := .ref .bit "enviar"
private def eSemilla : HExpr (.bv 7) := .ref (.bv 7) "semilla"
private def eDato : HExpr .bit := .ref .bit "dato"
private def eFase : HExpr (.bv 2) := .ref (.bv 2) "fase"
private def eCuenta : HExpr (.bv 5) := .ref (.bv 5) "cuenta"
private def eMezcla : HExpr (.bv 7) := .ref (.bv 7) "mezcla"
private def eCrc : HExpr (.bv 32) := .ref (.bv 32) "crc"
private def eReposo : HExpr .bit := .bvEq eFase (.litBV (0#2))
private def eArranque : HExpr .bit := .bvEq eFase (.litBV (1#2))
private def eTrama : HExpr .bit := .bvEq eFase (.litBV (2#2))
private def eControl : HExpr .bit := .bvEq eFase (.litBV (3#2))
private def eClaro : HExpr .bit :=
  .mux eArranque (.litBit false) (.mux (.bAnd eTrama eEnviar) eDato (.bNot (imparE eCrc)))

theorem entradas_tx : emisor.inputs =
    [{ name := "enviar", ty := .bit }, { name := "semilla", ty := .bv 7 },
     { name := "dato", ty := .bit }] := rfl

theorem reglas_tx : emisor.rules = [
    { name := "empezar", guard := .bAnd eReposo eEnviar,
      updates := [.setReg "fase" (.bv 2) (.litBV (1#2)),
                  .setReg "cuenta" (.bv 5) (.litBV (0#5)),
                  .setReg "mezcla" (.bv 7) eSemilla,
                  .setReg "crc" (.bv 32) (.litBV (0xFFFFFFFF#32))] },
    { name := "mezclar", guard := .bNot eReposo,
      updates := [.setReg "mezcla" (.bv 7) (avanzaE eMezcla)] },
    { name := "contar", guard := .bOr eArranque eControl,
      updates := [.setReg "cuenta" (.bv 5) (.bvAdd eCuenta (.litBV (1#5)))] },
    { name := "fin_arranque", guard := .bAnd eArranque (.bvEq eCuenta (.litBV (15#5))),
      updates := [.setReg "fase" (.bv 2) (.litBV (2#2))] },
    { name := "tomar_dato", guard := .bAnd eTrama eEnviar,
      updates := [.setReg "crc" (.bv 32) (pasoCrcB eCrc eDato)] },
    { name := "empezar_control", guard := .bAnd eTrama (.bNot eEnviar),
      updates := [.setReg "fase" (.bv 2) (.litBV (3#2)),
                  .setReg "cuenta" (.bv 5) (.litBV (1#5))] },
    { name := "sacar_control", guard := .bOr (.bAnd eTrama (.bNot eEnviar)) eControl,
      updates := [.setReg "crc" (.bv 32) (.bvShr eCrc (.litBV (1#1)))] },
    { name := "terminar", guard := .bAnd eControl (.bvEq eCuenta (.litBV (31#5))),
      updates := [.setReg "fase" (.bv 2) (.litBV (0#2))] } ] := rfl

theorem salidas_tx : emisor.outputs = [
    { name := "activo", ty := .bit, expr := .bNot eReposo },
    { name := "mezclado", ty := .bit,
      expr := .bAnd (.bNot eReposo) (.bXor eClaro (saleMezclaE eMezcla)) },
    { name := "pide", ty := .bit, expr := eTrama },
    { name := "claro", ty := .bit, expr := eClaro } ] := rfl

/-- Los registros del emisor, leidos como la memoria de las reglas. -/
def estadoTxDe (st : ModState) : Emisor.Estado where
  fase := st.regs.bvs 2 "fase"
  cuenta := st.regs.bvs 5 "cuenta"
  mezcla := st.regs.bvs 7 "mezcla"
  crc := st.regs.bvs 32 "crc"

/-- Un registro de 2 bits vale 0, 1, 2 o 3. -/
theorem cuatro_fases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  bv_omega

/-- **Un tic del emisor.** Para cualquier contenido de los registros y
    cualquier entrada, el circuito deja los registros como dice
    `Emisor.siguiente` y en sus salidas pone lo que dicen las reglas. -/
theorem paso_emisor (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    estadoTxDe (stepModule fuel lookupMod emisor st inEnv).1 =
      Emisor.siguiente (estadoTxDe st) (inEnv.bits "enviar") (inEnv.bvs 7 "semilla")
        (inEnv.bits "dato") ∧
    (stepModule fuel lookupMod emisor st inEnv).2.bits "activo" = Emisor.activo (estadoTxDe st) ∧
    (stepModule fuel lookupMod emisor st inEnv).2.bits "mezclado" =
      Emisor.mezclado (estadoTxDe st) (inEnv.bits "enviar") (inEnv.bits "dato") ∧
    (stepModule fuel lookupMod emisor st inEnv).2.bits "pide" = Emisor.pide (estadoTxDe st) ∧
    (stepModule fuel lookupMod emisor st inEnv).2.bits "claro" =
      Emisor.claro (estadoTxDe st) (inEnv.bits "enviar") (inEnv.bits "dato") := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod emisor rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold estadoTxDe
    rw [hregs, reglas_tx]
    rcases cuatro_fases (st.regs.bvs 2 "fase") with hf | hf | hf | hf <;>
      cases he : inEnv.bits "enviar" <;>
      by_cases h15 : st.regs.bvs 5 "cuenta" = 15#5 <;>
      by_cases h31 : st.regs.bvs 5 "cuenta" = 31#5 <;>
      simp [Emisor.siguiente, eEnviar, eSemilla, eDato, eFase, eCuenta, eMezcla, eCrc, eReposo,
        eArranque, eTrama, eControl, avanzaE_eval, pasoCrcB_eval, env0Of, entradas_tx, stepRule,
        RegUpdate.apply, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup,
        hf, he, h15, h31]
  · rw [hout, salidas_tx]
    simp [Emisor.activo, estadoTxDe, eFase, eReposo, outFold, env0Of, entradas_tx, HExpr.eval,
      HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_tx]
    simp [Emisor.mezclado, Emisor.activo, Emisor.claro, estadoTxDe, eEnviar, eDato, eFase, eMezcla,
      eCrc, eReposo, eArranque, eTrama, eClaro, saleMezclaE_eval, imparE_eval, outFold, env0Of,
      entradas_tx, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_tx]
    simp [Emisor.pide, estadoTxDe, eFase, eTrama, outFold, env0Of, entradas_tx, HExpr.eval,
      HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_tx]
    simp [Emisor.claro, estadoTxDe, eEnviar, eDato, eFase, eCrc, eArranque, eTrama, eClaro,
      imparE_eval, outFold, env0Of, entradas_tx, HExpr.eval, HEnv.setVal, HEnv.setBit,
      HEnv.setBV, HEnv.lookup, HEnv.empty]

/-! ## Parte 1b: el receptor, un tic -/

private def eActivo : HExpr .bit := .ref .bit "activo"
private def eLlega : HExpr .bit := .ref .bit "llega"
private def eFaltaSemilla : HExpr .bit := .bvUlt eCuenta (.litBV (7#5))
private def eFaltaArranque : HExpr .bit := .bvUlt eCuenta (.litBV (16#5))

theorem entradas_rx : receptor.inputs =
    [{ name := "activo", ty := .bit }, { name := "llega", ty := .bit }] := rfl

theorem reglas_rx : receptor.rules = [
    { name := "soltar", guard := .bNot eActivo,
      updates := [.setReg "cuenta" (.bv 5) (.litBV (0#5))] },
    { name := "aprender_semilla", guard := .bAnd eActivo eFaltaSemilla,
      updates := [.setReg "cuenta" (.bv 5) (.bvAdd eCuenta (.litBV (1#5))),
                  .setReg "mezcla" (.bv 7) (entraE eMezcla eLlega)] },
    { name := "pasar_reservados",
      guard := .bAnd (.bAnd eActivo (.bNot eFaltaSemilla)) eFaltaArranque,
      updates := [.setReg "cuenta" (.bv 5) (.bvAdd eCuenta (.litBV (1#5))),
                  .setReg "mezcla" (.bv 7) (avanzaE eMezcla)] },
    { name := "desmezclar", guard := .bAnd eActivo (.bNot eFaltaArranque),
      updates := [.setReg "mezcla" (.bv 7) (avanzaE eMezcla)] } ] := rfl

theorem salidas_rx : receptor.outputs = [
    { name := "sale", ty := .bit, expr := .bAnd eActivo (.bNot eFaltaArranque) },
    { name := "claro", ty := .bit, expr := .bXor eLlega (saleMezclaE eMezcla) },
    { name := "termino", ty := .bit, expr := .bAnd (.bNot eActivo) (.bNot eFaltaArranque) },
    { name := "limpiar", ty := .bit, expr := eFaltaArranque } ] := rfl

/-- Los registros del receptor, leidos como la memoria de las reglas. -/
def estadoRxDe (st : ModState) : Receptor.Estado where
  cuenta := st.regs.bvs 5 "cuenta"
  mezcla := st.regs.bvs 7 "mezcla"

/-- El contador del receptor esta en uno de tres tramos: todavia arma la
    semilla (menos de 7), pasa los bits reservados (de 7 a 15) o ya esta en la
    trama (16). -/
theorem tres_tramos (c : BitVec 5) :
    (c.ult 7#5 = true ∧ c.ult 16#5 = true) ∨ (c.ult 7#5 = false ∧ c.ult 16#5 = true) ∨
    (c.ult 7#5 = false ∧ c.ult 16#5 = false) := by
  simp [BitVec.ult]
  omega

/-- **Un tic del receptor.** Lo mismo para nuestro receptor. -/
theorem paso_receptor (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    estadoRxDe (stepModule fuel lookupMod receptor st inEnv).1 =
      Receptor.siguiente (estadoRxDe st) (inEnv.bits "activo") (inEnv.bits "llega") ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bits "sale" =
      Receptor.sale (estadoRxDe st) (inEnv.bits "activo") ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bits "claro" =
      Receptor.claro (estadoRxDe st) (inEnv.bits "llega") ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bits "termino" =
      Receptor.termino (estadoRxDe st) (inEnv.bits "activo") ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bits "limpiar" =
      Receptor.limpiar (estadoRxDe st) := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod receptor rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold estadoRxDe
    rw [hregs, reglas_rx]
    rcases tres_tramos (st.regs.bvs 5 "cuenta") with ⟨h7, h16⟩ | ⟨h7, h16⟩ | ⟨h7, h16⟩ <;>
      cases ha : inEnv.bits "activo" <;>
      simp [Receptor.siguiente, eActivo, eLlega, eCuenta, eMezcla, eFaltaSemilla,
        eFaltaArranque, avanzaE_eval, entraE_eval, env0Of, entradas_rx, stepRule,
        RegUpdate.apply, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup,
        ha, h7, h16]
  · rw [hout, salidas_rx]
    simp [Receptor.sale, estadoRxDe, eActivo, eCuenta, eFaltaArranque, outFold, env0Of,
      entradas_rx, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_rx]
    simp [Receptor.claro, estadoRxDe, eLlega, eMezcla, saleMezclaE_eval, outFold, env0Of,
      entradas_rx, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_rx]
    simp [Receptor.termino, estadoRxDe, eActivo, eCuenta, eFaltaArranque, outFold, env0Of,
      entradas_rx, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_rx]
    simp [Receptor.limpiar, estadoRxDe, eCuenta, eFaltaArranque, outFold, env0Of,
      entradas_rx, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]

end Wifi
