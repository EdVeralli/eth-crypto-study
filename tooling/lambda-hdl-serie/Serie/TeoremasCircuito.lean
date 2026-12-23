import Serie.Circuitos
import Serie.TeoremasReglas
import LambdaHDL.Proofs.Support
import LambdaHDL.Protocols.Streaming

/-!
# Los circuitos hacen lo que dicen las reglas

`TeoremasReglas.lean` demuestra "lo que se manda es lo que llega" sobre
funciones de Lean. Aca se demuestra que los dos circuitos, el transmisor de
lambda-hdl y nuestro receptor, hacen en cada tic exactamente lo que dicen esas
funciones. Con eso, los teoremas pasan a valer para los circuitos.

Son tres partes.

1. **Cada circuito, un tic.** `paso_tx` y `paso_rx`: para cualquier contenido de
   los registros y cualquier entrada, un tic del circuito (`stepModule`, la
   semantica de referencia de lambda-hdl) deja los registros como dice la
   funcion `siguiente` y pone en las salidas lo que dicen las reglas.
2. **Los dos conectados, todos los tics.** Se enchufa la salida `tx_out` del
   transmisor a la entrada `rx` del receptor, se los enciende y se los deja
   correr. En cada tic, los registros de los dos coinciden con `correr`.
3. **Los teoremas, sobre los circuitos.**

De lambda-hdl se usan aca: `stepModule` y `initModState` (la semantica), los
lemas `Support.stepModule_flat` y `Streaming.stepModule_plain` (un tic de un
modulo sin memorias ni submodulos), y `Support.stepN` y `Streaming.outN` (correr
muchos tics).
-/

namespace Serie

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming LambdaHDL.DAG

/-! ## El chequeador estatico de lambda-hdl -/

/-- Los tres disenos pasan el chequeador estatico. -/
theorem pasan_el_chequeador :
    Check.checkDesign disenioTransmisor = .ok () ∧
    Check.checkDesign disenioReceptor = .ok () ∧
    Check.checkDesign disenioEnlace = .ok () := ⟨rfl, rfl, rfl⟩

/-! ## Parte 1a: el receptor, un tic -/

private def eRx : HExpr .bit := .ref .bit "rx"
private def eRecibiendo : HExpr .bit := .ref .bit "recibiendo"
private def eAviso : HExpr .bit := .ref .bit "aviso"
private def eCuenta : HExpr (.bv 2) := .ref (.bv 2) "cuenta"
private def eIndice : HExpr (.bv 4) := .ref (.bv 4) "indice"
private def eArmado : HExpr (.bv 8) := .ref (.bv 8) "armado"
private def eMirar : HExpr .bit := .bAnd eRecibiendo (.bvEq eCuenta (.litBV (3#2)))
private def eEnArranque : HExpr .bit := .bvEq eIndice (.litBV (0#4))
private def eFaltanDatos : HExpr .bit := .bvUlt eIndice (.litBV (9#4))

theorem entradas_rx : receptor.inputs = [{ name := "rx", ty := .bit }] := rfl

theorem reglas_rx : receptor.rules = [
    { name := "arrancar", guard := .bAnd (.bNot eRecibiendo) (.bNot eRx),
      updates := [.setReg "recibiendo" .bit (.litBit true),
                  .setReg "cuenta" (.bv 2) (.litBV (2#2)),
                  .setReg "indice" (.bv 4) (.litBV (0#4))] },
    { name := "contar", guard := eRecibiendo,
      updates := [.setReg "cuenta" (.bv 2) (.bvAdd eCuenta (.litBV (1#2)))] },
    { name := "descartar", guard := .bAnd (.bAnd eMirar eEnArranque) eRx,
      updates := [.setReg "recibiendo" .bit (.litBit false)] },
    { name := "confirmar", guard := .bAnd (.bAnd eMirar eEnArranque) (.bNot eRx),
      updates := [.setReg "indice" (.bv 4) (.litBV (1#4))] },
    { name := "tomar_bit", guard := .bAnd (.bAnd eMirar (.bNot eEnArranque)) eFaltanDatos,
      updates := [.setReg "armado" (.bv 8)
                    (.bvCat (.mux eRx (.litBV (1#1)) (.litBV (0#1))) (.bvSlice eArmado 1 7)),
                  .setReg "indice" (.bv 4) (.bvAdd eIndice (.litBV (1#4)))] },
    { name := "entregar", guard := .bAnd (.bAnd eMirar (.bNot eFaltanDatos)) eRx,
      updates := [.setReg "aviso" .bit (.litBit true),
                  .setReg "recibiendo" .bit (.litBit false),
                  .setReg "indice" (.bv 4) (.litBV (0#4))] },
    { name := "abandonar", guard := .bAnd (.bAnd eMirar (.bNot eFaltanDatos)) (.bNot eRx),
      updates := [.setReg "recibiendo" .bit (.litBit false),
                  .setReg "indice" (.bv 4) (.litBV (0#4)),
                  .setReg "armado" (.bv 8) (.litBV (0#8))] },
    { name := "bajar", guard := .bAnd (.bNot eRecibiendo) eAviso,
      updates := [.setReg "aviso" .bit (.litBit false),
                  .setReg "armado" (.bv 8) (.litBV (0#8))] } ] := rfl

theorem salidas_rx : receptor.outputs = [
    { name := "llego", ty := .bit, expr := eAviso },
    { name := "dato", ty := .bv 8, expr := eArmado },
    { name := "ocupado", ty := .bit, expr := eRecibiendo } ] := rfl

/-- Los registros del receptor, leidos como la memoria de las reglas. -/
def estadoRxDe (st : ModState) : Receptor.Estado where
  recibiendo := st.regs.bits "recibiendo"
  cuenta := st.regs.bvs 2 "cuenta"
  indice := st.regs.bvs 4 "indice"
  armado := st.regs.bvs 8 "armado"
  aviso := st.regs.bits "aviso"

/-- **Un tic del receptor.** Para cualquier contenido de los registros y
    cualquier valor de la linea, el circuito deja los registros como dice
    `Receptor.siguiente`, y en sus salidas pone el aviso, el byte armado y si
    esta recibiendo. -/
theorem paso_rx (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState) (inEnv : HEnv) :
    estadoRxDe (stepModule fuel lookupMod receptor st inEnv).1 =
      Receptor.siguiente (estadoRxDe st) (inEnv.bits "rx") ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bits "llego" = (estadoRxDe st).aviso ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bvs 8 "dato" = (estadoRxDe st).armado ∧
    (stepModule fuel lookupMod receptor st inEnv).2.bits "ocupado" = (estadoRxDe st).recibiendo := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod receptor rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold estadoRxDe
    rw [hregs, reglas_rx]
    cases hx : inEnv.bits "rx" <;> cases hr : st.regs.bits "recibiendo" <;>
      cases ha : st.regs.bits "aviso" <;>
      by_cases hc : st.regs.bvs 2 "cuenta" = 3#2 <;>
      by_cases hi : st.regs.bvs 4 "indice" = 0#4 <;>
      cases hf : (st.regs.bvs 4 "indice").ult 9#4 <;>
      simp [Receptor.siguiente, eRx, eRecibiendo, eAviso, eCuenta, eIndice, eArmado, eMirar,
        eEnArranque, eFaltanDatos, env0Of, entradas_rx, stepRule, RegUpdate.apply, HExpr.eval,
        HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, hx, hr, ha, hc, hi, hf]
  · rw [hout, salidas_rx]
    simp [estadoRxDe, eAviso, eArmado, eRecibiendo, outFold, env0Of, entradas_rx, HExpr.eval,
      HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_rx]
    simp [estadoRxDe, eAviso, eArmado, eRecibiendo, outFold, env0Of, entradas_rx, HExpr.eval,
      HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_rx]
    simp [estadoRxDe, eAviso, eArmado, eRecibiendo, outFold, env0Of, entradas_rx, HExpr.eval,
      HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]

/-! ## Parte 1b: el transmisor de lambda-hdl, un tic

El transmisor tiene cinco cables internos (`tx_ready_w`, `start_fire`,
`baud_tick`, `last_bit`, `tx_out_w`), asi que se usa el lema
`Support.stepModule_flat`, que es el de modulos con cables.
-/

private def eValid : HExpr .bit := .ref .bit "tx_valid"
private def eData : HExpr (.bv 8) := .ref (.bv 8) "tx_data"
private def eBusy : HExpr .bit := .ref .bit "busy_r"
private def eShift : HExpr (.bv 10) := .ref (.bv 10) "shift_r"
private def eIdx : HExpr (.bv 4) := .ref (.bv 4) "bit_idx_r"
private def eBaud : HExpr (.bv 16) := .ref (.bv 16) "baud_cnt_r"
private def eReadyW : HExpr .bit := .ref .bit "tx_ready_w"
private def eStart : HExpr .bit := .ref .bit "start_fire"
private def eTick : HExpr .bit := .ref .bit "baud_tick"
private def eLast : HExpr .bit := .ref .bit "last_bit"
private def eOutW : HExpr .bit := .ref .bit "tx_out_w"

/-- El transmisor no tiene memorias ni submodulos. -/
theorem transmisor_plano : Flat transmisor := ⟨rfl, rfl⟩

theorem entradas_tx : transmisor.inputs =
    [{ name := "tx_valid", ty := .bit }, { name := "tx_data", ty := .bv 8 }] := rfl

theorem cables_tx : transmisor.wires = [
    { name := "tx_ready_w", ty := .bit, expr := .bNot eBusy },
    { name := "start_fire", ty := .bit, expr := .bAnd eValid eReadyW },
    { name := "baud_tick", ty := .bit, expr := .bvEq eBaud (.litBV (3#16)) },
    { name := "last_bit", ty := .bit, expr := .bvEq eIdx (.litBV (9#4)) },
    { name := "tx_out_w", ty := .bit,
      expr := .mux eBusy (.bvEq (.bvSlice eShift 0 1) (.litBV (1#1))) (.litBit true) } ] := rfl

theorem reglas_tx : transmisor.rules = [
    { name := "rule_uart_start", guard := eStart,
      updates := [.setReg "busy_r" .bit (.litBit true),
                  .setReg "shift_r" (.bv 10)
                    (.bvCat (.litBV (1#1)) (.bvCat eData (.litBV (0#1)))),
                  .setReg "bit_idx_r" (.bv 4) (.litBV (0#4)),
                  .setReg "baud_cnt_r" (.bv 16) (.litBV (0#16))] },
    { name := "rule_uart_baud_inc", guard := .bAnd eBusy (.bNot eTick),
      updates := [.setReg "baud_cnt_r" (.bv 16) (.bvAdd eBaud (.litBV (1#16)))] },
    { name := "rule_uart_shift", guard := .bAnd (.bAnd eBusy eTick) (.bNot eLast),
      updates := [.setReg "baud_cnt_r" (.bv 16) (.litBV (0#16)),
                  .setReg "bit_idx_r" (.bv 4) (.bvAdd eIdx (.litBV (1#4))),
                  .setReg "shift_r" (.bv 10) (.bvCat (.litBV (1#1)) (.bvSlice eShift 1 9))] },
    { name := "rule_uart_done", guard := .bAnd (.bAnd eBusy eTick) eLast,
      updates := [.setReg "busy_r" .bit (.litBit false),
                  .setReg "baud_cnt_r" (.bv 16) (.litBV (0#16)),
                  .setReg "bit_idx_r" (.bv 4) (.litBV (0#4)),
                  .setReg "shift_r" (.bv 10) (.litBV (0x3FF#10))] } ] := rfl

theorem salidas_tx : transmisor.outputs = [
    { name := "tx_ready", ty := .bit, expr := eReadyW },
    { name := "tx_busy", ty := .bit, expr := eBusy },
    { name := "tx_out", ty := .bit, expr := eOutW } ] := rfl

/-- Los registros del transmisor, leidos como la memoria de las reglas. -/
def estadoTxDe (st : ModState) : Transmisor.Estado where
  ocupado := st.regs.bits "busy_r"
  trama := st.regs.bvs 10 "shift_r"
  indice := st.regs.bvs 4 "bit_idx_r"
  cuenta := st.regs.bvs 16 "baud_cnt_r"

/-- Las entradas del transmisor, leidas como un pedido. -/
def pedidoDe (inEnv : HEnv) : Pedido where
  enviar := inEnv.bits "tx_valid"
  byte := inEnv.bvs 8 "tx_data"

/-- **Un tic del transmisor de lambda-hdl.** Para cualquier contenido de los
    registros y cualquier entrada, el circuito deja los registros como dice
    `Transmisor.siguiente`, y en sus salidas pone la linea (`tx_out`), si esta
    listo (`tx_ready`) y si esta ocupado (`tx_busy`). -/
theorem paso_tx (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState) (inEnv : HEnv) :
    estadoTxDe (stepModule fuel lookupMod transmisor st inEnv).1 =
      Transmisor.siguiente (estadoTxDe st) (pedidoDe inEnv) ∧
    (stepModule fuel lookupMod transmisor st inEnv).2.bits "tx_out" =
      Transmisor.linea (estadoTxDe st) ∧
    (stepModule fuel lookupMod transmisor st inEnv).2.bits "tx_ready" =
      Transmisor.listo (estadoTxDe st) ∧
    (stepModule fuel lookupMod transmisor st inEnv).2.bits "tx_busy" =
      (estadoTxDe st).ocupado := by
  obtain ⟨hout, hregs⟩ := stepModule_flat fuel lookupMod transmisor transmisor_plano st inEnv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold estadoTxDe
    rw [hregs, reglas_tx]
    cases hv : inEnv.bits "tx_valid" <;> cases hb : st.regs.bits "busy_r" <;>
      by_cases ht : st.regs.bvs 16 "baud_cnt_r" = 3#16 <;>
      by_cases hl : st.regs.bvs 4 "bit_idx_r" = 9#4 <;>
      simp [Transmisor.siguiente, Transmisor.inicial, pedidoDe, eValid, eData, eBusy, eShift,
        eIdx, eBaud, eReadyW, eStart, eTick, eLast, readEnvOf, evalWires, cables_tx,
        env0Of, entradas_tx, stepRule, RegUpdate.apply, HExpr.eval, HEnv.setVal, HEnv.setBit,
        HEnv.setBV, HEnv.lookup, hv, hb, ht, hl]
  · rw [hout, salidas_tx]
    cases hb : st.regs.bits "busy_r" <;>
      simp [Transmisor.linea, estadoTxDe, eValid, eBusy, eShift, eIdx, eBaud, eReadyW, eOutW,
        outFold, readEnvOf, evalWires, cables_tx, env0Of, entradas_tx, HExpr.eval, HEnv.setVal,
        HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty, hb]
  · rw [hout, salidas_tx]
    simp [Transmisor.listo, estadoTxDe, eValid, eBusy, eShift, eIdx, eBaud, eReadyW, eOutW,
      outFold, readEnvOf, evalWires, cables_tx, env0Of, entradas_tx, HExpr.eval, HEnv.setVal,
      HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_tx]
    simp [estadoTxDe, eValid, eBusy, eShift, eIdx, eBaud, eReadyW, eOutW,
      outFold, readEnvOf, evalWires, cables_tx, env0Of, entradas_tx, HExpr.eval, HEnv.setVal,
      HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]

/-! ## Parte 2: los dos circuitos conectados, todos los tics -/

section Conectados

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- Recien encendido, los registros del transmisor son los de `Transmisor.inicial`. -/
theorem arranca_tx :
    estadoTxDe (initModState fuel lookupMod transmisor) = Transmisor.inicial := by
  cases fuel <;> rfl

/-- Recien encendido, los registros del receptor son los de `Receptor.inicial`. -/
theorem arranca_rx :
    estadoRxDe (initModState fuel lookupMod receptor) = Receptor.inicial := by
  cases fuel <;> rfl

/-- Lo que sale del transmisor en el tic `n`, si en el tic `i` le entra `ins i`. -/
def salidaTx (ins : Nat → HEnv) (n : Nat) : HEnv :=
  outN fuel lookupMod transmisor ins (initModState fuel lookupMod transmisor) n

/-- **El cable.** Lo que le entra al receptor en el tic `n`: en su entrada `rx`
    esta lo que el transmisor pone en su salida `tx_out` en ese mismo tic. -/
def entradaRx (ins : Nat → HEnv) (n : Nat) : HEnv :=
  HEnv.empty.setBit "rx" ((salidaTx fuel lookupMod ins n).bits "tx_out")

/-- Lo que sale del receptor en el tic `n`, con el cable puesto. -/
def salidaRx (ins : Nat → HEnv) (n : Nat) : HEnv :=
  outN fuel lookupMod receptor (entradaRx fuel lookupMod ins)
    (initModState fuel lookupMod receptor) n

/-- Lo que se le pide al transmisor en cada tic, leido de sus entradas. -/
def pedidosDe (ins : Nat → HEnv) : Nat → Pedido := fun n => pedidoDe (ins n)

/-- En cada tic, los registros del transmisor coinciden con las reglas. -/
theorem tx_tras (ins : Nat → HEnv) (n : Nat) :
    estadoTxDe (stepN fuel lookupMod transmisor ins (initModState fuel lookupMod transmisor) n) =
      (correr (pedidosDe ins) n).tx := by
  induction n with
  | zero => exact arranca_tx fuel lookupMod
  | succ n ih =>
    show estadoTxDe (stepModule fuel lookupMod transmisor _ (ins n)).1 = _
    rw [(paso_tx fuel lookupMod _ (ins n)).1, ih]
    rfl

/-- En cada tic, lo que hay en el cable es lo que dicen las reglas. -/
theorem cable_eq (ins : Nat → HEnv) (n : Nat) :
    (entradaRx fuel lookupMod ins n).bits "rx" = lineaEn (pedidosDe ins) n := by
  have h : (salidaTx fuel lookupMod ins n).bits "tx_out" = lineaEn (pedidosDe ins) n := by
    unfold salidaTx outN lineaEn
    rw [(paso_tx fuel lookupMod _ (ins n)).2.1, tx_tras]
  simpa [entradaRx, HEnv.setBit] using h

/-- En cada tic, los registros del receptor coinciden con las reglas. -/
theorem rx_tras (ins : Nat → HEnv) (n : Nat) :
    estadoRxDe (stepN fuel lookupMod receptor (entradaRx fuel lookupMod ins)
      (initModState fuel lookupMod receptor) n) = (correr (pedidosDe ins) n).rx := by
  induction n with
  | zero => exact arranca_rx fuel lookupMod
  | succ n ih =>
    show estadoRxDe (stepModule fuel lookupMod receptor _ (entradaRx fuel lookupMod ins n)).1 = _
    rw [(paso_rx fuel lookupMod _ _).1, ih, cable_eq]
    rfl

/-! ### Lo que se ve desde afuera de los circuitos -/

/-- En el tic `n` el transmisor toma un byte: le piden (`tx_valid`) y avisa que
    esta listo (`tx_ready`). -/
def tomaC (ins : Nat → HEnv) (n : Nat) : Bool :=
  (ins n).bits "tx_valid" && (salidaTx fuel lookupMod ins n).bits "tx_ready"

/-- Lo que hay en el cable en el tic `n`. -/
def lineaC (ins : Nat → HEnv) (n : Nat) : Bool :=
  (salidaTx fuel lookupMod ins n).bits "tx_out"

/-- En el tic `n` el receptor avisa que llego un byte (salida `llego`). -/
def llegaC (ins : Nat → HEnv) (n : Nat) : Bool :=
  (salidaRx fuel lookupMod ins n).bits "llego"

/-- El byte que muestra el receptor en el tic `n` (salida `dato`). -/
def datoC (ins : Nat → HEnv) (n : Nat) : BitVec 8 :=
  (salidaRx fuel lookupMod ins n).bvs 8 "dato"

/-- El byte que le piden mandar al transmisor en el tic `n` (entrada `tx_data`). -/
def pedidoC (ins : Nat → HEnv) (n : Nat) : BitVec 8 := (ins n).bvs 8 "tx_data"

theorem tomaC_eq (ins : Nat → HEnv) (n : Nat) :
    tomaC fuel lookupMod ins n = toma (pedidosDe ins) n := by
  unfold tomaC salidaTx outN toma
  rw [(paso_tx fuel lookupMod _ (ins n)).2.2.1, tx_tras]
  rfl

theorem lineaC_eq (ins : Nat → HEnv) (n : Nat) :
    lineaC fuel lookupMod ins n = lineaEn (pedidosDe ins) n := by
  unfold lineaC salidaTx outN lineaEn
  rw [(paso_tx fuel lookupMod _ (ins n)).2.1, tx_tras]

theorem llegaC_eq (ins : Nat → HEnv) (n : Nat) :
    llegaC fuel lookupMod ins n = llega (pedidosDe ins) n := by
  unfold llegaC salidaRx outN llega
  rw [(paso_rx fuel lookupMod _ _).2.1, rx_tras]

theorem datoC_eq (ins : Nat → HEnv) (n : Nat) :
    datoC fuel lookupMod ins n = recibido (pedidosDe ins) n := by
  unfold datoC salidaRx outN recibido
  rw [(paso_rx fuel lookupMod _ _).2.2.1, rx_tras]

/-! ## Parte 3: los teoremas, sobre los circuitos -/

/-- **Todo lo que el transmisor toma, llega.** Con los dos circuitos conectados:
    si en el tic `n` el transmisor toma un byte, 40 tics despues el receptor
    levanta `llego` y en `dato` esta ese mismo byte. Vale para cualquier byte y
    para cualquier forma de manejar las entradas del transmisor. -/
theorem circuito_lo_tomado_llega (ins : Nat → HEnv) (n : Nat)
    (h : tomaC fuel lookupMod ins n = true) :
    llegaC fuel lookupMod ins (n + demora) = true ∧
    datoC fuel lookupMod ins (n + demora) = pedidoC ins n := by
  rw [tomaC_eq] at h
  rw [llegaC_eq, datoC_eq]
  exact lo_tomado_llega (pedidosDe ins) n h

/-- **El receptor no inventa nada.** Si en el tic `n` el receptor levanta
    `llego`, es porque 40 tics antes el transmisor tomo un byte, y en `dato`
    esta ese byte. -/
theorem circuito_no_inventa (ins : Nat → HEnv) (n : Nat)
    (h : llegaC fuel lookupMod ins n = true) :
    demora ≤ n ∧ tomaC fuel lookupMod ins (n - demora) = true ∧
    datoC fuel lookupMod ins n = pedidoC ins (n - demora) := by
  rw [llegaC_eq] at h
  rw [tomaC_eq, datoC_eq]
  exact lo_que_llega_fue_tomado (pedidosDe ins) n h

/-- **La trama del transmisor de lambda-hdl es la correcta.** Si en el tic `n`
    toma el byte `b`, en los 40 tics siguientes pone en `tx_out`, de a 4 tics
    cada uno: un 0 de arranque, los 8 bits de `b` empezando por el menos pesado,
    y un 1 de parada. -/
theorem circuito_trama (ins : Nat → HEnv) (n : Nat) (h : tomaC fuel lookupMod ins n = true)
    (j : Nat) (hj : j < 40) :
    lineaC fuel lookupMod ins (n + 1 + j) = bitDeTrama (pedidoC ins n) (j / ticsPorBit) := by
  rw [tomaC_eq] at h
  rw [lineaC_eq]
  exact trama_en_la_linea (pedidosDe ins) n h j hj

/-- Los bytes que el transmisor tomo antes del tic `n`, en orden. -/
def tomadosC (ins : Nat → HEnv) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    if tomaC fuel lookupMod ins n then tomadosC ins n ++ [pedidoC ins n] else tomadosC ins n

/-- Los bytes que el receptor aviso antes del tic `n`, en orden. -/
def recibidosC (ins : Nat → HEnv) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    if llegaC fuel lookupMod ins n then recibidosC ins n ++ [datoC fuel lookupMod ins n]
    else recibidosC ins n

theorem tomadosC_eq (ins : Nat → HEnv) (n : Nat) :
    tomadosC fuel lookupMod ins n = tomados (pedidosDe ins) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tomadosC, tomados, tomaC_eq, ih]
    rfl

theorem recibidosC_eq (ins : Nat → HEnv) (n : Nat) :
    recibidosC fuel lookupMod ins n = recibidos (pedidosDe ins) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [recibidosC, recibidos, llegaC_eq, datoC_eq, ih]

/-- **El teorema principal, sobre los circuitos.** La tira de bytes que salen
    del receptor hasta el tic `n + 40` es exactamente la tira de bytes que el
    transmisor tomo hasta el tic `n`: los mismos, en el mismo orden, sin que
    falte ni sobre ninguno. Vale para tiras de cualquier largo. -/
theorem circuito_recibidos_eq_tomados (ins : Nat → HEnv) (n : Nat) :
    recibidosC fuel lookupMod ins (n + demora) = tomadosC fuel lookupMod ins n := by
  rw [recibidosC_eq, tomadosC_eq]
  exact recibidos_eq_tomados (pedidosDe ins) n

/-! ## El receptor solo: el ruido corto se descarta -/

/-- El circuito receptor solo, sin transmisor, con cualquier cosa en `rx`: en
    cada tic sus registros coinciden con las reglas. -/
theorem rx_solo_tras (insRx : Nat → HEnv) (n : Nat) :
    estadoRxDe (stepN fuel lookupMod receptor insRx (initModState fuel lookupMod receptor) n) =
      Receptor.correr (fun i => (insRx i).bits "rx") n := by
  induction n with
  | zero => exact arranca_rx fuel lookupMod
  | succ n ih =>
    show estadoRxDe (stepModule fuel lookupMod receptor _ (insRx n)).1 = _
    rw [(paso_rx fuel lookupMod _ _).1, ih]
    rfl

/-- **El ruido corto se descarta, en el circuito.** El receptor esta en reposo,
    igual que recien encendido, y `rx` baja a 0 en el tic `n`. Si en el tic
    `n + 2` ya volvio a 1, la salida `llego` se queda en 0 y en el tic `n + 3`
    los registros estan otra vez como recien encendido. -/
theorem circuito_ruido_corto (insRx : Nat → HEnv) (n : Nat)
    (h0 : estadoRxDe (stepN fuel lookupMod receptor insRx
      (initModState fuel lookupMod receptor) n) = Receptor.inicial)
    (h1 : (insRx n).bits "rx" = false) (h2 : (insRx (n + 2)).bits "rx" = true) :
    (outN fuel lookupMod receptor insRx (initModState fuel lookupMod receptor)
      (n + 1)).bits "llego" = false ∧
    (outN fuel lookupMod receptor insRx (initModState fuel lookupMod receptor)
      (n + 2)).bits "llego" = false ∧
    (outN fuel lookupMod receptor insRx (initModState fuel lookupMod receptor)
      (n + 3)).bits "llego" = false ∧
    estadoRxDe (stepN fuel lookupMod receptor insRx
      (initModState fuel lookupMod receptor) (n + 3)) = Receptor.inicial := by
  rw [rx_solo_tras] at h0
  obtain ⟨a1, a2, a3⟩ := ruido_corto_se_descarta (fun i => (insRx i).bits "rx") n h0 h1 h2
  have hsal : ∀ k, (outN fuel lookupMod receptor insRx (initModState fuel lookupMod receptor)
      k).bits "llego" = (Receptor.correr (fun i => (insRx i).bits "rx") k).aviso := by
    intro k
    unfold outN
    rw [(paso_rx fuel lookupMod _ _).2.1, rx_solo_tras]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsal, a1]
  · rw [hsal, a2]
  · rw [hsal, a3]
    rfl
  · rw [rx_solo_tras, a3]

end Conectados

end Serie
