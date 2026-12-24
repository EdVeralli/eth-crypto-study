import Wifi.TeoremasCircuito

/-!
# El diseno completo: la caja `TramaWifi`

`TeoremasCircuito.lean` demuestra que el emisor y el receptor, cada uno por su
lado, hacen en un tic lo que dicen las reglas. Pero lo que se convierte a
Verilog es otra cosa: la caja `TramaWifi`, un modulo de lambda-hdl que tiene
adentro tres submodulos conectados:

    emisor  --(aire, con ruido)-->  receptor  -->  verificador

Aca se demuestra que esa caja hace exactamente lo que uno espera de esa
conexion, y con eso los teoremas pasan a valer para el diseno completo,
`disenioTrama`. Al final estan los teoremas que importan, escritos sobre lo
que se ve en las patas de la caja.

De lambda-hdl se usan aca: `StepCongr.stepModule_eq` (un tic de un modulo
cualquiera, desarmado en sus etapas), `StepCongr.combRound` y
`StepCongr.subStepFn` (la etapa en que un modulo le da el tic a los de
adentro), y del verificador `Streaming.foldChecker` su teorema
`Streaming.foldChecker_acc`, tal cual, sin tocarlo.
-/

namespace Wifi

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming LambdaHDL.DAG

/-! ## Como esta armada la caja -/

def subTx : SubModInst :=
  { instName := "u_tx", moduleName := "EmisorWifi",
    inWires := [{ portName := "enviar", ty := .bit, expr := .ref .bit "enviar" },
                { portName := "semilla", ty := .bv 7, expr := .ref (.bv 7) "semilla" },
                { portName := "dato", ty := .bit, expr := .ref .bit "dato" }],
    outPorts := [{ name := "activo", ty := .bit }, { name := "mezclado", ty := .bit },
                 { name := "pide", ty := .bit }, { name := "claro", ty := .bit }] }

def subRx : SubModInst :=
  { instName := "u_rx", moduleName := "ReceptorWifi",
    inWires := [{ portName := "activo", ty := .bit, expr := .ref .bit "u_tx_activo" },
                { portName := "llega", ty := .bit,
                  expr := .bXor (.ref .bit "u_tx_mezclado") (.ref .bit "ruido") }],
    outPorts := [{ name := "sale", ty := .bit }, { name := "claro", ty := .bit },
                 { name := "termino", ty := .bit }, { name := "limpiar", ty := .bit }] }

def subFcs : SubModInst :=
  { instName := "u_fcs", moduleName := "FoldChecker1x32",
    inWires := [{ portName := "clear", ty := .bit, expr := .ref .bit "u_rx_limpiar" },
                { portName := "valid", ty := .bit, expr := .ref .bit "u_rx_sale" },
                { portName := "word", ty := .bv 1,
                  expr := HExpr.bitToBV1 (.ref .bit "u_rx_claro") },
                { portName := "expected", ty := .bv 32, expr := .litBV residuo }],
    outPorts := [{ name := "acc_out", ty := .bv 32 }, { name := "ok", ty := .bit }] }

theorem submods_caja : caja.submods = [subTx, subRx, subFcs] := rfl
theorem caja_sin_cables : caja.wires = [] := rfl
theorem caja_sin_memorias : caja.mems = [] := rfl
theorem entradas_caja : caja.inputs =
    [{ name := "enviar", ty := .bit }, { name := "semilla", ty := .bv 7 },
     { name := "dato", ty := .bit }, { name := "ruido", ty := .bit }] := rfl
theorem salidas_caja : caja.outputs = [
    { name := "pide", ty := .bit, expr := .ref .bit "u_tx_pide" },
    { name := "aire_activo", ty := .bit, expr := .ref .bit "u_tx_activo" },
    { name := "aire_bit", ty := .bit, expr := .ref .bit "u_tx_mezclado" },
    { name := "sale", ty := .bit, expr := .ref .bit "u_rx_sale" },
    { name := "recibido", ty := .bit, expr := .ref .bit "u_rx_claro" },
    { name := "termino", ty := .bit, expr := .ref .bit "u_rx_termino" },
    { name := "buena", ty := .bit,
      expr := .bAnd (.ref .bit "u_rx_termino") (.ref .bit "u_fcs_ok") },
    { name := "mala", ty := .bit,
      expr := .bAnd (.ref .bit "u_rx_termino") (.bNot (.ref .bit "u_fcs_ok")) } ] := rfl
theorem puertos_caja : combPortCount caja = 10 := rfl
theorem buscar_tx : disenioTrama.findModule "EmisorWifi" = some emisor := rfl
theorem buscar_rx : disenioTrama.findModule "ReceptorWifi" = some receptor := rfl
theorem buscar_fcs : disenioTrama.findModule "FoldChecker1x32" = some verificador := rfl
theorem buscar_top : disenioTrama.findModule "TramaWifi" = some caja := rfl

/-! ## Un tic de la caja -/

/-- La etapa en que un modulo le da el tic a uno de los de adentro, escrita sin
    desarmar pares. Es un lema general; lambda-hdl no lo trae. -/
theorem subStepFn_some (fuel' : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (acc : List (String × ModState) × HEnv) (sub : SubModInst) (cm : HModule)
    (h : lookupMod sub.moduleName = some cm) :
    subStepFn fuel' lookupMod st acc sub =
      (acc.1 ++ [(sub.instName,
          (stepModule fuel' lookupMod cm (st.getChild sub.instName)
            (sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
              cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval acc.2)) HEnv.empty)).1)],
       sub.outPorts.foldl (fun (e : HEnv) (op : PortDecl) =>
          e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name)
            ((stepModule fuel' lookupMod cm (st.getChild sub.instName)
              (sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
                cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval acc.2)) HEnv.empty)).2.lookup
              op.ty op.name)) acc.2) := by
  obtain ⟨accC, env⟩ := acc
  unfold subStepFn
  simp only [h]

/-- Las cuatro entradas de la caja en un tic, leidas como las de las reglas. -/
def entradaDe (e : HEnv) : Entrada :=
  { enviar := e.bits "enviar", semilla := e.bvs 7 "semilla", dato := e.bits "dato",
    ruido := e.bits "ruido" }

/-- Lo que la caja le pasa al emisor. -/
def envTx (x : Entrada) : HEnv :=
  ((HEnv.empty.setBit "enviar" x.enviar).setBV "semilla" x.semilla).setBit "dato" x.dato

/-- Lo que la caja le pasa al receptor: si hay senal, y el bit del emisor dado
    vuelta si en ese tic hay ruido. Eso es "el aire". -/
def envRx (salTx : HEnv) (x : Entrada) : HEnv :=
  (HEnv.empty.setBit "activo" (salTx.bits "activo")).setBit "llega"
    (salTx.bits "mezclado" != x.ruido)

/-- Lo que la caja le pasa al verificador: cuando limpiarse, cuando hay un bit,
    el bit, y el numero que tiene que dar al final. -/
def envFcs (salRx : HEnv) : HEnv :=
  (((HEnv.empty.setBit "clear" (salRx.bits "limpiar")).setBit "valid"
    (salRx.bits "sale")).setBV "word" (if salRx.bits "claro" then 1#1 else 0#1)).setBV
    "expected" residuo

theorem envTx_enviar (x : Entrada) : (envTx x).bits "enviar" = x.enviar := by
  simp [envTx, HEnv.setBit, HEnv.setBV]
theorem envTx_semilla (x : Entrada) : (envTx x).bvs 7 "semilla" = x.semilla := by
  simp [envTx, HEnv.setBit, HEnv.setBV]
theorem envTx_dato (x : Entrada) : (envTx x).bits "dato" = x.dato := by
  simp [envTx, HEnv.setBit, HEnv.setBV]
theorem envRx_activo (o : HEnv) (x : Entrada) : (envRx o x).bits "activo" = o.bits "activo" := by
  simp [envRx, HEnv.setBit]
theorem envRx_llega (o : HEnv) (x : Entrada) :
    (envRx o x).bits "llega" = (o.bits "mezclado" != x.ruido) := by
  simp [envRx, HEnv.setBit]

section Caja

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- El tic del emisor de adentro de la caja. -/
def pasoTxEn (st : ModState) (x : Entrada) : ModState × HEnv :=
  stepModule fuel lookupMod emisor (st.getChild "u_tx") (envTx x)

/-- El tic del receptor de adentro: le llega lo que el emisor saca en ese
    mismo tic, pasado por el aire. -/
def pasoRxEn (st : ModState) (x : Entrada) : ModState × HEnv :=
  stepModule fuel lookupMod receptor (st.getChild "u_rx")
    (envRx (pasoTxEn fuel lookupMod st x).2 x)

/-- El tic del verificador de adentro: le llega lo que el receptor saca en ese
    mismo tic. -/
def pasoFcsEn (st : ModState) (x : Entrada) : ModState × HEnv :=
  stepModule fuel lookupMod verificador (st.getChild "u_fcs")
    (envFcs (pasoRxEn fuel lookupMod st x).2)

/-- Una ronda de la caja: les da el tic a los tres, en orden, y anota en su
    entorno lo que sale de cada uno. -/
theorem ronda_caja (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) (st : ModState) (e : HEnv) :
    combRound (fuel + 1) lookupMod caja st e =
      ([("u_tx", (pasoTxEn fuel lookupMod st (entradaDe e)).1),
        ("u_rx", (pasoRxEn fuel lookupMod st (entradaDe e)).1),
        ("u_fcs", (pasoFcsEn fuel lookupMod st (entradaDe e)).1)],
       ((((((((((e.setBit "u_tx_activo"
          ((pasoTxEn fuel lookupMod st (entradaDe e)).2.bits "activo")).setBit "u_tx_mezclado"
          ((pasoTxEn fuel lookupMod st (entradaDe e)).2.bits "mezclado")).setBit "u_tx_pide"
          ((pasoTxEn fuel lookupMod st (entradaDe e)).2.bits "pide")).setBit "u_tx_claro"
          ((pasoTxEn fuel lookupMod st (entradaDe e)).2.bits "claro")).setBit "u_rx_sale"
          ((pasoRxEn fuel lookupMod st (entradaDe e)).2.bits "sale")).setBit "u_rx_claro"
          ((pasoRxEn fuel lookupMod st (entradaDe e)).2.bits "claro")).setBit "u_rx_termino"
          ((pasoRxEn fuel lookupMod st (entradaDe e)).2.bits "termino")).setBit "u_rx_limpiar"
          ((pasoRxEn fuel lookupMod st (entradaDe e)).2.bits "limpiar")).setBV "u_fcs_acc_out"
          ((pasoFcsEn fuel lookupMod st (entradaDe e)).2.bvs 32 "acc_out")).setBit "u_fcs_ok"
          ((pasoFcsEn fuel lookupMod st (entradaDe e)).2.bits "ok"))) := by
  have h1 := fun acc => subStepFn_some fuel lookupMod st acc subTx emisor hTx
  have h2 := fun acc => subStepFn_some fuel lookupMod st acc subRx receptor hRx
  have h3 := fun acc => subStepFn_some fuel lookupMod st acc subFcs verificador hFcs
  simp only [combRound, subStep, submods_caja, caja_sin_cables, caja_sin_memorias,
    combLoad, evalWires, List.foldl, h1, h2, h3]
  rfl

/-- Una ronda no toca las entradas de la caja. -/
theorem ronda_respeta (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) (st : ModState) (e : HEnv) :
    entradaDe (combRound (fuel + 1) lookupMod caja st e).2 = entradaDe e := by
  rw [ronda_caja fuel lookupMod hTx hRx hFcs]
  simp [entradaDe, HEnv.setBit, HEnv.setBV]

/-- Varias rondas seguidas tampoco. -/
theorem rondas_respetan (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) (st : ModState) (e : HEnv)
    (k : Nat) :
    entradaDe (Nat.repeat (fun e => (combRound (fuel + 1) lookupMod caja st e).2) k e) =
      entradaDe e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show entradaDe (combRound (fuel + 1) lookupMod caja st _).2 = _
    rw [ronda_respeta fuel lookupMod hTx hRx hFcs, ih]

theorem entradaDe_env0 (st : ModState) (inEnv : HEnv) :
    entradaDe (env0Of caja st inEnv) = entradaDe inEnv := by
  simp [entradaDe, env0Of, entradas_caja, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]

/-- **Un tic de la caja.** La caja `TramaWifi` hace lo que uno espera: le da un
    tic al emisor con las entradas de la caja, un tic al receptor con lo que el
    emisor saca en ese mismo tic (pasado por el aire) y un tic al verificador
    con lo que el receptor saca en ese mismo tic. Y por sus salidas saca lo que
    sale de ellos. -/
theorem paso_caja (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) (st : ModState) (inEnv : HEnv) :
    ((stepModule (fuel + 1) lookupMod caja st inEnv).1.getChild "u_tx" =
      (pasoTxEn fuel lookupMod st (entradaDe inEnv)).1) ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).1.getChild "u_rx" =
      (pasoRxEn fuel lookupMod st (entradaDe inEnv)).1) ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).1.getChild "u_fcs" =
      (pasoFcsEn fuel lookupMod st (entradaDe inEnv)).1) ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "pide" =
      (pasoTxEn fuel lookupMod st (entradaDe inEnv)).2.bits "pide") ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "aire_activo" =
      (pasoTxEn fuel lookupMod st (entradaDe inEnv)).2.bits "activo") ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "aire_bit" =
      (pasoTxEn fuel lookupMod st (entradaDe inEnv)).2.bits "mezclado") ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "sale" =
      (pasoRxEn fuel lookupMod st (entradaDe inEnv)).2.bits "sale") ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "recibido" =
      (pasoRxEn fuel lookupMod st (entradaDe inEnv)).2.bits "claro") ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "termino" =
      (pasoRxEn fuel lookupMod st (entradaDe inEnv)).2.bits "termino") ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "buena" =
      ((pasoRxEn fuel lookupMod st (entradaDe inEnv)).2.bits "termino" &&
        (pasoFcsEn fuel lookupMod st (entradaDe inEnv)).2.bits "ok")) ∧
    ((stepModule (fuel + 1) lookupMod caja st inEnv).2.bits "mala" =
      ((pasoRxEn fuel lookupMod st (entradaDe inEnv)).2.bits "termino" &&
        !(pasoFcsEn fuel lookupMod st (entradaDe inEnv)).2.bits "ok")) := by
  -- El entorno despues de las 10 rondas de asentamiento.
  have hS := rondas_respetan fuel lookupMod hTx hRx hFcs st (env0Of caja st inEnv) 10
  rw [entradaDe_env0] at hS
  rw [stepModule_eq]
  simp only [caja_sin_memorias, caja_sin_cables, puertos_caja, syncLoad, evalWires, List.foldl]
  generalize Nat.repeat (fun e => (combRound (fuel + 1) lookupMod caja st e).2) 10
    (env0Of caja st inEnv) = eS at hS ⊢
  rw [ronda_caja fuel lookupMod hTx hRx hFcs st eS, hS]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [salidas_caja, outFold, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty]

/-! ## Un tic de la caja, contra las reglas -/

/-- Lo que le llega al verificador en un tic, dicho con las reglas. -/
def envFcsDe (s : Estado) (x : Entrada) : HEnv :=
  (((HEnv.empty.setBit "clear" (Receptor.limpiar s.rx)).setBit "valid"
    (Receptor.sale s.rx (Emisor.activo s.tx))).setBV "word"
    (if Receptor.claro s.rx (bitRecibido s x) then 1#1 else 0#1)).setBV "expected" residuo

theorem pasoTxEn_reglas (st : ModState) (x : Entrada) (s : Emisor.Estado)
    (h : estadoTxDe (st.getChild "u_tx") = s) :
    estadoTxDe (pasoTxEn fuel lookupMod st x).1 = Emisor.siguiente s x.enviar x.semilla x.dato ∧
    (pasoTxEn fuel lookupMod st x).2.bits "activo" = Emisor.activo s ∧
    (pasoTxEn fuel lookupMod st x).2.bits "mezclado" = Emisor.mezclado s x.enviar x.dato ∧
    (pasoTxEn fuel lookupMod st x).2.bits "pide" = Emisor.pide s ∧
    (pasoTxEn fuel lookupMod st x).2.bits "claro" = Emisor.claro s x.enviar x.dato := by
  have he := paso_emisor fuel lookupMod (st.getChild "u_tx") (envTx x)
  rw [h, envTx_enviar, envTx_semilla, envTx_dato] at he
  exact he

theorem pasoRxEn_reglas (st : ModState) (x : Entrada) (s : Estado)
    (htx : estadoTxDe (st.getChild "u_tx") = s.tx)
    (hrx : estadoRxDe (st.getChild "u_rx") = s.rx) :
    estadoRxDe (pasoRxEn fuel lookupMod st x).1 =
      Receptor.siguiente s.rx (Emisor.activo s.tx) (bitRecibido s x) ∧
    (pasoRxEn fuel lookupMod st x).2.bits "sale" = Receptor.sale s.rx (Emisor.activo s.tx) ∧
    (pasoRxEn fuel lookupMod st x).2.bits "claro" = Receptor.claro s.rx (bitRecibido s x) ∧
    (pasoRxEn fuel lookupMod st x).2.bits "termino" =
      Receptor.termino s.rx (Emisor.activo s.tx) ∧
    (pasoRxEn fuel lookupMod st x).2.bits "limpiar" = Receptor.limpiar s.rx := by
  obtain ⟨_, hact, hmez, _, _⟩ := pasoTxEn_reglas fuel lookupMod st x s.tx htx
  have hr := paso_receptor fuel lookupMod (st.getChild "u_rx")
    (envRx (pasoTxEn fuel lookupMod st x).2 x)
  rw [hrx, envRx_activo, envRx_llega, hact, hmez] at hr
  exact hr

theorem pasoFcsEn_reglas (st : ModState) (x : Entrada) (s : Estado)
    (htx : estadoTxDe (st.getChild "u_tx") = s.tx)
    (hrx : estadoRxDe (st.getChild "u_rx") = s.rx) :
    pasoFcsEn fuel lookupMod st x =
      stepModule fuel lookupMod verificador (st.getChild "u_fcs") (envFcsDe s x) := by
  obtain ⟨_, hsale, hclaro, _, hlimpiar⟩ := pasoRxEn_reglas fuel lookupMod st x s htx hrx
  unfold pasoFcsEn envFcs
  rw [hsale, hclaro, hlimpiar]
  rfl

/-! ## La caja, todos los tics -/

/-- Las entradas de la caja, tic por tic, leidas como las de las reglas. -/
def entradasDe (ins : Nat → HEnv) : Nat → Entrada := fun n => entradaDe (ins n)

/-- Lo que le llega al verificador, tic por tic. -/
def entradaFcs (es : Nat → Entrada) : Nat → HEnv := fun n => envFcsDe (correr es n) (es n)

/-- Recien encendida, la caja tiene adentro a los tres recien encendidos. -/
theorem hijos_iniciales (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) :
    (initModState (fuel + 1) lookupMod caja).children =
      [("u_tx", initModState fuel lookupMod emisor),
       ("u_rx", initModState fuel lookupMod receptor),
       ("u_fcs", initModState fuel lookupMod verificador)] := by
  show (caja.submods.map fun sub =>
      match lookupMod sub.moduleName with
      | some cm => (sub.instName, initModState fuel lookupMod cm)
      | none => (sub.instName, ModState.empty)) = _
  rw [submods_caja]
  simp only [List.map, subTx, subRx, subFcs, hTx, hRx, hFcs]

theorem arranca_tx : estadoTxDe (initModState fuel lookupMod emisor) = Emisor.inicial := by
  cases fuel <;> rfl

theorem arranca_rx : estadoRxDe (initModState fuel lookupMod receptor) = Receptor.inicial := by
  cases fuel <;> rfl

/-- **En cada tic, adentro de la caja pasa lo que dicen las reglas.** Los
    registros del emisor y del receptor de adentro son los de `correr`, y el
    verificador de adentro esta como un verificador suelto al que le dieron,
    tic por tic, lo que entrego el receptor. -/
theorem caja_tras (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) (ins : Nat → HEnv) (n : Nat) :
    estadoTxDe ((stepN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).getChild "u_tx") =
      (correr (entradasDe ins) n).tx ∧
    estadoRxDe ((stepN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).getChild "u_rx") =
      (correr (entradasDe ins) n).rx ∧
    (stepN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).getChild "u_fcs" =
      stepN fuel lookupMod verificador (entradaFcs (entradasDe ins))
        (initModState fuel lookupMod verificador) n := by
  induction n with
  | zero =>
    have h := hijos_iniciales fuel lookupMod hTx hRx hFcs
    refine ⟨?_, ?_, ?_⟩
    · show estadoTxDe (ModState.getChild (initModState (fuel + 1) lookupMod caja) "u_tx") = _
      unfold ModState.getChild
      rw [h]
      exact arranca_tx fuel lookupMod
    · show estadoRxDe (ModState.getChild (initModState (fuel + 1) lookupMod caja) "u_rx") = _
      unfold ModState.getChild
      rw [h]
      exact arranca_rx fuel lookupMod
    · show ModState.getChild (initModState (fuel + 1) lookupMod caja) "u_fcs" = _
      unfold ModState.getChild
      rw [h]
      rfl
  | succ n ih =>
    obtain ⟨ihT, ihR, ihF⟩ := ih
    have hp := paso_caja fuel lookupMod hTx hRx hFcs
      (stepN (fuel + 1) lookupMod caja ins (initModState (fuel + 1) lookupMod caja) n) (ins n)
    have hT := pasoTxEn_reglas fuel lookupMod _ (entradaDe (ins n)) _ ihT
    have hR := pasoRxEn_reglas fuel lookupMod _ (entradaDe (ins n)) _ ihT ihR
    have hF := pasoFcsEn_reglas fuel lookupMod _ (entradaDe (ins n)) _ ihT ihR
    refine ⟨?_, ?_, ?_⟩
    · show estadoTxDe ((stepModule (fuel + 1) lookupMod caja _ (ins n)).1.getChild "u_tx") = _
      rw [hp.1, hT.1]
      rfl
    · show estadoRxDe ((stepModule (fuel + 1) lookupMod caja _ (ins n)).1.getChild "u_rx") = _
      rw [hp.2.1, hR.1]
      rfl
    · show (stepModule (fuel + 1) lookupMod caja _ (ins n)).1.getChild "u_fcs" = _
      rw [hp.2.2.1, hF, ihF]
      rfl

/-- Lo que sale del verificador de adentro en el tic `n`. -/
def salidaFcs (es : Nat → Entrada) (n : Nat) : HEnv :=
  outN fuel lookupMod verificador (entradaFcs es) (initModState fuel lookupMod verificador) n

/-- **Y por las salidas de la caja sale lo que dicen las reglas.** El veredicto
    es el del verificador de lambda-hdl, mirado cuando el receptor avisa que
    la trama termino. -/
theorem salidas_caja_tras (hTx : lookupMod "EmisorWifi" = some emisor)
    (hRx : lookupMod "ReceptorWifi" = some receptor)
    (hFcs : lookupMod "FoldChecker1x32" = some verificador) (ins : Nat → HEnv) (n : Nat) :
    (outN (fuel + 1) lookupMod caja ins (initModState (fuel + 1) lookupMod caja) n).bits "pide" =
      pideEn (entradasDe ins) n ∧
    (outN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).bits "aire_activo" =
      activoEn (entradasDe ins) n ∧
    (outN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).bits "aire_bit" =
      aireEn (entradasDe ins) n ∧
    (outN (fuel + 1) lookupMod caja ins (initModState (fuel + 1) lookupMod caja) n).bits "sale" =
      saleEn (entradasDe ins) n ∧
    (outN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).bits "recibido" =
      recibidoEn (entradasDe ins) n ∧
    (outN (fuel + 1) lookupMod caja ins
        (initModState (fuel + 1) lookupMod caja) n).bits "termino" =
      terminoEn (entradasDe ins) n ∧
    (outN (fuel + 1) lookupMod caja ins (initModState (fuel + 1) lookupMod caja) n).bits "buena" =
      (terminoEn (entradasDe ins) n &&
        (salidaFcs fuel lookupMod (entradasDe ins) n).bits "ok") ∧
    (outN (fuel + 1) lookupMod caja ins (initModState (fuel + 1) lookupMod caja) n).bits "mala" =
      (terminoEn (entradasDe ins) n &&
        !(salidaFcs fuel lookupMod (entradasDe ins) n).bits "ok") := by
  obtain ⟨hT, hR, hF⟩ := caja_tras fuel lookupMod hTx hRx hFcs ins n
  have hp := paso_caja fuel lookupMod hTx hRx hFcs
    (stepN (fuel + 1) lookupMod caja ins (initModState (fuel + 1) lookupMod caja) n) (ins n)
  have hTx' := pasoTxEn_reglas fuel lookupMod _ (entradaDe (ins n)) _ hT
  have hRx' := pasoRxEn_reglas fuel lookupMod _ (entradaDe (ins n)) _ hT hR
  have hFcs' := pasoFcsEn_reglas fuel lookupMod _ (entradaDe (ins n)) _ hT hR
  rw [hF] at hFcs'
  obtain ⟨_, _, _, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h4.trans hTx'.2.2.2.1
  · exact h5.trans hTx'.2.1
  · exact h6.trans hTx'.2.2.1
  · exact h7.trans hRx'.2.1
  · exact h8.trans hRx'.2.2.1
  · exact h9.trans hRx'.2.2.2.1
  · refine h10.trans ?_
    rw [hRx'.2.2.2.1, hFcs']
    rfl
  · refine h11.trans ?_
    rw [hRx'.2.2.2.1, hFcs']
    rfl

/-! ## El veredicto, con el teorema de lambda-hdl -/

theorem entradaFcs_clear (es : Nat → Entrada) (n : Nat) :
    (entradaFcs es n).bits "clear" = limpiarEn es n := by
  simp [entradaFcs, envFcsDe, limpiarEn, HEnv.setBit, HEnv.setBV]

theorem entradaFcs_valid (es : Nat → Entrada) (n : Nat) :
    (entradaFcs es n).bits "valid" = saleEn es n := by
  simp [entradaFcs, envFcsDe, saleEn, activoEn, HEnv.setBit, HEnv.setBV]

theorem entradaFcs_word (es : Nat → Entrada) (n : Nat) :
    (entradaFcs es n).bvs 1 "word" = (if recibidoEn es n then 1#1 else 0#1) := by
  simp [entradaFcs, envFcsDe, recibidoEn, HEnv.setBit, HEnv.setBV]

theorem entradaFcs_expected (es : Nat → Entrada) (n : Nat) :
    (entradaFcs es n).bvs 32 "expected" = residuo := by
  simp [entradaFcs, envFcsDe, HEnv.setBit, HEnv.setBV]

/-- Lo que el verificador fue acumulando es la cuenta del control sobre los
    bits que entrego el receptor. -/
theorem alimentado (es : Nat → Entrada) (t N : Nat)
    (h : ∀ k, k < N → saleEn es (t + 1 + k) = true) :
    (fedWords 1 (fun k => entradaFcs es (t + 1 + k)) N).foldl pasoPalabra (0xFFFFFFFF#32) =
      crcHasta (fun k => recibidoEn es (t + 1 + k)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hv : (entradaFcs es (t + 1 + N)).bits "valid" = true := by
      rw [entradaFcs_valid]
      exact h N (by omega)
    show (fedWords 1 (fun k => entradaFcs es (t + 1 + k)) N ++
        (if (entradaFcs es (t + 1 + N)).bits "valid" then
          [(entradaFcs es (t + 1 + N)).bvs 1 "word"] else [])).foldl pasoPalabra _ = _
    rw [hv, List.foldl_append, ih (fun k hk => h k (by omega)), entradaFcs_word]
    show pasoCrc _ ((if recibidoEn es (t + 1 + N) then 1#1 else 0#1) == 1#1) =
      pasoCrc _ (recibidoEn es (t + 1 + N))
    cases recibidoEn es (t + 1 + N) <;> rfl

/-- **El veredicto del verificador.** Si en el tic `t` se limpia y en los `N`
    tics siguientes recibe un bit por tic sin limpiarse, en el tic `t + 1 + N`
    dice si la cuenta del control sobre esos `N` bits da `residuo`. Sale del
    teorema `foldChecker_acc` de lambda-hdl; vale para cualquier contenido
    previo del verificador. -/
theorem veredicto (st0 : ModState) (es : Nat → Entrada) (t N : Nat)
    (hlimpia : limpiarEn es t = true)
    (hcorre : ∀ k, k < N → limpiarEn es (t + 1 + k) = false ∧ saleEn es (t + 1 + k) = true) :
    (outN fuel lookupMod verificador (entradaFcs es) st0 (t + 1 + N)).bits "ok" =
      (crcHasta (fun k => recibidoEn es (t + 1 + k)) N == residuo) := by
  have h := (foldChecker_acc 1 32 (0xFFFFFFFF#32) pasoCrcE pasoPalabra pasoCrcE_impl fuel
    lookupMod st0 (entradaFcs es) t N (by rw [entradaFcs_clear]; exact hlimpia)
    (fun k hk => by rw [entradaFcs_clear]; exact (hcorre k hk).1)).2
  rw [alimentado es t N (fun k hk => (hcorre k hk).2), entradaFcs_expected] at h
  exact h

end Caja

/-! ## Los teoremas, sobre el diseno completo

Desde aca se habla de `disenioTrama`, el diseno que se convierte a Verilog: la
caja `TramaWifi` con el emisor, el receptor y el verificador adentro.
-/

/-- Un tic del diseno es un tic de la caja, buscando los modulos de adentro en
    el propio diseno. Es la definicion de `stepDesign`, sin mas. -/
theorem paso_disenio (st : ModState) (inEnv : HEnv) :
    stepDesign disenioTrama st inEnv =
      stepModule 5 disenioTrama.findModule caja st inEnv := rfl

/-- El diseno recien encendido. Es la definicion de `initDesignState`. -/
theorem inicio_disenio :
    initDesignState disenioTrama = initModState 5 disenioTrama.findModule caja := rfl

/-- Lo que sale del diseno en el tic `n`: se lo enciende y en el tic `i` se le
    dan las entradas `ins i` (`enviar`, `semilla`, `dato` y `ruido`). -/
def salidaTrama (ins : Nat → HEnv) (n : Nat) : HEnv :=
  outN 5 disenioTrama.findModule caja ins (initDesignState disenioTrama) n

/-- **Las salidas del diseno son las de las reglas, en todos los tics.** -/
theorem salidaTrama_eq (ins : Nat → HEnv) (n : Nat) :
    (salidaTrama ins n).bits "pide" = pideEn (entradasDe ins) n ∧
    (salidaTrama ins n).bits "aire_activo" = activoEn (entradasDe ins) n ∧
    (salidaTrama ins n).bits "aire_bit" = aireEn (entradasDe ins) n ∧
    (salidaTrama ins n).bits "sale" = saleEn (entradasDe ins) n ∧
    (salidaTrama ins n).bits "recibido" = recibidoEn (entradasDe ins) n ∧
    (salidaTrama ins n).bits "termino" = terminoEn (entradasDe ins) n ∧
    (salidaTrama ins n).bits "buena" =
      (terminoEn (entradasDe ins) n &&
        (salidaFcs 4 disenioTrama.findModule (entradasDe ins) n).bits "ok") ∧
    (salidaTrama ins n).bits "mala" =
      (terminoEn (entradasDe ins) n &&
        !(salidaFcs 4 disenioTrama.findModule (entradasDe ins) n).bits "ok") := by
  have e : salidaTrama ins n = outN (4 + 1) disenioTrama.findModule caja ins
      (initModState (4 + 1) disenioTrama.findModule caja) n := by
    unfold salidaTrama
    rw [inicio_disenio]
  rw [e]
  exact salidas_caja_tras 4 disenioTrama.findModule buscar_tx buscar_rx buscar_fcs ins n

/-- El ruido del tic `n` (entrada `ruido`). -/
def ruidoEn (ins : Nat → HEnv) (n : Nat) : Bool := (ins n).bits "ruido"

/-- **Se manda una trama por el diseno.** Lo mismo que `Manda`, dicho sobre las
    patas de la caja: en el tic `t` no hay senal en el aire y se pide `enviar`
    con la semilla `sem`; desde el tic `t + 17` se dan los `n` bits de `d`, uno
    por tic, con `enviar` en 1; en el tic `t + 17 + n` se baja `enviar`. -/
structure MandaTrama (ins : Nat → HEnv) (t n : Nat) (sem : BitVec 7) (d : Nat → Bool) :
    Prop where
  libre : (salidaTrama ins t).bits "aire_activo" = false
  empezar : (ins t).bits "enviar" = true
  semilla : (ins t).bvs 7 "semilla" = sem
  seguir : ∀ k, k < n → (ins (t + 17 + k)).bits "enviar" = true ∧
    (ins (t + 17 + k)).bits "dato" = d k
  cortar : (ins (t + 17 + n)).bits "enviar" = false

theorem MandaTrama.aReglas {ins : Nat → HEnv} {t n : Nat} {sem : BitVec 7} {d : Nat → Bool}
    (h : MandaTrama ins t n sem d) : Manda (entradasDe ins) t n sem d where
  libre := by rw [← (salidaTrama_eq ins t).2.1]; exact h.libre
  empezar := h.empezar
  semilla := h.semilla
  seguir := h.seguir
  cortar := h.cortar

section Finales

variable {ins : Nat → HEnv} {t n : Nat} {sem : BitVec 7} {d : Nat → Bool}

/-- **Lo que va por el aire.** Durante los `48 + n` tics de la trama hay senal,
    y el bit del aire es el que toca (un cero del arranque, un bit de la trama
    o un bit de su control) dado vuelta segun la secuencia de la semilla. -/
theorem trama_en_el_aire (h : MandaTrama ins t n sem d) (j : Nat) (hj : j < 48 + n) :
    (salidaTrama ins (t + 1 + j)).bits "aire_activo" = true ∧
    (salidaTrama ins (t + 1 + j)).bits "aire_bit" = (campo d n j != secuencia sem j) := by
  obtain ⟨_, h2, h3, _⟩ := salidaTrama_eq ins (t + 1 + j)
  rw [h2, h3]
  exact ⟨(tx_en_la_trama h.aReglas j hj).1, aire_en_la_trama h.aReglas j hj⟩

/-- El emisor pide cada bit de la trama en su tic. -/
theorem trama_pide (h : MandaTrama ins t n sem d) (k : Nat) (hk : k ≤ n) :
    (salidaTrama ins (t + 17 + k)).bits "pide" = true := by
  rw [(salidaTrama_eq ins (t + 17 + k)).1]
  simp [pideEn, Emisor.pide, tx_trama h.aReglas k hk]

/-- **Lo que entrega el receptor.** Si el ruido no toca los 7 bits con que el
    receptor arma la semilla, en el tic `t + 17 + k` el receptor entrega un
    bit, y es el bit `k` de "la trama y su control", dado vuelta solo si en ese
    tic hubo ruido. No se pide nada sobre el ruido en los 9 bits reservados. -/
theorem trama_llega (h : MandaTrama ins t n sem d)
    (hsemilla : ∀ j, j < 7 → ruidoEn ins (t + 1 + j) = false) (k : Nat) (hk : k < n + 32) :
    (salidaTrama ins (t + 17 + k)).bits "sale" = true ∧
    (salidaTrama ins (t + 17 + k)).bits "recibido" =
      (conFcs d n k != ruidoEn ins (t + 17 + k)) := by
  obtain ⟨_, _, _, h4, h5, _⟩ := salidaTrama_eq ins (t + 17 + k)
  obtain ⟨hs, hr, _⟩ := entrega_en_la_trama h.aReglas hsemilla k hk
  rw [h4, h5]
  exact ⟨hs, hr⟩

/-- **Sin ruido, llega lo que se mando.** El bit `k` de la trama sale del
    receptor en el tic `t + 17 + k`, igual a como entro al emisor. -/
theorem sin_ruido_llega_lo_mandado (h : MandaTrama ins t n sem d)
    (hsemilla : ∀ j, j < 7 → ruidoEn ins (t + 1 + j) = false) (k : Nat) (hk : k < n)
    (hsin : ruidoEn ins (t + 17 + k) = false) :
    (salidaTrama ins (t + 17 + k)).bits "sale" = true ∧
    (salidaTrama ins (t + 17 + k)).bits "recibido" = d k := by
  obtain ⟨hs, hr⟩ := trama_llega h hsemilla k (by omega)
  refine ⟨hs, ?_⟩
  rw [hr, hsin]
  simp [conFcs, hk]

/-- **El veredicto, en general.** En el tic `t + 17 + n + 32` el receptor avisa
    que la trama termino, y la da por buena exactamente cuando la cuenta del
    control sobre los bits que entrego da `residuo`. -/
theorem veredicto_de_la_trama (h : MandaTrama ins t n sem d)
    (hsemilla : ∀ j, j < 7 → ruidoEn ins (t + 1 + j) = false) :
    (salidaTrama ins (t + 17 + n + 32)).bits "termino" = true ∧
    (salidaTrama ins (t + 17 + n + 32)).bits "buena" =
      (crcHasta (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) (n + 32) == residuo) ∧
    (salidaTrama ins (t + 17 + n + 32)).bits "mala" =
      !(crcHasta (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) (n + 32) == residuo) := by
  have hm := h.aReglas
  obtain ⟨_, _, _, _, _, h6, h7, h8⟩ := salidaTrama_eq ins (t + 17 + n + 32)
  obtain ⟨_, hterm, _⟩ := termina_la_trama hm hsemilla
  have hv := veredicto 4 disenioTrama.findModule
    (initModState 4 disenioTrama.findModule verificador) (entradasDe ins) (t + 16) (n + 32)
    (limpia_antes_de_la_trama hm hsemilla)
    (fun k hk => by
      have e : t + 16 + 1 + k = t + 17 + k := by omega
      rw [e]
      obtain ⟨hs, _, hl⟩ := entrega_en_la_trama hm hsemilla k hk
      exact ⟨hl, hs⟩)
  have hc : crcHasta (fun k => recibidoEn (entradasDe ins) (t + 16 + 1 + k)) (n + 32) =
      crcHasta (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) (n + 32) := by
    apply crcHasta_congr
    intro k hk
    have e : t + 16 + 1 + k = t + 17 + k := by omega
    show recibidoEn (entradasDe ins) (t + 16 + 1 + k) = _
    rw [e]
    exact (entrega_en_la_trama hm hsemilla k hk).2.1
  have e2 : t + 16 + 1 + (n + 32) = t + 17 + n + 32 := by omega
  rw [e2, hc] at hv
  have hok : (salidaFcs 4 disenioTrama.findModule (entradasDe ins) (t + 17 + n + 32)).bits "ok" =
      (crcHasta (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) (n + 32) == residuo) := hv
  rw [h6, h7, h8, hterm, hok]
  simp

/-- **Una trama sin ruido se da por buena.** Para cualquier trama, de cualquier
    largo y con cualquier semilla: si el ruido no toca ni los 7 bits de la
    semilla ni los bits de la trama y su control, en el tic `t + 17 + n + 32`
    el receptor avisa que termino y `buena` esta en 1. -/
theorem trama_sin_ruido_es_buena (h : MandaTrama ins t n sem d)
    (hsemilla : ∀ j, j < 7 → ruidoEn ins (t + 1 + j) = false)
    (hsin : ∀ k, k < n + 32 → ruidoEn ins (t + 17 + k) = false) :
    (salidaTrama ins (t + 17 + n + 32)).bits "termino" = true ∧
    (salidaTrama ins (t + 17 + n + 32)).bits "buena" = true ∧
    (salidaTrama ins (t + 17 + n + 32)).bits "mala" = false := by
  obtain ⟨ht, hb, hm⟩ := veredicto_de_la_trama h hsemilla
  have hc := sin_cambios_da_el_residuo d n
    (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) (fun i hi => by simp [hsin i hi])
  rw [hc] at hb hm
  exact ⟨ht, by simpa using hb, by simpa using hm⟩

/-- **Un bit cambiado se nota siempre.** Para cualquier trama, de cualquier
    largo y con cualquier semilla: si el ruido da vuelta un solo bit de la
    trama o de su control, el que sea, en el tic `t + 17 + n + 32` el receptor
    avisa que termino y `mala` esta en 1. -/
theorem trama_con_un_bit_cambiado_es_mala (h : MandaTrama ins t n sem d)
    (hsemilla : ∀ j, j < 7 → ruidoEn ins (t + 1 + j) = false) (j : Nat) (hj : j < n + 32)
    (hruido : ruidoEn ins (t + 17 + j) = true)
    (hotros : ∀ k, k < n + 32 → k ≠ j → ruidoEn ins (t + 17 + k) = false) :
    (salidaTrama ins (t + 17 + n + 32)).bits "termino" = true ∧
    (salidaTrama ins (t + 17 + n + 32)).bits "mala" = true ∧
    (salidaTrama ins (t + 17 + n + 32)).bits "buena" = false := by
  obtain ⟨ht, hb, hm⟩ := veredicto_de_la_trama h hsemilla
  have hc := un_bit_cambiado_no_da_el_residuo d n
    (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) j hj (by simp [hruido])
    (fun i hi hne => by simp [hotros i hi hne])
  have hf : (crcHasta (fun k => conFcs d n k != ruidoEn ins (t + 17 + k)) (n + 32) == residuo) =
      false := by simpa using hc
  rw [hf] at hb hm
  exact ⟨ht, by simpa using hm, hb⟩

/-- **Al terminar, el aire queda libre.** En el mismo tic del veredicto ya no
    hay senal: se puede pedir otra trama, y para ella valen los mismos
    teoremas. -/
theorem aire_libre_al_terminar (h : MandaTrama ins t n sem d) :
    (salidaTrama ins (t + 17 + n + 32)).bits "aire_activo" = false := by
  rw [(salidaTrama_eq ins (t + 17 + n + 32)).2.1]
  exact tx_fin h.aReglas

end Finales

/-! ## La simulacion y los teoremas hablan de lo mismo

Para simular, lambda-hdl trae `runDesign`: se le da una lista de entradas y
devuelve la lista de salidas. Los teoremas de arriba estan escritos con `outN`,
que da la salida de un tic. El repo no trae el lema que une las dos formas; es
este, y vale para cualquier diseno.
-/

/-- Simular un diseno con `runDesign` durante `k` tics da, tic por tic, lo
    mismo que `outN`. -/
theorem runDesign_eq_outN (d : HDesign) (m : HModule) (hm : d.findModule d.top = some m)
    (ins : Nat → HEnv) (k : Nat) :
    runDesign d ((List.range k).map ins) =
      (List.range k).map fun n =>
        outN (d.modules.length + 1) d.findModule m ins (initDesignState d) n := by
  have hstep : ∀ (st : ModState) (inEnv : HEnv),
      stepDesign d st inEnv = stepModule (d.modules.length + 1) d.findModule m st inEnv := by
    intro st inEnv
    simp only [stepDesign, hm]
  have key : ∀ k, ((List.range k).map ins).foldl
      (fun (acc : ModState × List HEnv) (inp : HEnv) =>
        ((stepDesign d acc.1 inp).1, acc.2 ++ [(stepDesign d acc.1 inp).2]))
      (initDesignState d, []) =
      (stepN (d.modules.length + 1) d.findModule m ins (initDesignState d) k,
       (List.range k).map fun n =>
         outN (d.modules.length + 1) d.findModule m ins (initDesignState d) n) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp [hstep, stepN, outN]
  exact congrArg Prod.snd (key k)

/-- En particular, para la caja: lo que da la simulacion del diseno completo
    es, tic por tic, la salida de la que hablan los teoremas. -/
theorem simulacion_eq (ins : Nat → HEnv) (k : Nat) :
    runDesign disenioTrama ((List.range k).map ins) = (List.range k).map (salidaTrama ins) :=
  runDesign_eq_outN disenioTrama caja buscar_top ins k

end Wifi
