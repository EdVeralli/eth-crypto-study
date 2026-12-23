import Serie.TeoremasCircuito

/-!
# El diseno completo: la caja `EnlaceSerie`

`TeoremasCircuito.lean` demuestra los teoremas para el transmisor y el receptor
conectados "a mano": se toma la salida de uno y se la da de entrada al otro.

Pero lo que se convierte a Verilog es otra cosa: la caja `EnlaceSerie`, un
modulo de lambda-hdl que tiene adentro a los dos como submodulos. Aca se
demuestra que esa caja hace exactamente lo mismo, y con eso los teoremas pasan
a valer para el diseno completo, `disenioEnlace`.

De lambda-hdl se usan aca `StepCongr.stepModule_eq` (un tic de un modulo
cualquiera, desarmado en sus etapas), `StepCongr.combRound` y
`StepCongr.subStepFn` (la etapa en que un modulo le da el tic a los de adentro).
El repo no trae lemas para razonar sobre modulos con submodulos; los que hacen
falta para esta caja estan escritos aca.
-/

namespace Serie

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming LambdaHDL.DAG

/-! ## Como esta armada la caja -/

def subTx : SubModInst :=
  { instName := "u_tx", moduleName := "UARTTx",
    inWires := [{ portName := "tx_valid", ty := .bit, expr := .ref .bit "enviar" },
                { portName := "tx_data", ty := .bv 8, expr := .ref (.bv 8) "dato" }],
    outPorts := [{ name := "tx_ready", ty := .bit }, { name := "tx_busy", ty := .bit },
                 { name := "tx_out", ty := .bit }] }

def subRx : SubModInst :=
  { instName := "u_rx", moduleName := "ReceptorSerie",
    inWires := [{ portName := "rx", ty := .bit, expr := .ref .bit "u_tx_tx_out" }],
    outPorts := [{ name := "llego", ty := .bit }, { name := "dato", ty := .bv 8 },
                 { name := "ocupado", ty := .bit }] }

theorem submods_enlace : enlace.submods = [subTx, subRx] := rfl
theorem enlace_sin_cables : enlace.wires = [] := rfl
theorem enlace_sin_memorias : enlace.mems = [] := rfl
theorem entradas_enlace : enlace.inputs =
    [{ name := "enviar", ty := .bit }, { name := "dato", ty := .bv 8 }] := rfl
theorem salidas_enlace : enlace.outputs = [
    { name := "listo", ty := .bit, expr := .ref .bit "u_tx_tx_ready" },
    { name := "linea", ty := .bit, expr := .ref .bit "u_tx_tx_out" },
    { name := "llego", ty := .bit, expr := .ref .bit "u_rx_llego" },
    { name := "recibido", ty := .bv 8, expr := .ref (.bv 8) "u_rx_dato" } ] := rfl
theorem puertos_enlace : combPortCount enlace = 6 := rfl
theorem buscar_tx : disenioEnlace.findModule "UARTTx" = some transmisor := rfl
theorem buscar_rx : disenioEnlace.findModule "ReceptorSerie" = some receptor := rfl
theorem buscar_top : disenioEnlace.findModule "EnlaceSerie" = some enlace := rfl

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

/-- Lo que la caja le pasa al transmisor: sus propias entradas `enviar` y `dato`. -/
def entradaTxDesde (e : HEnv) : HEnv :=
  (HEnv.empty.setBit "tx_valid" (e.bits "enviar")).setBV "tx_data" (e.bvs 8 "dato")

section Caja

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- El tic del transmisor de adentro de la caja. -/
def pasoTxEn (st : ModState) (e : HEnv) : ModState × HEnv :=
  stepModule fuel lookupMod transmisor (st.getChild "u_tx") (entradaTxDesde e)

/-- El tic del receptor de adentro de la caja: por `rx` le entra el `tx_out`
    del transmisor en ese mismo tic. -/
def pasoRxEn (st : ModState) (e : HEnv) : ModState × HEnv :=
  stepModule fuel lookupMod receptor (st.getChild "u_rx")
    (HEnv.empty.setBit "rx" ((pasoTxEn fuel lookupMod st e).2.bits "tx_out"))

theorem ronda_enlace (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) (st : ModState) (e : HEnv) :
    combRound (fuel + 1) lookupMod enlace st e =
      ([("u_tx", (pasoTxEn fuel lookupMod st e).1), ("u_rx", (pasoRxEn fuel lookupMod st e).1)],
       (((((e.setBit "u_tx_tx_ready" ((pasoTxEn fuel lookupMod st e).2.bits "tx_ready")).setBit
          "u_tx_tx_busy" ((pasoTxEn fuel lookupMod st e).2.bits "tx_busy")).setBit
          "u_tx_tx_out" ((pasoTxEn fuel lookupMod st e).2.bits "tx_out")).setBit
          "u_rx_llego" ((pasoRxEn fuel lookupMod st e).2.bits "llego")).setBV
          "u_rx_dato" ((pasoRxEn fuel lookupMod st e).2.bvs 8 "dato")).setBit
          "u_rx_ocupado" ((pasoRxEn fuel lookupMod st e).2.bits "ocupado")) := by
  have h1 := fun acc => subStepFn_some fuel lookupMod st acc subTx transmisor hTx
  have h2 := fun acc => subStepFn_some fuel lookupMod st acc subRx receptor hRx
  simp only [combRound, subStep, submods_enlace, enlace_sin_cables, enlace_sin_memorias,
    combLoad, evalWires, List.foldl, h1, h2]
  rfl

/-- Una ronda no toca las entradas de la caja. -/
theorem ronda_respeta (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) (st : ModState) (e : HEnv) :
    entradaTxDesde (combRound (fuel + 1) lookupMod enlace st e).2 = entradaTxDesde e := by
  rw [ronda_enlace fuel lookupMod hTx hRx]
  simp [entradaTxDesde, HEnv.setBit, HEnv.setBV]

/-- Varias rondas seguidas tampoco. -/
theorem rondas_respetan (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) (st : ModState) (e : HEnv) (k : Nat) :
    entradaTxDesde
      (Nat.repeat (fun e => (combRound (fuel + 1) lookupMod enlace st e).2) k e) =
      entradaTxDesde e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show entradaTxDesde (combRound (fuel + 1) lookupMod enlace st _).2 = _
    rw [ronda_respeta fuel lookupMod hTx hRx, ih]

/-- Los tics de adentro dependen de `e` solo por las entradas de la caja. -/
theorem pasoTxEn_congr (st : ModState) (e e' : HEnv) (h : entradaTxDesde e' = entradaTxDesde e) :
    pasoTxEn fuel lookupMod st e' = pasoTxEn fuel lookupMod st e := by
  unfold pasoTxEn
  rw [h]

theorem pasoRxEn_congr (st : ModState) (e e' : HEnv) (h : entradaTxDesde e' = entradaTxDesde e) :
    pasoRxEn fuel lookupMod st e' = pasoRxEn fuel lookupMod st e := by
  unfold pasoRxEn
  rw [pasoTxEn_congr fuel lookupMod st e e' h]

/-- Lo que la caja le pasa al transmisor, leido de las entradas de la caja. -/
def entradaTxDe (inEnv : HEnv) : HEnv :=
  (HEnv.empty.setBit "tx_valid" (inEnv.bits "enviar")).setBV "tx_data" (inEnv.bvs 8 "dato")

theorem entradaTxDesde_env0 (st : ModState) (inEnv : HEnv) :
    entradaTxDesde (env0Of enlace st inEnv) = entradaTxDe inEnv := by
  simp [entradaTxDesde, entradaTxDe, env0Of, entradas_enlace, HEnv.setVal, HEnv.setBit,
    HEnv.setBV, HEnv.lookup]

/-- **Un tic de la caja.** La caja `EnlaceSerie` hace lo que uno espera: le da
    un tic al transmisor de adentro con las entradas de la caja, le da un tic al
    receptor de adentro con `rx` igual al `tx_out` del transmisor en ese mismo
    tic, y saca por sus salidas lo que sale de ellos. -/
theorem paso_enlace (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) (st : ModState) (inEnv : HEnv) :
    ((stepModule (fuel + 1) lookupMod enlace st inEnv).1.getChild "u_tx" =
      (stepModule fuel lookupMod transmisor (st.getChild "u_tx") (entradaTxDe inEnv)).1) ∧
    ((stepModule (fuel + 1) lookupMod enlace st inEnv).1.getChild "u_rx" =
      (stepModule fuel lookupMod receptor (st.getChild "u_rx")
        (HEnv.empty.setBit "rx"
          ((stepModule fuel lookupMod transmisor (st.getChild "u_tx")
            (entradaTxDe inEnv)).2.bits "tx_out"))).1) ∧
    ((stepModule (fuel + 1) lookupMod enlace st inEnv).2.bits "listo" =
      (stepModule fuel lookupMod transmisor (st.getChild "u_tx")
        (entradaTxDe inEnv)).2.bits "tx_ready") ∧
    ((stepModule (fuel + 1) lookupMod enlace st inEnv).2.bits "linea" =
      (stepModule fuel lookupMod transmisor (st.getChild "u_tx")
        (entradaTxDe inEnv)).2.bits "tx_out") ∧
    ((stepModule (fuel + 1) lookupMod enlace st inEnv).2.bits "llego" =
      (stepModule fuel lookupMod receptor (st.getChild "u_rx")
        (HEnv.empty.setBit "rx"
          ((stepModule fuel lookupMod transmisor (st.getChild "u_tx")
            (entradaTxDe inEnv)).2.bits "tx_out"))).2.bits "llego") ∧
    ((stepModule (fuel + 1) lookupMod enlace st inEnv).2.bvs 8 "recibido" =
      (stepModule fuel lookupMod receptor (st.getChild "u_rx")
        (HEnv.empty.setBit "rx"
          ((stepModule fuel lookupMod transmisor (st.getChild "u_tx")
            (entradaTxDe inEnv)).2.bits "tx_out"))).2.bvs 8 "dato") := by
  -- El entorno despues de las 6 rondas de asentamiento.
  have hS := rondas_respetan fuel lookupMod hTx hRx st (env0Of enlace st inEnv) 6
  rw [entradaTxDesde_env0] at hS
  -- Los tics de adentro en la ronda final son los de las entradas de la caja.
  have hT : ∀ e, entradaTxDesde e = entradaTxDe inEnv → pasoTxEn fuel lookupMod st e =
      stepModule fuel lookupMod transmisor (st.getChild "u_tx") (entradaTxDe inEnv) := by
    intro e he
    unfold pasoTxEn
    rw [he]
  have hR : ∀ e, entradaTxDesde e = entradaTxDe inEnv → pasoRxEn fuel lookupMod st e =
      stepModule fuel lookupMod receptor (st.getChild "u_rx")
        (HEnv.empty.setBit "rx"
          ((stepModule fuel lookupMod transmisor (st.getChild "u_tx")
            (entradaTxDe inEnv)).2.bits "tx_out")) := by
    intro e he
    unfold pasoRxEn
    rw [hT e he]
  rw [stepModule_eq]
  simp only [enlace_sin_memorias, enlace_sin_cables, puertos_enlace, syncLoad, evalWires,
    List.foldl]
  generalize Nat.repeat (fun e => (combRound (fuel + 1) lookupMod enlace st e).2) 6
    (env0Of enlace st inEnv) = eS at hS ⊢
  rw [ronda_enlace fuel lookupMod hTx hRx st eS, hT eS hS, hR eS hS]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [salidas_enlace, outFold, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty]

/-! ## La caja, todos los tics -/

/-- Lo que la caja le pasa al transmisor de adentro, tic por tic. -/
def insTx (ins : Nat → HEnv) : Nat → HEnv := fun n => entradaTxDe (ins n)

/-- Recien encendida, la caja tiene adentro a los dos recien encendidos. -/
theorem hijos_iniciales (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) :
    (initModState (fuel + 1) lookupMod enlace).children =
      [("u_tx", initModState fuel lookupMod transmisor),
       ("u_rx", initModState fuel lookupMod receptor)] := by
  show (enlace.submods.map fun sub =>
      match lookupMod sub.moduleName with
      | some cm => (sub.instName, initModState fuel lookupMod cm)
      | none => (sub.instName, ModState.empty)) = _
  rw [submods_enlace]
  simp only [List.map, subTx, subRx, hTx, hRx]

theorem arranca_enlace (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) :
    (initModState (fuel + 1) lookupMod enlace).getChild "u_tx" =
      initModState fuel lookupMod transmisor ∧
    (initModState (fuel + 1) lookupMod enlace).getChild "u_rx" =
      initModState fuel lookupMod receptor := by
  have h := hijos_iniciales fuel lookupMod hTx hRx
  unfold ModState.getChild
  rw [h]
  exact ⟨rfl, rfl⟩

/-- **En cada tic, adentro de la caja estan los dos circuitos conectados.** El
    transmisor de adentro esta como el transmisor suelto, y el receptor de
    adentro como el receptor suelto con el cable puesto. -/
theorem enlace_tras (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) (ins : Nat → HEnv) (n : Nat) :
    (stepN (fuel + 1) lookupMod enlace ins
        (initModState (fuel + 1) lookupMod enlace) n).getChild "u_tx" =
      stepN fuel lookupMod transmisor (insTx ins) (initModState fuel lookupMod transmisor) n ∧
    (stepN (fuel + 1) lookupMod enlace ins
        (initModState (fuel + 1) lookupMod enlace) n).getChild "u_rx" =
      stepN fuel lookupMod receptor (entradaRx fuel lookupMod (insTx ins))
        (initModState fuel lookupMod receptor) n := by
  induction n with
  | zero => exact arranca_enlace fuel lookupMod hTx hRx
  | succ n ih =>
    obtain ⟨ihT, ihR⟩ := ih
    have hp := paso_enlace fuel lookupMod hTx hRx
      (stepN (fuel + 1) lookupMod enlace ins (initModState (fuel + 1) lookupMod enlace) n) (ins n)
    rw [ihT, ihR] at hp
    exact ⟨hp.1, hp.2.1⟩

/-- Y por las salidas de la caja sale lo que sale de ellos. -/
theorem salidas_enlace_tras (hTx : lookupMod "UARTTx" = some transmisor)
    (hRx : lookupMod "ReceptorSerie" = some receptor) (ins : Nat → HEnv) (n : Nat) :
    (outN (fuel + 1) lookupMod enlace ins
        (initModState (fuel + 1) lookupMod enlace) n).bits "listo" =
      (salidaTx fuel lookupMod (insTx ins) n).bits "tx_ready" ∧
    (outN (fuel + 1) lookupMod enlace ins
        (initModState (fuel + 1) lookupMod enlace) n).bits "linea" =
      lineaC fuel lookupMod (insTx ins) n ∧
    (outN (fuel + 1) lookupMod enlace ins
        (initModState (fuel + 1) lookupMod enlace) n).bits "llego" =
      llegaC fuel lookupMod (insTx ins) n ∧
    (outN (fuel + 1) lookupMod enlace ins
        (initModState (fuel + 1) lookupMod enlace) n).bvs 8 "recibido" =
      datoC fuel lookupMod (insTx ins) n := by
  obtain ⟨hT, hR⟩ := enlace_tras fuel lookupMod hTx hRx ins n
  have hp := paso_enlace fuel lookupMod hTx hRx
    (stepN (fuel + 1) lookupMod enlace ins (initModState (fuel + 1) lookupMod enlace) n) (ins n)
  rw [hT, hR] at hp
  exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

end Caja

/-! ## Los teoremas, sobre el diseno completo

Desde aca se habla de `disenioEnlace`, el diseno que se convierte a Verilog:
la caja `EnlaceSerie` con el transmisor y el receptor adentro.
-/

/-- Un tic del diseno es un tic de la caja, buscando los modulos de adentro en
    el propio diseno. Es la definicion de `stepDesign`, sin mas. -/
theorem paso_disenio (st : ModState) (inEnv : HEnv) :
    stepDesign disenioEnlace st inEnv =
      stepModule 4 disenioEnlace.findModule enlace st inEnv := rfl

/-- El diseno recien encendido. Es la definicion de `initDesignState`. -/
theorem inicio_disenio :
    initDesignState disenioEnlace = initModState 4 disenioEnlace.findModule enlace := rfl

/-- Lo que sale del diseno en el tic `n`: se lo enciende y en el tic `i` se le
    dan las entradas `ins i` (`enviar`, un bit, y `dato`, un byte). -/
def salidaEnlace (ins : Nat → HEnv) (n : Nat) : HEnv :=
  outN 4 disenioEnlace.findModule enlace ins (initDesignState disenioEnlace) n

/-- En el tic `n` el enlace toma un byte: le piden (`enviar`) y avisa que esta
    listo (`listo`). -/
def tomaE (ins : Nat → HEnv) (n : Nat) : Bool :=
  (ins n).bits "enviar" && (salidaEnlace ins n).bits "listo"

/-- Lo que hay en el cable en el tic `n` (salida `linea`). -/
def lineaE (ins : Nat → HEnv) (n : Nat) : Bool := (salidaEnlace ins n).bits "linea"

/-- En el tic `n` el enlace avisa que llego un byte (salida `llego`). -/
def llegaE (ins : Nat → HEnv) (n : Nat) : Bool := (salidaEnlace ins n).bits "llego"

/-- El byte que muestra el enlace en el tic `n` (salida `recibido`). -/
def recibidoE (ins : Nat → HEnv) (n : Nat) : BitVec 8 := (salidaEnlace ins n).bvs 8 "recibido"

/-- El byte que le piden mandar en el tic `n` (entrada `dato`). -/
def pedidoE (ins : Nat → HEnv) (n : Nat) : BitVec 8 := (ins n).bvs 8 "dato"

theorem salidaEnlace_eq (ins : Nat → HEnv) (n : Nat) :
    (salidaEnlace ins n).bits "listo" =
      (salidaTx 3 disenioEnlace.findModule (insTx ins) n).bits "tx_ready" ∧
    (salidaEnlace ins n).bits "linea" = lineaC 3 disenioEnlace.findModule (insTx ins) n ∧
    (salidaEnlace ins n).bits "llego" = llegaC 3 disenioEnlace.findModule (insTx ins) n ∧
    (salidaEnlace ins n).bvs 8 "recibido" = datoC 3 disenioEnlace.findModule (insTx ins) n :=
  salidas_enlace_tras 3 disenioEnlace.findModule buscar_tx buscar_rx ins n

theorem tomaE_eq (ins : Nat → HEnv) (n : Nat) :
    tomaE ins n = tomaC 3 disenioEnlace.findModule (insTx ins) n := by
  unfold tomaE tomaC
  rw [(salidaEnlace_eq ins n).1]
  simp [insTx, entradaTxDe, HEnv.setBit, HEnv.setBV]

theorem pedidoE_eq (ins : Nat → HEnv) (n : Nat) : pedidoE ins n = pedidoC (insTx ins) n := by
  simp [pedidoE, pedidoC, insTx, entradaTxDe, HEnv.setBit, HEnv.setBV]

theorem lineaE_eq (ins : Nat → HEnv) (n : Nat) :
    lineaE ins n = lineaC 3 disenioEnlace.findModule (insTx ins) n := (salidaEnlace_eq ins n).2.1

theorem llegaE_eq (ins : Nat → HEnv) (n : Nat) :
    llegaE ins n = llegaC 3 disenioEnlace.findModule (insTx ins) n := (salidaEnlace_eq ins n).2.2.1

theorem recibidoE_eq (ins : Nat → HEnv) (n : Nat) :
    recibidoE ins n = datoC 3 disenioEnlace.findModule (insTx ins) n :=
  (salidaEnlace_eq ins n).2.2.2

/-- **Todo lo que el enlace toma, llega.** Si en el tic `n` el enlace toma un
    byte (le piden `enviar` y esta `listo`), 40 tics despues levanta `llego` y
    en `recibido` esta ese mismo byte. Vale para cualquier byte y para
    cualquier forma de manejar las entradas. -/
theorem enlace_lo_tomado_llega (ins : Nat → HEnv) (n : Nat) (h : tomaE ins n = true) :
    llegaE ins (n + demora) = true ∧ recibidoE ins (n + demora) = pedidoE ins n := by
  rw [tomaE_eq] at h
  rw [llegaE_eq, recibidoE_eq, pedidoE_eq]
  exact circuito_lo_tomado_llega 3 disenioEnlace.findModule (insTx ins) n h

/-- **El enlace no inventa nada.** Si en el tic `n` levanta `llego`, es porque
    40 tics antes tomo un byte, y en `recibido` esta ese byte. -/
theorem enlace_no_inventa (ins : Nat → HEnv) (n : Nat) (h : llegaE ins n = true) :
    demora ≤ n ∧ tomaE ins (n - demora) = true ∧ recibidoE ins n = pedidoE ins (n - demora) := by
  rw [llegaE_eq] at h
  rw [tomaE_eq, recibidoE_eq, pedidoE_eq]
  exact circuito_no_inventa 3 disenioEnlace.findModule (insTx ins) n h

/-- **La trama en el cable es la correcta.** Si en el tic `n` el enlace toma el
    byte `b`, en los 40 tics siguientes en `linea` hay, de a 4 tics cada uno: un
    0 de arranque, los 8 bits de `b` empezando por el menos pesado, y un 1 de
    parada. -/
theorem enlace_trama (ins : Nat → HEnv) (n : Nat) (h : tomaE ins n = true)
    (j : Nat) (hj : j < 40) :
    lineaE ins (n + 1 + j) = bitDeTrama (pedidoE ins n) (j / ticsPorBit) := by
  rw [tomaE_eq] at h
  rw [lineaE_eq, pedidoE_eq]
  exact circuito_trama 3 disenioEnlace.findModule (insTx ins) n h j hj

/-- Los bytes que el enlace tomo antes del tic `n`, en orden. -/
def tomadosE (ins : Nat → HEnv) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => if tomaE ins n then tomadosE ins n ++ [pedidoE ins n] else tomadosE ins n

/-- Los bytes que el enlace aviso antes del tic `n`, en orden. -/
def recibidosE (ins : Nat → HEnv) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => if llegaE ins n then recibidosE ins n ++ [recibidoE ins n] else recibidosE ins n

theorem tomadosE_eq (ins : Nat → HEnv) (n : Nat) :
    tomadosE ins n = tomadosC 3 disenioEnlace.findModule (insTx ins) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tomadosE, tomadosC, tomaE_eq, pedidoE_eq, ih]

theorem recibidosE_eq (ins : Nat → HEnv) (n : Nat) :
    recibidosE ins n = recibidosC 3 disenioEnlace.findModule (insTx ins) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [recibidosE, recibidosC, llegaE_eq, recibidoE_eq, ih]

/-- **El teorema principal, sobre el diseno completo.** La tira de bytes que el
    enlace aviso hasta el tic `n + 40` es exactamente la tira de bytes que tomo
    hasta el tic `n`: los mismos, en el mismo orden, sin que falte ni sobre
    ninguno. Vale para tiras de cualquier largo y para cualquier forma de
    manejar las entradas. -/
theorem enlace_recibidos_eq_tomados (ins : Nat → HEnv) (n : Nat) :
    recibidosE ins (n + demora) = tomadosE ins n := by
  rw [recibidosE_eq, tomadosE_eq]
  exact circuito_recibidos_eq_tomados 3 disenioEnlace.findModule (insTx ins) n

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

/-- En particular, para el enlace: lo que da la simulacion del diseno completo
    es, tic por tic, la salida de la que hablan los teoremas. -/
theorem simulacion_eq (ins : Nat → HEnv) (k : Nat) :
    runDesign disenioEnlace ((List.range k).map ins) = (List.range k).map (salidaEnlace ins) :=
  runDesign_eq_outN disenioEnlace enlace buscar_top ins k

end Serie
