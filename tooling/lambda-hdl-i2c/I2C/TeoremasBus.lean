import I2C.TeoremasCircuito
import I2C.TeoremasReglas

/-!
# El diseno completo: la caja `BusI2C`

`TeoremasCircuito.lean` demuestra que cada circuito, solo, hace en cada tic lo
que dicen sus reglas. `TeoremasReglas.lean` demuestra las propiedades del bus
sobre las reglas. Falta unir las dos cosas, y eso se hace aca.

Lo que se convierte a Verilog es la caja `BusI2C`: un modulo de lambda-hdl que
tiene adentro al controlador y al periferico como submodulos. La caja los
conecta **en los dos sentidos**: lo que suelta el controlador le llega al
periferico, y lo que suelta el periferico le llega al controlador, en el mismo
tic. El cable de datos es la cuenta `suelta_c Y suelta_p`.

Aca se demuestra que un tic de esa caja es exactamente un tic del bus de las
reglas (`paso_bus`). Con eso, todos los teoremas de `TeoremasReglas.lean` pasan
a valer para el diseno completo, `disenioBus`.

De lambda-hdl se usan aca `StepCongr.stepModule_eq` (un tic de un modulo
cualquiera, desarmado en sus etapas), `StepCongr.combRound` y
`StepCongr.subStepFn` (la etapa en que un modulo le da el tic a los de
adentro), `stepN`, `outN`, `stepDesign`, `runDesign` e `initDesignState`.

Un detalle de como simula lambda-hdl, que aca importa. Para un modulo con
submodulos, la semantica da varias **rondas**: en cada una recorre los
submodulos en orden y anota lo que sale de cada uno. Las rondas son para que
los valores se asienten cuando un submodulo depende de otro. En esta caja la
dependencia va en los dos sentidos, asi que hay que mostrar que se asientan:
lo hacen en la primera ronda, porque lo que cada punta saca depende solo de
sus registros y no de lo que le entra en ese tic.
-/

namespace I2C

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming LambdaHDL.DAG

/-! ## Como esta armada la caja -/

/-- El cable de datos, como lo calcula la caja: vale 1 solo si las dos puntas
    sueltan. -/
def cableSda : HExpr .bit := .bAnd (.ref .bit "u_c_sda_suelta") (.ref .bit "u_p_sda_suelta")

/-- El controlador de adentro. Por `sda_in` le entra el cable de datos. -/
def subC : SubModInst :=
  { instName := "u_c", moduleName := "ControladorI2C",
    inWires := [{ portName := "pedir", ty := .bit, expr := .ref .bit "pedir" },
                { portName := "leer", ty := .bit, expr := .ref .bit "leer" },
                { portName := "direccion", ty := .bv 7, expr := .ref (.bv 7) "direccion" },
                { portName := "dato", ty := .bv 8, expr := .ref (.bv 8) "dato" },
                { portName := "sda_in", ty := .bit, expr := cableSda }],
    outPorts := [{ name := "listo", ty := .bit }, { name := "termino", ty := .bit },
                 { name := "contesto", ty := .bit }, { name := "leido", ty := .bv 8 },
                 { name := "scl", ty := .bit }, { name := "sda_suelta", ty := .bit }] }

/-- El periferico de adentro. Le entran los dos cables: el reloj, que pone el
    controlador, y el de datos. -/
def subP : SubModInst :=
  { instName := "u_p", moduleName := "PerifericoI2C",
    inWires := [{ portName := "scl", ty := .bit, expr := .ref .bit "u_c_scl" },
                { portName := "sda_in", ty := .bit, expr := cableSda }],
    outPorts := [{ name := "sda_suelta", ty := .bit }, { name := "guardado", ty := .bv 8 },
                 { name := "atendiendo", ty := .bit }] }

theorem submods_bus : bus.submods = [subC, subP] := rfl
theorem bus_sin_cables : bus.wires = [] := rfl
theorem bus_sin_memorias : bus.mems = [] := rfl
theorem entradas_bus : bus.inputs =
    [{ name := "pedir", ty := .bit }, { name := "leer", ty := .bit },
     { name := "direccion", ty := .bv 7 }, { name := "dato", ty := .bv 8 }] := rfl
theorem salidas_bus : bus.outputs = [
    { name := "listo", ty := .bit, expr := .ref .bit "u_c_listo" },
    { name := "termino", ty := .bit, expr := .ref .bit "u_c_termino" },
    { name := "contesto", ty := .bit, expr := .ref .bit "u_c_contesto" },
    { name := "leido", ty := .bv 8, expr := .ref (.bv 8) "u_c_leido" },
    { name := "scl", ty := .bit, expr := .ref .bit "u_c_scl" },
    { name := "sda", ty := .bit, expr := cableSda },
    { name := "suelta_c", ty := .bit, expr := .ref .bit "u_c_sda_suelta" },
    { name := "suelta_p", ty := .bit, expr := .ref .bit "u_p_sda_suelta" },
    { name := "guardado", ty := .bv 8, expr := .ref (.bv 8) "u_p_guardado" } ] := rfl

/-- Cuantas rondas da la semantica de lambda-hdl antes de la ronda final: una
    por cada salida de los submodulos (6 del controlador y 3 del periferico). -/
theorem puertos_bus : combPortCount bus = 9 := rfl

theorem buscar_c : disenioBus.findModule "ControladorI2C" = some controlador := rfl
theorem buscar_p : disenioBus.findModule "PerifericoI2C" = some periferico := rfl
theorem buscar_top : disenioBus.findModule "BusI2C" = some bus := rfl

/-! ## Una ronda de la caja -/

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

/-- Lo que la caja le pasa al controlador, leido del entorno `e`: las entradas
    de la caja y el cable de datos. -/
def entradaCDesde (e : HEnv) : HEnv :=
  ((((HEnv.empty.setBit "pedir" (e.bits "pedir")).setBit "leer" (e.bits "leer")).setBV
    "direccion" (e.bvs 7 "direccion")).setBV "dato" (e.bvs 8 "dato")).setBit "sda_in"
    (e.bits "u_c_sda_suelta" && e.bits "u_p_sda_suelta")

/-- Lo que la caja le pasa al controlador en un tic, dicho de una: el pedido
    que viene de afuera y lo que hay en el cable de datos. -/
def entradaC (inEnv : HEnv) (sda : Bool) : HEnv :=
  ((((HEnv.empty.setBit "pedir" (inEnv.bits "pedir")).setBit "leer" (inEnv.bits "leer")).setBV
    "direccion" (inEnv.bvs 7 "direccion")).setBV "dato" (inEnv.bvs 8 "dato")).setBit "sda_in" sda

/-- Lo que la caja le pasa al periferico en un tic: los dos cables. -/
def entradaP (scl sda : Bool) : HEnv := (HEnv.empty.setBit "scl" scl).setBit "sda_in" sda

theorem pedido_entradaC (inEnv : HEnv) (sda : Bool) :
    pedidoDe (entradaC inEnv sda) = pedidoDe inEnv := by
  simp [pedidoDe, entradaC, HEnv.setBit, HEnv.setBV]

theorem sda_entradaC (inEnv : HEnv) (sda : Bool) : (entradaC inEnv sda).bits "sda_in" = sda := by
  simp [entradaC, HEnv.setBit, HEnv.setBV]

theorem scl_entradaP (scl sda : Bool) : (entradaP scl sda).bits "scl" = scl := by
  simp [entradaP, HEnv.setBit]

theorem sda_entradaP (scl sda : Bool) : (entradaP scl sda).bits "sda_in" = sda := by
  simp [entradaP, HEnv.setBit]

/-- La memoria de la caja, leida como la del bus de las reglas: la del
    controlador de adentro y la del periferico de adentro. -/
def estadoDe (st : ModState) : Estado :=
  { c := estadoCDe (st.getChild "u_c"), p := estadoPDe (st.getChild "u_p") }

theorem estadoDe_mk (r : HEnv) (m : String → MemRuntime) (a b : ModState) :
    estadoDe (ModState.mk r m [("u_c", a), ("u_p", b)]) =
      { c := estadoCDe a, p := estadoPDe b } := rfl

section Caja

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- El tic del controlador de adentro, con lo que hay en el entorno `e`. -/
def pasoCEn (st : ModState) (e : HEnv) : ModState × HEnv :=
  stepModule fuel lookupMod controlador (st.getChild "u_c") (entradaCDesde e)

/-- El tic del periferico de adentro. Le entran el reloj y lo que suelta el
    controlador, que salen del controlador en esta misma ronda, y lo que suelta
    el propio periferico segun el entorno `e`. -/
def pasoPEn (st : ModState) (e : HEnv) : ModState × HEnv :=
  stepModule fuel lookupMod periferico (st.getChild "u_p")
    ((HEnv.empty.setBit "scl" ((pasoCEn fuel lookupMod st e).2.bits "scl")).setBit "sda_in"
      ((pasoCEn fuel lookupMod st e).2.bits "sda_suelta" && e.bits "u_p_sda_suelta"))

/-- Una ronda de la caja: le da el tic al controlador, anota sus seis salidas,
    le da el tic al periferico y anota sus tres salidas. -/
theorem ronda_bus (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (st : ModState) (e : HEnv) :
    combRound (fuel + 1) lookupMod bus st e =
      ([("u_c", (pasoCEn fuel lookupMod st e).1), ("u_p", (pasoPEn fuel lookupMod st e).1)],
       ((((((((e.setBit "u_c_listo" ((pasoCEn fuel lookupMod st e).2.bits "listo")).setBit
          "u_c_termino" ((pasoCEn fuel lookupMod st e).2.bits "termino")).setBit
          "u_c_contesto" ((pasoCEn fuel lookupMod st e).2.bits "contesto")).setBV
          "u_c_leido" ((pasoCEn fuel lookupMod st e).2.bvs 8 "leido")).setBit
          "u_c_scl" ((pasoCEn fuel lookupMod st e).2.bits "scl")).setBit
          "u_c_sda_suelta" ((pasoCEn fuel lookupMod st e).2.bits "sda_suelta")).setBit
          "u_p_sda_suelta" ((pasoPEn fuel lookupMod st e).2.bits "sda_suelta")).setBV
          "u_p_guardado" ((pasoPEn fuel lookupMod st e).2.bvs 8 "guardado")).setBit
          "u_p_atendiendo" ((pasoPEn fuel lookupMod st e).2.bits "atendiendo")) := by
  have h1 := fun acc => subStepFn_some fuel lookupMod st acc subC controlador hC
  have h2 := fun acc => subStepFn_some fuel lookupMod st acc subP periferico hP
  simp only [combRound, subStep, submods_bus, bus_sin_cables, bus_sin_memorias, combLoad,
    evalWires, List.foldl, h1, h2]
  rfl

/-! ## Los valores se asientan en la primera ronda -/

/-- En el entorno `e` estan las entradas de la caja tal como vienen de afuera. -/
def ConEntradas (inEnv e : HEnv) : Prop :=
  e.bits "pedir" = inEnv.bits "pedir" ∧ e.bits "leer" = inEnv.bits "leer" ∧
  e.bvs 7 "direccion" = inEnv.bvs 7 "direccion" ∧ e.bvs 8 "dato" = inEnv.bvs 8 "dato"

/-- Ademas, en el entorno ya esta anotado lo que suelta cada punta. -/
def Asentado (st : ModState) (inEnv e : HEnv) : Prop :=
  ConEntradas inEnv e ∧
  e.bits "u_c_sda_suelta" = (estadoCDe (st.getChild "u_c")).sda ∧
  e.bits "u_p_sda_suelta" = (estadoPDe (st.getChild "u_p")).sda

/-- Al empezar el tic, en el entorno estan las entradas de la caja. -/
theorem env0_con_entradas (st : ModState) (inEnv : HEnv) :
    ConEntradas inEnv (env0Of bus st inEnv) := by
  simp [ConEntradas, env0Of, entradas_bus, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]

/-- **Una ronda alcanza.** Despues de una ronda, en el entorno esta anotado lo
    que suelta cada punta, sin importar lo que hubiera antes. Vale porque lo
    que cada punta saca depende solo de sus registros (`paso_ctrl`, `paso_per`). -/
theorem ronda_asienta (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (st : ModState) (inEnv e : HEnv)
    (h : ConEntradas inEnv e) :
    Asentado st inEnv (combRound (fuel + 1) lookupMod bus st e).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : (pasoCEn fuel lookupMod st e).2.bits "sda_suelta" =
      (estadoCDe (st.getChild "u_c")).sda := (paso_ctrl fuel lookupMod _ _).2.2.2.2.2.2
  have hp : (pasoPEn fuel lookupMod st e).2.bits "sda_suelta" =
      (estadoPDe (st.getChild "u_p")).sda := (paso_per fuel lookupMod _ _).2.1
  rw [ronda_bus fuel lookupMod hC hP]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [HEnv.setBit, HEnv.setBV] using h1
  · simpa [HEnv.setBit, HEnv.setBV] using h2
  · simpa [HEnv.setBit, HEnv.setBV] using h3
  · simpa [HEnv.setBit, HEnv.setBV] using h4
  · simpa [HEnv.setBit, HEnv.setBV] using hc
  · simpa [HEnv.setBit, HEnv.setBV] using hp

/-- Varias rondas seguidas no tocan las entradas de la caja. -/
theorem rondas_con_entradas (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (st : ModState) (inEnv e : HEnv)
    (h : ConEntradas inEnv e) (k : Nat) :
    ConEntradas inEnv
      (Nat.repeat (fun e => (combRound (fuel + 1) lookupMod bus st e).2) k e) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (ronda_asienta fuel lookupMod hC hP st inEnv _ ih).1

/-- Despues de una ronda o mas, el entorno esta asentado. -/
theorem rondas_asientan (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (st : ModState) (inEnv e : HEnv)
    (h : ConEntradas inEnv e) (k : Nat) :
    Asentado st inEnv
      (Nat.repeat (fun e => (combRound (fuel + 1) lookupMod bus st e).2) (k + 1) e) :=
  ronda_asienta fuel lookupMod hC hP st inEnv _
    (rondas_con_entradas fuel lookupMod hC hP st inEnv e h k)

/-- Con el entorno asentado, el tic del controlador de adentro es el de las
    entradas de la caja con el cable de datos. -/
theorem pasoCEn_asentado (st : ModState) (inEnv e : HEnv) (h : Asentado st inEnv e) :
    pasoCEn fuel lookupMod st e =
      stepModule fuel lookupMod controlador (st.getChild "u_c")
        (entradaC inEnv
          ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda)) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  unfold pasoCEn entradaCDesde entradaC
  rw [h1, h2, h3, h4, h5, h6]

/-- Y el del periferico de adentro es el de los dos cables. -/
theorem pasoPEn_asentado (st : ModState) (inEnv e : HEnv) (h : Asentado st inEnv e) :
    pasoPEn fuel lookupMod st e =
      stepModule fuel lookupMod periferico (st.getChild "u_p")
        (entradaP (estadoCDe (st.getChild "u_c")).scl
          ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda)) := by
  have hscl : (pasoCEn fuel lookupMod st e).2.bits "scl" = (estadoCDe (st.getChild "u_c")).scl :=
    (paso_ctrl fuel lookupMod _ _).2.2.2.2.2.1
  have hsda : (pasoCEn fuel lookupMod st e).2.bits "sda_suelta" =
      (estadoCDe (st.getChild "u_c")).sda := (paso_ctrl fuel lookupMod _ _).2.2.2.2.2.2
  unfold pasoPEn
  rw [hscl, hsda, h.2.2]
  rfl

/-! ## Un tic de la caja -/

/-- Un tic de la caja, con lo que sale escrito en terminos de los registros de
    los dos circuitos de adentro. -/
theorem paso_bus_crudo (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (st : ModState) (inEnv : HEnv) :
    estadoDe (stepModule (fuel + 1) lookupMod bus st inEnv).1 =
      { c := Controlador.siguiente (estadoCDe (st.getChild "u_c")) (pedidoDe inEnv)
          ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda)
        p := Periferico.siguiente (estadoPDe (st.getChild "u_p")) (estadoCDe (st.getChild "u_c")).scl
          ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda) } ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "listo" =
      Controlador.listo (estadoCDe (st.getChild "u_c")) ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "termino" =
      Controlador.termino (estadoCDe (st.getChild "u_c")) ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "contesto" =
      (estadoCDe (st.getChild "u_c")).contesto ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bvs 8 "leido" =
      (estadoCDe (st.getChild "u_c")).entrante ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "scl" =
      (estadoCDe (st.getChild "u_c")).scl ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "sda" =
      ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda) ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "suelta_c" =
      (estadoCDe (st.getChild "u_c")).sda ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "suelta_p" =
      (estadoPDe (st.getChild "u_p")).sda ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bvs 8 "guardado" =
      (estadoPDe (st.getChild "u_p")).guardado := by
  -- El entorno despues de las 9 rondas de asentamiento.
  have hS : Asentado st inEnv
      (Nat.repeat (fun e => (combRound (fuel + 1) lookupMod bus st e).2) 9
        (env0Of bus st inEnv)) :=
    rondas_asientan fuel lookupMod hC hP st inEnv _ (env0_con_entradas st inEnv) 8
  -- Lo que hacen los dos circuitos de adentro en la ronda final.
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := paso_ctrl fuel lookupMod (st.getChild "u_c")
    (entradaC inEnv ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda))
  obtain ⟨p1, p2, p3, _⟩ := paso_per fuel lookupMod (st.getChild "u_p")
    (entradaP (estadoCDe (st.getChild "u_c")).scl
      ((estadoCDe (st.getChild "u_c")).sda && (estadoPDe (st.getChild "u_p")).sda))
  rw [pedido_entradaC, sda_entradaC] at c1
  rw [scl_entradaP, sda_entradaP] at p1
  rw [stepModule_eq]
  simp only [bus_sin_memorias, bus_sin_cables, puertos_bus, syncLoad, evalWires, List.foldl]
  generalize Nat.repeat (fun e => (combRound (fuel + 1) lookupMod bus st e).2) 9
    (env0Of bus st inEnv) = eS at hS ⊢
  rw [ronda_bus fuel lookupMod hC hP st eS, pasoCEn_asentado fuel lookupMod st inEnv eS hS,
    pasoPEn_asentado fuel lookupMod st inEnv eS hS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans (estadoDe_mk _ _ _ _) ?_
    rw [c1, p1]
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using c2
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using c3
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using c4
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using c5
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using c6
  · simp only [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty, List.foldl]
    simp [c7, p2]
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using c7
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using p2
  · simpa [salidas_bus, outFold, cableSda, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV,
      HEnv.lookup, HEnv.empty] using p3

/-- **Un tic de la caja es un tic del bus de las reglas.** La caja `BusI2C`,
    con sus dos circuitos conectados en los dos sentidos, deja la memoria como
    dice `siguiente`, la funcion de `Especificacion.lean`. Y por sus salidas
    saca lo que dicen las reglas: el aviso de libre, el de terminado, la
    respuesta, el byte leido, los dos cables, lo que suelta cada punta y el
    byte guardado. -/
theorem paso_bus (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (st : ModState) (inEnv : HEnv) :
    estadoDe (stepModule (fuel + 1) lookupMod bus st inEnv).1 =
      siguiente (estadoDe st) (pedidoDe inEnv) ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "listo" =
      Controlador.listo (estadoDe st).c ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "termino" =
      Controlador.termino (estadoDe st).c ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "contesto" =
      (estadoDe st).c.contesto ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bvs 8 "leido" =
      (estadoDe st).c.entrante ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "scl" = sclDe (estadoDe st) ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "sda" = sdaDe (estadoDe st) ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "suelta_c" = (estadoDe st).c.sda ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bits "suelta_p" = (estadoDe st).p.sda ∧
    (stepModule (fuel + 1) lookupMod bus st inEnv).2.bvs 8 "guardado" =
      (estadoDe st).p.guardado :=
  paso_bus_crudo fuel lookupMod hC hP st inEnv

/-! ## La caja, todos los tics -/

/-- Recien encendida, la caja tiene adentro a los dos recien encendidos. -/
theorem hijos_iniciales (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) :
    (initModState (fuel + 1) lookupMod bus).children =
      [("u_c", initModState fuel lookupMod controlador),
       ("u_p", initModState fuel lookupMod periferico)] := by
  show (bus.submods.map fun sub =>
      match lookupMod sub.moduleName with
      | some cm => (sub.instName, initModState fuel lookupMod cm)
      | none => (sub.instName, ModState.empty)) = _
  rw [submods_bus]
  simp only [List.map, subC, subP, hC, hP]

/-- El controlador recien encendido esta como dicen las reglas. -/
theorem arranca_ctrl : estadoCDe (initModState fuel lookupMod controlador) =
    Controlador.inicial := by
  cases fuel <;> rfl

/-- El periferico recien encendido tambien. -/
theorem arranca_per : estadoPDe (initModState fuel lookupMod periferico) =
    Periferico.inicial := by
  cases fuel <;> rfl

/-- Y la caja recien encendida es el bus recien encendido. -/
theorem arranca_bus (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) :
    estadoDe (initModState (fuel + 1) lookupMod bus) = inicial := by
  have h := hijos_iniciales fuel lookupMod hC hP
  unfold estadoDe ModState.getChild
  rw [h]
  show ({ c := estadoCDe (initModState fuel lookupMod controlador),
          p := estadoPDe (initModState fuel lookupMod periferico) } : Estado) = _
  rw [arranca_ctrl, arranca_per]
  rfl

/-- Los pedidos que le llegan a la caja, tic por tic. -/
def pedidosDe (ins : Nat → HEnv) : Nat → Pedido := fun n => pedidoDe (ins n)

/-- **En cada tic, la caja esta como el bus de las reglas.** Encendida y con
    cualquier entrada, despues de `n` tics su memoria es la de `correr`. -/
theorem bus_tras (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (ins : Nat → HEnv) (n : Nat) :
    estadoDe (stepN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n) =
      correr (pedidosDe ins) n := by
  induction n with
  | zero => exact arranca_bus fuel lookupMod hC hP
  | succ n ih =>
    show estadoDe (stepModule (fuel + 1) lookupMod bus
      (stepN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n) (ins n)).1 = _
    rw [(paso_bus fuel lookupMod hC hP _ _).1, ih]
    rfl

/-- Y por las salidas de la caja sale lo que dicen las reglas. -/
theorem salidas_bus_tras (hC : lookupMod "ControladorI2C" = some controlador)
    (hP : lookupMod "PerifericoI2C" = some periferico) (ins : Nat → HEnv) (n : Nat) :
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "listo" =
      Controlador.listo (correr (pedidosDe ins) n).c ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "termino" =
      termina (pedidosDe ins) n ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "contesto" =
      contestoEn (pedidosDe ins) n ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bvs 8 "leido" =
      leidoEn (pedidosDe ins) n ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "scl" =
      sclEn (pedidosDe ins) n ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "sda" =
      sdaEn (pedidosDe ins) n ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "suelta_c" =
      (correr (pedidosDe ins) n).c.sda ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bits "suelta_p" =
      (correr (pedidosDe ins) n).p.sda ∧
    (outN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n).bvs 8 "guardado" =
      guardadoEn (pedidosDe ins) n := by
  have hp := (paso_bus fuel lookupMod hC hP
    (stepN (fuel + 1) lookupMod bus ins (initModState (fuel + 1) lookupMod bus) n) (ins n)).2
  rw [bus_tras fuel lookupMod hC hP ins n] at hp
  exact hp

end Caja

/-! ## Los teoremas, sobre el diseno completo

Desde aca se habla de `disenioBus`, el diseno que se convierte a Verilog: la
caja `BusI2C` con el controlador y el periferico adentro.
-/

/-- Un tic del diseno es un tic de la caja, buscando los modulos de adentro en
    el propio diseno. Es la definicion de `stepDesign`, sin mas. -/
theorem paso_disenio (st : ModState) (inEnv : HEnv) :
    stepDesign disenioBus st inEnv = stepModule 4 disenioBus.findModule bus st inEnv := rfl

/-- El diseno recien encendido. Es la definicion de `initDesignState`. -/
theorem inicio_disenio :
    initDesignState disenioBus = initModState 4 disenioBus.findModule bus := rfl

/-- Lo que sale del diseno en el tic `n`: se lo enciende y en el tic `i` se le
    dan las entradas `ins i` (`pedir`, `leer`, `direccion` y `dato`). -/
def salidaBus (ins : Nat → HEnv) (n : Nat) : HEnv :=
  outN 4 disenioBus.findModule bus ins (initDesignState disenioBus) n

/-- En el tic `n` el bus toma un pedido: le piden (`pedir`) y avisa que esta
    libre (`listo`). -/
def tomaB (ins : Nat → HEnv) (n : Nat) : Bool :=
  (ins n).bits "pedir" && (salidaBus ins n).bits "listo"

/-- En el tic `n` el bus avisa que termino una conversacion (salida `termino`). -/
def terminaB (ins : Nat → HEnv) (n : Nat) : Bool := (salidaBus ins n).bits "termino"

/-- Si alguien contesto a la direccion (salida `contesto`). -/
def contestoB (ins : Nat → HEnv) (n : Nat) : Bool := (salidaBus ins n).bits "contesto"

/-- El byte leido (salida `leido`). -/
def leidoB (ins : Nat → HEnv) (n : Nat) : BitVec 8 := (salidaBus ins n).bvs 8 "leido"

/-- El byte que tiene guardado el periferico (salida `guardado`). -/
def guardadoB (ins : Nat → HEnv) (n : Nat) : BitVec 8 := (salidaBus ins n).bvs 8 "guardado"

/-- El cable de reloj (salida `scl`). -/
def sclB (ins : Nat → HEnv) (n : Nat) : Bool := (salidaBus ins n).bits "scl"

/-- El cable de datos (salida `sda`). -/
def sdaB (ins : Nat → HEnv) (n : Nat) : Bool := (salidaBus ins n).bits "sda"

/-- Todas las salidas del diseno, en terminos de las reglas. -/
theorem salidaBus_eq (ins : Nat → HEnv) (n : Nat) :
    (salidaBus ins n).bits "listo" = Controlador.listo (correr (pedidosDe ins) n).c ∧
    terminaB ins n = termina (pedidosDe ins) n ∧
    contestoB ins n = contestoEn (pedidosDe ins) n ∧
    leidoB ins n = leidoEn (pedidosDe ins) n ∧
    sclB ins n = sclEn (pedidosDe ins) n ∧
    sdaB ins n = sdaEn (pedidosDe ins) n ∧
    (salidaBus ins n).bits "suelta_c" = (correr (pedidosDe ins) n).c.sda ∧
    (salidaBus ins n).bits "suelta_p" = (correr (pedidosDe ins) n).p.sda ∧
    guardadoB ins n = guardadoEn (pedidosDe ins) n :=
  salidas_bus_tras 3 disenioBus.findModule buscar_c buscar_p ins n

theorem tomaB_eq (ins : Nat → HEnv) (n : Nat) : tomaB ins n = toma (pedidosDe ins) n := by
  unfold tomaB toma
  rw [(salidaBus_eq ins n).1]
  rfl

theorem terminaB_eq (ins : Nat → HEnv) (n : Nat) : terminaB ins n = termina (pedidosDe ins) n :=
  (salidaBus_eq ins n).2.1

theorem contestoB_eq (ins : Nat → HEnv) (n : Nat) :
    contestoB ins n = contestoEn (pedidosDe ins) n := (salidaBus_eq ins n).2.2.1

theorem leidoB_eq (ins : Nat → HEnv) (n : Nat) : leidoB ins n = leidoEn (pedidosDe ins) n :=
  (salidaBus_eq ins n).2.2.2.1

theorem sclB_eq (ins : Nat → HEnv) (n : Nat) : sclB ins n = sclEn (pedidosDe ins) n :=
  (salidaBus_eq ins n).2.2.2.2.1

theorem sdaB_eq (ins : Nat → HEnv) (n : Nat) : sdaB ins n = sdaEn (pedidosDe ins) n :=
  (salidaBus_eq ins n).2.2.2.2.2.1

theorem guardadoB_eq (ins : Nat → HEnv) (n : Nat) :
    guardadoB ins n = guardadoEn (pedidosDe ins) n := (salidaBus_eq ins n).2.2.2.2.2.2.2.2

/-- **Una escritura guarda el dato.** Si en el tic `n` el bus toma una
    escritura a la direccion del periferico, 80 tics despues avisa que termino,
    el periferico contesto y tiene guardado ese dato. Vale para cualquier dato y
    para cualquier forma de manejar las entradas. -/
theorem bus_escritura_guarda (ins : Nat → HEnv) (n : Nat) (h : tomaB ins n = true)
    (hd : (ins n).bvs 7 "direccion" = direccionPropia) (hl : (ins n).bits "leer" = false) :
    terminaB ins (n + demora) = true ∧ contestoB ins (n + demora) = true ∧
    guardadoB ins (n + demora) = (ins n).bvs 8 "dato" := by
  rw [tomaB_eq] at h
  rw [terminaB_eq, contestoB_eq, guardadoB_eq]
  exact escritura_guarda (pedidosDe ins) n h hd hl

/-- **Una lectura devuelve lo guardado.** Si en el tic `n` el bus toma una
    lectura a la direccion del periferico, 80 tics despues avisa que termino,
    el periferico contesto y el byte leido es el que el periferico tenia
    guardado. El byte guardado no cambia. -/
theorem bus_lectura_devuelve (ins : Nat → HEnv) (n : Nat) (h : tomaB ins n = true)
    (hd : (ins n).bvs 7 "direccion" = direccionPropia) (hl : (ins n).bits "leer" = true) :
    terminaB ins (n + demora) = true ∧ contestoB ins (n + demora) = true ∧
    leidoB ins (n + demora) = guardadoB ins n ∧
    guardadoB ins (n + demora) = guardadoB ins n := by
  rw [tomaB_eq] at h
  rw [terminaB_eq, contestoB_eq, leidoB_eq, guardadoB_eq, guardadoB_eq]
  exact lectura_devuelve (pedidosDe ins) n h hd hl

/-- **Si no hay nadie en esa direccion, no pasa nada.** Si en el tic `n` el bus
    toma un pedido a una direccion que no es la del periferico, 44 tics despues
    avisa que termino y que nadie contesto. El byte guardado no cambia. -/
theorem bus_sin_respuesta (ins : Nat → HEnv) (n : Nat) (h : tomaB ins n = true)
    (hd : (ins n).bvs 7 "direccion" ≠ direccionPropia) :
    terminaB ins (n + demoraSinRespuesta) = true ∧
    contestoB ins (n + demoraSinRespuesta) = false ∧
    guardadoB ins (n + demoraSinRespuesta) = guardadoB ins n := by
  rw [tomaB_eq] at h
  rw [terminaB_eq, contestoB_eq, guardadoB_eq, guardadoB_eq]
  exact sin_respuesta (pedidosDe ins) n h hd

/-- **Lo que se escribe es lo que se lee.** El bus toma una escritura en el
    tic `n`. Mas tarde, en el tic `m`, toma una lectura, sin haber tomado ningun
    otro pedido en el medio. Entonces, 80 tics despues de `m`, avisa que
    termino, el periferico contesto y el byte leido es el dato que se escribio. -/
theorem bus_lo_escrito_se_lee (ins : Nat → HEnv) (n m : Nat)
    (hw : tomaB ins n = true) (hwd : (ins n).bvs 7 "direccion" = direccionPropia)
    (hwl : (ins n).bits "leer" = false)
    (hr : tomaB ins m = true) (hrd : (ins m).bvs 7 "direccion" = direccionPropia)
    (hrl : (ins m).bits "leer" = true)
    (hnm : n < m) (hno : ∀ i, n < i → i < m → tomaB ins i = false) :
    terminaB ins (m + demora) = true ∧ contestoB ins (m + demora) = true ∧
    leidoB ins (m + demora) = (ins n).bvs 8 "dato" := by
  rw [tomaB_eq] at hw hr
  rw [terminaB_eq, contestoB_eq, leidoB_eq]
  exact lo_escrito_se_lee (pedidosDe ins) n m hw hwd hwl hr hrd hrl hnm
    (fun i h1 h2 => by rw [← tomaB_eq]; exact hno i h1 h2)

/-- **El bus no inventa avisos.** Si en el tic `n` avisa que termino, es porque
    tomo un pedido, y hace exactamente lo que dura su conversacion: 80 tics, o
    44 si en esa direccion no habia nadie. -/
theorem bus_aviso_fue_pedido (ins : Nat → HEnv) (n : Nat) (h : terminaB ins n = true) :
    ∃ m, tomaB ins m = true ∧ n = m + duracion (pedidosDe ins m) := by
  rw [terminaB_eq] at h
  obtain ⟨m, hm, hn⟩ := aviso_fue_pedido (pedidosDe ins) n h
  exact ⟨m, by rw [tomaB_eq]; exact hm, hn⟩

/-- **Habla uno solo.** En ningun tic las dos puntas tiran a la vez del cable
    de datos: de las salidas `suelta_c` y `suelta_p`, al menos una vale 1.
    Vale siempre, pidan lo que pidan. -/
theorem bus_habla_uno_solo (ins : Nat → HEnv) (n : Nat) :
    ((salidaBus ins n).bits "suelta_c" || (salidaBus ins n).bits "suelta_p") = true := by
  rw [(salidaBus_eq ins n).2.2.2.2.2.2.1, (salidaBus_eq ins n).2.2.2.2.2.2.2.1]
  have h := habla_uno_solo (pedidosDe ins) n
  unfold tiranLosDos at h
  cases hc : (correr (pedidosDe ins) n).c.sda <;> cases hp : (correr (pedidosDe ins) n).p.sda <;>
    simp [hc, hp] at h ⊢

/-- **Lo que viaja por los cables es lo que manda I2C.** Si en el tic `n` el
    bus toma un pedido, durante toda la conversacion en la salida `scl` esta
    `relojEn` y en la salida `sda` esta `datoEn`: el arranque, la direccion y
    el sentido, la respuesta, el dato, la segunda respuesta y la parada. -/
theorem bus_cables_en_conversacion (ins : Nat → HEnv) (n : Nat) (h : tomaB ins n = true)
    (k : Nat) (hk : k < duracion (pedidosDe ins n)) :
    sclB ins (n + 1 + k) = relojEn k ∧
    sdaB ins (n + 1 + k) =
      datoEn (mensajeDe (pedidosDe ins n) (guardadoB ins n)) (duracion (pedidosDe ins n)) k := by
  rw [tomaB_eq] at h
  rw [sclB_eq, sdaB_eq, guardadoB_eq]
  exact cables_en_conversacion (pedidosDe ins) n h k hk

/-- Con el bus libre, los dos cables estan en reposo: valen 1. -/
theorem bus_cables_en_reposo (ins : Nat → HEnv) (n : Nat)
    (h : (salidaBus ins n).bits "listo" = true) : sclB ins n = true ∧ sdaB ins n = true := by
  rw [(salidaBus_eq ins n).1] at h
  rw [sclB_eq, sdaB_eq]
  exact cables_en_reposo (pedidosDe ins) n h

/-- Los pedidos que el bus tomo antes del tic `n`, en orden. -/
def tomadosB (ins : Nat → HEnv) : Nat → List Pedido
  | 0 => []
  | n + 1 => if tomaB ins n then tomadosB ins n ++ [pedidoDe (ins n)] else tomadosB ins n

/-- Las respuestas que dio el bus antes del tic `n`, en orden: una por cada
    aviso de que termino. -/
def respuestasB (ins : Nat → HEnv) : Nat → List Respuesta
  | 0 => []
  | n + 1 =>
    if terminaB ins n then
      respuestasB ins n ++ [{ contesto := contestoB ins n, leido := leidoB ins n }]
    else respuestasB ins n

theorem tomadosB_eq (ins : Nat → HEnv) (n : Nat) :
    tomadosB ins n = tomados (pedidosDe ins) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tomadosB, tomados, tomaB_eq, ih]
    rfl

theorem respuestasB_eq (ins : Nat → HEnv) (n : Nat) :
    respuestasB ins n = respuestas (pedidosDe ins) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [respuestasB, respuestas, respuestaEn, terminaB_eq, contestoB_eq, leidoB_eq, ih]

/-- **El teorema principal, sobre el diseno completo.** Cada vez que el bus
    esta libre, la lista de respuestas que dio hasta ese momento es exactamente
    la que da el modelo de cuatro renglones (`modelo`) para la lista de pedidos
    que tomo, y el periferico tiene guardado lo que dice el modelo. Vale para
    listas de cualquier largo y para cualquier forma de manejar las entradas.

    Dicho de otro modo: visto desde afuera, todo el diseno (dos circuitos, dos
    cables, 80 tics por conversacion) se comporta como una variable de un byte
    que arranca en 0. -/
theorem bus_como_una_variable (ins : Nat → HEnv) (n : Nat)
    (h : (salidaBus ins n).bits "listo" = true) :
    respuestasB ins n = responder 0#8 (tomadosB ins n) ∧
    guardadoB ins n = memoria 0#8 (tomadosB ins n) := by
  rw [(salidaBus_eq ins n).1] at h
  rw [respuestasB_eq, tomadosB_eq, guardadoB_eq]
  exact como_una_variable (pedidosDe ins) n h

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

/-- En particular, para el bus: lo que da la simulacion del diseno completo
    es, tic por tic, la salida de la que hablan los teoremas. -/
theorem simulacion_eq (ins : Nat → HEnv) (k : Nat) :
    runDesign disenioBus ((List.range k).map ins) = (List.range k).map (salidaBus ins) :=
  runDesign_eq_outN disenioBus bus buscar_top ins k

end I2C
