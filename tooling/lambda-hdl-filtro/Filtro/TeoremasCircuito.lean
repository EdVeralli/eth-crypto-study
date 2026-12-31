import Filtro.Circuito
import Filtro.TeoremasMediana
import LambdaHDL.Proofs.Support
import LambdaHDL.Protocols.Streaming

/-!
# El refactor mantiene el comportamiento

Lo que se demuestra aca, para cualquier tira de lecturas, de cualquier largo:

- **El filtro simple saca lo que tiene que sacar**: la mediana de las tres
  ultimas lecturas.
- **El filtro en etapas saca lo mismo que el simple, 2 tics despues.** Es el
  teorema principal: `mantiene_el_comportamiento`.
- **El filtro roto a proposito no filtra nada**: saca cada lectura tal cual,
  5 tics despues. Y con lecturas en subida o en bajada da lo mismo que el
  bueno: por eso una prueba con una rampa no lo descubre.

El camino tiene tres partes.

1. **Un tic.** Para cada circuito: que queda en los registros despues de un
   tic (`stepModule`, la semantica de referencia de lambda-hdl), para
   cualquier contenido de los registros y cualquier lectura.
2. **La tuberia.** lambda-hdl trae, en `Core/Pipeline.lean`, la descripcion
   pura de un calculo partido en etapas (`Pipe4Spec`) y un teorema que dice
   que sale por la punta (`pipe4_refines_spec`). Lo que NO trae es el paso
   que une eso con un circuito. Ese paso se demuestra aca
   (`sigue_a_la_tuberia`): un circuito que en cada tic hace lo que dice la
   tuberia, saca en todos los tics lo que saca la tuberia.
3. **Las cuentas con numeros de tic.**

Ojo con el alcance: todo habla del circuito tal como lo entiende Lean,
encendido desde cero. Que el Verilog generado se comporte igual no esta
demostrado en lambda-hdl (ver el README).

De lambda-hdl se usan aca: `stepModule` e `initModState` (la semantica), el
lema `Streaming.stepModule_plain` (un tic de un modulo sin cables internos),
el lema `Support.stepModule_flat` (lo mismo, con cables internos: se usa para
la pieza automatica), `Support.stepN` y `Streaming.outN` (correr muchos
tics), `runDesign`, y lo nuevo: `Pipeline.Pipe4Spec`, `Pipe4Spec.step`,
`Pipe4Spec.run` y el teorema `Pipeline.pipe4_refines_spec`.
-/

namespace Filtro

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming

/-- El chequeador estatico de lambda-hdl acepta los cuatro filtros. Tambien
    al roto: esta bien escrito. Lo que tiene mal es lo que calcula, y eso el
    chequeador no lo mira. Lo evalua el nucleo de Lean. -/
theorem pasan_el_chequeador :
    Check.checkDesign (disenioDe filtroSimple) = .ok () ∧
    Check.checkDesign (disenioDe filtroEnEtapas) = .ok () ∧
    Check.checkDesign (disenioDe filtroSimpleConEspera) = .ok () ∧
    Check.checkDesign (disenioDe filtroRoto) = .ok () := ⟨rfl, rfl, rfl, rfl⟩

/-- "El chequeador estatico de lambda-hdl acepta el diseno", como si o no. -/
def pasaElChequeador (d : HDesign) : Bool :=
  match Check.checkDesign d with
  | .ok () => true
  | .error _ => false

/-- Tambien acepta los disenos con partes adentro: el filtro automatico y los
    tres circuitos de comparacion. Aca la cuenta es mas larga (hay que correr
    la pieza automatica de lambda-hdl) y la hace el nucleo de Lean directo. -/
theorem pasan_el_chequeador_los_de_partes :
    pasaElChequeador disenioAutomatico = true ∧
    pasaElChequeador disenioComparacion = true ∧
    pasaElChequeador disenioComparacionRota = true ∧
    pasaElChequeador disenioComparacionAutomatica = true := by
  decide +kernel

/-- **Lo que armo lambda-hdl solo** (`AutoPipeline.autoPipelineModule`), dicho
    por el nucleo de Lean: 2 tics de demora y cinco registros. Son los mismos
    cinco que pusimos a mano en el filtro en etapas, con otros nombres. -/
theorem lo_que_armo_lambda_hdl :
    nucleoPartido.2 = 2 ∧
    nucleoPartido.1.regs.map (·.name) =
      ["_ap_s1_c", "_ap_s1_lo", "_ap_s2_lo", "_ap_s1_hi", "_ap_s2_mid"] ∧
    (filtroEnEtapas.regs.map (·.name)).drop 3 =
      ["lo1", "hi1", "espera_c_d0", "mid2", "espera_lo_d0", "sal"] := by
  decide +kernel

/-! ## Parte 1: un tic -/

/-! Los cables y registros, como expresiones del circuito. -/

private def eDato : HExpr (.bv 8) := .ref (.bv 8) "dato"
private def eM0 : HExpr (.bv 8) := .ref (.bv 8) "m0"
private def eM1 : HExpr (.bv 8) := .ref (.bv 8) "m1"
private def eM2 : HExpr (.bv 8) := .ref (.bv 8) "m2"
private def eSal : HExpr (.bv 8) := .ref (.bv 8) "sal"
private def eLo1 : HExpr (.bv 8) := .ref (.bv 8) "lo1"
private def eHi1 : HExpr (.bv 8) := .ref (.bv 8) "hi1"
private def eC1 : HExpr (.bv 8) := .ref (.bv 8) "espera_c_d0"
private def eMid2 : HExpr (.bv 8) := .ref (.bv 8) "mid2"
private def eLo2 : HExpr (.bv 8) := .ref (.bv 8) "espera_lo_d0"

/-- La regla que corre la ventana. Es la misma en todos los filtros. -/
private def reglaVentana : HRule :=
  { name := "correr_ventana", guard := .litBit true,
    updates := [.setReg "m0" (.bv 8) eDato, .setReg "m1" (.bv 8) eM0,
                .setReg "m2" (.bv 8) eM1] }

/-- La entrada que arma el constructor (`buildModule`), igual en todos. -/
private def laEntrada : List PortDecl := [{ name := "dato", ty := .bv 8 }]

/-- La salida que arma el constructor: lee el registro `sal`. -/
private def laSalida : List OutAssign := [{ name := "salida", ty := .bv 8, expr := eSal }]

/-- Las dos reglas del filtro simple, escritas a mano. -/
theorem simple_reglas : filtroSimple.rules = [
    reglaVentana,
    { name := "calcular", guard := .litBit true,
      updates := [.setReg "sal" (.bv 8)
        (eMayor (eMenor eM0 eM1) (eMenor (eMayor eM0 eM1) eM2))] } ] := rfl

/-- Las seis reglas del filtro en etapas. Dos de ellas (`espera_c_d0_adv` y
    `espera_lo_d0_adv`) no estan escritas en `Circuito.lean`: las armo
    `Pipeline.delayMatch`, con sus registros. -/
theorem etapas_reglas : filtroEnEtapas.rules = [
    reglaVentana,
    { name := "etapa1", guard := .litBit true,
      updates := [.setReg "lo1" (.bv 8) (eMenor eM0 eM1),
                  .setReg "hi1" (.bv 8) (eMayor eM0 eM1)] },
    { name := "espera_c_d0_adv", guard := .litBit true,
      updates := [.setReg "espera_c_d0" (.bv 8) eM2] },
    { name := "etapa2", guard := .litBit true,
      updates := [.setReg "mid2" (.bv 8) (eMenor eHi1 eC1)] },
    { name := "espera_lo_d0_adv", guard := .litBit true,
      updates := [.setReg "espera_lo_d0" (.bv 8) eLo1] },
    { name := "etapa3", guard := .litBit true,
      updates := [.setReg "sal" (.bv 8) (eMayor eLo2 eMid2)] } ] := rfl

/-- Las cinco reglas del filtro roto. Falta la espera de la tercera lectura,
    y la etapa 2 lee `m2` directo de la ventana. -/
theorem roto_reglas : filtroRoto.rules = [
    reglaVentana,
    { name := "etapa1", guard := .litBit true,
      updates := [.setReg "lo1" (.bv 8) (eMenor eM0 eM1),
                  .setReg "hi1" (.bv 8) (eMayor eM0 eM1)] },
    { name := "etapa2", guard := .litBit true,
      updates := [.setReg "mid2" (.bv 8) (eMenor eHi1 eM2)] },
    { name := "espera_lo_d0_adv", guard := .litBit true,
      updates := [.setReg "espera_lo_d0" (.bv 8) eLo1] },
    { name := "etapa3", guard := .litBit true,
      updates := [.setReg "sal" (.bv 8) (eMayor eLo2 eMid2)] } ] := rfl

theorem entradas_y_salidas :
    filtroSimple.inputs = laEntrada ∧ filtroSimple.outputs = laSalida ∧
    filtroEnEtapas.inputs = laEntrada ∧ filtroEnEtapas.outputs = laSalida ∧
    filtroRoto.inputs = laEntrada ∧ filtroRoto.outputs = laSalida :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- La ventana que tiene guardada un circuito: sus registros `m0`, `m1` y
    `m2`. -/
def ventanaDe (st : ModState) : Tres :=
  (st.regs.bvs 8 "m0", st.regs.bvs 8 "m1", st.regs.bvs 8 "m2")

/-- La lectura que entra al circuito en un tic. -/
def lecturaDe (inEnv : HEnv) : Lectura := inEnv.bvs 8 "dato"

/-- Una lectura, puesta en el cable de entrada del circuito. -/
def entradaDe (l : Lectura) : HEnv := HEnv.empty.setBV "dato" l

/-- Poner una lectura en el cable y volver a leerla da la misma lectura. -/
theorem lecturaDe_entradaDe (l : Lectura) : lecturaDe (entradaDe l) = l := by
  simp [lecturaDe, entradaDe, HEnv.setBV]

/-- El comparador del circuito ("menor sin signo") es el `<` de la cuenta. -/
theorem ult_es_menor (a b : Lectura) : a.ult b = decide (a < b) := rfl

/-- La pieza "menor de dos" del circuito calcula `menor`. -/
theorem eMenor_eval (a b : HExpr (.bv 8)) (env : HEnv) :
    (eMenor a b).eval env = menor (a.eval env) (b.eval env) := by
  simp [eMenor, menor, HExpr.eval, ult_es_menor]

/-- La pieza "mayor de dos" del circuito calcula `mayor`. -/
theorem eMayor_eval (a b : HExpr (.bv 8)) (env : HEnv) :
    (eMayor a b).eval env = mayor (a.eval env) (b.eval env) := by
  simp [eMayor, mayor, HExpr.eval, ult_es_menor]

/-- **Un tic del filtro simple.** La ventana se corre un lugar, en `sal`
    queda la mediana de la ventana que habia, y por la salida se ve el `sal`
    que habia. -/
theorem paso_simple (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    ventanaDe (stepModule fuel lookupMod filtroSimple st inEnv).1 =
      (lecturaDe inEnv, (ventanaDe st).1, (ventanaDe st).2.1) ∧
    (stepModule fuel lookupMod filtroSimple st inEnv).1.regs.bvs 8 "sal" =
      medianaDe (ventanaDe st) ∧
    (stepModule fuel lookupMod filtroSimple st inEnv).2.bvs 8 "salida" =
      st.regs.bvs 8 "sal" := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod filtroSimple rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_⟩
  · unfold ventanaDe
    rw [hregs, simple_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eDato, eM0, eM1,
      env0Of, entradas_y_salidas.1, laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup, lecturaDe]
  · rw [hregs, simple_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eMenor_eval,
      eMayor_eval, eM0, eM1, eM2, env0Of, entradas_y_salidas.1, laEntrada, HEnv.setVal,
      HEnv.setBV, HEnv.lookup, medianaDe, mediana, ventanaDe]
  · rw [hout, entradas_y_salidas.2.1]
    simp [laSalida, outFold, List.foldl, HExpr.eval, eSal, env0Of, entradas_y_salidas.1,
      laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup, HEnv.empty]

/-! ## Parte 2: la tuberia de lambda-hdl -/

/-- Lo que guarda cada una de las tres etapas, leido de los registros:
    etapa 1, la menor, la mayor y la tercera que espera; etapa 2, la menor
    que espera y la del paso 2; etapa 3, el resultado. -/
def etapasDe (st : ModState) : Tres × (Lectura × Lectura) × Lectura :=
  ((st.regs.bvs 8 "lo1", st.regs.bvs 8 "hi1", st.regs.bvs 8 "espera_c_d0"),
   (st.regs.bvs 8 "espera_lo_d0", st.regs.bvs 8 "mid2"),
   st.regs.bvs 8 "sal")

/-- Lo mismo para el filtro roto. No tiene el registro de espera: lo que la
    etapa 2 usa como "la tercera" es lo que haya en `m2` en ese momento. -/
def etapasDelRoto (st : ModState) : Tres × (Lectura × Lectura) × Lectura :=
  ((st.regs.bvs 8 "lo1", st.regs.bvs 8 "hi1", st.regs.bvs 8 "m2"),
   (st.regs.bvs 8 "espera_lo_d0", st.regs.bvs 8 "mid2"),
   st.regs.bvs 8 "sal")

/-- **El calculo en etapas, como "tuberia" de lambda-hdl** (`Pipe4Spec`): que
    cuenta hace cada etapa, sin hablar de circuitos. Entra la ventana.

    - `f0`, la etapa 1: ordena las dos primeras y deja pasar la tercera;
    - `f1`, la etapa 2: deja pasar la menor y toma la menor entre la mayor y
      la tercera;
    - `f2`, la etapa 3: la mayor de las dos que quedaron;
    - `f3`: la salida lee el ultimo registro tal cual. -/
def tuberia : Pipeline.Pipe4Spec Tres Tres (Lectura × Lectura) Lectura Lectura where
  f0 v := (menor v.1 v.2.1, mayor v.1 v.2.1, v.2.2)
  f1 s := (s.1, menor s.2.1 s.2.2)
  f2 s := mayor s.1 s.2
  f3 s := s
  init0 := (0, 0, 0)
  init1 := (0, 0)
  init2 := 0

/-- La tuberia del filtro roto. Una sola diferencia, en la etapa 1: como
    "tercera" deja pasar otra vez la segunda. Es lo que le pasa al circuito
    por no esperar: cuando la etapa 2 lee `m2`, la ventana ya se corrio, y
    en `m2` esta la que antes estaba en `m1`. -/
def tuberiaRota : Pipeline.Pipe4Spec Tres Tres (Lectura × Lectura) Lectura Lectura where
  f0 v := (menor v.1 v.2.1, mayor v.1 v.2.1, v.2.1)
  f1 s := (s.1, menor s.2.1 s.2.2)
  f2 s := mayor s.1 s.2
  f3 s := s
  init0 := (0, 0, 0)
  init1 := (0, 0)
  init2 := 0

/-- Por la punta de la tuberia buena sale la mediana de lo que entro. -/
theorem tuberia_calcula (v : Tres) :
    tuberia.f3 (tuberia.f2 (tuberia.f1 (tuberia.f0 v))) = medianaDe v := rfl

/-- La mediana de tres lecturas donde la segunda esta repetida es esa
    segunda. -/
theorem mediana_con_la_segunda_repetida (a b : Lectura) : mediana a b b = b := by
  simp only [mediana, menor, mayor]
  repeat' split
  all_goals bv_omega

/-- Por la punta de la tuberia rota sale, sin mas, la segunda lectura de la
    ventana. No hay filtro. -/
theorem tuberia_rota_calcula (v : Tres) :
    tuberiaRota.f3 (tuberiaRota.f2 (tuberiaRota.f1 (tuberiaRota.f0 v))) = v.2.1 :=
  mediana_con_la_segunda_repetida v.1 v.2.1

/-- **Un tic del filtro en etapas es un tic de la tuberia.** La ventana se
    corre un lugar, los registros de las etapas quedan como dice
    `Pipe4Spec.step`, y por la salida se ve lo que dice `Pipe4Spec.step`. -/
theorem paso_etapas (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    ventanaDe (stepModule fuel lookupMod filtroEnEtapas st inEnv).1 =
      (lecturaDe inEnv, (ventanaDe st).1, (ventanaDe st).2.1) ∧
    etapasDe (stepModule fuel lookupMod filtroEnEtapas st inEnv).1 =
      (tuberia.step (etapasDe st) (ventanaDe st)).1 ∧
    (stepModule fuel lookupMod filtroEnEtapas st inEnv).2.bvs 8 "salida" =
      (tuberia.step (etapasDe st) (ventanaDe st)).2 := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod filtroEnEtapas rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_⟩
  · unfold ventanaDe
    rw [hregs, etapas_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eDato, eM0, eM1,
      env0Of, entradas_y_salidas.2.2.1, laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup,
      lecturaDe]
  · unfold etapasDe
    rw [hregs, etapas_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eMenor_eval,
      eMayor_eval, eM0, eM1, eM2, eLo1, eHi1, eC1, eMid2, eLo2, env0Of,
      entradas_y_salidas.2.2.1, laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup, tuberia,
      Pipeline.Pipe4Spec.step, ventanaDe]
  · rw [hout, entradas_y_salidas.2.2.2.1]
    simp [laSalida, outFold, List.foldl, HExpr.eval, eSal, env0Of, entradas_y_salidas.2.2.1,
      laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup, HEnv.empty, tuberia,
      Pipeline.Pipe4Spec.step, etapasDe]

/-- **Un tic del filtro roto es un tic de la tuberia rota.** -/
theorem paso_roto (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    ventanaDe (stepModule fuel lookupMod filtroRoto st inEnv).1 =
      (lecturaDe inEnv, (ventanaDe st).1, (ventanaDe st).2.1) ∧
    etapasDelRoto (stepModule fuel lookupMod filtroRoto st inEnv).1 =
      (tuberiaRota.step (etapasDelRoto st) (ventanaDe st)).1 ∧
    (stepModule fuel lookupMod filtroRoto st inEnv).2.bvs 8 "salida" =
      (tuberiaRota.step (etapasDelRoto st) (ventanaDe st)).2 := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod filtroRoto rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_⟩
  · unfold ventanaDe
    rw [hregs, roto_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eDato, eM0, eM1,
      env0Of, entradas_y_salidas.2.2.2.2.1, laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup,
      lecturaDe]
  · unfold etapasDelRoto
    rw [hregs, roto_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eMenor_eval,
      eMayor_eval, eDato, eM0, eM1, eM2, eLo1, eHi1, eMid2, eLo2, env0Of,
      entradas_y_salidas.2.2.2.2.1, laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup,
      tuberiaRota, Pipeline.Pipe4Spec.step, ventanaDe]
  · rw [hout, entradas_y_salidas.2.2.2.2.2]
    simp [laSalida, outFold, List.foldl, HExpr.eval, eSal, env0Of,
      entradas_y_salidas.2.2.2.2.1, laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup,
      HEnv.empty, tuberiaRota, Pipeline.Pipe4Spec.step, etapasDelRoto]

/-! ### El filtro simple con espera

Es el filtro simple con dos registros mas a la salida. Las herramientas de
afuera (Z3 y el comparador de Verilog) comparan tic a tic, y para eso los dos
circuitos tienen que demorar lo mismo. Aca se demuestra que esta copia saca
lo mismo que el filtro en etapas en todos los tics (`tic_a_tic`): es la misma
pregunta que se les hace a esas herramientas.
-/

private def eD0 : HExpr (.bv 8) := .ref (.bv 8) "espera_sal_d0"
private def eD1 : HExpr (.bv 8) := .ref (.bv 8) "espera_sal_d1"

/-- Las cuatro reglas del filtro simple con espera. Las dos primeras son las
    del filtro simple. Las otras dos las armo `Pipeline.delayMatch`. -/
theorem con_espera_reglas : filtroSimpleConEspera.rules = [
    reglaVentana,
    { name := "calcular", guard := .litBit true,
      updates := [.setReg "sal" (.bv 8)
        (eMayor (eMenor eM0 eM1) (eMenor (eMayor eM0 eM1) eM2))] },
    { name := "espera_sal_d0_adv", guard := .litBit true,
      updates := [.setReg "espera_sal_d0" (.bv 8) eSal] },
    { name := "espera_sal_d1_adv", guard := .litBit true,
      updates := [.setReg "espera_sal_d1" (.bv 8) eD0] } ] := rfl

theorem con_espera_entradas_y_salidas :
    filtroSimpleConEspera.inputs = laEntrada ∧
    filtroSimpleConEspera.outputs = [{ name := "salida", ty := .bv 8, expr := eD1 }] :=
  ⟨rfl, rfl⟩

/-- El resultado y los dos registros de espera, leidos de los registros. -/
def etapasConEspera (st : ModState) : Lectura × Lectura × Lectura :=
  (st.regs.bvs 8 "sal", st.regs.bvs 8 "espera_sal_d0", st.regs.bvs 8 "espera_sal_d1")

/-- El filtro simple con espera, como tuberia: toda la cuenta en la primera
    etapa, y dos etapas que solo esperan. -/
def tuberiaConEspera : Pipeline.Pipe4Spec Tres Lectura Lectura Lectura Lectura where
  f0 v := medianaDe v
  f1 s := s
  f2 s := s
  f3 s := s
  init0 := 0
  init1 := 0
  init2 := 0

/-- **Un tic del filtro simple con espera es un tic de su tuberia.** -/
theorem paso_con_espera (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    ventanaDe (stepModule fuel lookupMod filtroSimpleConEspera st inEnv).1 =
      (lecturaDe inEnv, (ventanaDe st).1, (ventanaDe st).2.1) ∧
    etapasConEspera (stepModule fuel lookupMod filtroSimpleConEspera st inEnv).1 =
      (tuberiaConEspera.step (etapasConEspera st) (ventanaDe st)).1 ∧
    (stepModule fuel lookupMod filtroSimpleConEspera st inEnv).2.bvs 8 "salida" =
      (tuberiaConEspera.step (etapasConEspera st) (ventanaDe st)).2 := by
  obtain ⟨hout, hregs⟩ :=
    stepModule_plain fuel lookupMod filtroSimpleConEspera rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_⟩
  · unfold ventanaDe
    rw [hregs, con_espera_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eDato, eM0, eM1,
      env0Of, con_espera_entradas_y_salidas.1, laEntrada, HEnv.setVal, HEnv.setBV,
      HEnv.lookup, lecturaDe]
  · unfold etapasConEspera
    rw [hregs, con_espera_reglas]
    simp [reglaVentana, List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eMenor_eval,
      eMayor_eval, eM0, eM1, eM2, eSal, eD0, env0Of, con_espera_entradas_y_salidas.1,
      laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup, tuberiaConEspera,
      Pipeline.Pipe4Spec.step, ventanaDe, medianaDe, mediana]
  · rw [hout, con_espera_entradas_y_salidas.2]
    simp [outFold, List.foldl, HExpr.eval, eD1, env0Of, con_espera_entradas_y_salidas.1,
      laEntrada, HEnv.setVal, HEnv.setBV, HEnv.lookup, HEnv.empty, tuberiaConEspera,
      Pipeline.Pipe4Spec.step, etapasConEspera]

section Circuito

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- Las entradas del circuito, tic por tic, leidas como lecturas. -/
def lecturasDe (ins : Nat → HEnv) : Nat → Lectura := fun k => lecturaDe (ins k)

/-- La lectura que entra en el tic `n`. -/
def lecturaEn (ins : Nat → HEnv) (n : Nat) : Lectura := (ins n).bvs 8 "dato"

/-- Lo que se ve en la salida `salida` de un circuito en el tic `n`. -/
def salidaDe (m : HModule) (ins : Nat → HEnv) (n : Nat) : Lectura :=
  (outN fuel lookupMod m ins (initModState fuel lookupMod m) n).bvs 8 "salida"

/-- **El paso que lambda-hdl no trae: de un tic a todos los tics.** Si un
    circuito arranca como la tuberia `p`, y en cada tic corre la ventana y
    hace lo que dice `p.step`, entonces en todos los tics saca lo que saca
    `p.run` alimentada con la ventana.

    Con esto, el teorema `pipe4_refines_spec` de lambda-hdl, que habla de la
    tuberia pura, pasa a hablar del circuito. -/
theorem sigue_a_la_tuberia {β γ : Type} (m : HModule)
    (p : Pipeline.Pipe4Spec Tres β γ Lectura Lectura)
    (etapas : ModState → β × γ × Lectura)
    (harranca : ventanaDe (initModState fuel lookupMod m) = (0, 0, 0) ∧
      etapas (initModState fuel lookupMod m) = (p.init0, p.init1, p.init2))
    (hpaso : ∀ (st : ModState) (inEnv : HEnv),
      ventanaDe (stepModule fuel lookupMod m st inEnv).1 =
        (lecturaDe inEnv, (ventanaDe st).1, (ventanaDe st).2.1) ∧
      etapas (stepModule fuel lookupMod m st inEnv).1 =
        (p.step (etapas st) (ventanaDe st)).1 ∧
      (stepModule fuel lookupMod m st inEnv).2.bvs 8 "salida" =
        (p.step (etapas st) (ventanaDe st)).2)
    (ins : Nat → HEnv) (n : Nat) :
    salidaDe fuel lookupMod m ins n = (p.run (ventana (lecturasDe ins)) n).2 := by
  -- La ventana del circuito es, en todos los tics, la ventana de la cuenta.
  have hvent : ∀ k, ventanaDe (stepN fuel lookupMod m ins (initModState fuel lookupMod m) k) =
      ventana (lecturasDe ins) k := by
    intro k
    induction k with
    | zero => exact harranca.1
    | succ k ih =>
      show ventanaDe (stepModule fuel lookupMod m _ (ins k)).1 = _
      rw [(hpaso _ (ins k)).1, ih]
      rfl
  -- Los registros de las etapas son, en todos los tics, los de la tuberia.
  have hetapas : ∀ k,
      etapas (stepN fuel lookupMod m ins (initModState fuel lookupMod m) (k + 1)) =
        (p.run (ventana (lecturasDe ins)) k).1 := by
    intro k
    induction k with
    | zero =>
      show etapas (stepModule fuel lookupMod m (initModState fuel lookupMod m) (ins 0)).1 = _
      rw [(hpaso _ (ins 0)).2.1, harranca.1, harranca.2]
      rfl
    | succ k ih =>
      show etapas (stepModule fuel lookupMod m _ (ins (k + 1))).1 = _
      rw [(hpaso _ (ins (k + 1))).2.1, ih, hvent]
      rfl
  unfold salidaDe outN
  rw [(hpaso _ (ins n)).2.2]
  cases n with
  | zero =>
    show (p.step (etapas (initModState fuel lookupMod m))
      (ventanaDe (initModState fuel lookupMod m))).2 = _
    rw [harranca.1, harranca.2]
    rfl
  | succ n =>
    rw [hetapas, hvent]
    rfl

/-- Al encender, los registros de los tres filtros estan en cero. -/
theorem arrancan_en_cero :
    ventanaDe (initModState fuel lookupMod filtroSimple) = (0, 0, 0) ∧
    (initModState fuel lookupMod filtroSimple).regs.bvs 8 "sal" = 0 ∧
    ventanaDe (initModState fuel lookupMod filtroEnEtapas) = (0, 0, 0) ∧
    etapasDe (initModState fuel lookupMod filtroEnEtapas) = ((0, 0, 0), (0, 0), 0) ∧
    ventanaDe (initModState fuel lookupMod filtroRoto) = (0, 0, 0) ∧
    etapasDelRoto (initModState fuel lookupMod filtroRoto) = ((0, 0, 0), (0, 0), 0) := by
  cases fuel <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Y los del filtro simple con espera. -/
theorem con_espera_arranca_en_cero :
    ventanaDe (initModState fuel lookupMod filtroSimpleConEspera) = (0, 0, 0) ∧
    etapasConEspera (initModState fuel lookupMod filtroSimpleConEspera) = (0, 0, 0) := by
  cases fuel <;> exact ⟨rfl, rfl⟩

/-- La salida del filtro simple en el tic `n`. -/
def salidaSimple (ins : Nat → HEnv) (n : Nat) : Lectura :=
  salidaDe fuel lookupMod filtroSimple ins n

/-- La salida del filtro en etapas en el tic `n`. -/
def salidaEnEtapas (ins : Nat → HEnv) (n : Nat) : Lectura :=
  salidaDe fuel lookupMod filtroEnEtapas ins n

/-- La salida del filtro roto en el tic `n`. -/
def salidaRoto (ins : Nat → HEnv) (n : Nat) : Lectura :=
  salidaDe fuel lookupMod filtroRoto ins n

/-- La salida del filtro simple con espera en el tic `n`. -/
def salidaConEspera (ins : Nat → HEnv) (n : Nat) : Lectura :=
  salidaDe fuel lookupMod filtroSimpleConEspera ins n

/-- Lo que hay en los registros del filtro simple despues de `n` tics: la
    ventana de la cuenta, y en `sal` lo que tiene que salir. -/
theorem simple_tras (ins : Nat → HEnv) (n : Nat) :
    ventanaDe (stepN fuel lookupMod filtroSimple ins
        (initModState fuel lookupMod filtroSimple) n) = ventana (lecturasDe ins) n ∧
    (stepN fuel lookupMod filtroSimple ins
        (initModState fuel lookupMod filtroSimple) n).regs.bvs 8 "sal" =
      debeSalir (lecturasDe ins) n := by
  induction n with
  | zero => exact ⟨(arrancan_en_cero fuel lookupMod).1, (arrancan_en_cero fuel lookupMod).2.1⟩
  | succ n ih =>
    constructor
    · show ventanaDe (stepModule fuel lookupMod filtroSimple _ (ins n)).1 = _
      rw [(paso_simple fuel lookupMod _ (ins n)).1, ih.1]
      rfl
    · show (stepModule fuel lookupMod filtroSimple _ (ins n)).1.regs.bvs 8 "sal" = _
      rw [(paso_simple fuel lookupMod _ (ins n)).2.1, ih.1]
      rfl

/-- **El filtro simple saca lo que tiene que salir**, en todos los tics. -/
theorem el_simple_saca_lo_que_debe (ins : Nat → HEnv) (n : Nat) :
    salidaSimple fuel lookupMod ins n = debeSalir (lecturasDe ins) n := by
  unfold salidaSimple salidaDe outN
  rw [(paso_simple fuel lookupMod _ (ins n)).2.2, (simple_tras fuel lookupMod ins n).2]

/-- El filtro en etapas saca, en todos los tics, lo que saca la tuberia de
    lambda-hdl alimentada con la ventana. -/
theorem en_etapas_es_la_tuberia (ins : Nat → HEnv) (n : Nat) :
    salidaEnEtapas fuel lookupMod ins n = (tuberia.run (ventana (lecturasDe ins)) n).2 :=
  sigue_a_la_tuberia fuel lookupMod filtroEnEtapas tuberia etapasDe
    ⟨(arrancan_en_cero fuel lookupMod).2.2.1, (arrancan_en_cero fuel lookupMod).2.2.2.1⟩
    (paso_etapas fuel lookupMod) ins n

/-- Lo mismo para el filtro roto y su tuberia. -/
theorem el_roto_es_la_tuberia_rota (ins : Nat → HEnv) (n : Nat) :
    salidaRoto fuel lookupMod ins n = (tuberiaRota.run (ventana (lecturasDe ins)) n).2 :=
  sigue_a_la_tuberia fuel lookupMod filtroRoto tuberiaRota etapasDelRoto
    ⟨(arrancan_en_cero fuel lookupMod).2.2.2.2.1, (arrancan_en_cero fuel lookupMod).2.2.2.2.2⟩
    (paso_roto fuel lookupMod) ins n

/-! ## Parte 3: lo que queda demostrado, con numeros de tic -/

/-- **El filtro en etapas saca lo que tiene que salir, 2 tics despues.** Aca
    se usa el teorema de lambda-hdl `pipe4_refines_spec`. -/
theorem en_etapas_saca_lo_que_debe (ins : Nat → HEnv) (n : Nat) :
    salidaEnEtapas fuel lookupMod ins (n + 2) = debeSalir (lecturasDe ins) n := by
  rw [en_etapas_es_la_tuberia]
  cases n with
  | zero => exact mediana_de_iguales 0
  | succ k =>
    rw [Pipeline.pipe4_refines_spec tuberia (ventana (lecturasDe ins)) k, tuberia_calcula]
    rfl

/-- **EL TEOREMA PRINCIPAL: el refactor mantiene el comportamiento.** Para
    cualquier tira de lecturas y en todos los tics, el filtro en etapas saca
    lo mismo que el filtro simple, 2 tics despues. -/
theorem mantiene_el_comportamiento (ins : Nat → HEnv) (t : Nat) :
    salidaEnEtapas fuel lookupMod ins (t + 2) = salidaSimple fuel lookupMod ins t := by
  rw [en_etapas_saca_lo_que_debe, el_simple_saca_lo_que_debe]

/-- En los dos primeros tics el filtro en etapas todavia no tiene nada que
    sacar: saca 0. Con el teorema principal, queda dicho que saca en todos
    los tics. -/
theorem en_etapas_arranca_en_cero (ins : Nat → HEnv) :
    salidaEnEtapas fuel lookupMod ins 0 = 0 ∧ salidaEnEtapas fuel lookupMod ins 1 = 0 := by
  constructor
  · rw [en_etapas_es_la_tuberia]
    rfl
  · rw [en_etapas_es_la_tuberia]
    exact mediana_de_iguales 0

/-- El filtro simple, con numeros de tic: en el tic `n + 4` saca la mediana
    de las lecturas que entraron en los tics `n`, `n + 1` y `n + 2`. -/
theorem el_simple_saca_la_mediana (ins : Nat → HEnv) (n : Nat) :
    salidaSimple fuel lookupMod ins (n + 4) =
      mediana (lecturaEn ins n) (lecturaEn ins (n + 1)) (lecturaEn ins (n + 2)) := by
  rw [el_simple_saca_lo_que_debe, debeSalir_eq]
  rfl

/-- El filtro en etapas, con numeros de tic: la misma mediana, en el tic
    `n + 6`. -/
theorem en_etapas_saca_la_mediana (ins : Nat → HEnv) (n : Nat) :
    salidaEnEtapas fuel lookupMod ins (n + 6) =
      mediana (lecturaEn ins n) (lecturaEn ins (n + 1)) (lecturaEn ins (n + 2)) := by
  rw [mantiene_el_comportamiento, el_simple_saca_la_mediana]

/-- **Un pico no sale del filtro en etapas.** Si de tres lecturas seguidas
    dos estan entre `piso` y `techo`, lo que sale por ellas tambien, valga lo
    que valga la tercera. -/
theorem un_pico_no_sale_del_filtro (ins : Nat → HEnv) (n : Nat) (piso techo : Lectura)
    (h : dosDeTres (entre piso techo) (lecturaEn ins n) (lecturaEn ins (n + 1))
      (lecturaEn ins (n + 2))) :
    entre piso techo (salidaEnEtapas fuel lookupMod ins (n + 6)) := by
  rw [en_etapas_saca_la_mediana]
  exact un_pico_no_sale piso techo _ _ _ h

/-- **El filtro roto no filtra nada**: saca cada lectura tal cual, 5 tics
    despues. Un pico que entra, sale. -/
theorem el_roto_no_filtra (ins : Nat → HEnv) (n : Nat) :
    salidaRoto fuel lookupMod ins (n + 5) = lecturaEn ins n := by
  rw [el_roto_es_la_tuberia_rota,
    Pipeline.pipe4_refines_spec tuberiaRota (ventana (lecturasDe ins)) (n + 2),
    tuberia_rota_calcula]
  rfl

/-- **Con lecturas en subida, el roto no se nota**: da lo mismo que el filtro
    bueno. Una prueba con una rampa no descubre el error. -/
theorem en_subida_el_roto_no_se_nota (ins : Nat → HEnv) (n : Nat)
    (h1 : lecturaEn ins n ≤ lecturaEn ins (n + 1))
    (h2 : lecturaEn ins (n + 1) ≤ lecturaEn ins (n + 2)) :
    salidaRoto fuel lookupMod ins (n + 6) = salidaEnEtapas fuel lookupMod ins (n + 6) := by
  rw [el_roto_no_filtra fuel lookupMod ins (n + 1), en_etapas_saca_la_mediana,
    mediana_en_subida _ _ _ h1 h2]

/-- Con lecturas en bajada, tampoco. -/
theorem en_bajada_el_roto_no_se_nota (ins : Nat → HEnv) (n : Nat)
    (h1 : lecturaEn ins (n + 2) ≤ lecturaEn ins (n + 1))
    (h2 : lecturaEn ins (n + 1) ≤ lecturaEn ins n) :
    salidaRoto fuel lookupMod ins (n + 6) = salidaEnEtapas fuel lookupMod ins (n + 6) := by
  rw [el_roto_no_filtra fuel lookupMod ins (n + 1), en_etapas_saca_la_mediana,
    mediana_en_bajada _ _ _ h1 h2]

/-! ### Lo que sale en todos los tics, sin dejar ninguno afuera -/

/-- El filtro en etapas, en todos los tics: 0 en los dos primeros, y despues
    lo que tenia que salir 2 tics antes. -/
theorem en_etapas_en_todos_los_tics (ins : Nat → HEnv) (n : Nat) :
    salidaEnEtapas fuel lookupMod ins n =
      if n < 2 then 0 else debeSalir (lecturasDe ins) (n - 2) := by
  match n with
  | 0 => exact (en_etapas_arranca_en_cero fuel lookupMod ins).1
  | 1 => exact (en_etapas_arranca_en_cero fuel lookupMod ins).2
  | k + 2 =>
    rw [if_neg (by omega : ¬ (k + 2 < 2))]
    exact en_etapas_saca_lo_que_debe fuel lookupMod ins k

/-- El filtro roto saca, 3 tics despues, la segunda lectura de la ventana. -/
theorem el_roto_saca_la_segunda (ins : Nat → HEnv) (n : Nat) :
    salidaRoto fuel lookupMod ins (n + 3) = (ventana (lecturasDe ins) n).2.1 := by
  rw [el_roto_es_la_tuberia_rota,
    Pipeline.pipe4_refines_spec tuberiaRota (ventana (lecturasDe ins)) n, tuberia_rota_calcula]

/-- El filtro roto, en todos los tics: 0 en los cinco primeros, y despues la
    lectura de 5 tics antes, tal cual. -/
theorem el_roto_en_todos_los_tics (ins : Nat → HEnv) (n : Nat) :
    salidaRoto fuel lookupMod ins n = if n < 5 then 0 else lecturaEn ins (n - 5) := by
  match n with
  | 0 => rw [el_roto_es_la_tuberia_rota]; rfl
  | 1 => rw [el_roto_es_la_tuberia_rota]; exact mediana_de_iguales 0
  | 2 => rw [el_roto_es_la_tuberia_rota]; exact mediana_de_iguales 0
  | 3 => exact el_roto_saca_la_segunda fuel lookupMod ins 0
  | 4 => exact el_roto_saca_la_segunda fuel lookupMod ins 1
  | k + 5 =>
    rw [if_neg (by omega : ¬ (k + 5 < 5))]
    exact el_roto_no_filtra fuel lookupMod ins k

/-- El filtro simple con espera saca, en todos los tics, lo que saca su
    tuberia. -/
theorem con_espera_es_su_tuberia (ins : Nat → HEnv) (n : Nat) :
    salidaConEspera fuel lookupMod ins n =
      (tuberiaConEspera.run (ventana (lecturasDe ins)) n).2 :=
  sigue_a_la_tuberia fuel lookupMod filtroSimpleConEspera tuberiaConEspera etapasConEspera
    (con_espera_arranca_en_cero fuel lookupMod) (paso_con_espera fuel lookupMod) ins n

/-- El filtro simple con espera, en todos los tics: lo mismo que el filtro en
    etapas. -/
theorem con_espera_en_todos_los_tics (ins : Nat → HEnv) (n : Nat) :
    salidaConEspera fuel lookupMod ins n =
      if n < 2 then 0 else debeSalir (lecturasDe ins) (n - 2) := by
  rw [con_espera_es_su_tuberia]
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    rw [Pipeline.pipe4_refines_spec tuberiaConEspera (ventana (lecturasDe ins)) k]
    simp
    rfl

/-- **Tic a tic.** El filtro en etapas saca en cada tic lo mismo que el
    filtro simple con 2 tics de espera. Es, palabra por palabra, lo que se
    les pregunta a Z3 (paso 8 del recorrido) y al comparador de Verilog
    (paso 10). -/
theorem tic_a_tic (ins : Nat → HEnv) (n : Nat) :
    salidaEnEtapas fuel lookupMod ins n = salidaConEspera fuel lookupMod ins n := by
  rw [en_etapas_en_todos_los_tics, con_espera_en_todos_los_tics]

end Circuito

/-! ## La pieza que partio lambda-hdl sola

`AutoPipeline.autoPipelineModule` recibe el calculo de la mediana sin memoria
(`nucleo`) y devuelve el mismo calculo partido en etapas (`nucleoPartido`),
con los registros que le hicieron falta. Es el mismo cambio que hicimos a mano
en el filtro en etapas, pero lo hace lambda-hdl.

lambda-hdl trae un teorema sobre esa pieza (`autoPipe_retiming_sound`), pero
pide como hipotesis como se mueven los registros, y esas hipotesis no salen
del modulo generado (lo dice su README). Aca, para este modulo, se demuestra
directo y sin hipotesis: lo que sale 2 tics despues es lo que el calculo sin
partir saca en el momento.
-/

private def eA : HExpr (.bv 8) := .ref (.bv 8) "a"
private def eB : HExpr (.bv 8) := .ref (.bv 8) "b"
private def eC : HExpr (.bv 8) := .ref (.bv 8) "c"
private def eWLo : HExpr (.bv 8) := .ref (.bv 8) "lo"
private def eWHi : HExpr (.bv 8) := .ref (.bv 8) "hi"
private def eWMid : HExpr (.bv 8) := .ref (.bv 8) "mid"
private def eWMed : HExpr (.bv 8) := .ref (.bv 8) "med"
private def eS1c : HExpr (.bv 8) := .ref (.bv 8) "_ap_s1_c"
private def eS1lo : HExpr (.bv 8) := .ref (.bv 8) "_ap_s1_lo"
private def eS2lo : HExpr (.bv 8) := .ref (.bv 8) "_ap_s2_lo"
private def eS1hi : HExpr (.bv 8) := .ref (.bv 8) "_ap_s1_hi"
private def eS2mid : HExpr (.bv 8) := .ref (.bv 8) "_ap_s2_mid"

/-- El calculo sin partir, tal como esta escrito: tres entradas, cuatro
    cables y una salida. -/
theorem nucleo_forma :
    nucleo.inputs =
      [{ name := "a", ty := .bv 8 }, { name := "b", ty := .bv 8 }, { name := "c", ty := .bv 8 }] ∧
    nucleo.wires = [
      { name := "lo", ty := .bv 8, expr := eMenor eA eB },
      { name := "hi", ty := .bv 8, expr := eMayor eA eB },
      { name := "mid", ty := .bv 8, expr := eMenor eWHi eC },
      { name := "med", ty := .bv 8, expr := eMayor eWLo eWMid } ] ∧
    nucleo.outputs = [{ name := "mediana", ty := .bv 8, expr := eWMed }] ∧
    nucleo.mems = [] ∧ nucleo.submods = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Lo que devolvio lambda-hdl**, completo: los mismos cuatro cables (dos de
    ellos leen ahora de registros) y una regla que mueve los cinco registros.
    No lo escribimos nosotros: lo calcula Lean corriendo
    `autoPipelineModule`. Por eso la prueba no es un `rfl` comun: hay que
    dejarle abrir todas las definiciones. -/
theorem nucleo_partido_forma :
    nucleoPartido.1.inputs =
      [{ name := "a", ty := .bv 8 }, { name := "b", ty := .bv 8 }, { name := "c", ty := .bv 8 }] ∧
    nucleoPartido.1.wires = [
      { name := "lo", ty := .bv 8, expr := eMenor eA eB },
      { name := "hi", ty := .bv 8, expr := eMayor eA eB },
      { name := "mid", ty := .bv 8, expr := eMenor eS1hi eS1c },
      { name := "med", ty := .bv 8, expr := eMayor eS2lo eS2mid } ] ∧
    nucleoPartido.1.rules = [
      { name := "rule_autopipe_advance", guard := .litBit true,
        updates := [.setReg "_ap_s1_c" (.bv 8) eC, .setReg "_ap_s1_lo" (.bv 8) eWLo,
          .setReg "_ap_s2_lo" (.bv 8) eS1lo, .setReg "_ap_s1_hi" (.bv 8) eWHi,
          .setReg "_ap_s2_mid" (.bv 8) eWMid] } ] ∧
    nucleoPartido.1.outputs = [{ name := "mediana", ty := .bv 8, expr := eWMed }] ∧
    nucleoPartido.1.mems = [] ∧ nucleoPartido.1.submods = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- Las tres entradas de la pieza. -/
def entradasDelNucleo (inEnv : HEnv) : Tres :=
  (inEnv.bvs 8 "a", inEnv.bvs 8 "b", inEnv.bvs 8 "c")

/-- Lo que hay en los cinco registros que puso lambda-hdl, en el mismo orden
    que `etapasDe`: (menor, mayor, la tercera) y (menor, la del medio). -/
def etapasDelNucleo (st : ModState) : Tres × (Lectura × Lectura) :=
  ((st.regs.bvs 8 "_ap_s1_lo", st.regs.bvs 8 "_ap_s1_hi", st.regs.bvs 8 "_ap_s1_c"),
   (st.regs.bvs 8 "_ap_s2_lo", st.regs.bvs 8 "_ap_s2_mid"))

/-- El calculo sin partir saca la mediana de sus tres entradas, en el mismo
    tic. -/
theorem el_nucleo_saca_la_mediana (fuel : Nat) (lookupMod : String → Option HModule)
    (st : ModState) (inEnv : HEnv) :
    (stepModule fuel lookupMod nucleo st inEnv).2.bvs 8 "mediana" =
      medianaDe (entradasDelNucleo inEnv) := by
  obtain ⟨hout, -⟩ := stepModule_flat fuel lookupMod nucleo
    ⟨nucleo_forma.2.2.2.1, nucleo_forma.2.2.2.2⟩ st inEnv
  rw [hout, nucleo_forma.2.2.1]
  simp [outFold, readEnvOf, DAG.evalWires, nucleo_forma.2.1, nucleo_forma.1, List.foldl,
    HExpr.eval, eMenor_eval, eMayor_eval, eA, eB, eC, eWLo, eWHi, eWMid, eWMed, env0Of,
    HEnv.setVal, HEnv.setBV, HEnv.lookup, HEnv.empty, entradasDelNucleo, medianaDe, mediana]

/-- **Un tic de la pieza automatica**: sus registros hacen las mismas tres
    cuentas que las etapas hechas a mano (`tuberia`). Usa el lema de lambda-hdl
    para modulos con cables (`stepModule_flat`). -/
theorem paso_nucleo (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    etapasDelNucleo (stepModule fuel lookupMod nucleoPartido.1 st inEnv).1 =
      (tuberia.f0 (entradasDelNucleo inEnv), tuberia.f1 (etapasDelNucleo st).1) ∧
    (stepModule fuel lookupMod nucleoPartido.1 st inEnv).2.bvs 8 "mediana" =
      tuberia.f2 (etapasDelNucleo st).2 := by
  obtain ⟨hout, hregs⟩ := stepModule_flat fuel lookupMod nucleoPartido.1
    ⟨nucleo_partido_forma.2.2.2.2.1, nucleo_partido_forma.2.2.2.2.2⟩ st inEnv
  refine ⟨?_, ?_⟩
  · unfold etapasDelNucleo
    rw [hregs, nucleo_partido_forma.2.2.1]
    simp [readEnvOf, DAG.evalWires, nucleo_partido_forma.2.1, nucleo_partido_forma.1,
      List.foldl, stepRule, RegUpdate.apply, HExpr.eval, eMenor_eval, eMayor_eval, eA, eB, eC,
      eWLo, eWHi, eWMid, eS1c, eS1lo, eS1hi, eS2lo, eS2mid, env0Of, HEnv.setVal, HEnv.setBV,
      HEnv.lookup, tuberia, entradasDelNucleo]
  · rw [hout, nucleo_partido_forma.2.2.2.1]
    simp [outFold, readEnvOf, DAG.evalWires, nucleo_partido_forma.2.1, nucleo_partido_forma.1,
      List.foldl, HExpr.eval, eMenor_eval, eMayor_eval, eA, eB, eWMed, eS1c, eS1hi, eS2lo,
      eS2mid, env0Of, HEnv.setVal, HEnv.setBV, HEnv.lookup, HEnv.empty, tuberia,
      etapasDelNucleo]

/-- **La pieza automatica saca, 2 tics despues, la mediana de lo que le
    entro.** Vale para cualquier entrada y arrancando con cualquier cosa en
    los registros. -/
theorem el_nucleo_partido_saca_la_mediana (fuel : Nat) (lookupMod : String → Option HModule)
    (ins : Nat → HEnv) (st : ModState) (t : Nat) :
    (outN fuel lookupMod nucleoPartido.1 ins st (t + 2)).bvs 8 "mediana" =
      medianaDe (entradasDelNucleo (ins t)) := by
  have h2 := paso_nucleo fuel lookupMod (stepN fuel lookupMod nucleoPartido.1 ins st (t + 2))
    (ins (t + 2))
  have h1 := paso_nucleo fuel lookupMod (stepN fuel lookupMod nucleoPartido.1 ins st (t + 1))
    (ins (t + 1))
  have h0 := paso_nucleo fuel lookupMod (stepN fuel lookupMod nucleoPartido.1 ins st t) (ins t)
  have e2 : etapasDelNucleo (stepN fuel lookupMod nucleoPartido.1 ins st (t + 2)) = _ := h1.1
  have e1 : etapasDelNucleo (stepN fuel lookupMod nucleoPartido.1 ins st (t + 1)) = _ := h0.1
  show (stepModule fuel lookupMod nucleoPartido.1
    (stepN fuel lookupMod nucleoPartido.1 ins st (t + 2)) (ins (t + 2))).2.bvs 8 "mediana" = _
  rw [h2.2, e2, e1]
  exact tuberia_calcula _

/-- **El cambio que hizo lambda-hdl solo mantiene el comportamiento.** Lo que
    saca el calculo partido en el tic `t + 2` es lo que saca el calculo sin
    partir en el tic `t`. Es lo que afirma `autoPipe_retiming_sound`, pero
    sobre los dos modulos de verdad y sin hipotesis. -/
theorem la_pieza_automatica_mantiene_el_comportamiento (fuel fuel' : Nat)
    (lookupMod lookupMod' : String → Option HModule) (ins : Nat → HEnv) (st st' : ModState)
    (t : Nat) :
    (outN fuel lookupMod nucleoPartido.1 ins st (t + 2)).bvs 8 "mediana" =
      (outN fuel' lookupMod' nucleo ins st' t).bvs 8 "mediana" := by
  rw [el_nucleo_partido_saca_la_mediana]
  exact (el_nucleo_saca_la_mediana fuel' lookupMod' _ (ins t)).symm

/-! ## La simulacion y los teoremas hablan de lo mismo

Para simular, lambda-hdl trae `runDesign`: se le da una lista de entradas y
devuelve la lista de salidas. Los teoremas de arriba estan escritos con
`outN`, que da la salida de un tic. El repo no trae el lema que une las dos
formas; es este, y vale para cualquier diseno. (Es el mismo de las demos
serie, I2C, WiFi y guardia.)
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

/-- Lo que saca un filtro simulado con una lista de lecturas, una por tic. Es
    lo que usa el programa `generar`. -/
def salidas (m : HModule) (ls : List Lectura) : List Lectura :=
  (runDesign (disenioDe m) (ls.map entradaDe)).map fun s => s.bvs 8 "salida"

/-- Las lecturas de una lista, como funcion del tic. Pasada la lista, 0. -/
def lecturasDeLista (ls : List Lectura) : Nat → Lectura := fun k => ls.getD k 0

/-- Una lista de lecturas, puesta en la entrada tic por tic. -/
def entradasDeLista (ls : List Lectura) : Nat → HEnv := fun k => entradaDe (lecturasDeLista ls k)

theorem lecturasDe_entradasDeLista (ls : List Lectura) :
    lecturasDe (entradasDeLista ls) = lecturasDeLista ls := by
  funext k
  exact lecturaDe_entradaDe _

theorem lecturaEn_entradasDeLista (ls : List Lectura) (n : Nat) :
    lecturaEn (entradasDeLista ls) n = lecturasDeLista ls n :=
  lecturaDe_entradaDe _

/-- Simular un filtro con una lista da, tic por tic, las salidas de las que
    hablan los teoremas. -/
theorem salidas_eq (m : HModule) (hm : (disenioDe m).findModule (disenioDe m).top = some m)
    (hinit : initDesignState (disenioDe m) = initModState 2 (disenioDe m).findModule m)
    (ls : List Lectura) :
    salidas m ls = (List.range ls.length).map fun n =>
      salidaDe 2 (disenioDe m).findModule m (entradasDeLista ls) n := by
  have hl : ls.map entradaDe = (List.range ls.length).map (entradasDeLista ls) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < ls.length := by simpa using h1
      simp [entradasDeLista, lecturasDeLista, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
  unfold salidas
  rw [hl, runDesign_eq_outN (disenioDe m) m hm, List.map_map, hinit]
  rfl

/-- **Simular el filtro simple con cualquier lista de lecturas da lo que
    tiene que salir.** -/
theorem simular_el_simple (ls : List Lectura) :
    salidas filtroSimple ls = (List.range ls.length).map (debeSalir (lecturasDeLista ls)) := by
  rw [salidas_eq filtroSimple rfl rfl]
  apply List.map_congr_left
  intro n _
  have h := el_simple_saca_lo_que_debe 2 (disenioDe filtroSimple).findModule
    (entradasDeLista ls) n
  rw [lecturasDe_entradasDeLista] at h
  exact h

/-- **Simular el filtro en etapas con cualquier lista da lo mismo, 2 tics
    despues.** -/
theorem simular_en_etapas (ls : List Lectura) :
    salidas filtroEnEtapas ls = (List.range ls.length).map fun n =>
      if n < 2 then 0 else debeSalir (lecturasDeLista ls) (n - 2) := by
  rw [salidas_eq filtroEnEtapas rfl rfl]
  apply List.map_congr_left
  intro n _
  have h := en_etapas_en_todos_los_tics 2 (disenioDe filtroEnEtapas).findModule
    (entradasDeLista ls) n
  rw [lecturasDe_entradasDeLista] at h
  exact h

/-- **Simular el filtro roto con cualquier lista devuelve la misma lista, 5
    tics despues.** -/
theorem simular_el_roto (ls : List Lectura) :
    salidas filtroRoto ls = (List.range ls.length).map fun n =>
      if n < 5 then 0 else lecturasDeLista ls (n - 5) := by
  rw [salidas_eq filtroRoto rfl rfl]
  apply List.map_congr_left
  intro n _
  have h := el_roto_en_todos_los_tics 2 (disenioDe filtroRoto).findModule
    (entradasDeLista ls) n
  rw [lecturaEn_entradasDeLista] at h
  exact h

end Filtro
