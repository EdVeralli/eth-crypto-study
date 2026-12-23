import I2C.Circuitos
import LambdaHDL.Proofs.Support
import LambdaHDL.Protocols.Streaming
import LambdaHDL.Tactics.BitBlast

/-!
# Los circuitos hacen lo que dicen las reglas

`TeoremasReglas.lean` demuestra las propiedades del bus sobre funciones de
Lean. Aca se demuestra que los dos circuitos, el controlador y el periferico,
hacen en cada tic exactamente lo que dicen esas funciones.

Son dos teoremas, `paso_ctrl` y `paso_per`. Dicen lo mismo de cada circuito:
para cualquier contenido de los registros y cualquier entrada, un tic del
circuito (`stepModule`, la semantica de referencia de lambda-hdl) deja los
registros como dice la funcion `siguiente` y pone en las salidas lo que dicen
las reglas.

Los dos circuitos conectados se ven en `TeoremasBus.lean`.

De lambda-hdl se usan aca: `stepModule` (la semantica), el lema
`Streaming.stepModule_plain` (un tic de un modulo sin cables, memorias ni
submodulos), `Check.checkDesign` (el chequeador) y la tactica `bv_cases`.
-/

namespace I2C

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming LambdaHDL.DAG

/-! ## El chequeador estatico de lambda-hdl -/

/-- El diseno pasa el chequeador, dicho con un si o un no. -/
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

/-- Los tres disenos pasan el chequeador estatico. El del bus incluye la
    conexion de ida y vuelta entre los dos circuitos de adentro.

    La cuenta la hace el nucleo de Lean, que corre el chequeador entero sobre
    cada diseno. Ojo: `decide +kernel` no va directo sobre la igualdad
    `Check.checkDesign d = .ok ()`. Asi no compila, porque a esa igualdad le
    falta la instancia `Decidable`. Va sobre la igualdad de Bool
    `pasa d = true`, y `pasa_sirve` la lleva a la forma de arriba. -/
theorem pasan_el_chequeador :
    Check.checkDesign disenioControlador = .ok () ∧
    Check.checkDesign disenioPeriferico = .ok () ∧
    Check.checkDesign disenioBus = .ok () :=
  ⟨pasa_sirve (by decide +kernel), pasa_sirve (by decide +kernel),
    pasa_sirve (by decide +kernel)⟩

/-! ## Dos listas de casos -/

/-- Un contador de 2 bits vale 0, 1, 2 o 3. -/
theorem dos_bits (c : BitVec 2) : c = 0#2 ∨ c = 1#2 ∨ c = 2#2 ∨ c = 3#2 := by
  bv_cases c <;> decide

/-- Un numero de 3 bits vale de 0 a 7. -/
theorem tres_bits (f : BitVec 3) :
    f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨ f = 6#3 ∨ f = 7#3 := by
  bv_cases f <;> decide

/-! ## El controlador, un tic

Primero, como esta armado el circuito: sus entradas, sus reglas y sus salidas,
escritas una por una. Lean confirma (`rfl`) que son las del circuito de
`Circuitos.lean`.
-/

private def cPedir : HExpr .bit := .ref .bit "pedir"
private def cLeer : HExpr .bit := .ref .bit "leer"
private def cDireccion : HExpr (.bv 7) := .ref (.bv 7) "direccion"
private def cDato : HExpr (.bv 8) := .ref (.bv 8) "dato"
private def cSdaIn : HExpr .bit := .ref .bit "sda_in"
private def cOcupado : HExpr .bit := .ref .bit "ocupado"
private def cIndice : HExpr (.bv 5) := .ref (.bv 5) "indice"
private def cCuenta : HExpr (.bv 2) := .ref (.bv 2) "cuenta"
private def cScl : HExpr .bit := .ref .bit "scl_r"
private def cSda : HExpr .bit := .ref .bit "sda_r"
private def cSaliente : HExpr (.bv 8) := .ref (.bv 8) "saliente"
private def cPendiente : HExpr (.bv 8) := .ref (.bv 8) "pendiente"
private def cLeyendo : HExpr .bit := .ref .bit "leyendo"
private def cEntrante : HExpr (.bv 8) := .ref (.bv 8) "entrante"
private def cContesto : HExpr .bit := .ref .bit "contesto_r"
private def cTic0 : HExpr .bit := .bAnd cOcupado (.bvEq cCuenta (.litBV (0#2)))
private def cTic1 : HExpr .bit := .bAnd cOcupado (.bvEq cCuenta (.litBV (1#2)))
private def cTic2 : HExpr .bit := .bAnd cOcupado (.bvEq cCuenta (.litBV (2#2)))
private def cTic3 : HExpr .bit := .bAnd cOcupado (.bvEq cCuenta (.litBV (3#2)))
private def cArranque : HExpr .bit := .bvEq cIndice (.litBV (0#5))
private def cNueve : HExpr .bit := .bvEq cIndice (.litBV (9#5))
private def cDieciocho : HExpr .bit := .bvEq cIndice (.litBV (18#5))
private def cParada : HExpr .bit := .bvEq cIndice (.litBV (19#5))
private def cRespuesta : HExpr .bit := .bOr cNueve cDieciocho
private def cEsDato : HExpr .bit :=
  .bAnd (.bvUlt (.litBV (9#5)) cIndice) (.bvUlt cIndice (.litBV (18#5)))
private def cPrimerBit : HExpr .bit := .bvEq (.bvSlice cSaliente 7 1) (.litBV (1#1))

theorem entradas_ctrl : controlador.inputs = [
    { name := "pedir", ty := .bit },
    { name := "leer", ty := .bit },
    { name := "direccion", ty := .bv 7 },
    { name := "dato", ty := .bv 8 },
    { name := "sda_in", ty := .bit } ] := rfl

theorem reglas_ctrl : controlador.rules = [
    { name := "tomar", guard := .bAnd (.bNot cOcupado) cPedir,
      updates := [.setReg "ocupado" .bit (.litBit true),
                  .setReg "indice" (.bv 5) (.litBV (0#5)),
                  .setReg "cuenta" (.bv 2) (.litBV (0#2)),
                  .setReg "saliente" (.bv 8)
                      (.bvCat cDireccion (.mux cLeer (.litBV (1#1)) (.litBV (0#1)))),
                  .setReg "pendiente" (.bv 8) cDato,
                  .setReg "leyendo" .bit cLeer,
                  .setReg "entrante" (.bv 8) (.litBV (0#8)),
                  .setReg "contesto_r" .bit (.litBit false)] },
    { name := "contar", guard := cOcupado,
      updates := [.setReg "cuenta" (.bv 2) (.bvAdd cCuenta (.litBV (1#2)))] },
    { name := "bajar_dato", guard := .bAnd cTic0 (.bOr cArranque cParada),
      updates := [.setReg "sda_r" .bit (.litBit false)] },
    { name := "soltar_dato", guard := .bAnd cTic0 cRespuesta,
      updates := [.setReg "sda_r" .bit (.litBit true),
                  .setReg "saliente" (.bv 8) cPendiente] },
    { name := "poner_bit",
      guard := .bAnd (.bAnd cTic0 (.bNot (.bOr cArranque cParada))) (.bNot cRespuesta),
      updates := [.setReg "sda_r" .bit (.bOr (.bAnd cLeyendo cEsDato) cPrimerBit),
                  .setReg "saliente" (.bv 8) (.bvCat (.bvSlice cSaliente 0 7) (.litBV (0#1)))] },
    { name := "subir_reloj", guard := cTic1,
      updates := [.setReg "scl_r" .bit (.litBit true)] },
    { name := "empezar", guard := .bAnd cTic2 cArranque,
      updates := [.setReg "scl_r" .bit (.litBit false)] },
    { name := "mirar_respuesta", guard := .bAnd cTic2 cNueve,
      updates := [.setReg "contesto_r" .bit (.bNot cSdaIn)] },
    { name := "subir_dato", guard := .bAnd cTic2 cParada,
      updates := [.setReg "sda_r" .bit (.litBit true)] },
    { name := "mirar_bit", guard := .bAnd (.bAnd cTic2 cLeyendo) cEsDato,
      updates := [.setReg "entrante" (.bv 8)
                      (.bvCat (.bvSlice cEntrante 0 7) (.mux cSdaIn (.litBV (1#1)) (.litBV (0#1))))] },
    { name := "terminar", guard := .bAnd cTic3 cParada,
      updates := [.setReg "ocupado" .bit (.litBit false)] },
    { name := "cortar",
      guard := .bAnd (.bAnd cTic3 (.bNot cParada)) (.bAnd cNueve (.bNot cContesto)),
      updates := [.setReg "indice" (.bv 5) (.litBV (19#5)),
                  .setReg "scl_r" .bit (.litBit false)] },
    { name := "avanzar",
      guard := .bAnd (.bAnd cTic3 (.bNot cParada)) (.bNot (.bAnd cNueve (.bNot cContesto))),
      updates := [.setReg "indice" (.bv 5) (.bvAdd cIndice (.litBV (1#5))),
                  .setReg "scl_r" .bit (.litBit false)] } ] := rfl

theorem salidas_ctrl : controlador.outputs = [
    { name := "listo", ty := .bit, expr := .bNot cOcupado },
    { name := "termino", ty := .bit, expr := .bAnd cTic3 cParada },
    { name := "contesto", ty := .bit, expr := cContesto },
    { name := "leido", ty := .bv 8, expr := cEntrante },
    { name := "scl", ty := .bit, expr := cScl },
    { name := "sda_suelta", ty := .bit, expr := cSda } ] := rfl

/-- Los registros del controlador, leidos como la memoria de las reglas. -/
def estadoCDe (st : ModState) : Controlador.Estado where
  ocupado := st.regs.bits "ocupado"
  indice := st.regs.bvs 5 "indice"
  cuenta := st.regs.bvs 2 "cuenta"
  scl := st.regs.bits "scl_r"
  sda := st.regs.bits "sda_r"
  saliente := st.regs.bvs 8 "saliente"
  pendiente := st.regs.bvs 8 "pendiente"
  leyendo := st.regs.bits "leyendo"
  entrante := st.regs.bvs 8 "entrante"
  contesto := st.regs.bits "contesto_r"

/-- Las entradas del controlador, leidas como un pedido. -/
def pedidoDe (inEnv : HEnv) : Pedido where
  pedir := inEnv.bits "pedir"
  leer := inEnv.bits "leer"
  direccion := inEnv.bvs 7 "direccion"
  dato := inEnv.bvs 8 "dato"

open Lean.Parser.Tactic in
/-- Calcula un tic del controlador: desarma las reglas del circuito y las de
    Lean, y usa los casos que se le pasan. -/
local macro "calcular_c" "[" hs:simpLemma,* "]" : tactic =>
  `(tactic| simp [Controlador.siguiente, Controlador.esArranque, Controlador.esRespuesta,
      Controlador.esParada, Controlador.esDato, primero, correr1, empujar, unBit, pedidoDe,
      cPedir, cLeer, cDireccion, cDato, cSdaIn, cOcupado, cIndice, cCuenta, cScl, cSda,
      cSaliente, cPendiente, cLeyendo, cEntrante, cContesto, cTic0, cTic1, cTic2, cTic3,
      cArranque, cNueve, cDieciocho, cParada, cRespuesta, cEsDato, cPrimerBit, env0Of,
      entradas_ctrl, stepRule, RegUpdate.apply, HExpr.eval, HEnv.setVal, HEnv.setBit,
      HEnv.setBV, HEnv.lookup, $hs,*])

open Lean.Parser.Tactic in
/-- Calcula una salida del controlador. -/
local macro "salida_c" "[" hs:simpLemma,* "]" : tactic =>
  `(tactic| simp [Controlador.listo, Controlador.termino, estadoCDe,
      cOcupado, cIndice, cCuenta, cScl, cSda, cEntrante, cContesto, cTic3, cParada, outFold,
      env0Of, entradas_ctrl, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup,
      HEnv.empty, $hs,*])

set_option maxHeartbeats 4000000 in
/-- **Un tic del controlador.** Para cualquier contenido de los registros y
    cualquier entrada, el circuito deja los registros como dice
    `Controlador.siguiente`, y en sus salidas pone lo que dicen las reglas.

    Importa un detalle para lo que sigue: las seis salidas dependen solo de los
    registros, no de lo que entra en ese tic. -/
theorem paso_ctrl (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    estadoCDe (stepModule fuel lookupMod controlador st inEnv).1 =
      Controlador.siguiente (estadoCDe st) (pedidoDe inEnv) (inEnv.bits "sda_in") ∧
    (stepModule fuel lookupMod controlador st inEnv).2.bits "listo" =
      Controlador.listo (estadoCDe st) ∧
    (stepModule fuel lookupMod controlador st inEnv).2.bits "termino" =
      Controlador.termino (estadoCDe st) ∧
    (stepModule fuel lookupMod controlador st inEnv).2.bits "contesto" =
      (estadoCDe st).contesto ∧
    (stepModule fuel lookupMod controlador st inEnv).2.bvs 8 "leido" =
      (estadoCDe st).entrante ∧
    (stepModule fuel lookupMod controlador st inEnv).2.bits "scl" = (estadoCDe st).scl ∧
    (stepModule fuel lookupMod controlador st inEnv).2.bits "sda_suelta" =
      (estadoCDe st).sda := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod controlador rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold estadoCDe
    rw [hregs, reglas_ctrl]
    cases ho : st.regs.bits "ocupado"
    · -- Libre: toma el pedido, si hay.
      cases hp : inEnv.bits "pedir" <;> calcular_c [ho, hp]
    · rcases dos_bits (st.regs.bvs 2 "cuenta") with hc | hc | hc | hc
      · -- Primer tic del lugar: que hacer con el cable de datos.
        by_cases h0 : st.regs.bvs 5 "indice" = 0#5
        · calcular_c [ho, hc, h0]
        · by_cases h19 : st.regs.bvs 5 "indice" = 19#5
          · calcular_c [ho, hc, h19]
          · by_cases h9 : st.regs.bvs 5 "indice" = 9#5
            · calcular_c [ho, hc, h9]
            · by_cases h18 : st.regs.bvs 5 "indice" = 18#5
              · calcular_c [ho, hc, h18]
              · calcular_c [ho, hc, h0, h19, h9, h18]
      · -- Segundo tic: sube el reloj.
        calcular_c [ho, hc]
      · -- Tercer tic: mirar el cable.
        by_cases h0 : st.regs.bvs 5 "indice" = 0#5
        · calcular_c [ho, hc, h0]
        · by_cases h9 : st.regs.bvs 5 "indice" = 9#5
          · calcular_c [ho, hc, h9]
          · by_cases h19 : st.regs.bvs 5 "indice" = 19#5
            · calcular_c [ho, hc, h19]
            · cases hl : st.regs.bits "leyendo" <;>
                cases hu : (9#5).ult (st.regs.bvs 5 "indice") <;>
                cases hv : (st.regs.bvs 5 "indice").ult 18#5 <;>
                calcular_c [ho, hc, h0, h9, h19, hl, hu, hv]
      · -- Cuarto tic: pasar al lugar que sigue.
        by_cases h19 : st.regs.bvs 5 "indice" = 19#5
        · calcular_c [ho, hc, h19]
        · by_cases h9 : st.regs.bvs 5 "indice" = 9#5
          · cases hk : st.regs.bits "contesto_r" <;> calcular_c [ho, hc, h9, hk]
          · calcular_c [ho, hc, h19, h9]
  · rw [hout, salidas_ctrl]
    salida_c []
  · rw [hout, salidas_ctrl]
    salida_c []
  · rw [hout, salidas_ctrl]
    salida_c []
  · rw [hout, salidas_ctrl]
    salida_c []
  · rw [hout, salidas_ctrl]
    salida_c []
  · rw [hout, salidas_ctrl]
    salida_c []

/-! ## El periferico, un tic -/

private def pScl : HExpr .bit := .ref .bit "scl"
private def pSdaIn : HExpr .bit := .ref .bit "sda_in"
private def pSclAntes : HExpr .bit := .ref .bit "scl_antes"
private def pSdaAntes : HExpr .bit := .ref .bit "sda_antes"
private def pFase : HExpr (.bv 3) := .ref (.bv 3) "fase"
private def pCuenta : HExpr (.bv 4) := .ref (.bv 4) "cuenta"
private def pArmado : HExpr (.bv 8) := .ref (.bv 8) "armado"
private def pGuardado : HExpr (.bv 8) := .ref (.bv 8) "guardado_r"
private def pSda : HExpr .bit := .ref .bit "sda_r"
private def pArranque : HExpr .bit :=
  .bAnd (.bAnd (.bAnd pSclAntes pScl) pSdaAntes) (.bNot pSdaIn)
private def pParada : HExpr .bit :=
  .bAnd (.bAnd (.bAnd pSclAntes pScl) (.bNot pSdaAntes)) pSdaIn
private def pSube : HExpr .bit := .bAnd (.bNot pSclAntes) pScl
private def pBaja : HExpr .bit := .bAnd pSclAntes (.bNot pScl)
private def pEnFase (k : BitVec 3) : HExpr .bit := .bvEq pFase (.litBV k)
private def pOcho : HExpr .bit := .bvEq pCuenta (.litBV (8#4))
private def pEsParaMi : HExpr .bit := .bvEq (.bvSlice pArmado 1 7) (.litBV (80#7))
private def pPidenLeer : HExpr .bit := .bvEq (.bvSlice pArmado 0 1) (.litBV (1#1))

theorem entradas_per : periferico.inputs = [
    { name := "scl", ty := .bit },
    { name := "sda_in", ty := .bit } ] := rfl

theorem reglas_per : periferico.rules = [
    { name := "recordar", guard := .litBit true,
      updates := [.setReg "scl_antes" .bit pScl,
                  .setReg "sda_antes" .bit pSdaIn] },
    { name := "arranque", guard := pArranque,
      updates := [.setReg "fase" (.bv 3) (.litBV (1#3)),
                  .setReg "cuenta" (.bv 4) (.litBV (0#4)),
                  .setReg "armado" (.bv 8) (.litBV (0#8)),
                  .setReg "sda_r" .bit (.litBit true)] },
    { name := "parada", guard := pParada,
      updates := [.setReg "fase" (.bv 3) (.litBV (0#3)),
                  .setReg "sda_r" .bit (.litBit true)] },
    { name := "tomar_bit", guard := .bAnd pSube (.bOr (pEnFase (1#3)) (pEnFase (3#3))),
      updates := [.setReg "armado" (.bv 8)
                      (.bvCat (.bvSlice pArmado 0 7) (.mux pSdaIn (.litBV (1#1)) (.litBV (0#1)))),
                  .setReg "cuenta" (.bv 4) (.bvAdd pCuenta (.litBV (1#4)))] },
    { name := "contestar", guard := .bAnd (.bAnd (.bAnd pBaja (pEnFase (1#3))) pOcho) pEsParaMi,
      updates := [.setReg "fase" (.bv 3) (.litBV (2#3)),
                  .setReg "sda_r" .bit (.litBit false)] },
    { name := "ignorar",
      guard := .bAnd (.bAnd (.bAnd pBaja (pEnFase (1#3))) pOcho) (.bNot pEsParaMi),
      updates := [.setReg "fase" (.bv 3) (.litBV (0#3))] },
    { name := "empezar_a_mandar", guard := .bAnd (.bAnd pBaja (pEnFase (2#3))) pPidenLeer,
      updates := [.setReg "fase" (.bv 3) (.litBV (5#3)),
                  .setReg "cuenta" (.bv 4) (.litBV (1#4)),
                  .setReg "sda_r" .bit (.bvEq (.bvSlice pGuardado 7 1) (.litBV (1#1))),
                  .setReg "armado" (.bv 8) (.bvCat (.bvSlice pGuardado 0 7) (.litBV (0#1)))] },
    { name := "empezar_a_recibir", guard := .bAnd (.bAnd pBaja (pEnFase (2#3))) (.bNot pPidenLeer),
      updates := [.setReg "fase" (.bv 3) (.litBV (3#3)),
                  .setReg "cuenta" (.bv 4) (.litBV (0#4)),
                  .setReg "armado" (.bv 8) (.litBV (0#8)),
                  .setReg "sda_r" .bit (.litBit true)] },
    { name := "guardar", guard := .bAnd (.bAnd pBaja (pEnFase (3#3))) pOcho,
      updates := [.setReg "fase" (.bv 3) (.litBV (4#3)),
                  .setReg "guardado_r" (.bv 8) pArmado,
                  .setReg "sda_r" .bit (.litBit false)] },
    { name := "soltar", guard := .bAnd pBaja (pEnFase (4#3)),
      updates := [.setReg "fase" (.bv 3) (.litBV (0#3)),
                  .setReg "sda_r" .bit (.litBit true)] },
    { name := "terminar_de_mandar", guard := .bAnd (.bAnd pBaja (pEnFase (5#3))) pOcho,
      updates := [.setReg "fase" (.bv 3) (.litBV (0#3)),
                  .setReg "sda_r" .bit (.litBit true)] },
    { name := "mandar_bit", guard := .bAnd (.bAnd pBaja (pEnFase (5#3))) (.bNot pOcho),
      updates := [.setReg "cuenta" (.bv 4) (.bvAdd pCuenta (.litBV (1#4))),
                  .setReg "sda_r" .bit (.bvEq (.bvSlice pArmado 7 1) (.litBV (1#1))),
                  .setReg "armado" (.bv 8) (.bvCat (.bvSlice pArmado 0 7) (.litBV (0#1)))] } ] := rfl

theorem salidas_per : periferico.outputs = [
    { name := "sda_suelta", ty := .bit, expr := pSda },
    { name := "guardado", ty := .bv 8, expr := pGuardado },
    { name := "atendiendo", ty := .bit, expr := .bNot (pEnFase (0#3)) } ] := rfl

/-- Los registros del periferico, leidos como la memoria de las reglas. -/
def estadoPDe (st : ModState) : Periferico.Estado where
  sclAntes := st.regs.bits "scl_antes"
  sdaAntes := st.regs.bits "sda_antes"
  fase := st.regs.bvs 3 "fase"
  cuenta := st.regs.bvs 4 "cuenta"
  armado := st.regs.bvs 8 "armado"
  guardado := st.regs.bvs 8 "guardado_r"
  sda := st.regs.bits "sda_r"

open Lean.Parser.Tactic in
/-- Calcula un tic del periferico. -/
local macro "calcular_p" "[" hs:simpLemma,* "]" : tactic =>
  `(tactic| simp [Periferico.siguiente, direccionPropia, primero, correr1, empujar, unBit,
      pScl, pSdaIn, pSclAntes, pSdaAntes, pFase, pCuenta, pArmado, pGuardado, pSda, pArranque,
      pParada, pSube, pBaja, pEnFase, pOcho, pEsParaMi, pPidenLeer, env0Of, entradas_per,
      stepRule, RegUpdate.apply, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup,
      $hs,*])

open Lean.Parser.Tactic in
/-- Calcula una salida del periferico. -/
local macro "salida_p" "[" hs:simpLemma,* "]" : tactic =>
  `(tactic| simp [Periferico.atendiendo, bne, estadoPDe, pFase, pGuardado, pSda, pEnFase, outFold,
      env0Of, entradas_per, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup,
      HEnv.empty, $hs,*])

set_option maxHeartbeats 4000000 in
/-- **Un tic del periferico.** Para cualquier contenido de los registros y
    cualquier cosa que haya en los dos cables, el circuito deja los registros
    como dice `Periferico.siguiente`, y en sus salidas pone lo que dicen las
    reglas. Tambien aca las salidas dependen solo de los registros. -/
theorem paso_per (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    estadoPDe (stepModule fuel lookupMod periferico st inEnv).1 =
      Periferico.siguiente (estadoPDe st) (inEnv.bits "scl") (inEnv.bits "sda_in") ∧
    (stepModule fuel lookupMod periferico st inEnv).2.bits "sda_suelta" =
      (estadoPDe st).sda ∧
    (stepModule fuel lookupMod periferico st inEnv).2.bvs 8 "guardado" =
      (estadoPDe st).guardado ∧
    (stepModule fuel lookupMod periferico st inEnv).2.bits "atendiendo" =
      Periferico.atendiendo (estadoPDe st) := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod periferico rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold estadoPDe
    rw [hregs, reglas_per]
    cases ha : st.regs.bits "scl_antes" <;> cases hs : inEnv.bits "scl"
    · -- El reloj estaba bajo y sigue bajo: no pasa nada.
      calcular_p [ha, hs]
    · -- Subio el reloj.
      by_cases h1 : st.regs.bvs 3 "fase" = 1#3
      · calcular_p [ha, hs, h1]
      · by_cases h3 : st.regs.bvs 3 "fase" = 3#3
        · calcular_p [ha, hs, h3]
        · calcular_p [ha, hs, h1, h3]
    · -- Bajo el reloj.
      rcases tres_bits (st.regs.bvs 3 "fase") with hf | hf | hf | hf | hf | hf | hf | hf
      · calcular_p [ha, hs, hf]
      · by_cases h8 : st.regs.bvs 4 "cuenta" = 8#4 <;>
          by_cases hm : (st.regs.bvs 8 "armado").extractLsb' 1 7 = 80#7 <;>
          calcular_p [ha, hs, hf, h8, hm]
      · by_cases hl : (st.regs.bvs 8 "armado").extractLsb' 0 1 = 1#1 <;>
          calcular_p [ha, hs, hf, hl]
      · by_cases h8 : st.regs.bvs 4 "cuenta" = 8#4 <;> calcular_p [ha, hs, hf, h8]
      · calcular_p [ha, hs, hf]
      · by_cases h8 : st.regs.bvs 4 "cuenta" = 8#4 <;> calcular_p [ha, hs, hf, h8]
      · calcular_p [ha, hs, hf]
      · calcular_p [ha, hs, hf]
    · -- El reloj estaba alto y sigue alto: puede ser arranque o parada.
      cases hd : st.regs.bits "sda_antes" <;> cases hi : inEnv.bits "sda_in" <;>
        calcular_p [ha, hs, hd, hi]
  · rw [hout, salidas_per]
    salida_p []
  · rw [hout, salidas_per]
    salida_p []
  · rw [hout, salidas_per]
    salida_p []

end I2C
