import Guardia.Circuito
import Guardia.TeoremasRegla
import LambdaHDL.Proofs.Support
import LambdaHDL.Protocols.Streaming

/-!
# El circuito hace lo que dice la regla, y por eso cumple lo mismo

`TeoremasRegla.lean` demuestra lo que cumple la regla, que es una funcion
comun de Lean. Aca se pasa al circuito, en tres partes.

1. **Un tic.** `paso`: para cualquier contenido de los registros y cualquier
   pedido, un tic del circuito (`stepModule`, la semantica de referencia de
   lambda-hdl) deja los registros como dice la regla y contesta lo que dice
   la regla.
2. **Todos los tics.** Desde el encendido, tic por tic, los registros del
   circuito son el registro de la regla.
3. **Por lo tanto el circuito cumple lo que cumple la regla.** Los teoremas
   del final hablan de las salidas `firmar_voto` y `firmar_bloque` del
   circuito, para cualquier tira de entradas.

Ojo con el alcance: hablan del circuito tal como lo entiende Lean, encendido
desde cero. Que el Verilog generado se comporte igual no esta demostrado en
lambda-hdl (ver el README).

De lambda-hdl se usan aca: `stepModule` e `initModState` (la semantica), el
lema `Streaming.stepModule_plain` (un tic de un modulo sin cables internos),
`Support.stepN` y `Streaming.outN` (correr muchos tics), y `runDesign`.
-/

namespace Guardia

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming

/-- El chequeador estatico de lambda-hdl acepta la guardia y su copia con
    testigo. Lo evalua el nucleo de Lean. -/
theorem pasan_el_chequeador :
    Check.checkDesign disenioGuardia = .ok () ∧
    Check.checkDesign disenioConTestigo = .ok () := ⟨rfl, rfl⟩

/-! ## Parte 1: un tic -/

/-! Los cables y registros, como expresiones del circuito. -/

private def ePideVoto : HExpr .bit := .ref .bit "pide_voto"
private def eOrigen : HExpr (.bv 64) := .ref (.bv 64) "origen"
private def eDestino : HExpr (.bv 64) := .ref (.bv 64) "destino"
private def ePideBloque : HExpr .bit := .ref .bit "pide_bloque"
private def eTurno : HExpr (.bv 64) := .ref (.bv 64) "turno"
private def eFirmoVoto : HExpr .bit := .ref .bit "firmo_voto"
private def eOrigenFirmado : HExpr (.bv 64) := .ref (.bv 64) "origen_firmado"
private def eDestinoFirmado : HExpr (.bv 64) := .ref (.bv 64) "destino_firmado"
private def eFirmoBloque : HExpr .bit := .ref .bit "firmo_bloque"
private def eTurnoFirmado : HExpr (.bv 64) := .ref (.bv 64) "turno_firmado"

/-- "El origen esta en el destino o mas alla, y no es cero." -/
private def eOrigenPasado : HExpr .bit :=
  .bAnd (.bNot (.bvUlt eOrigen eDestino)) (.bNot (.bvEq eOrigen (.litBV (0#64))))

/-- La decision sobre el voto, como expresion del circuito. -/
private def eFirmarVoto : HExpr .bit :=
  .bAnd (.bAnd ePideVoto (.bNot eOrigenPasado))
    (.bOr (.bNot eFirmoVoto)
      (.bAnd (.bvUlt eDestinoFirmado eDestino) (.bNot (.bvUlt eOrigen eOrigenFirmado))))

/-- La decision sobre el bloque, como expresion del circuito. -/
private def eFirmarBloque : HExpr .bit :=
  .bAnd ePideBloque (.bOr (.bNot eFirmoBloque) (.bvUlt eTurnoFirmado eTurno))

/-- Las entradas que arma el constructor (`buildModule`). -/
theorem entradas_eq : guardia.inputs =
    [{ name := "pide_voto", ty := .bit }, { name := "origen", ty := .bv 64 },
     { name := "destino", ty := .bv 64 }, { name := "pide_bloque", ty := .bit },
     { name := "turno", ty := .bv 64 }] := rfl

/-- Las dos reglas que arma el constructor, escritas a mano. -/
theorem reglas_eq : guardia.rules = [
    { name := "anotar_voto", guard := eFirmarVoto,
      updates := [.setReg "firmo_voto" .bit (.litBit true),
                  .setReg "origen_firmado" (.bv 64) eOrigen,
                  .setReg "destino_firmado" (.bv 64) eDestino] },
    { name := "anotar_bloque", guard := eFirmarBloque,
      updates := [.setReg "firmo_bloque" .bit (.litBit true),
                  .setReg "turno_firmado" (.bv 64) eTurno] } ] := rfl

/-- Las dos salidas que arma el constructor. -/
theorem salidas_eq : guardia.outputs = [
    { name := "firmar_voto", ty := .bit, expr := eFirmarVoto },
    { name := "firmar_bloque", ty := .bit, expr := eFirmarBloque } ] := rfl

/-- Los registros del circuito, leidos como el registro de la regla. Un bit
    en 0 al lado de una marca quiere decir "nunca firmo": es el `none` de la
    regla. -/
def registroDe (st : ModState) : Registro where
  turno :=
    if st.regs.bits "firmo_bloque" then some (st.regs.bvs 64 "turno_firmado") else none
  voto :=
    if st.regs.bits "firmo_voto" then
      some { origen := st.regs.bvs 64 "origen_firmado",
             destino := st.regs.bvs 64 "destino_firmado" }
    else none

/-- Lo que entra al circuito en un tic, leido como un pedido. -/
def pedidoDe (inEnv : HEnv) : Pedido where
  pideVoto := inEnv.bits "pide_voto"
  origen := inEnv.bvs 64 "origen"
  destino := inEnv.bvs 64 "destino"
  pideBloque := inEnv.bits "pide_bloque"
  turno := inEnv.bvs 64 "turno"

/-- Un pedido, puesto en los cables de entrada del circuito. -/
def entradaDe (p : Pedido) : HEnv :=
  ((((HEnv.empty.setBit "pide_voto" p.pideVoto).setBV "origen" p.origen).setBV "destino"
    p.destino).setBit "pide_bloque" p.pideBloque).setBV "turno" p.turno

/-- Poner un pedido en los cables y volver a leerlo da el mismo pedido. -/
theorem pedidoDe_entradaDe (p : Pedido) : pedidoDe (entradaDe p) = p := by
  obtain ⟨pv, o, d, pb, t⟩ := p
  simp [pedidoDe, entradaDe, HEnv.setBit, HEnv.setBV]

/-- El comparador del circuito ("menor sin signo") y el `<` de la regla. -/
theorem ult_es_menor (a b : BitVec 64) : a.ult b = decide (a < b) := rfl

/-- El mismo comparador, negado, es el `≤` de la regla al reves. -/
theorem ult_es_no_menor_igual (a b : BitVec 64) : a.ult b = !decide (b ≤ a) := by
  rw [Bool.eq_iff_iff]
  simp [BitVec.ult, BitVec.le_def]

/-- La decision de la regla sobre un voto, escrita con las mismas cuentas
    que hace el circuito: comparadores "menor sin signo" y compuertas. -/
theorem firmaVoto_en_bits (r : Registro) (p : Pedido) :
    firmaVoto r p =
      (p.pideVoto && (p.origen.ult p.destino || p.origen == 0#64) &&
        match r.voto with
        | none => true
        | some f => f.destino.ult p.destino && !p.origen.ult f.origen) := by
  obtain ⟨pv, o, d, pb, t⟩ := p
  obtain ⟨rt, rv⟩ := r
  simp only [firmaVoto, Registro.revisarVoto, origenPasado]
  cases rv with
  | none =>
    by_cases h1 : d ≤ o <;> by_cases h2 : o = 0#64 <;>
      simp [Veredicto.firma, ult_es_no_menor_igual o d, h1, h2]
  | some f =>
    obtain ⟨oF, dF⟩ := f
    by_cases h2 : o = 0#64
    · -- El origen es cero: el voto del arranque de la cadena de bloques.
      subst h2
      by_cases h1 : d ≤ 0#64 <;> by_cases h3 : d ≤ dF <;> by_cases h4 : 0#64 < oF <;>
        simp [Veredicto.firma, ult_es_no_menor_igual (0#64) d, ult_es_no_menor_igual dF d,
          ult_es_menor (0#64) oF, h1, h3, h4]
    · by_cases h1 : d ≤ o <;> by_cases h3 : d ≤ dF <;> by_cases h4 : o < oF <;>
        simp [Veredicto.firma, ult_es_no_menor_igual o d, ult_es_no_menor_igual dF d,
          ult_es_menor o oF, h1, h2, h3, h4]

/-- Lo mismo para un bloque. -/
theorem firmaBloque_en_bits (r : Registro) (p : Pedido) :
    firmaBloque r p =
      (p.pideBloque &&
        match r.turno with
        | none => true
        | some f => f.ult p.turno) := by
  obtain ⟨pv, o, d, pb, t⟩ := p
  obtain ⟨rt, rv⟩ := r
  simp only [firmaBloque, Registro.revisarBloque]
  cases rt with
  | none => simp [Veredicto.firma]
  | some f =>
    by_cases h : t ≤ f <;> simp [Veredicto.firma, ult_es_no_menor_igual f t, h]

/-- La decision del circuito sobre el voto es la de la regla. -/
theorem firmar_voto_eval (st : ModState) (inEnv : HEnv) :
    eFirmarVoto.eval (env0Of guardia st inEnv) =
      firmaVoto (registroDe st) (pedidoDe inEnv) := by
  rw [firmaVoto_en_bits]
  simp [eFirmarVoto, eOrigenPasado, ePideVoto, eOrigen, eDestino, eFirmoVoto,
    eOrigenFirmado, eDestinoFirmado, env0Of, entradas_eq, HExpr.eval, HEnv.setVal,
    HEnv.setBit, HEnv.setBV, HEnv.lookup, registroDe, pedidoDe]
  cases st.regs.bits "firmo_voto" <;> simp

/-- La decision del circuito sobre el bloque es la de la regla. -/
theorem firmar_bloque_eval (st : ModState) (inEnv : HEnv) :
    eFirmarBloque.eval (env0Of guardia st inEnv) =
      firmaBloque (registroDe st) (pedidoDe inEnv) := by
  rw [firmaBloque_en_bits]
  simp [eFirmarBloque, ePideBloque, eTurno, eFirmoBloque, eTurnoFirmado, env0Of,
    entradas_eq, HExpr.eval, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup,
    registroDe, pedidoDe]
  cases st.regs.bits "firmo_bloque" <;> simp

/-- Dos registros con las mismas marcas son el mismo registro. -/
theorem Registro.igual {a b : Registro} (h1 : a.turno = b.turno) (h2 : a.voto = b.voto) :
    a = b := by
  cases a
  cases b
  simp_all

/-- **Un tic del circuito es un tic de la regla.** Vale para cualquier
    contenido de los registros y cualquier pedido. Ademas dice que contestan
    las dos salidas. -/
theorem paso (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    registroDe (stepModule fuel lookupMod guardia st inEnv).1 =
      siguiente (registroDe st) (pedidoDe inEnv) ∧
    (stepModule fuel lookupMod guardia st inEnv).2.bits "firmar_voto" =
      firmaVoto (registroDe st) (pedidoDe inEnv) ∧
    (stepModule fuel lookupMod guardia st inEnv).2.bits "firmar_bloque" =
      firmaBloque (registroDe st) (pedidoDe inEnv) := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod guardia rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_⟩
  · apply Registro.igual
    · rw [siguiente_turno]
      cases hv : firmaVoto (registroDe st) (pedidoDe inEnv) <;>
        cases hb : firmaBloque (registroDe st) (pedidoDe inEnv) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        unfold registroDe <;>
        rw [hregs, reglas_eq] <;>
        simp only [List.foldl, stepRule, firmar_voto_eval, firmar_bloque_eval, hv, hb,
          Bool.false_eq_true, ↓reduceIte] <;>
        simp [RegUpdate.apply, HExpr.eval, eOrigen, eDestino, eTurno, env0Of, entradas_eq,
          HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, pedidoDe]
    · rw [siguiente_voto]
      cases hv : firmaVoto (registroDe st) (pedidoDe inEnv) <;>
        cases hb : firmaBloque (registroDe st) (pedidoDe inEnv) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        unfold registroDe <;>
        rw [hregs, reglas_eq] <;>
        simp only [List.foldl, stepRule, firmar_voto_eval, firmar_bloque_eval, hv, hb,
          Bool.false_eq_true, ↓reduceIte] <;>
        simp [RegUpdate.apply, HExpr.eval, eOrigen, eDestino, eTurno, env0Of, entradas_eq,
          HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, pedidoDe]
  · rw [hout, salidas_eq]
    simp only [outFold, List.foldl, firmar_voto_eval, firmar_bloque_eval]
    simp [HEnv.setVal, HEnv.setBit, HEnv.empty]
  · rw [hout, salidas_eq]
    simp only [outFold, List.foldl, firmar_voto_eval, firmar_bloque_eval]
    simp [HEnv.setVal, HEnv.setBit, HEnv.empty]

/-! ## Parte 2: todos los tics -/

section Circuito

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- Al encender, el circuito no tiene nada anotado. -/
theorem arranca : registroDe (initModState fuel lookupMod guardia) = inicial := by
  cases fuel <;> rfl

/-- Las entradas del circuito, tic por tic, leidas como pedidos. -/
def pedidosDe (ins : Nat → HEnv) : Nat → Pedido := fun k => pedidoDe (ins k)

/-- **Despues de `n` tics, el circuito tiene anotado lo que dice la regla.** -/
theorem registro_tras (ins : Nat → HEnv) (n : Nat) :
    registroDe (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n) =
      correr (pedidosDe ins) n := by
  induction n with
  | zero => exact arranca fuel lookupMod
  | succ n ih =>
    show registroDe (stepModule fuel lookupMod guardia _ (ins n)).1 = _
    rw [(paso fuel lookupMod _ (ins n)).1, ih]
    rfl

/-- Lo que contesta el circuito al voto que le piden en el tic `n`: la salida
    `firmar_voto`. -/
def firmarVoto (ins : Nat → HEnv) (n : Nat) : Bool :=
  (outN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n).bits "firmar_voto"

/-- Lo que contesta al bloque que le piden en el tic `n`: la salida
    `firmar_bloque`. -/
def firmarBloque (ins : Nat → HEnv) (n : Nat) : Bool :=
  (outN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n).bits "firmar_bloque"

/-- **El circuito contesta en cada tic lo que contesta la regla de
    ethlambda.** -/
theorem firmarVoto_eq (ins : Nat → HEnv) (n : Nat) :
    firmarVoto fuel lookupMod ins n = firmaVotoEn (pedidosDe ins) n := by
  unfold firmarVoto outN
  rw [(paso fuel lookupMod _ (ins n)).2.1, registro_tras]
  rfl

theorem firmarBloque_eq (ins : Nat → HEnv) (n : Nat) :
    firmarBloque fuel lookupMod ins n = firmaBloqueEn (pedidosDe ins) n := by
  unfold firmarBloque outN
  rw [(paso fuel lookupMod _ (ins n)).2.2, registro_tras]
  rfl

/-! ## Parte 3: por lo tanto, el circuito cumple lo mismo -/

/-- El origen del voto que piden en el tic `n`. -/
def origenEn (ins : Nat → HEnv) (n : Nat) : BitVec 64 := (ins n).bvs 64 "origen"

/-- El destino del voto que piden en el tic `n`. -/
def destinoEn (ins : Nat → HEnv) (n : Nat) : BitVec 64 := (ins n).bvs 64 "destino"

/-- El turno del bloque que piden en el tic `n`. -/
def turnoEn (ins : Nat → HEnv) (n : Nat) : BitVec 64 := (ins n).bvs 64 "turno"

/-- **Los votos que el circuito manda firmar avanzan.** De dos, el de despues
    apunta a un destino mayor y no parte de un origen menor. -/
theorem los_votos_firmados_avanzan (ins : Nat → HEnv) (i j : Nat) (hij : i < j)
    (hi : firmarVoto fuel lookupMod ins i = true)
    (hj : firmarVoto fuel lookupMod ins j = true) :
    destinoEn ins i < destinoEn ins j ∧ origenEn ins i ≤ origenEn ins j := by
  rw [firmarVoto_eq] at hi hj
  exact votos_firmados_avanzan (pedidosDe ins) i j hij hi hj

/-- **El circuito nunca manda firmar dos votos que se contradigan.** Ni dos
    con el mismo destino, ni uno que rodee a otro. Para cualquier tira de
    entradas, de cualquier largo. -/
theorem nunca_firma_dos_votos_que_se_contradigan (ins : Nat → HEnv) (i j : Nat) (hij : i < j)
    (hi : firmarVoto fuel lookupMod ins i = true)
    (hj : firmarVoto fuel lookupMod ins j = true) :
    ¬ seContradicen (origenEn ins i) (destinoEn ins i) (origenEn ins j) (destinoEn ins j) := by
  rw [firmarVoto_eq] at hi hj
  exact votos_firmados_no_se_contradicen (pedidosDe ins) i j hij hi hj

/-- **Los bloques que el circuito manda firmar avanzan**: el de despues es de
    un turno mayor. -/
theorem los_bloques_firmados_avanzan (ins : Nat → HEnv) (i j : Nat) (hij : i < j)
    (hi : firmarBloque fuel lookupMod ins i = true)
    (hj : firmarBloque fuel lookupMod ins j = true) :
    turnoEn ins i < turnoEn ins j := by
  rw [firmarBloque_eq] at hi hj
  exact bloques_firmados_avanzan (pedidosDe ins) i j hij hi hj

/-- **El circuito nunca manda firmar dos bloques del mismo turno.** -/
theorem nunca_firma_dos_bloques_del_mismo_turno (ins : Nat → HEnv) (i j : Nat) (hij : i < j)
    (hi : firmarBloque fuel lookupMod ins i = true)
    (hj : firmarBloque fuel lookupMod ins j = true) :
    turnoEn ins i ≠ turnoEn ins j := by
  have h := los_bloques_firmados_avanzan fuel lookupMod ins i j hij hi hj
  intro heq
  rw [heq] at h
  bv_omega

/-- **El circuito no rechaza de mas.** Manda firmar el voto del tic `n` si y
    solo si: se lo piden, el origen no esta pasado, y supera a todos los
    votos que mando firmar antes. -/
theorem firma_el_voto_sii (ins : Nat → HEnv) (n : Nat) :
    firmarVoto fuel lookupMod ins n = true ↔
      (ins n).bits "pide_voto" = true ∧
      origenPasado (origenEn ins n) (destinoEn ins n) = false ∧
      ∀ i, i < n → firmarVoto fuel lookupMod ins i = true →
        destinoEn ins i < destinoEn ins n ∧ origenEn ins i ≤ origenEn ins n := by
  have h := firma_voto_sii (pedidosDe ins) n
  constructor
  · intro hn
    rw [firmarVoto_eq] at hn
    obtain ⟨a, b, c⟩ := h.mp hn
    exact ⟨a, b, fun i hi hfi => c i hi (by rw [← firmarVoto_eq]; exact hfi)⟩
  · rintro ⟨a, b, c⟩
    rw [firmarVoto_eq]
    exact h.mpr ⟨a, b, fun i hi hfi => c i hi (by rw [firmarVoto_eq]; exact hfi)⟩

/-- Lo mismo para los bloques: manda firmar el del tic `n` si y solo si se lo
    piden y su turno supera al de todos los que mando firmar antes. -/
theorem firma_el_bloque_sii (ins : Nat → HEnv) (n : Nat) :
    firmarBloque fuel lookupMod ins n = true ↔
      (ins n).bits "pide_bloque" = true ∧
      ∀ i, i < n → firmarBloque fuel lookupMod ins i = true → turnoEn ins i < turnoEn ins n := by
  have h := firma_bloque_sii (pedidosDe ins) n
  constructor
  · intro hn
    rw [firmarBloque_eq] at hn
    obtain ⟨a, c⟩ := h.mp hn
    exact ⟨a, fun i hi hfi => c i hi (by rw [← firmarBloque_eq]; exact hfi)⟩
  · rintro ⟨a, c⟩
    rw [firmarBloque_eq]
    exact h.mpr ⟨a, fun i hi hfi => c i hi (by rw [firmarBloque_eq]; exact hfi)⟩

/-- **Un rechazo no anota nada.** Si en el tic `n` el circuito no manda
    firmar nada, sus marcas quedan como estaban. -/
theorem un_rechazo_no_anota (ins : Nat → HEnv) (n : Nat)
    (hv : firmarVoto fuel lookupMod ins n = false)
    (hb : firmarBloque fuel lookupMod ins n = false) :
    registroDe (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) (n + 1)) =
      registroDe (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n) := by
  rw [firmarVoto_eq] at hv
  rw [firmarBloque_eq] at hb
  rw [registro_tras, registro_tras]
  exact rechazo_no_anota _ _ hv hb

/-- **En los registros, el origen anotado nunca queda despues del destino.**
    Es lo que el circuito declara con `assertProp "registro_sano"`. -/
theorem el_registro_queda_sano (ins : Nat → HEnv) (n : Nat)
    (h : (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n).regs.bits
      "firmo_voto" = true) :
    (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n).regs.bvs 64
        "origen_firmado" ≤
      (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n).regs.bvs 64
        "destino_firmado" := by
  have hr := registro_tras fuel lookupMod ins n
  generalize stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n = st at h hr ⊢
  have hv : (correr (pedidosDe ins) n).voto =
      some { origen := st.regs.bvs 64 "origen_firmado",
             destino := st.regs.bvs 64 "destino_firmado" } := by
    rw [← hr]
    simp [registroDe, h]
  exact registro_sano _ _ _ hv

/-- La afirmacion que declara el circuito, como expresion. -/
private def eSano : HExpr .bit :=
  .bOr (.bNot eFirmoVoto) (.bNot (.bvUlt eDestinoFirmado eOrigenFirmado))

/-- Lo que arma `assertProp`. -/
theorem afirmaciones_eq : guardia.asserts =
    [{ name := "registro_sano", cond := eSano,
       msg := "en el registro quedo un origen despues de su destino" }] := rfl

/-- **La afirmacion del circuito vale en todos los tics**, entre lo que entre.
    Z3 llega a lo mismo por su lado (paso 8 del recorrido). -/
theorem la_afirmacion_vale_siempre (ins : Nat → HEnv) (n : Nat) (inEnv : HEnv) :
    eSano.eval (env0Of guardia
      (stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n) inEnv) = true := by
  have hs := el_registro_queda_sano fuel lookupMod ins n
  generalize stepN fuel lookupMod guardia ins (initModState fuel lookupMod guardia) n = st at hs ⊢
  simp [eSano, eFirmoVoto, eOrigenFirmado, eDestinoFirmado, env0Of, entradas_eq, HExpr.eval,
    HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]
  cases hb : st.regs.bits "firmo_voto"
  · simp
  · right
    rw [ult_es_no_menor_igual]
    simp [hs hb]

end Circuito

/-! ## La copia con testigo lleva adentro la misma guardia

Sobre la copia con testigo no hay teoremas de comportamiento: esta para
preguntarle a Z3. Lo que si queda revisado por el nucleo de Lean es que sus
primeras entradas, registros y reglas, y sus salidas, son las de la guardia,
y que las reglas del testigo no escriben ningun registro de la guardia.
-/

theorem la_copia_lleva_la_misma_guardia :
    guardiaConTestigo.inputs.take 5 = guardia.inputs ∧
    guardiaConTestigo.regs.take 5 = guardia.regs ∧
    guardiaConTestigo.rules.take 2 = guardia.rules ∧
    guardiaConTestigo.outputs = guardia.outputs := ⟨rfl, rfl, rfl, rfl⟩

theorem el_testigo_no_toca_la_guardia :
    ((guardiaConTestigo.rules.drop 2).all fun r =>
      r.targets.all fun t => !(guardia.regs.map (·.name)).contains t) = true := by
  decide

/-! ## La simulacion y los teoremas hablan de lo mismo

Para simular, lambda-hdl trae `runDesign`: se le da una lista de entradas y
devuelve la lista de salidas. Los teoremas de arriba estan escritos con
`outN`, que da la salida de un tic. El repo no trae el lema que une las dos
formas; es este, y vale para cualquier diseno. (Es el mismo de las demos
serie, I2C y WiFi.)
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

/-- En particular, para la guardia: lo que contesta la simulacion en cada tic
    son las salidas de las que hablan los teoremas. -/
theorem simulacion_eq (ins : Nat → HEnv) (k : Nat) :
    (runDesign disenioGuardia ((List.range k).map ins)).map
        (fun s => (s.bits "firmar_voto", s.bits "firmar_bloque")) =
      (List.range k).map fun n =>
        (firmarVoto 2 disenioGuardia.findModule ins n,
         firmarBloque 2 disenioGuardia.findModule ins n) := by
  rw [runDesign_eq_outN disenioGuardia guardia rfl ins k, List.map_map]
  rfl

/-! ## Lo mismo, dicho con listas

`generar` simula el circuito con una lista de pedidos, uno por tic. Este
teorema dice que esa simulacion contesta, para cualquier lista, lo que
contesta la regla.
-/

/-- Lo que contesta el circuito simulado a una lista de pedidos, uno por tic.
    Por cada tic, un par: `firmar_voto` y `firmar_bloque`. -/
def respuestas (ps : List Pedido) : List (Bool × Bool) :=
  (runDesign disenioGuardia (ps.map entradaDe)).map fun s =>
    (s.bits "firmar_voto", s.bits "firmar_bloque")

/-- Los pedidos de una lista, como funcion del tic. Pasada la lista, nada. -/
def pedidosDeLista (ps : List Pedido) : Nat → Pedido := fun k => ps.getD k .nada

/-- Un tic de `contestar`: avanza el registro y agrega una respuesta. -/
private def unTic (acc : Registro × List (Bool × Bool)) (p : Pedido) :
    Registro × List (Bool × Bool) :=
  (siguiente acc.1 p, acc.2 ++ [(firmaVoto acc.1 p, firmaBloque acc.1 p)])

/-- Lo que lleva armado `contestar` despues de atender `qs`, y lo que queda
    cuando termina con `ps`. -/
private theorem contestar_aux (qs ps : List Pedido) :
    ps.foldl unTic
        (correr (pedidosDeLista (qs ++ ps)) qs.length,
         (List.range qs.length).map fun n =>
           (firmaVotoEn (pedidosDeLista (qs ++ ps)) n,
            firmaBloqueEn (pedidosDeLista (qs ++ ps)) n)) =
      (correr (pedidosDeLista (qs ++ ps)) (qs ++ ps).length,
       (List.range (qs ++ ps).length).map fun n =>
         (firmaVotoEn (pedidosDeLista (qs ++ ps)) n,
          firmaBloqueEn (pedidosDeLista (qs ++ ps)) n)) := by
  induction ps generalizing qs with
  | nil => simp
  | cons p ps ih =>
    have h := ih (qs ++ [p])
    rw [List.append_assoc, List.singleton_append] at h
    have hp : pedidosDeLista (qs ++ p :: ps) qs.length = p := by
      simp [pedidosDeLista, List.getD_eq_getElem?_getD]
    have hs : correr (pedidosDeLista (qs ++ p :: ps)) (qs.length + 1) =
        siguiente (correr (pedidosDeLista (qs ++ p :: ps)) qs.length)
          (pedidosDeLista (qs ++ p :: ps) qs.length) := rfl
    rw [List.foldl_cons, ← h]
    congr 1
    simp only [unTic, List.length_append, List.length_singleton, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, firmaVotoEn, firmaBloqueEn, hs, hp]

/-- `contestar` va armando, tic por tic, el registro y las respuestas de la
    regla. -/
theorem contestar_eq (ps : List Pedido) :
    contestar ps =
      (List.range ps.length).map fun n =>
        (firmaVotoEn (pedidosDeLista ps) n, firmaBloqueEn (pedidosDeLista ps) n) := by
  have h := contestar_aux [] ps
  simp only [List.nil_append, List.length_nil, List.range_zero, List.map_nil] at h
  exact congrArg Prod.snd h

/-- **Simular el circuito con cualquier lista de pedidos da lo que contesta
    la regla.** -/
theorem respuestas_eq_contestar (ps : List Pedido) : respuestas ps = contestar ps := by
  have hl : ps.map entradaDe =
      (List.range ps.length).map (fun n => entradaDe (pedidosDeLista ps n)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < ps.length := by simpa using h1
      simp [pedidosDeLista, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hf : pedidosDe (fun n => entradaDe (pedidosDeLista ps n)) = pedidosDeLista ps := by
    funext k
    exact pedidoDe_entradaDe _
  unfold respuestas
  rw [hl, simulacion_eq, contestar_eq]
  apply List.map_congr_left
  intro n _
  rw [firmarVoto_eq, firmarBloque_eq, hf]

end Guardia
