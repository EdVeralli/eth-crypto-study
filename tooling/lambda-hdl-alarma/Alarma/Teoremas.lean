import Alarma.Circuito
import LambdaHDL.Protocols.Streaming
import LambdaHDL.Tactics.BitBlast

/-!
# Lo que demostramos de la alarma de gas

El plan tiene tres partes:

1. **El circuito hace lo que dicen las reglas** (`paso`): un ciclo de reloj del
   circuito, segun `stepModule` de lambda-hdl, es exactamente un paso de la
   funcion `siguiente` de la especificacion.
2. **Las reglas cumplen lo que queremos**: se demuestra sobre `siguiente`, que
   es una funcion comun de Lean y se razona facil.
3. **Por lo tanto el circuito lo cumple**: los teoremas del final hablan de la
   luz del circuito, ciclo por ciclo, para cualquier secuencia de entradas.

Son pruebas que revisa el nucleo de Lean: valen para **todas** las entradas y
**todos** los ciclos, no para algunos casos de prueba.

Ojo con el alcance: hablan del circuito tal como lo entiende Lean. Que el
Verilog generado se comporte igual no esta demostrado en lambda-hdl (ver el
README).
-/

namespace Alarma

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.Streaming

/-- El chequeador estatico acepta el diseno. Lo evalua el nucleo de Lean. -/
theorem pasa_el_chequeador : Check.checkDesign disenioAlarma = .ok () := rfl

/-! ## Parte 1: el circuito hace lo que dicen las reglas -/

/-- "El sensor esta frio", como expresion del circuito. -/
def eFrio : HExpr .bit := .bvUlt (.ref (.bv 4) "espera") (.litBV calentamiento)

/-- "Todavia faltan avisos", como expresion del circuito. -/
def ePocos : HExpr .bit := .bvUlt (.ref (.bv 2) "seguidas") (.litBV avisosPrevios)

/-- "Hay gas sostenido", como expresion del circuito. -/
def eDispara : HExpr .bit := .bAnd (.bAnd (.bNot eFrio) (.ref .bit "gas")) (.bNot ePocos)

/-- Las entradas que arma el constructor (`buildModule`). -/
theorem entradas_eq : alarmaGas.inputs =
    [{ name := "gas", ty := .bit }, { name := "boton", ty := .bit }] := rfl

/-- Las cinco reglas que arma el constructor, escritas a mano. -/
theorem reglas_eq : alarmaGas.rules = [
    { name := "calentar"
      guard := eFrio
      updates := [.setReg "espera" (.bv 4)
        (.bvAdd (.ref (.bv 4) "espera") (.litBV (1#4)))] },
    { name := "contar"
      guard := .bAnd (.bAnd (.bNot eFrio) (.ref .bit "gas")) ePocos
      updates := [.setReg "seguidas" (.bv 2)
        (.bvAdd (.ref (.bv 2) "seguidas") (.litBV (1#2)))] },
    { name := "olvidar"
      guard := .bNot (.ref .bit "gas")
      updates := [.setReg "seguidas" (.bv 2) (.litBV (0#2))] },
    { name := "disparar"
      guard := eDispara
      updates := [.setReg "alarma" .bit (.litBit true)] },
    { name := "apagar"
      guard := .bAnd (.ref .bit "boton") (.bNot eDispara)
      updates := [.setReg "alarma" .bit (.litBit false)] } ] := rfl

/-- Las dos salidas que arma el constructor. -/
theorem salidas_eq : alarmaGas.outputs = [
    { name := "led", ty := .bit, expr := .ref .bit "alarma" },
    { name := "listo", ty := .bit, expr := .bNot eFrio } ] := rfl

/-- Lo que guardan los registros del circuito, visto como un `Estado`. -/
def estadoDe (st : ModState) : Estado where
  espera := st.regs.bvs 4 "espera"
  seguidas := st.regs.bvs 2 "seguidas"
  alarma := st.regs.bits "alarma"

/-- Lo que entra al circuito en un ciclo, visto como una `Entrada`. -/
def entradaDe (inEnv : HEnv) : Entrada where
  gas := inEnv.bits "gas"
  boton := inEnv.bits "boton"

/-- **Un ciclo del circuito es un paso de las reglas.** Vale para cualquier
    estado y cualquier entrada. Ademas dice que muestran las dos salidas. -/
theorem paso (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    estadoDe (stepModule fuel lookupMod alarmaGas st inEnv).1 =
      siguiente (estadoDe st) (entradaDe inEnv) ∧
    (stepModule fuel lookupMod alarmaGas st inEnv).2.bits "led" = (estadoDe st).alarma ∧
    (stepModule fuel lookupMod alarmaGas st inEnv).2.bits "listo" = (estadoDe st).listo := by
  obtain ⟨hout, hregs⟩ :=
    stepModule_plain fuel lookupMod alarmaGas rfl rfl rfl st inEnv
  refine ⟨?_, ?_, ?_⟩
  · unfold estadoDe
    rw [hregs, reglas_eq]
    cases hg : inEnv.bits "gas" <;> cases hb : inEnv.bits "boton" <;>
      cases hf : (st.regs.bvs 4 "espera").ult calentamiento <;>
      cases hp : (st.regs.bvs 2 "seguidas").ult avisosPrevios <;>
      simp [siguiente, dispara, Estado.listo, Estado.sostenido, entradaDe, eFrio, ePocos,
        eDispara, env0Of, entradas_eq, stepRule, RegUpdate.apply, HExpr.eval, HEnv.setVal,
        HEnv.setBit, HEnv.setBV, HEnv.lookup, hg, hb, hf, hp]
  · rw [hout, salidas_eq]
    simp [estadoDe, outFold, env0Of, entradas_eq, HExpr.eval, HEnv.setVal, HEnv.setBit,
      HEnv.setBV, HEnv.lookup, HEnv.empty]
  · rw [hout, salidas_eq]
    simp [estadoDe, Estado.listo, eFrio, outFold, env0Of, entradas_eq, HExpr.eval,
      HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup, HEnv.empty]

/-! ## Parte 2: las reglas cumplen lo que queremos -/

/-- La luz solo puede pasar a prendida si ya lo estaba o si hay gas sostenido. -/
theorem prende_solo_si_dispara (s : Estado) (e : Entrada)
    (h : (siguiente s e).alarma = true) : s.alarma = true ∨ dispara s e = true := by
  cases hd : dispara s e
  · cases hb : e.boton <;> simp [siguiente, hd, hb] at h
    exact Or.inl h
  · exact Or.inr rfl

/-- Si hay gas sostenido, la luz queda prendida, este como este el boton. -/
theorem dispara_prende (s : Estado) (e : Entrada) (h : dispara s e = true) :
    (siguiente s e).alarma = true := by
  simp [siguiente, h]

/-- Para que haya gas sostenido tiene que haber gas en este ciclo. -/
theorem dispara_pide_gas (s : Estado) (e : Entrada) (h : dispara s e = true) :
    e.gas = true := by
  simp [dispara] at h
  exact h.1.2

/-- Para que haya gas sostenido, el sensor tiene que estar listo. -/
theorem dispara_pide_listo (s : Estado) (e : Entrada) (h : dispara s e = true) :
    s.listo = true := by
  simp [dispara] at h
  exact h.1.1

/-- Para que haya gas sostenido tienen que haberse juntado los avisos previos. -/
theorem dispara_pide_avisos (s : Estado) (e : Entrada) (h : dispara s e = true) :
    s.sostenido = true := by
  simp [dispara] at h
  exact h.2

/-- Una vez que el sensor esta listo, sigue listo. -/
theorem sigue_listo (s : Estado) (e : Entrada) (h : s.listo = true) :
    (siguiente s e).listo = true := by
  have : (siguiente s e).espera = s.espera := by simp [siguiente, h]
  simpa [Estado.listo, this] using h

/-- Si "luz prendida implica sensor listo" vale ahora, vale en el ciclo siguiente. -/
theorem luz_pide_listo_paso (s : Estado) (e : Entrada)
    (inv : s.alarma = true → s.listo = true) :
    (siguiente s e).alarma = true → (siguiente s e).listo = true := by
  intro h
  rcases prende_solo_si_dispara s e h with ha | hd
  · exact sigue_listo s e (inv ha)
  · exact sigue_listo s e (dispara_pide_listo s e hd)

/-- **Una vez prendida, la luz no se apaga sola**: sin boton, sigue prendida. -/
theorem no_se_apaga_sola_paso (s : Estado) (e : Entrada)
    (ha : s.alarma = true) (hb : e.boton = false) : (siguiente s e).alarma = true := by
  cases hd : dispara s e <;> simp [siguiente, hd, hb, ha]

/-- **El boton apaga la luz** cuando el sensor no esta avisando. -/
theorem el_boton_apaga_paso (s : Estado) (e : Entrada)
    (hb : e.boton = true) (hg : e.gas = false) : (siguiente s e).alarma = false := by
  simp [siguiente, dispara, hb, hg]

/-- Un ciclo sin gas borra la cuenta de avisos. -/
theorem sin_gas_borra (s : Estado) (e : Entrada) (hg : e.gas = false) :
    (siguiente s e).seguidas = 0#2 := by
  simp [siguiente, hg]

/-- Con la cuenta en cero no hay avisos suficientes. -/
theorem cero_no_alcanza (s : Estado) (h : s.seguidas = 0#2) : s.sostenido = false := by
  simp [Estado.sostenido, h, avisosPrevios]

/-- Con la cuenta en cero, un ciclo despues todavia no hay avisos suficientes. -/
theorem cero_no_alcanza_en_un_paso (s : Estado) (e : Entrada) (h : s.seguidas = 0#2) :
    (siguiente s e).sostenido = false := by
  cases hg : e.gas <;> cases hl : s.listo <;>
    simp [siguiente, Estado.sostenido, h, hg, hl, avisosPrevios]

/-- **Un aviso corto no prende la luz.** Con la luz apagada, despues de un
    ciclo sin gas la luz sigue apagada los tres ciclos siguientes, entre lo
    que entre. Hacen falta tres avisos seguidos. -/
theorem aviso_corto_no_prende_paso (s : Estado) (e0 e1 e2 : Entrada)
    (ha : s.alarma = false) (hg : e0.gas = false) :
    (siguiente s e0).alarma = false ∧
    (siguiente (siguiente s e0) e1).alarma = false ∧
    (siguiente (siguiente (siguiente s e0) e1) e2).alarma = false := by
  have h1 : (siguiente s e0).alarma = false := by
    cases h : (siguiente s e0).alarma
    · rfl
    · rcases prende_solo_si_dispara s e0 h with h' | h'
      · simp [ha] at h'
      · have := dispara_pide_gas s e0 h'
        simp [hg] at this
  have c1 : (siguiente s e0).seguidas = 0#2 := sin_gas_borra s e0 hg
  have h2 : (siguiente (siguiente s e0) e1).alarma = false := by
    cases h : (siguiente (siguiente s e0) e1).alarma
    · rfl
    · rcases prende_solo_si_dispara _ e1 h with h' | h'
      · simp [h1] at h'
      · have := dispara_pide_avisos _ e1 h'
        simp [cero_no_alcanza _ c1] at this
  have h3 : (siguiente (siguiente (siguiente s e0) e1) e2).alarma = false := by
    cases h : (siguiente (siguiente (siguiente s e0) e1) e2).alarma
    · rfl
    · rcases prende_solo_si_dispara _ e2 h with h' | h'
      · simp [h2] at h'
      · have := dispara_pide_avisos _ e2 h'
        simp [cero_no_alcanza_en_un_paso _ e1 c1] at this
  exact ⟨h1, h2, h3⟩

/-- Con el sensor listo y gas, la cuenta de avisos sube uno hasta el tope. -/
theorem con_gas_cuenta (s : Estado) (e : Entrada) (hl : s.listo = true) (hg : e.gas = true) :
    (siguiente s e).seguidas =
      if s.seguidas.ult avisosPrevios then s.seguidas + 1#2 else s.seguidas := by
  cases hp : s.seguidas.ult avisosPrevios <;> simp [siguiente, Estado.sostenido, hl, hg, hp]

/-- Dos subidas seguidas alcanzan el tope, se empiece donde se empiece. -/
theorem dos_subidas_alcanzan (x : BitVec 2) :
    (let y := if x.ult avisosPrevios then x + 1#2 else x
     (if y.ult avisosPrevios then y + 1#2 else y).ult avisosPrevios) = false := by
  bv_cases x <;> decide

/-- **Gas sostenido prende la luz.** Con el sensor listo, tres ciclos seguidos
    con gas prenden la luz, este como este el boton. -/
theorem gas_sostenido_prende_paso (s : Estado) (e0 e1 e2 : Entrada)
    (hl : s.listo = true) (h0 : e0.gas = true) (h1 : e1.gas = true) (h2 : e2.gas = true) :
    (siguiente (siguiente (siguiente s e0) e1) e2).alarma = true := by
  have l1 := sigue_listo s e0 hl
  have l2 := sigue_listo _ e1 l1
  have c2 : (siguiente (siguiente s e0) e1).sostenido = true := by
    have := dos_subidas_alcanzan s.seguidas
    simp only [Estado.sostenido, con_gas_cuenta _ e1 l1 h1, con_gas_cuenta s e0 hl h0]
    simpa using this
  have hd : dispara (siguiente (siguiente s e0) e1) e2 = true := by
    simp [dispara, l2, h2, c2]
  exact dispara_prende _ e2 hd

/-! ### Lo mismo, a lo largo de muchos ciclos -/

/-- En toda la historia del aparato, luz prendida implica sensor listo. -/
theorem luz_pide_listo (es : Nat → Entrada) (n : Nat) :
    (correr es n).alarma = true → (correr es n).listo = true := by
  induction n with
  | zero => intro h; simp [correr, inicial] at h
  | succ n ih => exact luz_pide_listo_paso _ _ ih

/-- Despues de `n` ciclos, la espera vale `n`, hasta quedarse en 8. -/
theorem espera_tras (es : Nat → Entrada) (n : Nat) :
    (correr es n).espera = BitVec.ofNat 4 (min n 8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (siguiente (correr es n) (es n)).espera = _
    simp only [siguiente, Estado.listo, ih]
    by_cases h : n < 8
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      all_goals decide
    · have h1 : min n 8 = 8 := by omega
      have h2 : min (n + 1) 8 = 8 := by omega
      rw [h1, h2]
      decide

/-- **El sensor queda listo exactamente a partir del ciclo 8.** -/
theorem listo_tras (es : Nat → Entrada) (n : Nat) :
    (correr es n).listo = decide (8 ≤ n) := by
  simp only [Estado.listo, espera_tras]
  by_cases h : n < 8
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    all_goals decide
  · have h1 : min n 8 = 8 := by omega
    have h2 : 8 ≤ n := by omega
    rw [h1]
    simp [h2, calentamiento]

/-! ## Parte 3: por lo tanto, el circuito lo cumple -/

section Circuito

variable (fuel : Nat) (lookupMod : String → Option HModule)

/-- El circuito arranca en el estado inicial de las reglas. -/
theorem arranca : estadoDe (initModState fuel lookupMod alarmaGas) = inicial := by
  cases fuel <;> rfl

/-- Las entradas del circuito, ciclo por ciclo, vistas como `Entrada`. -/
def entradasDe (ins : Nat → HEnv) : Nat → Entrada := fun k => entradaDe (ins k)

/-- **Despues de `n` ciclos, el circuito esta donde dicen las reglas.** -/
theorem estado_tras (ins : Nat → HEnv) (n : Nat) :
    estadoDe (stepN fuel lookupMod alarmaGas ins (initModState fuel lookupMod alarmaGas) n) =
      correr (entradasDe ins) n := by
  induction n with
  | zero => exact arranca fuel lookupMod
  | succ n ih =>
    show estadoDe (stepModule fuel lookupMod alarmaGas _ (ins n)).1 = _
    rw [(paso fuel lookupMod _ (ins n)).1, ih]
    rfl

/-- La salida `led` del circuito en el ciclo `n`. -/
def led (ins : Nat → HEnv) (n : Nat) : Bool :=
  (outN fuel lookupMod alarmaGas ins (initModState fuel lookupMod alarmaGas) n).bits "led"

/-- La salida `listo` del circuito en el ciclo `n`. -/
def listo (ins : Nat → HEnv) (n : Nat) : Bool :=
  (outN fuel lookupMod alarmaGas ins (initModState fuel lookupMod alarmaGas) n).bits "listo"

theorem led_eq (ins : Nat → HEnv) (n : Nat) :
    led fuel lookupMod ins n = (correr (entradasDe ins) n).alarma := by
  unfold led outN
  rw [(paso fuel lookupMod _ (ins n)).2.1, estado_tras]

theorem listo_eq (ins : Nat → HEnv) (n : Nat) :
    listo fuel lookupMod ins n = (correr (entradasDe ins) n).listo := by
  unfold listo outN
  rw [(paso fuel lookupMod _ (ins n)).2.2, estado_tras]

/-- **La luz nunca esta prendida con el sensor frio.** Es la misma propiedad
    que el circuito declara con `assertProp "sin_alarma_en_frio"`. -/
theorem sin_luz_con_el_sensor_frio (ins : Nat → HEnv) (n : Nat)
    (h : listo fuel lookupMod ins n = false) : led fuel lookupMod ins n = false := by
  rw [listo_eq] at h
  rw [led_eq]
  cases ha : (correr (entradasDe ins) n).alarma
  · rfl
  · have := luz_pide_listo (entradasDe ins) n ha
    simp [h] at this

/-- **El sensor se da por listo exactamente a partir del ciclo 8.** -/
theorem listo_desde_el_ciclo_8 (ins : Nat → HEnv) (n : Nat) :
    listo fuel lookupMod ins n = decide (8 ≤ n) := by
  rw [listo_eq, listo_tras]

/-- **Durante el calentamiento la luz esta apagada**, diga lo que diga el
    sensor y se apriete o no el boton. -/
theorem sin_luz_durante_el_calentamiento (ins : Nat → HEnv) (n : Nat) (h : n < 8) :
    led fuel lookupMod ins n = false := by
  apply sin_luz_con_el_sensor_frio
  rw [listo_desde_el_ciclo_8]
  simp
  omega

/-- **Una vez prendida, la luz no se apaga sola.** Si en el ciclo `n` esta
    prendida y no se aprieta el boton, en el ciclo siguiente sigue prendida. -/
theorem no_se_apaga_sola (ins : Nat → HEnv) (n : Nat)
    (hl : led fuel lookupMod ins n = true) (hb : (ins n).bits "boton" = false) :
    led fuel lookupMod ins (n + 1) = true := by
  rw [led_eq] at hl ⊢
  exact no_se_apaga_sola_paso _ _ hl hb

/-- **El boton apaga la luz** cuando el sensor no esta avisando. -/
theorem el_boton_apaga (ins : Nat → HEnv) (n : Nat)
    (hb : (ins n).bits "boton" = true) (hg : (ins n).bits "gas" = false) :
    led fuel lookupMod ins (n + 1) = false := by
  rw [led_eq]
  exact el_boton_apaga_paso _ _ hb hg

/-- **Un aviso corto no prende la luz.** Si en el ciclo `n` la luz esta
    apagada y el sensor no avisa, la luz sigue apagada en los ciclos `n+1`,
    `n+2` y `n+3`, entre lo que entre. Hacen falta tres avisos seguidos. -/
theorem aviso_corto_no_prende (ins : Nat → HEnv) (n : Nat)
    (hl : led fuel lookupMod ins n = false) (hg : (ins n).bits "gas" = false) :
    led fuel lookupMod ins (n + 1) = false ∧
    led fuel lookupMod ins (n + 2) = false ∧
    led fuel lookupMod ins (n + 3) = false := by
  rw [led_eq] at hl
  simp only [led_eq]
  exact aviso_corto_no_prende_paso _ _ _ _ hl hg

/-- **Gas sostenido prende la luz.** Con el sensor listo, tres ciclos seguidos
    con aviso de gas prenden la luz, este como este el boton. -/
theorem gas_sostenido_prende (ins : Nat → HEnv) (n : Nat)
    (hl : listo fuel lookupMod ins n = true)
    (h0 : (ins n).bits "gas" = true) (h1 : (ins (n + 1)).bits "gas" = true)
    (h2 : (ins (n + 2)).bits "gas" = true) :
    led fuel lookupMod ins (n + 3) = true := by
  rw [listo_eq] at hl
  rw [led_eq]
  exact gas_sostenido_prende_paso _ _ _ _ hl h0 h1 h2

end Circuito

end Alarma
