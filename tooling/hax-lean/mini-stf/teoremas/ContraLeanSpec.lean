/- El puente contra el modelo en Lean de la especificacion.

   Los teoremas de `ProofObligations.lean` hablan de las definiciones que
   salen de traducir este crate. Este archivo las compara con OTRO objeto: el
   modelo en Lean de leanSpec que mantiene NyxFoundation
   (`formal-leanSpec`), importado tal cual, sin copiarlo ni tocarlo, y fijado
   a un commit en `regenerar.sh`.

   Copia de trabajo: este archivo vive en `teoremas/` del crate (que si se
   commitea) y se copia a `proofs/lean/MiniStf/Verification/` (que no).
-/
import MiniStf.Verification.ProofObligations
-- El modelo. Viene de la dependencia `LeanSpec` del proyecto Lean.
import LeanSpec.Forks.Lstar.StateTransition

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 47 — el primer tramo del puente: slots, raices y la ventana

   La revision de ethlambda pide un refinamiento contra la especificacion.
   Hasta el teorema 46 lo demostrado dice que hace el codigo, y que eso sea
   lo que pide leanSpec era por lectura. Aca empieza la comparacion contra
   un objeto formal: el modelo en Lean de `formal-leanSpec`.

   Que se prueba:

   - `aSlot` y `aRaiz` llevan un slot y una raiz del crate a los del modelo.
     `aRaiz_inj` y `aRaiz_beq`: raices distintas siguen distintas, y la
     igualdad de raices del modelo es la del crate.
   - `indice_modelo`: el indice de un slot en la ventana de slots
     justificados es, en el modelo, el mismo numero que usa el crate.
   - `consulta_modelo`: la consulta a esa ventana (`isSlotJustified` del
     modelo), sobre la misma lista de bits que tiene el crate.
   - `justificado_modelo`, `sin_justificar_modelo`, `fuera_modelo`: las tres
     respuestas posibles de esa consulta son `Justificado`, `SinJustificar`
     y `FueraDeLaVentana` del teorema 30, que son las que deciden las dos
     primeras guardas de `is_valid_vote`.

   Lo que NO esta: es el primer tramo. Falta el resto de las guardas del
   voto, el diccionario de votos, la justificacion, la finalizacion y las
   dos puntas. Y hay una diferencia conocida que el puente va a tener que
   tratar: ante un empate de slots el modelo conserva el justificado viejo y
   el codigo de ethlambda toma el target.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX

/-- Un slot del crate, como slot del modelo. -/
def aSlot (s : Std.U64) : LeanSpec.Slot := UInt64.ofNat s.val

theorem aSlot_toNat (s : Std.U64) : (aSlot s).toNat = s.val := by
  unfold aSlot
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem aSlot_le (a b : Std.U64) : aSlot a ≤ aSlot b ↔ a.val ≤ b.val := by
  rw [UInt64.le_iff_toNat_le, aSlot_toNat, aSlot_toNat]

theorem aSlot_lt (a b : Std.U64) : aSlot a < aSlot b ↔ a.val < b.val := by
  rw [UInt64.lt_iff_toNat_lt, aSlot_toNat, aSlot_toNat]

/-- El indice de un slot en la ventana, en el modelo: el mismo numero que
    usa el crate. -/
theorem indice_modelo (f t : Std.U64) :
    LeanSpec.Slot.justifiedIndexAfter (aSlot f) (aSlot t) =
      if t.val ≤ f.val then none else some (t.val - f.val - 1) := by
  unfold LeanSpec.Slot.justifiedIndexAfter
  by_cases h : t.val ≤ f.val
  · rw [if_pos ((aSlot_le t f).mpr h), if_pos h]
  · rw [if_neg (fun hx => h ((aSlot_le t f).mp hx)), if_neg h, aSlot_toNat, aSlot_toNat]

/-- La consulta a la ventana de slots justificados, en el modelo, sobre la
    misma lista de bits que tiene el crate. -/
theorem consulta_modelo (bits : List Bool) (f t : Std.U64) :
    LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified bits.toArray (aSlot f) (aSlot t) =
      if t.val ≤ f.val then .ok true
      else match bits[t.val - f.val - 1]? with
        | some b => .ok b
        | none => .error (.justifiedSlotOutOfRange (aSlot f) (aSlot t)) := by
  unfold LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified
  rw [indice_modelo]
  by_cases h : t.val ≤ f.val
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hi : t.val - f.val - 1 < bits.length
    · simp [hi]
    · simp [hi]

/-- La primera guarda del voto, contra el modelo: la consulta del modelo
    responde `true` exactamente cuando el slot esta `Justificado`. -/
theorem justificado_modelo (st : tipos.State) (slot : Std.U64) :
    LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified
        st.justified_slots.bits.val.toArray (aSlot st.latest_finalized.slot) (aSlot slot)
      = .ok true ↔ Justificado st slot.val := by
  rw [consulta_modelo]
  unfold Justificado
  by_cases h : slot.val ≤ st.latest_finalized.slot.val
  · rw [if_pos h]
    exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
  · rw [if_neg h]
    cases hb : st.justified_slots.bits.val[slot.val - st.latest_finalized.slot.val - 1]? with
    | none => simp [h]
    | some b => cases b <;> simp [h]

/-- Responde `false` exactamente cuando el slot esta `SinJustificar`. -/
theorem sin_justificar_modelo (st : tipos.State) (slot : Std.U64) :
    LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified
        st.justified_slots.bits.val.toArray (aSlot st.latest_finalized.slot) (aSlot slot)
      = .ok false ↔ SinJustificar st slot.val := by
  rw [consulta_modelo]
  unfold SinJustificar
  by_cases h : slot.val ≤ st.latest_finalized.slot.val
  · rw [if_pos h]
    constructor
    · intro hx
      cases hx
    · rintro ⟨h1, -⟩
      omega
  · rw [if_neg h]
    cases hb : st.justified_slots.bits.val[slot.val - st.latest_finalized.slot.val - 1]? with
    | none => simp
    | some b =>
      cases b
      · simp
        omega
      · simp

/-- Y da error exactamente cuando el slot esta `FueraDeLaVentana`. -/
theorem fuera_modelo (st : tipos.State) (slot : Std.U64) :
    (∃ e, LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified
        st.justified_slots.bits.val.toArray (aSlot st.latest_finalized.slot) (aSlot slot)
      = .error e) ↔ FueraDeLaVentana st slot.val := by
  rw [consulta_modelo]
  unfold FueraDeLaVentana
  by_cases h : slot.val ≤ st.latest_finalized.slot.val
  · rw [if_pos h]
    constructor
    · rintro ⟨e, he⟩
      cases he
    · rintro ⟨h1, -⟩
      omega
  · rw [if_neg h]
    cases hb : st.justified_slots.bits.val[slot.val - st.latest_finalized.slot.val - 1]? with
    | none =>
      have hl := List.getElem?_eq_none_iff.mp hb
      constructor
      · intro _
        exact ⟨by omega, hl⟩
      · intro _
        exact ⟨_, rfl⟩
    | some b =>
      have hl := (List.getElem?_eq_some_iff.mp hb).1
      constructor
      · rintro ⟨e, he⟩
        cases he
      · rintro ⟨-, h2⟩
        omega

/-- Una raiz del crate, como raiz del modelo: los mismos 32 bytes. -/
def aRaiz (h : tipos.H256) : LeanSpec.Root :=
  ⟨⟨(h.val.map (fun b => UInt8.ofNat b.val)).toArray⟩, by
    simp only [ByteArray.size, List.size_toArray, List.length_map]
    simp⟩

/-- Dos raices distintas del crate son distintas en el modelo. -/
theorem aRaiz_inj (a b : tipos.H256) (h : aRaiz a = aRaiz b) : a = b := by
  have h1 : a.val.map (fun x => UInt8.ofNat x.val) = b.val.map (fun x => UInt8.ofNat x.val) := by
    have h0 := congrArg (fun r => r.val.data.toList) h
    simpa [aRaiz] using h0
  apply Subtype.ext
  refine List.map_injective_iff.mpr (fun x y hxy => ?_) h1
  have h2 := congrArg UInt8.toNat hxy
  simp only [UInt8.toNat_ofNat'] at h2
  exact UScalar.eq_of_val_eq (by scalar_tac)

/-- La igualdad de raices del modelo es la igualdad de raices del crate. -/
theorem aRaiz_beq (a b : tipos.H256) : (aRaiz a == aRaiz b) = true ↔ a = b := by
  rw [beq_iff_eq]
  exact ⟨aRaiz_inj a b, fun h => by rw [h]⟩

end MOD

/- ===========================================================================
   Teorema 48 — las cinco guardas del voto, contra el modelo

   El teorema 47 conecto las dos primeras guardas de `is_valid_vote` con el
   modelo. Aca estan las otras tres, y las cinco juntas.

   Que se prueba:

   - `aRaiz_zero`: la raiz cero del crate es la del modelo.
   - `coincide_modelo`: `liesOnChain` del modelo responde `true` exactamente
     cuando el voto cumple `CoincideConElHistorial`. Pide `usize` de 64
     bits: el crate lee el historial con el slot pasado a `usize`.
   - `regla_modelo`: la regla de justificabilidad del modelo es `Regla`,
     POR DEBAJO de `2 ^ 62`. De ahi para arriba el crate no acepta los
     numeros pronicos, porque `4 * delta + 1` desborda, y el modelo si.
   - `voto_cuenta_modelo`: con `VotoCuenta`, `processAttestation` del modelo
     pasa las cinco guardas y sigue con `cola`.
   - `voto_descartado_modelo`: si el voto no cuenta ni invalida el bloque,
     el modelo deja el acumulador como estaba.
   - `voto_invalida_modelo`: si el voto invalida el bloque, el modelo
     tambien lo rechaza.

   `Enlazado` dice que el acumulador del modelo, su historial y su
   attestation hablan del mismo estado y del mismo voto que el crate. `cola`
   es el final de `processAttestation`: lo que el modelo hace con un voto
   que ya paso las guardas.

   Lo que NO esta: `cola` es una copia del final de la definicion del
   modelo; que es ese final lo prueba `voto_cuenta_modelo`, pero lo que
   `cola` hace todavia no esta comparado con el crate. Faltan el diccionario
   de votos, la justificacion, la finalizacion y las dos puntas. La cota de
   `2 ^ 62` es una diferencia real entre el crate y la especificacion; aca
   va como hipotesis.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX

/-- Un checkpoint del crate, como checkpoint del modelo. -/
def aCheckpoint (c : tipos.Checkpoint) : LeanSpec.Forks.Lstar.Checkpoint :=
  { root := aRaiz c.root, slot := aSlot c.slot }

/-- Los datos de una attestation, como los del modelo. -/
def aDatos (d : tipos.AttestationData) : LeanSpec.Forks.Lstar.AttestationData :=
  { slot := aSlot d.slot, head := aCheckpoint d.head,
    target := aCheckpoint d.target, source := aCheckpoint d.source }

/-- El historial de hashes, como el del modelo. -/
def aHist (l : List tipos.H256) : Array LeanSpec.Root := (l.map aRaiz).toArray

/-- La raiz cero del crate es la raiz cero del modelo. -/
theorem aRaiz_zero : aRaiz tipos.H256.ZERO = LeanSpec.SSZ.Bytes32.zero := by
  apply Subtype.ext
  simp [aRaiz, tipos.H256.ZERO, LeanSpec.SSZ.Bytes32.zero, Array.repeat]
  rfl

theorem es_cero_modelo (r : tipos.H256) :
    (aRaiz r == LeanSpec.SSZ.Bytes32.zero) = true ↔ r = tipos.H256.ZERO := by
  rw [← aRaiz_zero]
  exact aRaiz_beq r tipos.H256.ZERO

/-- Un checkpoint coincide con el historial, en el modelo: el slot tiene
    entrada y la raiz de esa entrada es la del checkpoint. -/
theorem coincide_uno (h64 : UScalarTy.Usize.numBits = 64) (hist : List tipos.H256)
    (c : tipos.Checkpoint) :
    (¬ (aHist hist).size ≤ (aSlot c.slot).toNat ∧
       (aRaiz c.root == (aHist hist)[(aSlot c.slot).toNat]!) = true) ↔
      Coincide hist c := by
  unfold Coincide
  rw [aSlot_toNat, VI.cast_usize_64 h64]
  have hsz : (aHist hist).size = hist.length := by simp [aHist]
  rw [hsz]
  by_cases hlt : c.slot.val < hist.length
  · have hg : (aHist hist)[c.slot.val]! = aRaiz hist[c.slot.val] := by
      simp [aHist, hlt]
    rw [hg, aRaiz_beq, List.getElem?_eq_getElem hlt]
    constructor
    · rintro ⟨-, e⟩
      rw [e]
    · intro e
      exact ⟨by omega, (Option.some.inj e).symm⟩
  · rw [List.getElem?_eq_none (by omega)]
    constructor
    · rintro ⟨h1, -⟩
      omega
    · intro e
      cases e

/-- La tercera guarda del voto, contra el modelo: `liesOnChain` responde
    `true` exactamente cuando el voto coincide con el historial. -/
theorem coincide_modelo (h64 : UScalarTy.Usize.numBits = 64) (hist : List tipos.H256)
    (d : tipos.AttestationData) :
    (aDatos d).liesOnChain (aHist hist) = true ↔ CoincideConElHistorial hist d := by
  have z1 := es_cero_modelo d.source.root
  have z2 := es_cero_modelo d.target.root
  have z3 := es_cero_modelo d.head.root
  have c1 := coincide_uno h64 hist d.source
  have c2 := coincide_uno h64 hist d.target
  have c3 := coincide_uno h64 hist d.head
  unfold CoincideConElHistorial
  simp only [LeanSpec.Forks.Lstar.AttestationData.liesOnChain, aDatos, aCheckpoint]
  split
  · rename_i hz
    constructor
    · intro h
      cases h
    · rintro ⟨a, b, c, -⟩
      simp only [Bool.or_eq_true] at hz
      rcases hz with (hz | hz) | hz
      · exact absurd (z1.mp hz) a
      · exact absurd (z2.mp hz) b
      · exact absurd (z3.mp hz) c
  · rename_i hz
    simp only [Bool.or_eq_true, not_or] at hz
    obtain ⟨⟨n1, n2⟩, n3⟩ := hz
    split
    · rename_i hn
      constructor
      · intro h
        cases h
      · rintro ⟨-, -, -, k1, k2, k3⟩
        rcases hn with hn | hn | hn
        · exact absurd hn (c1.mpr k1).1
        · exact absurd hn (c2.mpr k2).1
        · exact absurd hn (c3.mpr k3).1
    · rename_i hn
      simp only [not_or] at hn
      obtain ⟨m1, m2, m3⟩ := hn
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨⟨e1, e2⟩, e3⟩
        exact ⟨fun h => n1 (z1.mpr h), fun h => n2 (z2.mpr h), fun h => n3 (z3.mpr h),
          c1.mp ⟨m1, e1⟩, c2.mp ⟨m2, e2⟩, c3.mp ⟨m3, e3⟩⟩
      · rintro ⟨-, -, -, k1, k2, k3⟩
        exact ⟨⟨(c1.mpr k1).2, (c2.mpr k2).2⟩, (c3.mpr k3).2⟩

/-- La quinta guarda, contra el modelo: por debajo de `2 ^ 62`, la regla de
    justificabilidad del modelo es la del crate. -/
theorem regla_modelo (f t : Std.U64) (hft : f.val ≤ t.val)
    (hcota : t.val - f.val < 2 ^ 62) :
    LeanSpec.Slot.isJustifiableAfter (aSlot f) (aSlot t) = true ↔
      Regla (t.val - f.val) := by
  have h := LeanSpec.Slot.justifiable_iff (aSlot f) (aSlot t) ((aSlot_le f t).mpr hft)
  rw [aSlot_toNat, aSlot_toNat] at h
  unfold Regla
  constructor
  · intro hj
    rcases h.mp hj with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨hcota, h1⟩)
  · intro hr
    apply h.mpr
    rcases hr with h1 | h1 | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

/- ====================================================================
   Las cinco guardas juntas: que hace el modelo con un voto.
   ==================================================================== -/

/-- El acumulador del modelo, el historial y la attestation hablan del
    mismo estado y del mismo voto que el crate: la misma ventana, el mismo
    finalizado, el mismo historial y los mismos datos. -/
def Enlazado (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation) : Prop :=
  acc.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  acc.latestFinalized.slot = aSlot st.latest_finalized.slot ∧
  hist = aHist st.historical_block_hashes.items.val ∧
  att.data = aDatos d

/-- Lo que el modelo hace con un voto que ya paso las cinco guardas. Es el
    final de `processAttestation`, copiado. -/
def cola (vc : Nat) (rootSlot : LeanSpec.Root → Option Nat)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation) :
    LeanSpec.Forks.Lstar.ST.Result LeanSpec.Forks.Lstar.State.JFAcc :=
  let indices := LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices att.aggregationBits
  if indices.isEmpty then .error .emptyAggregationBits
  else if indices.any (fun i => decide (vc ≤ i)) then
    .error .validatorIndexOutOfRange
  else
    let votes := (LeanSpec.Forks.Lstar.State.lookupVotes acc.justifications
      att.data.target.root).getD (Array.replicate vc false)
    let votes := indices.foldl (fun v i => v.setIfInBounds i true) votes
    if 3 * LeanSpec.Forks.Lstar.State.countTrue votes < 2 * vc then
      .ok { acc with
        justifications := LeanSpec.Forks.Lstar.State.insertVotes acc.justifications
          att.data.target.root votes }
    else
      .ok (LeanSpec.Forks.Lstar.State.applyJustification rootSlot acc
        att.data.source att.data.target)

/-- Con un voto que cuenta, el modelo pasa las cinco guardas. -/
theorem voto_cuenta_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : Nat) (rootSlot : LeanSpec.Root → Option Nat)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d) :
    LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att =
      cola vc rootSlot acc att := by
  obtain ⟨hjs, hfin, hh, hdat⟩ := hl
  obtain ⟨g1, g2, g3, g4, g5⟩ := hc
  have q1 := (justificado_modelo st d.source.slot).mpr g1
  have q2 := (sin_justificar_modelo st d.target.slot).mpr g2
  have q3 := (coincide_modelo h64 st.historical_block_hashes.items.val d).mpr g3
  have q4 : ¬ aSlot d.target.slot ≤ aSlot d.source.slot := fun h => by
    have := (aSlot_le _ _).mp h
    omega
  have q5 := (regla_modelo st.latest_finalized.slot d.target.slot
    (by have := g2.1; omega) hcota).mpr g5
  unfold LeanSpec.Forks.Lstar.State.processAttestation cola
  simp only [hjs, hfin, hh, hdat, aDatos, aCheckpoint] at *
  simp [q1, q2, q3, q4, q5]

/-- Con un voto que invalida el bloque, el modelo tambien lo rechaza. -/
theorem voto_invalida_modelo
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : Nat) (rootSlot : LeanSpec.Root → Option Nat)
    (hl : Enlazado st d acc hist att)
    (hi : VotoInvalidaElBloque st d) :
    ∃ e, LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att =
      .error e := by
  obtain ⟨hjs, hfin, hh, hdat⟩ := hl
  unfold LeanSpec.Forks.Lstar.State.processAttestation
  simp only [hjs, hfin, hh, hdat, aDatos, aCheckpoint] at *
  rcases hi with hf | ⟨hj, hf⟩
  · obtain ⟨e, he⟩ := (fuera_modelo st d.source.slot).mpr hf
    exact ⟨e, by simp [he]⟩
  · have q1 := (justificado_modelo st d.source.slot).mpr hj
    obtain ⟨e, he⟩ := (fuera_modelo st d.target.slot).mpr hf
    exact ⟨e, by simp [q1, he]⟩

/-- Con un voto que el crate descarta, el modelo deja todo como estaba. -/
theorem voto_descartado_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : Nat) (rootSlot : LeanSpec.Root → Option Nat)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (h1 : ¬ VotoCuenta st d) (h2 : ¬ VotoInvalidaElBloque st d) :
    LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att = .ok acc := by
  obtain ⟨hjs, hfin, hh, hdat⟩ := hl
  unfold LeanSpec.Forks.Lstar.State.processAttestation
  simp only [hjs, hfin, hh, hdat, aDatos, aCheckpoint] at *
  cases hq1 : LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified
      st.justified_slots.bits.val.toArray (aSlot st.latest_finalized.slot)
      (aSlot d.source.slot) with
  | error e =>
    exact absurd (Or.inl ((fuera_modelo st d.source.slot).mp ⟨e, hq1⟩)) h2
  | ok b1 =>
    cases b1 with
    | false => rfl
    | true =>
      have g1 := (justificado_modelo st d.source.slot).mp hq1
      cases hq2 : LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified
          st.justified_slots.bits.val.toArray (aSlot st.latest_finalized.slot)
          (aSlot d.target.slot) with
      | error e =>
        exact absurd (Or.inr ⟨g1, (fuera_modelo st d.target.slot).mp ⟨e, hq2⟩⟩) h2
      | ok b2 =>
        cases b2 with
        | true => rfl
        | false =>
          have g2 := (sin_justificar_modelo st d.target.slot).mp hq2
          by_cases g3 : CoincideConElHistorial st.historical_block_hashes.items.val d
          · by_cases g4 : d.source.slot.val < d.target.slot.val
            · have g5 : ¬ Regla (d.target.slot.val - st.latest_finalized.slot.val) :=
                fun h => h1 ⟨g1, g2, g3, g4, h⟩
              have q3 := (coincide_modelo h64 st.historical_block_hashes.items.val d).mpr g3
              have q4 : ¬ aSlot d.target.slot ≤ aSlot d.source.slot := fun h => by
                have := (aSlot_le _ _).mp h
                omega
              have q5 : ¬ LeanSpec.Slot.isJustifiableAfter (aSlot st.latest_finalized.slot)
                  (aSlot d.target.slot) = true := fun h =>
                g5 ((regla_modelo st.latest_finalized.slot d.target.slot
                  (by have := g2.1; omega) hcota).mp h)
              simp only [aDatos, aCheckpoint] at q3
              simp [q3, q4, q5]
            · have q3 := (coincide_modelo h64 st.historical_block_hashes.items.val d).mpr g3
              have q4 : aSlot d.target.slot ≤ aSlot d.source.slot :=
                (aSlot_le _ _).mpr (by omega)
              simp only [aDatos, aCheckpoint] at q3
              simp [q3, q4]
          · have q3 : ¬ (aDatos d).liesOnChain
                (aHist st.historical_block_hashes.items.val) = true := fun h =>
              g3 ((coincide_modelo h64 st.historical_block_hashes.items.val d).mp h)
            simp only [aDatos, aCheckpoint] at q3
            simp [q3]

end MOD

#print axioms MOD.indice_modelo
#print axioms MOD.consulta_modelo
#print axioms MOD.justificado_modelo
#print axioms MOD.sin_justificar_modelo
#print axioms MOD.fuera_modelo
#print axioms MOD.aRaiz_inj
#print axioms MOD.aRaiz_beq
#print axioms MOD.aRaiz_zero
#print axioms MOD.coincide_modelo
#print axioms MOD.regla_modelo
#print axioms MOD.voto_cuenta_modelo
#print axioms MOD.voto_descartado_modelo
#print axioms MOD.voto_invalida_modelo
