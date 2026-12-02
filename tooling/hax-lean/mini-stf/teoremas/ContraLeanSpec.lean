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

/- ===========================================================================
   Teorema 49 — del voto que cuenta a la decision de los dos tercios

   El teorema 48 llevo el voto hasta pasar las guardas del modelo. Aca esta
   lo que el modelo hace despues, hasta decidir si se llega a los dos
   tercios, contra tres de los ocho casos de `PasoD`.

   Que se prueba:

   - `sumar_modelo`: sumar los participantes, en el modelo, es `agregar`. Y
     `contar_modelo`: su conteo es la cantidad de votos en `true`.
   - `Rep D js`: la lista de pares `js` del modelo representa al diccionario
     `D`. `rep_buscar`: consultar una es consultar el otro. `rep_insertar`:
     poner una entrada en una es cambiar esa raiz en el otro.
   - `paso_sin_participantes_modelo` y `paso_bit_fuera_modelo`: en esos dos
     casos de `PasoD` el modelo rechaza el bloque.
   - `paso_suma_modelo`: en el caso `suma`, el modelo acepta el voto, no
     toca nada mas que su diccionario, y ese diccionario pasa a representar
     al nuestro despues del voto.

   Como. Los indices que el modelo saca de los bits de participacion son los
   lugares con el bit prendido (`indices_mem`). Prenderlos uno por uno deja
   prendido lo que estaba y lo que esta en la lista (`foldl_prender`), que
   es lo que dice `agregar_bit` del teorema 34.

   Lo que NO esta: los dos casos que justifican (`justifica` y `finaliza`),
   donde aparece el empate de slots, y las dos puntas. El error con que el
   modelo rechaza y el del crate no se comparan: son tipos distintos, y el
   del modelo no lleva el indice.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   Los bits de participacion, la suma y el conteo.
   ==================================================================== -/

/-- Los indices que el modelo saca de los bits de participacion son los
    lugares con el bit prendido. -/
theorem indices_mem (bits : List Bool) (i : ℕ) :
    i ∈ LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray ↔
      bits[i]? = some true := by
  unfold LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices
  simp only [List.mem_filter, List.mem_range, List.size_toArray]
  by_cases hi : i < bits.length
  · simp [hi]
  · simp [hi]

theorem indices_vacio (bits : List Bool) :
    (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray).isEmpty = true ↔
      true ∉ bits := by
  rw [List.isEmpty_iff]
  constructor
  · intro h hmem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have := (indices_mem bits i).mpr hi
    rw [h] at this
    cases this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact h (List.mem_of_getElem? ((indices_mem bits i).mp hi))

theorem indices_fuera (bits : List Bool) (vc : ℕ) :
    (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray).any
        (fun i => decide (vc ≤ i)) = true ↔
      ∃ k, vc ≤ k ∧ bits[k]? = some true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hd⟩
    exact ⟨i, of_decide_eq_true hd, (indices_mem bits i).mp hi⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, (indices_mem bits k).mpr h2, decide_eq_true h1⟩

/-- Prender los lugares de una lista de indices: queda prendido lo que
    estaba y lo que esta en la lista. -/
theorem foldl_prender (l : List ℕ) (v : List Bool) (k : ℕ) :
    (l.foldl (fun (w : Array Bool) i => w.setIfInBounds i true) v.toArray).toList[k]? =
      if k ∈ l ∧ k < v.length then some true else v[k]? := by
  induction l generalizing v with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons]
    have e : v.toArray.setIfInBounds i true = (v.set i true).toArray := by
      apply Array.ext'
      simp
    rw [e, ih]
    simp only [List.length_set, List.mem_cons, List.getElem?_set]
    by_cases hki : k = i
    · subst hki
      by_cases hk : k < v.length
      · simp [hk]
      · simp [hk]
    · have hik : ¬ i = k := fun h => hki h.symm
      simp [hki, hik]

/-- La suma de los participantes, en el modelo, es `agregar`. -/
theorem sumar_modelo (v0 bits : List Bool) :
    ((LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray).foldl
        (fun (w : Array Bool) i => w.setIfInBounds i true) v0.toArray) =
      (agregar v0 bits).toArray := by
  apply Array.ext'
  apply List.ext_getElem?
  intro k
  rw [foldl_prender, agregar_bit]
  simp only [indices_mem]

theorem foldl_contar (l : List Bool) (c : ℕ) :
    l.foldl (fun n b => if b = true then n + 1 else n) c = c + l.count true := by
  induction l generalizing c with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    cases b
    · simp
    · simp only [↓reduceIte, List.count_cons_self]
      omega

/-- El conteo de votos del modelo es la cantidad de `true`. -/
theorem contar_modelo (v : List Bool) :
    LeanSpec.Forks.Lstar.State.countTrue v.toArray = v.count true := by
  unfold LeanSpec.Forks.Lstar.State.countTrue
  rw [List.foldl_toArray, foldl_contar]
  simp

/- ====================================================================
   El diccionario de votos del modelo y el nuestro.
   ==================================================================== -/

/-- La lista de pares del modelo `js` representa al diccionario `D`: no
    repite raices, cada par es una entrada de `D`, y cada entrada de `D`
    esta. -/
def Rep (D : Dic) (js : List (LeanSpec.Root × Array Bool)) : Prop :=
  (js.map (·.1)).Nodup ∧
  (∀ p ∈ js, ∃ r v, p = (aRaiz r, List.toArray v) ∧ D r = some v) ∧
  (∀ r v, D r = some v → (aRaiz r, List.toArray v) ∈ js)

/-- La consulta al diccionario del modelo es la consulta al nuestro. -/
theorem rep_buscar {D : Dic} {js : List (LeanSpec.Root × Array Bool)}
    (h : Rep D js) (r : tipos.H256) :
    LeanSpec.Forks.Lstar.State.lookupVotes js (aRaiz r) = (D r).map List.toArray := by
  obtain ⟨hnd, hin, hout⟩ := h
  unfold LeanSpec.Forks.Lstar.State.lookupVotes
  cases hf : js.find? (fun p => p.1 == aRaiz r) with
  | none =>
    cases hD : D r with
    | none => rfl
    | some v =>
      have hmem := hout r v hD
      have := List.find?_eq_none.mp hf _ hmem
      simp at this
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    obtain ⟨r', v', rfl, hD'⟩ := hin p hp
    have e : r' = r := (aRaiz_beq r' r).mp hk
    subst e
    rw [hD']
    rfl

open Classical in
/-- Poner una entrada en el diccionario del modelo: representa al nuestro
    con esa raiz cambiada. -/
theorem rep_insertar {D D' : Dic} {js : List (LeanSpec.Root × Array Bool)}
    (h : Rep D js) (k : tipos.H256) (w : List Bool)
    (hD' : ∀ r, D' r = if r = k then some w else D r) :
    Rep D' (LeanSpec.Forks.Lstar.State.insertVotes js (aRaiz k) w.toArray) := by
  obtain ⟨hnd, hin, hout⟩ := h
  unfold LeanSpec.Forks.Lstar.State.insertVotes
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hmem
      have hfil := (List.mem_filter.mp hp).2
      simp [hpk] at hfil
    · exact (hnd.sublist ((List.filter_sublist).map _))
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨k, w, rfl, by rw [hD', if_pos rfl]⟩
    · obtain ⟨hpj, hfil⟩ := List.mem_filter.mp hp
      obtain ⟨r, v, rfl, hDr⟩ := hin p hpj
      have hrk : r ≠ k := by
        intro e
        subst e
        simp at hfil
      exact ⟨r, v, rfl, by rw [hD', if_neg hrk]; exact hDr⟩
  · intro r v hDr
    rw [hD'] at hDr
    by_cases hrk : r = k
    · rw [if_pos hrk] at hDr
      cases hDr
      rw [hrk]
      exact List.mem_cons_self
    · rw [if_neg hrk] at hDr
      refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hout r v hDr, ?_⟩)
      have hne : ¬ (aRaiz r == aRaiz k) = true := fun h => hrk ((aRaiz_beq r k).mp h)
      simpa using hne

/- ====================================================================
   Lo que el modelo hace con un voto que ya paso las guardas, hasta la
   decision de los dos tercios.
   ==================================================================== -/

/-- Sin participantes, el modelo rechaza. -/
theorem cola_sin_participantes (vc : ℕ) (rootSlot : LeanSpec.Root → Option ℕ)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation) (bits : List Bool)
    (hb : att.aggregationBits = bits.toArray) (hno : true ∉ bits) :
    cola vc rootSlot acc att = .error .emptyAggregationBits := by
  unfold cola
  simp [hb, (indices_vacio bits).mpr hno]

/-- Con un participante que no es validador, el modelo rechaza. -/
theorem cola_bit_fuera (vc : ℕ) (rootSlot : LeanSpec.Root → Option ℕ)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation) (bits : List Bool)
    (hb : att.aggregationBits = bits.toArray) (hsi : true ∈ bits)
    (ix : ℕ) (h1 : vc ≤ ix) (h2 : bits[ix]? = some true) :
    cola vc rootSlot acc att = .error .validatorIndexOutOfRange := by
  have hne : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices
      bits.toArray).isEmpty = true := fun h => (indices_vacio bits).mp h hsi
  have hfu := (indices_fuera bits vc).mpr ⟨ix, h1, h2⟩
  unfold cola
  simp only [hb]
  rw [if_neg hne, if_pos hfu]

open Classical in
/-- Sin llegar a los dos tercios, el modelo guarda los votos sumados: su
    diccionario pasa a representar al nuestro despues del voto. -/
theorem cola_suma (vc : Std.Usize) (rootSlot : LeanSpec.Root → Option ℕ)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation) (bits : List Bool)
    (d : tipos.AttestationData) (D D' : Dic)
    (hb : att.aggregationBits = bits.toArray) (hd : att.data = aDatos d)
    (hsi : true ∈ bits) (hdentro : ∀ k, vc.val ≤ k → bits[k]? ≠ some true)
    (hrep : Rep D acc.justifications)
    (hD' : ∀ r, D' r = if r = d.target.root then some (votosNuevos D vc d bits) else D r)
    (hmenos : 3 * (votosNuevos D vc d bits).count true < 2 * vc.val) :
    ∃ js', cola vc.val rootSlot acc att = .ok { acc with justifications := js' } ∧
      Rep D' js' := by
  have hne : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices
      bits.toArray).isEmpty = true := fun h => (indices_vacio bits).mp h hsi
  have hnf : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray).any
      (fun i => decide (vc.val ≤ i)) = true := fun h => by
    obtain ⟨k, k1, k2⟩ := (indices_fuera bits vc.val).mp h
    exact hdentro k k1 k2
  have hlk := rep_buscar hrep d.target.root
  have hv0 : (LeanSpec.Forks.Lstar.State.lookupVotes acc.justifications
      (aRaiz d.target.root)).getD (Array.replicate vc.val false) =
      ((D d.target.root).getD (List.replicate vc.val false)).toArray := by
    rw [hlk]
    cases D d.target.root <;> simp
  refine ⟨LeanSpec.Forks.Lstar.State.insertVotes acc.justifications (aRaiz d.target.root)
    (votosNuevos D vc d bits).toArray, ?_, rep_insertar hrep _ _ hD'⟩
  unfold cola
  simp only [hb, hd, aDatos, aCheckpoint]
  rw [if_neg hne, if_neg hnf, hv0, sumar_modelo, contar_modelo]
  have hm : 3 * (agregar ((D d.target.root).getD (List.replicate vc.val false)) bits).count
      true < 2 * vc.val := hmenos
  rw [if_pos hm]
  rfl

/- ====================================================================
   Tres casos de `PasoD`, en el modelo.
   ==================================================================== -/

/-- El caso `sin_participantes`: el modelo rechaza el bloque. -/
theorem paso_sin_participantes_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : ℕ) (rootSlot : LeanSpec.Root → Option ℕ) (bits : List Bool)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d)
    (hb : att.aggregationBits = bits.toArray) (hno : true ∉ bits) :
    LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att =
      .error .emptyAggregationBits := by
  rw [voto_cuenta_modelo h64 st d acc hist att vc rootSlot hl hcota hc]
  exact cola_sin_participantes vc rootSlot acc att bits hb hno

/-- El caso `bit_fuera`: el modelo rechaza el bloque. -/
theorem paso_bit_fuera_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : ℕ) (rootSlot : LeanSpec.Root → Option ℕ) (bits : List Bool)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d)
    (hb : att.aggregationBits = bits.toArray) (hsi : true ∈ bits)
    (ix : ℕ) (h1 : vc ≤ ix) (h2 : bits[ix]? = some true) :
    LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att =
      .error .validatorIndexOutOfRange := by
  rw [voto_cuenta_modelo h64 st d acc hist att vc rootSlot hl hcota hc]
  exact cola_bit_fuera vc rootSlot acc att bits hb hsi ix h1 h2

open Classical in
/-- El caso `suma`: el modelo acepta el voto, no toca nada mas que su
    diccionario, y ese diccionario pasa a representar al nuestro despues
    del voto. -/
theorem paso_suma_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc) (hist : Array LeanSpec.Root)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : Std.Usize) (rootSlot : LeanSpec.Root → Option ℕ) (bits : List Bool)
    (D D' : Dic)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d)
    (hb : att.aggregationBits = bits.toArray) (hsi : true ∈ bits)
    (hdentro : ∀ k, vc.val ≤ k → bits[k]? ≠ some true)
    (hrep : Rep D acc.justifications)
    (hD' : ∀ r, D' r = if r = d.target.root then some (votosNuevos D vc d bits) else D r)
    (hmenos : 3 * (votosNuevos D vc d bits).count true < 2 * vc.val) :
    ∃ js', LeanSpec.Forks.Lstar.State.processAttestation vc.val hist rootSlot acc att =
        .ok { acc with justifications := js' } ∧
      Rep D' js' := by
  rw [voto_cuenta_modelo h64 st d acc hist att vc.val rootSlot hl hcota hc]
  exact cola_suma vc rootSlot acc att bits d D D' hb hl.2.2.2 hsi hdentro hrep hD' hmenos

end MOD

/- ===========================================================================
   Teorema 50 — justificar sin finalizar, contra el modelo, y el empate

   Cuarto tramo del puente: el caso `justifica` de `PasoD`. Se llega a los
   dos tercios, el target queda justificado y su raiz sale del diccionario.

   Que se prueba:

   - `sin_justificable_modelo`: "no hay slot justificable entre el source y
     el target" del modelo es lo que dice el crate, por debajo de `2 ^ 62`.
   - `rep_borrar`: sacar una raiz del diccionario del modelo es sacarla del
     nuestro.
   - `Acum st D acc`: el acumulador del modelo corresponde al estado `st` y
     al diccionario `D`. La misma ventana, los mismos dos checkpoints, y un
     diccionario que representa a `D`.
   - `justificar_modelo`: `applyJustification` del modelo deja un acumulador
     que corresponde al estado que deja el crate. `paso_justifica_modelo`:
     lo mismo desde `processAttestation`.
   - `sin_empate`: si el justificado vigente esta marcado como justificado,
     un voto que cuenta no puede tener el target en su mismo slot.

   EL EMPATE. Al justificar, el modelo se queda con el target solo si su
   slot es MAYOR que el del justificado vigente; el crate, si es mayor O
   IGUAL. Con los dos slots iguales dejan checkpoints distintos. Por eso
   `justificar_modelo` pide `hempate`: que los slots sean distintos. Sin esa
   hipotesis el enunciado es falso. `sin_empate` dice de donde sale: de un
   invariante, que el slot del justificado vigente este marcado en la
   ventana. Ese invariante esta demostrado en `ProofObligations.lean`,
   teorema 51 (`JB.alcanzable_just`, `JB.corre_conserva`): vale en todo
   estado alcanzable desde el genesis y a lo largo del lazo.

   Lo que NO esta: el caso `finaliza`, que esta en el teorema 52, y las dos
   puntas.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   La condicion de finalizacion, y sacar una raiz.
   ==================================================================== -/

/-- Por debajo de `2 ^ 62`, la regla del modelo sobre una distancia es
    `Regla`. -/
theorem regla_delta (δ : ℕ) (h : δ < 2 ^ 62) :
    LeanSpec.Slot.justifiableDelta δ = true ↔ Regla δ := by
  rw [LeanSpec.Slot.justifiableDelta_iff]
  unfold Regla
  constructor
  · rintro (h1 | h1 | h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h, h1⟩)
  · rintro (h1 | h1 | ⟨-, h1⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

/-- "No hay slot justificable entre el source y el target", en el modelo, es
    lo que dice el crate. -/
theorem sin_justificable_modelo (f src tgt : ℕ) (hc : tgt - f < 2 ^ 62) :
    LeanSpec.Forks.Lstar.State.noJustifiableBetween f src tgt = true ↔
      ¬ HayJustificable (src + 1) tgt f := by
  unfold LeanSpec.Forks.Lstar.State.noJustifiableBetween HayJustificable
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · rintro hall ⟨slot, h1, h2, h3, h4⟩
    have hk := hall (slot - src - 1) (by omega)
    have e : src + 1 + (slot - src - 1) = slot := by omega
    simp only [e] at hk
    rw [if_neg (by omega)] at hk
    have hj := (regla_delta (slot - f) (by omega)).mpr h4
    rw [hj] at hk
    cases hk
  · intro hno k hk
    by_cases hlt : src + 1 + k < f
    · simp [hlt]
    · simp only [hlt, if_false, Bool.not_eq_true']
      cases hj : LeanSpec.Slot.justifiableDelta (src + 1 + k - f) with
      | false => rfl
      | true =>
        exact absurd ⟨src + 1 + k, by omega, by omega, by omega,
          (regla_delta _ (by omega)).mp hj⟩ hno

open Classical in
/-- Sacar una raiz del diccionario del modelo: representa al nuestro sin
    esa raiz. -/
theorem rep_borrar {D D' : Dic} {js : List (LeanSpec.Root × Array Bool)}
    (h : Rep D js) (k : tipos.H256)
    (hD' : ∀ r, D' r = if r = k then none else D r) :
    Rep D' (LeanSpec.Forks.Lstar.State.eraseVotes js (aRaiz k)) := by
  obtain ⟨hnd, hin, hout⟩ := h
  unfold LeanSpec.Forks.Lstar.State.eraseVotes
  refine ⟨hnd.sublist ((List.filter_sublist).map _), ?_, ?_⟩
  · intro p hp
    obtain ⟨hpj, hfil⟩ := List.mem_filter.mp hp
    obtain ⟨r, v, rfl, hDr⟩ := hin p hpj
    have hrk : r ≠ k := by
      intro e
      subst e
      simp at hfil
    exact ⟨r, v, rfl, by rw [hD', if_neg hrk]; exact hDr⟩
  · intro r v hDr
    rw [hD'] at hDr
    by_cases hrk : r = k
    · rw [if_pos hrk] at hDr
      cases hDr
    · rw [if_neg hrk] at hDr
      refine List.mem_filter.mpr ⟨hout r v hDr, ?_⟩
      have hne : ¬ (aRaiz r == aRaiz k) = true := fun h => hrk ((aRaiz_beq r k).mp h)
      simpa using hne

/- ====================================================================
   El acumulador del modelo y el estado del crate.
   ==================================================================== -/

/-- El acumulador del modelo corresponde al estado `st` y al diccionario
    `D`: la misma ventana, los mismos dos checkpoints, y un diccionario que
    representa a `D`. -/
def Acum (st : tipos.State) (D : Dic) (acc : LeanSpec.Forks.Lstar.State.JFAcc) : Prop :=
  acc.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  acc.latestFinalized = aCheckpoint st.latest_finalized ∧
  acc.latestJustified = aCheckpoint st.latest_justified ∧
  Rep D acc.justifications

theorem acum_enlazado {st : tipos.State} {D : Dic}
    {acc : LeanSpec.Forks.Lstar.State.JFAcc} (h : Acum st D acc)
    (d : tipos.AttestationData) (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (hd : att.data = aDatos d) :
    Enlazado st d acc (aHist st.historical_block_hashes.items.val) att :=
  ⟨h.1, by rw [h.2.1]; rfl, rfl, hd⟩

/-- Con un voto que cuenta, el slot del target no es el del justificado
    vigente, si el justificado vigente esta marcado como justificado. -/
theorem sin_empate (st : tipos.State) (d : tipos.AttestationData)
    (hj : Justificado st st.latest_justified.slot.val) (hc : VotoCuenta st d) :
    st.latest_justified.slot.val ≠ d.target.slot.val := by
  intro e
  obtain ⟨g1, g2⟩ := hc.2.1
  rw [e] at hj
  rcases hj with h | h
  · omega
  · rw [g2] at h
    cases h

open Classical in
/-- Justificar sin finalizar, en el modelo: `applyJustification` deja un
    acumulador que corresponde al estado que deja el crate. Pide que no
    haya empate de slots entre el target y el justificado vigente. -/
theorem justificar_modelo (st : tipos.State) (d : tipos.AttestationData)
    (D D' : Dic) (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (rootSlot : LeanSpec.Root → Option ℕ) (sb : ssz.SszBitlist 262144#usize)
    (hacc : Acum st D acc) (hc : VotoCuenta st d)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hbit : sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true)
    (hD' : ∀ r, D' r = if r = d.target.root then none else D r)
    (hnf : ¬ Finaliza (conJustificado st d sb) d.source d.target)
    (hempate : st.latest_justified.slot.val ≠ d.target.slot.val) :
    Acum (conJustificado st d sb) D'
      (LeanSpec.Forks.Lstar.State.applyJustification rootSlot acc
        (aCheckpoint d.source) (aCheckpoint d.target)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hacc
  unfold LeanSpec.Forks.Lstar.State.applyJustification
  simp only [a1, a2, a3, aCheckpoint]
  have hft : st.latest_finalized.slot.val < d.target.slot.val := hc.2.1.1
  have hcond : ¬ (aSlot st.latest_finalized.slot < aSlot d.source.slot ∧
      LeanSpec.Forks.Lstar.State.noJustifiableBetween
        (UInt64.toNat (aSlot st.latest_finalized.slot))
        (UInt64.toNat (aSlot d.source.slot)) (UInt64.toNat (aSlot d.target.slot)) = true) := by
    rintro ⟨h1, h2⟩
    rw [aSlot_toNat, aSlot_toNat, aSlot_toNat] at h2
    exact hnf ⟨(aSlot_lt _ _).mp h1, (sin_justificable_modelo _ _ _ hcota).mp h2⟩
  rw [if_neg hcond]
  have hidx : (aSlot st.latest_finalized.slot).justifiedIndexAfter (aSlot d.target.slot) =
      some (d.target.slot.val - st.latest_finalized.slot.val - 1) := by
    rw [indice_modelo, if_neg (by omega)]
  refine ⟨?_, rfl, ?_, rep_borrar a4 d.target.root hD'⟩
  · simp only [hidx]
    apply Array.ext'
    simp [conJustificado, hbit]
  · have e : (conJustificado st d sb).latest_justified = elegido st d.target := rfl
    rw [e]
    unfold elegido aCheckpoint
    by_cases hlt : st.latest_justified.slot.val < d.target.slot.val
    · have h1 : aSlot st.latest_justified.slot < aSlot d.target.slot := (aSlot_lt _ _).mpr hlt
      have h2 : d.target.slot ≥ st.latest_justified.slot := by scalar_tac
      simp only [h1, h2, if_true]
    · have hgt : d.target.slot.val < st.latest_justified.slot.val := by omega
      have h1 : ¬ aSlot st.latest_justified.slot < aSlot d.target.slot :=
        fun h => hlt ((aSlot_lt _ _).mp h)
      have h2 : ¬ d.target.slot ≥ st.latest_justified.slot := by scalar_tac
      simp only [h1, h2, if_false]

open Classical in
/-- El caso `justifica` de `PasoD`, en el modelo: acepta el voto y deja un
    acumulador que corresponde al estado y al diccionario que deja el crate.
    Pide que no haya empate de slots. -/
theorem paso_justifica_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : Std.Usize) (rootSlot : LeanSpec.Root → Option ℕ) (bits : List Bool)
    (D D' : Dic) (sb : ssz.SszBitlist 262144#usize)
    (hacc : Acum st D acc) (hd : att.data = aDatos d)
    (hb : att.aggregationBits = bits.toArray)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d) (hsi : true ∈ bits)
    (hdentro : ∀ k, vc.val ≤ k → bits[k]? ≠ some true)
    (hmas : 2 * vc.val ≤ 3 * (votosNuevos D vc d bits).count true)
    (hbit : sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true)
    (hD' : ∀ r, D' r = if r = d.target.root then none else D r)
    (hnf : ¬ Finaliza (conJustificado st d sb) d.source d.target)
    (hempate : st.latest_justified.slot.val ≠ d.target.slot.val) :
    ∃ acc', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .ok acc' ∧
      Acum (conJustificado st d sb) D' acc' := by
  have hl := acum_enlazado hacc d att hd
  rw [voto_cuenta_modelo h64 st d acc _ att vc.val rootSlot hl hcota hc]
  have hne : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices
      bits.toArray).isEmpty = true := fun h => (indices_vacio bits).mp h hsi
  have hnf' : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray).any
      (fun i => decide (vc.val ≤ i)) = true := fun h => by
    obtain ⟨k, k1, k2⟩ := (indices_fuera bits vc.val).mp h
    exact hdentro k k1 k2
  have hlk := rep_buscar hacc.2.2.2 d.target.root
  have hv0 : (LeanSpec.Forks.Lstar.State.lookupVotes acc.justifications
      (aRaiz d.target.root)).getD (Array.replicate vc.val false) =
      ((D d.target.root).getD (List.replicate vc.val false)).toArray := by
    rw [hlk]
    cases D d.target.root <;> simp
  refine ⟨LeanSpec.Forks.Lstar.State.applyJustification rootSlot acc
    (aCheckpoint d.source) (aCheckpoint d.target), ?_,
    justificar_modelo st d D D' acc rootSlot sb hacc hc hcota hbit hD' hnf hempate⟩
  unfold cola
  simp only [hb, hd, aDatos, aCheckpoint]
  rw [if_neg hne, if_neg hnf', hv0, sumar_modelo, contar_modelo]
  have hm : ¬ 3 * (agregar ((D d.target.root).getD (List.replicate vc.val false)) bits).count
      true < 2 * vc.val := Nat.not_lt.mpr hmas
  rw [if_neg hm]

end MOD

/- ===========================================================================
   Teorema 52 — finalizar, y los ocho casos del paso juntos, contra el modelo

   Quinto tramo del puente. El caso `finaliza` de `PasoD`, que era el ultimo,
   y con el un solo enunciado para una attestation.

   Que se prueba:

   - `rootToSlot_exacta`: `rootToSlot` del modelo da el ULTIMO slot desde
     `start` donde la raiz aparece en el historial, o nada.
   - `queda_modelo`: el criterio con que el modelo deja una raiz tras
     finalizar es `QuedaPura` del teorema 46: aparece en un slot posterior
     al finalizado del estado inicial y al slot que se finaliza.
   - `rep_filtrar`: quedarse con las entradas del diccionario del modelo que
     cumplen un criterio es quedarse con las del nuestro.
   - `finalizar_modelo` y `paso_finaliza_modelo`: en el caso `finaliza`, el
     modelo deja lo que deja el crate: el source finalizado, la ventana
     corrida, y el diccionario filtrado.
   - `paso_modelo`: los ocho casos juntos. Si el paso del crate no anota
     error, `processAttestation` del modelo acepta y deja un acumulador que
     corresponde a lo que deja el crate. Si anota un error, el modelo
     rechaza.

   `Raices rootSlot rts` dice que la funcion `rootSlot` del modelo y el mapa
   `rts` del crate deciden lo mismo sobre que raices quedan.

   Hipotesis de `paso_modelo`: `usize` de 64 bits; la distancia del target
   al finalizado menor que `2 ^ 62`; y `JB.JustBien`, que descarga el empate
   y vale en todo estado alcanzable (teorema 51).

   Lo que NO esta: las dos puntas (armar el diccionario desde el estado y
   serializar) y el lazo entero. `paso_modelo` habla de UNA attestation.
   Los errores no se comparan: se dice que el modelo rechaza, no con que.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   Que raices sobreviven a una finalizacion, en el modelo.
   ==================================================================== -/

/-- Lo que `rootToSlot` lleva encontrado despues de mirar los slots de `a`
    a `i`: nada si la raiz no aparecio, o el ultimo slot donde aparecio. -/
def VistoN (hist : List tipos.H256) (a i : ℕ) (r : tipos.H256) (o : Option ℕ) : Prop :=
  match o with
  | none => ∀ s, a ≤ s → s < i → hist[s]? ≠ some r
  | some v => a ≤ v ∧ v < i ∧ hist[v]? = some r ∧
      ∀ s, a ≤ s → s < i → hist[s]? = some r → s ≤ v

theorem rootToSlot_visto (hist : List tipos.H256) (start : ℕ) (r : tipos.H256) (n : ℕ)
    (hn : start + n ≤ hist.length) :
    VistoN hist start (start + n) r
      ((List.range n).foldl
        (fun acc k => if (aHist hist)[start + k]! == aRaiz r then some (start + k) else acc)
        none) := by
  induction n with
  | zero =>
    intro s h1 h2
    omega
  | succ n ih =>
    have ih' := ih (by omega)
    have hlt : start + n < hist.length := by omega
    have hg : (aHist hist)[start + n]! = aRaiz hist[start + n] := by
      simp [aHist, hlt]
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, hg]
    by_cases he : hist[start + n] = r
    · rw [if_pos ((aRaiz_beq _ _).mpr he)]
      refine ⟨by omega, by omega, ?_, fun s _ h2 _ => by omega⟩
      rw [List.getElem?_eq_getElem hlt, he]
    · rw [if_neg (fun h => he ((aRaiz_beq _ _).mp h))]
      have hno : hist[start + n]? ≠ some r := by
        rw [List.getElem?_eq_getElem hlt]
        intro h
        exact he (Option.some.inj h)
      generalize (List.range n).foldl
        (fun acc k => if (aHist hist)[start + k]! == aRaiz r then some (start + k) else acc)
        none = o at ih' ⊢
      cases o with
      | none =>
        intro s h1 h2
        by_cases hs : s < start + n
        · exact ih' s h1 hs
        · have e : s = start + n := by omega
          rw [e]
          exact hno
      | some v =>
        obtain ⟨g1, g2, g3, g4⟩ := ih'
        refine ⟨g1, by omega, g3, fun s h1 h2 hs => ?_⟩
        by_cases hsn : s < start + n
        · exact g4 s h1 hsn hs
        · have e : s = start + n := by omega
          rw [e] at hs
          exact absurd hs hno

/-- `rootToSlot` del modelo, exacto: el ULTIMO slot desde `start` donde la
    raiz aparece en el historial, o nada si no aparece. -/
theorem rootToSlot_exacta (hist : List tipos.H256) (start : ℕ) (r : tipos.H256) :
    match LeanSpec.Forks.Lstar.State.rootToSlot (aHist hist) start (aRaiz r) with
    | none => ∀ s, start ≤ s → hist[s]? ≠ some r
    | some v => start ≤ v ∧ hist[v]? = some r ∧
        ∀ s, start ≤ s → hist[s]? = some r → s ≤ v := by
  have hsz : (aHist hist).size = hist.length := by simp [aHist]
  unfold LeanSpec.Forks.Lstar.State.rootToSlot
  rw [hsz]
  by_cases hle : start ≤ hist.length
  · have hv := rootToSlot_visto hist start r (hist.length - start) (by omega)
    have e : start + (hist.length - start) = hist.length := by omega
    rw [e] at hv
    generalize (List.range (hist.length - start)).foldl
      (fun acc k => if (aHist hist)[start + k]! == aRaiz r then some (start + k) else acc)
      none = o at hv ⊢
    cases o with
    | none =>
      intro s h1
      by_cases hs : s < hist.length
      · exact hv s h1 hs
      · rw [List.getElem?_eq_none (by omega)]
        simp
    | some v =>
      obtain ⟨g1, g2, g3, g4⟩ := hv
      refine ⟨g1, g3, fun s h1 hs => ?_⟩
      exact g4 s h1 (List.getElem?_eq_some_iff.mp hs).1 hs
  · have e : hist.length - start = 0 := by omega
    rw [e]
    intro s h1
    rw [List.getElem?_eq_none (by omega)]
    simp

/-- El criterio con que el modelo deja una raiz tras finalizar el slot
    `fs`, dicho sobre el historial: aparece en un slot posterior a `f0` y a
    `fs`. Es `QuedaPura` del teorema 46. -/
theorem queda_modelo (hist : List tipos.H256) (f0 fs : ℕ) (r : tipos.H256) :
    (match LeanSpec.Forks.Lstar.State.rootToSlot (aHist hist) (f0 + 1) (aRaiz r) with
     | some sl => decide (fs < sl)
     | none => false) = true ↔
      ∃ s, f0 < s ∧ fs < s ∧ hist[s]? = some r := by
  have h := rootToSlot_exacta hist (f0 + 1) r
  generalize LeanSpec.Forks.Lstar.State.rootToSlot (aHist hist) (f0 + 1) (aRaiz r) = o at h ⊢
  cases o with
  | none =>
    constructor
    · intro hx
      cases hx
    · rintro ⟨s, h1, -, h3⟩
      exact absurd h3 (h s (by omega))
  | some v =>
    obtain ⟨g1, g2, g3⟩ := h
    constructor
    · intro hx
      exact ⟨v, by omega, of_decide_eq_true hx, g2⟩
    · rintro ⟨s, h1, h2, h3⟩
      have := g3 s (by omega) h3
      exact decide_eq_true (by omega)

open Classical in
/-- Quedarse con las entradas del diccionario del modelo que cumplen un
    criterio sobre la raiz. -/
theorem rep_filtrar {D D' : Dic} {js : List (LeanSpec.Root × Array Bool)}
    (h : Rep D js) (P : tipos.H256 → Prop) (pm : LeanSpec.Root → Bool)
    (hpm : ∀ r, pm (aRaiz r) = true ↔ P r)
    (hD' : ∀ r, D' r = if P r then D r else none) :
    Rep D' (js.filter (fun p => pm p.1)) := by
  obtain ⟨hnd, hin, hout⟩ := h
  refine ⟨hnd.sublist ((List.filter_sublist).map _), ?_, ?_⟩
  · intro p hp
    obtain ⟨hpj, hfil⟩ := List.mem_filter.mp hp
    obtain ⟨r, v, rfl, hDr⟩ := hin p hpj
    exact ⟨r, v, rfl, by rw [hD', if_pos ((hpm r).mp hfil)]; exact hDr⟩
  · intro r v hDr
    rw [hD'] at hDr
    by_cases hP : P r
    · rw [if_pos hP] at hDr
      exact List.mem_filter.mpr ⟨hout r v hDr, (hpm r).mpr hP⟩
    · rw [if_neg hP] at hDr
      cases hDr

/-- La funcion `rootSlot` del modelo y el mapa `rts` del crate deciden lo
    mismo sobre que raices quedan despues de finalizar un slot. -/
def Raices (rootSlot : LeanSpec.Root → Option ℕ)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) : Prop :=
  ∀ (fs : Std.U64) (r : tipos.H256),
    (match rootSlot (aRaiz r) with
     | some sl => decide (fs.val < sl)
     | none => false) = true ↔ quedaB rts fs r = true

/- ====================================================================
   Justificar y finalizar, en el modelo.
   ==================================================================== -/

open Classical in
/-- Justificar y finalizar, en el modelo: `applyJustification` deja un
    acumulador que corresponde al estado y al diccionario que deja el
    crate. -/
theorem finalizar_modelo (st st4 : tipos.State) (d : tipos.AttestationData)
    (D D' : Dic) (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (rootSlot : LeanSpec.Root → Option ℕ)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (sb : ssz.SszBitlist 262144#usize)
    (hacc : Acum st D acc) (hc : VotoCuenta st d)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hbit : sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true)
    (hf : Finaliza (conJustificado st d sb) d.source d.target)
    (h4 : st4 = { conJustificado st d sb with latest_finalized := d.source,
                                              justified_slots := st4.justified_slots })
    (hb4 : st4.justified_slots.bits.val = sb.bits.val.drop
      (d.source.slot.val - st.latest_finalized.slot.val))
    (hD' : ∀ r, D' r = if r = d.target.root then none
                       else if quedaB rts d.source.slot r = true then D r else none)
    (hrs : Raices rootSlot rts)
    (hempate : st.latest_justified.slot.val ≠ d.target.slot.val) :
    Acum st4 D'
      (LeanSpec.Forks.Lstar.State.applyJustification rootSlot acc
        (aCheckpoint d.source) (aCheckpoint d.target)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hacc
  have hft : st.latest_finalized.slot.val < d.target.slot.val := hc.2.1.1
  have e4j : st4.latest_justified = elegido st d.target := by
    rw [h4]
    rfl
  have e4f : st4.latest_finalized = d.source := by
    rw [h4]
  -- `h4` nombra a `st4` de los dos lados: `scalar_tac` se pierde con ella.
  clear h4
  unfold LeanSpec.Forks.Lstar.State.applyJustification
  simp only [a1, a2, a3, aCheckpoint]
  have hcond : aSlot st.latest_finalized.slot < aSlot d.source.slot ∧
      LeanSpec.Forks.Lstar.State.noJustifiableBetween
        (UInt64.toNat (aSlot st.latest_finalized.slot))
        (UInt64.toNat (aSlot d.source.slot)) (UInt64.toNat (aSlot d.target.slot)) = true := by
    refine ⟨(aSlot_lt _ _).mpr hf.1, ?_⟩
    rw [aSlot_toNat, aSlot_toNat, aSlot_toNat]
    exact (sin_justificable_modelo _ _ _ hcota).mpr hf.2
  rw [if_pos hcond]
  have hidx : (aSlot st.latest_finalized.slot).justifiedIndexAfter (aSlot d.target.slot) =
      some (d.target.slot.val - st.latest_finalized.slot.val - 1) := by
    rw [indice_modelo, if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hidx]
    apply Array.ext'
    simp [hb4, hbit, aSlot_toNat]
  · rw [e4f]
    rfl
  · rw [e4j]
    unfold elegido aCheckpoint
    by_cases hlt : st.latest_justified.slot.val < d.target.slot.val
    · have h1 : aSlot st.latest_justified.slot < aSlot d.target.slot := (aSlot_lt _ _).mpr hlt
      have h2 : d.target.slot ≥ st.latest_justified.slot := by scalar_tac
      rw [if_pos h1, if_pos h2]
    · have hgt : d.target.slot.val < st.latest_justified.slot.val := by omega
      have h1 : ¬ aSlot st.latest_justified.slot < aSlot d.target.slot :=
        fun h => hlt ((aSlot_lt _ _).mp h)
      have h2 : ¬ d.target.slot ≥ st.latest_justified.slot := by scalar_tac
      rw [if_neg h1, if_neg h2]
  · have hr1 := rep_borrar (D' := fun r => if r = d.target.root then none else D r)
      a4 d.target.root (fun _ => rfl)
    refine rep_filtrar hr1 (fun r => quedaB rts d.source.slot r = true)
      (fun x => match rootSlot x with
        | some sl => decide (UInt64.toNat (aSlot d.source.slot) < sl)
        | none => false)
      (fun r => by rw [aSlot_toNat]; exact hrs d.source.slot r) ?_
    intro r
    rw [hD' r]
    by_cases hrk : r = d.target.root
    · rw [if_pos hrk]
      simp [hrk]
    · rw [if_neg hrk]
      simp [hrk]

open Classical in
/-- El caso `finaliza` de `PasoD`, en el modelo. -/
theorem paso_finaliza_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st4 : tipos.State) (d : tipos.AttestationData)
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (vc : Std.Usize) (rootSlot : LeanSpec.Root → Option ℕ)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (bits : List Bool) (D D' : Dic) (sb : ssz.SszBitlist 262144#usize)
    (hacc : Acum st D acc) (hd : att.data = aDatos d)
    (hb : att.aggregationBits = bits.toArray)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d) (hsi : true ∈ bits)
    (hdentro : ∀ k, vc.val ≤ k → bits[k]? ≠ some true)
    (hmas : 2 * vc.val ≤ 3 * (votosNuevos D vc d bits).count true)
    (hbit : sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true)
    (hf : Finaliza (conJustificado st d sb) d.source d.target)
    (h4 : st4 = { conJustificado st d sb with latest_finalized := d.source,
                                              justified_slots := st4.justified_slots })
    (hb4 : st4.justified_slots.bits.val = sb.bits.val.drop
      (d.source.slot.val - st.latest_finalized.slot.val))
    (hD' : ∀ r, D' r = if r = d.target.root then none
                       else if quedaB rts d.source.slot r = true then D r else none)
    (hrs : Raices rootSlot rts)
    (hempate : st.latest_justified.slot.val ≠ d.target.slot.val) :
    ∃ acc', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .ok acc' ∧
      Acum st4 D' acc' := by
  have hl := acum_enlazado hacc d att hd
  rw [voto_cuenta_modelo h64 st d acc _ att vc.val rootSlot hl hcota hc]
  have hne : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices
      bits.toArray).isEmpty = true := fun h => (indices_vacio bits).mp h hsi
  have hnf' : ¬ (LeanSpec.Forks.Lstar.AggregationBits.toValidatorIndices bits.toArray).any
      (fun i => decide (vc.val ≤ i)) = true := fun h => by
    obtain ⟨k, k1, k2⟩ := (indices_fuera bits vc.val).mp h
    exact hdentro k k1 k2
  have hlk := rep_buscar hacc.2.2.2 d.target.root
  have hv0 : (LeanSpec.Forks.Lstar.State.lookupVotes acc.justifications
      (aRaiz d.target.root)).getD (Array.replicate vc.val false) =
      ((D d.target.root).getD (List.replicate vc.val false)).toArray := by
    rw [hlk]
    cases D d.target.root <;> simp
  refine ⟨LeanSpec.Forks.Lstar.State.applyJustification rootSlot acc
    (aCheckpoint d.source) (aCheckpoint d.target), ?_,
    finalizar_modelo st st4 d D D' acc rootSlot rts sb hacc hc hcota hbit hf h4 hb4 hD'
      hrs hempate⟩
  unfold cola
  simp only [hb, hd, aDatos, aCheckpoint]
  rw [if_neg hne, if_neg hnf', hv0, sumar_modelo, contar_modelo]
  have hm : ¬ 3 * (agregar ((D d.target.root).getD (List.replicate vc.val false)) bits).count
      true < 2 * vc.val := Nat.not_lt.mpr hmas
  rw [if_neg hm]

/- ====================================================================
   Los ocho casos juntos: una attestation, en el crate y en el modelo.
   ==================================================================== -/

open Classical in
/-- Una attestation, en el crate y en el modelo. Si el paso del crate
    (`PasoD`) no anota error, `processAttestation` del modelo acepta y deja
    un acumulador que corresponde a lo que deja el crate. Si anota un
    error, el modelo rechaza. -/
theorem paso_modelo (h64 : UScalarTy.Usize.numBits = 64)
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {D D' : Dic} {f' : core.option.Option stf.Error}
    (h : PasoD rts vc d bits (st, D, none) (st', D', f'))
    (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (att : LeanSpec.Forks.Lstar.AggregatedAttestation)
    (rootSlot : LeanSpec.Root → Option ℕ)
    (hacc : Acum st D acc) (hd : att.data = aDatos d)
    (hb : att.aggregationBits = bits.toArray)
    (hrs : Raices rootSlot rts)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hj : JB.JustBien st) :
    (f' = none → ∃ acc', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .ok acc' ∧
        Acum st' D' acc') ∧
    (∀ e, f' = some e → ∃ e', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .error e') := by
  have hl := acum_enlazado hacc d att hd
  cases h with
  | descartado _ _ h1 h2 =>
    exact ⟨fun _ => ⟨acc, voto_descartado_modelo h64 st d acc _ att vc.val rootSlot hl
      hcota h1 h2, hacc⟩, fun e he => by cases he⟩
  | invalida _ _ e he =>
    exact ⟨fun h => (by cases h), fun _ _ => voto_invalida_modelo st d acc _ att vc.val
      rootSlot hl (UNI.error_invalida he)⟩
  | sin_participantes _ _ hc hno =>
    exact ⟨fun h => (by cases h), fun _ _ => ⟨_, paso_sin_participantes_modelo h64 st d acc _
      att vc.val rootSlot bits hl hcota hc hb hno⟩⟩
  | bit_fuera _ _ ix hc hsi g1 g2 g3 =>
    exact ⟨fun h => (by cases h), fun _ _ => ⟨_, paso_bit_fuera_modelo h64 st d acc _
      att vc.val rootSlot bits hl hcota hc hb hsi ix.val g1 g2⟩⟩
  | suma _ _ _ hc hsi hdentro hD' hm =>
    obtain ⟨js', k1, k2⟩ := paso_suma_modelo h64 st d acc _ att vc rootSlot bits D D' hl
      hcota hc hb hsi hdentro hacc.2.2.2 hD' hm
    exact ⟨fun _ => ⟨_, k1, hacc.1, hacc.2.1, hacc.2.2.1, k2⟩, fun e he => by cases he⟩
  | justifica _ _ _ sb hc hsi hdentro hm hbit hD' hnf =>
    exact ⟨fun _ => paso_justifica_modelo h64 st d acc att vc rootSlot bits D D' sb hacc
      hd hb hcota hc hsi hdentro hm hbit hD' hnf (sin_empate st d hj hc),
      fun e he => by cases he⟩
  | finaliza _ _ _ _ sb hc hsi hdentro hm hbit hf h4 hb4 hD' =>
    exact ⟨fun _ => paso_finaliza_modelo h64 st _ d acc att vc rootSlot rts bits D D' sb
      hacc hd hb hcota hc hsi hdentro hm hbit hf h4 hb4 hD' hrs (sin_empate st d hj hc),
      fun e he => by cases he⟩

end MOD

/- ===========================================================================
   Teorema 53 — el lazo de attestations entero, contra el modelo

   Sexto tramo del puente. El teorema 52 compara UNA attestation. Aca se
   encadena sobre todas las del bloque.

   Que se prueba:

   - `aAtt` y `aAtts` llevan las attestations del bloque a las del modelo.
     `att_en`: lo que el crate lee de la attestation `i` (sus datos y sus
     bits de participacion) es lo que tiene la del modelo.
   - `paso_historial`: una attestation no toca el historial de hashes. Hace
     falta porque el modelo usa un solo historial para todo el lazo, el del
     estado inicial.
   - `corre_modelo`: correr las primeras `n` attestations en el crate
     (`Corre`, teorema 43) y plegar `processAttestation` del modelo sobre
     las mismas (`foldlM`) dan lo mismo. Si el crate no anoto error, el
     modelo acepta y su acumulador corresponde al estado y al diccionario
     del crate. Si anoto un error, el modelo rechaza.

   Como. Induccion sobre `Corre`. En cada vuelta se llevan cuatro cosas: el
   historial es el del principio; el mapa esta bien formado (`DIC.Bien`); el
   invariante que excluye el empate (`JB.JustBien`); y el resultado del
   plegado del modelo. Con un error ya anotado el crate no hace nada, y el
   `foldlM` del modelo ya habia cortado.

   Hipotesis: `usize` de 64 bits, y que los slots de los targets del bloque
   sean menores que `2 ^ 62`. La segunda es mas simple de decir que la del
   paso, y alcanza: la distancia al finalizado no pasa del slot.

   Lo que NO esta: las dos puntas. `corre_modelo` arranca de un acumulador
   que ya corresponde al estado, y termina en otro; falta armar el primero
   desde el estado (`unpackJustifications`) y escribir el ultimo
   (`mergeSort` y el empaquetado).
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   Las attestations del bloque, como las del modelo.
   ==================================================================== -/

/-- Una attestation agregada del crate, como la del modelo. -/
def aAtt (a : tipos.AggregatedAttestation) : LeanSpec.Forks.Lstar.AggregatedAttestation :=
  { aggregationBits := a.aggregation_bits.bits.val.toArray, data := aDatos a.data }

/-- La lista de attestations del bloque, como la del modelo. -/
def aAtts (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    List LeanSpec.Forks.Lstar.AggregatedAttestation :=
  atts.items.val.map aAtt

/-- Lo que el crate lee de la attestation `i` es lo que tiene la del
    modelo. -/
theorem att_en (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : ℕ)
    (d : tipos.AttestationData) (hi : i < atts.items.val.length)
    (hd : (DAT.datosDe atts)[i]? = some d) :
    (aAtts atts)[i]? = some (aAtt atts.items.val[i]) ∧
    (aAtt atts.items.val[i]).data = aDatos d ∧
    (aAtt atts.items.val[i]).aggregationBits = (bitsDe atts i).toArray := by
  have ha := List.getElem?_eq_getElem hi
  refine ⟨?_, ?_, ?_⟩
  · unfold aAtts
    rw [List.getElem?_map, ha]
    rfl
  · unfold DAT.datosDe at hd
    rw [List.getElem?_map, ha] at hd
    have e : atts.items.val[i].data = d := Option.some.inj hd
    unfold aAtt
    rw [e]
  · unfold bitsDe aAtt
    rw [ha]
    rfl

/-- Una attestation no toca el historial de hashes. -/
theorem paso_historial
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) :
    st'.historical_block_hashes = st.historical_block_hashes := by
  cases h with
  | ya_fallo _ _ e => rfl
  | descartado _ _ h1 h2 => rfl
  | invalida _ _ e he => rfl
  | sin_participantes _ _ hc hno => rfl
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => rfl
  | suma _ _ j1 _ p hc hsi hd he hs hm => rfl
  | justifica _ _ j1 j2 _ p sb hc hsi hd he hs hm hbit hsac hnf => rfl
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd he hs hm hbit hsac hf hfin =>
    rw [hfin.1]
    rfl

/- ====================================================================
   El lazo entero: el `foldlM` del modelo.
   ==================================================================== -/

theorem foldlM_mas_ok {ε α β : Type} (f : β → α → Except ε β) (l : List α) (a : α)
    (init acc : β) (h : l.foldlM f init = .ok acc) :
    (l ++ [a]).foldlM f init = f acc a := by
  rw [List.foldlM_append, h]
  show [a].foldlM f acc = f acc a
  simp

theorem foldlM_mas_error {ε α β : Type} (f : β → α → Except ε β) (l : List α) (a : α)
    (init : β) (e : ε) (h : l.foldlM f init = .error e) :
    (l ++ [a]).foldlM f init = .error e := by
  rw [List.foldlM_append, h]
  rfl

/-- El lazo de attestations, en el crate y en el modelo. Correr las
    primeras `n` attestations en el crate (`Corre`) y plegar
    `processAttestation` sobre las mismas en el modelo dan lo mismo: si el
    crate no anoto error, el modelo acepta y su acumulador corresponde; si
    anoto un error, el modelo rechaza. -/
theorem corre_modelo (h64 : UScalarTy.Usize.numBits = 64)
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s)
    (acc0 : LeanSpec.Forks.Lstar.State.JFAcc) (rootSlot : LeanSpec.Root → Option ℕ)
    (hn : n ≤ atts.items.val.length) (hf0 : s0.2.2 = none)
    (hb0 : Bien s0.2.1) (hacc : Acum s0.1 (dic s0.2.1) acc0)
    (hrs : Raices rootSlot rts) (hj : JB.JustBien s0.1)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62) :
    s.1.historical_block_hashes = s0.1.historical_block_hashes ∧
    Bien s.2.1 ∧ JB.JustBien s.1 ∧
    (s.2.2 = none → ∃ acc,
       ((aAtts atts).take n).foldlM
         (LeanSpec.Forks.Lstar.State.processAttestation vc.val
           (aHist s0.1.historical_block_hashes.items.val) rootSlot) acc0 = .ok acc ∧
       Acum s.1 (dic s.2.1) acc) ∧
    (∀ e, s.2.2 = some e → ∃ e',
       ((aAtts atts).take n).foldlM
         (LeanSpec.Forks.Lstar.State.processAttestation vc.val
           (aHist s0.1.historical_block_hashes.items.val) rootSlot) acc0 = .error e') := by
  induction h with
  | cero =>
    refine ⟨rfl, hb0, hj, fun _ => ⟨acc0, rfl, hacc⟩, fun e he => ?_⟩
    rw [hf0] at he
    cases he
  | mas i d s s' hc hd hp ih =>
    obtain ⟨ihh, ihb, ihj, ihok, iherr⟩ := ih (by omega)
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    simp only at ihh ihb ihj ihok iherr ⊢
    have hi : i < atts.items.val.length := by omega
    obtain ⟨hat, hdat, hbits⟩ := att_en atts i d hi hd
    have htake : (aAtts atts).take (i + 1) =
        (aAtts atts).take i ++ [aAtt atts.items.val[i]] := by
      rw [List.take_add_one, hat]
      rfl
    rw [htake]
    cases f with
    | some e0 =>
      -- ya habia un error anotado: el paso no hace nada, y el modelo ya
      -- habia rechazado
      cases hp
      obtain ⟨e', he'⟩ := iherr e0 rfl
      refine ⟨ihh, ihb, ihj, fun hx => (by cases hx), fun e _ => ⟨e', ?_⟩⟩
      exact foldlM_mas_error _ _ _ _ _ he'
    | none =>
      obtain ⟨acc, hfold, haccS⟩ := ihok rfl
      obtain ⟨hb', hpd⟩ := paso_a_dic hp ihb
      have hc1 : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62 := by
        have := hcota d (List.mem_of_getElem? hd)
        omega
      have hpm := paso_modelo h64 hpd acc (aAtt atts.items.val[i]) rootSlot haccS hdat
        hbits hrs hc1 ihj
      rw [ihh] at hpm
      refine ⟨by rw [paso_historial hp]; exact ihh, hb', JB.paso_conserva hp ihj,
        fun hf' => ?_, fun e he => ?_⟩
      · obtain ⟨acc', h1, h2⟩ := hpm.1 hf'
        exact ⟨acc', by rw [foldlM_mas_ok _ _ _ _ _ hfold]; exact h1, h2⟩
      · obtain ⟨e', h1⟩ := hpm.2 e he
        exact ⟨e', by rw [foldlM_mas_ok _ _ _ _ _ hfold]; exact h1⟩

end MOD

/- ===========================================================================
   Teorema 54 — la primera punta: las guardas previas y el arranque

   Septimo tramo del puente. Lo que el modelo hace ANTES del lazo: cuatro
   guardas, y armar el acumulador y la funcion `rootSlot` con que arranca.

   Que se prueba:

   - `aDatos_beq`: la igualdad de datos de attestation del modelo, sobre
     los datos traducidos, es la igualdad de los datos del crate. El modelo
     solo tiene una igualdad booleana derivada, sin las propiedades que usan
     los lemas de la biblioteca; hubo que probarlas para estos valores.
   - `distintos_modelo`: la cantidad de datos distintos que cuenta el modelo
     (`eraseDups`) es la que cuenta el crate (teorema 40).
   - `tramo_modelo` y `rep_inicial`: el diccionario con que arranca el
     modelo (`unpackJustifications`) representa al que arma el crate desde
     el estado (teorema 45).
   - `Corresponde st s`: el estado del modelo corresponde al del crate en lo
     que mira `process_attestations`.
   - `arranque_modelo`: si el crate pasa sus cuatro guardas, el modelo pasa
     las suyas; el acumulador con que arranca cumple `Acum`; su `rootSlot`
     cumple `Raices`; y lo que calcula es plegar las attestations desde ahi
     y cerrar con `cierre`.

   `cierre` es el final de `processAttestations` del modelo, copiado: el
   ordenamiento de las raices y el empaquetado de los votos.

   Lo que NO esta: la segunda punta. `cierre` todavia no esta comparado con
   lo que escribe `serialize_justifications`. Y por lo tanto falta el
   enunciado sobre la funcion entera. Pide que las raices pendientes no se
   repitan, que vale en todo estado alcanzable.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   La igualdad de datos del modelo, sobre lo que sale de la traduccion.
   ==================================================================== -/

theorem aSlot_beq (a b : Std.U64) : (aSlot a == aSlot b) = true ↔ a = b := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg UInt64.toNat h
    rw [aSlot_toNat, aSlot_toNat] at h1
    exact UScalar.eq_of_val_eq h1
  · intro h
    rw [h]

theorem checkpoint_beq_def (a b : LeanSpec.Forks.Lstar.Checkpoint) :
    (a == b) = (a.root == b.root && a.slot == b.slot) := by
  cases a
  cases b
  rfl

theorem aCheckpoint_beq (a b : tipos.Checkpoint) :
    (aCheckpoint a == aCheckpoint b) = true ↔ a = b := by
  rw [checkpoint_beq_def, Bool.and_eq_true]
  unfold aCheckpoint
  simp only [aRaiz_beq, aSlot_beq]
  constructor
  · rintro ⟨h1, h2⟩
    cases a
    cases b
    simp_all
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

theorem datos_beq_def (a b : LeanSpec.Forks.Lstar.AttestationData) :
    (a == b) = (a.slot == b.slot && (a.head == b.head && (a.target == b.target &&
      a.source == b.source))) := by
  cases a
  cases b
  rfl

/-- La igualdad de datos del modelo, sobre los datos traducidos, es la
    igualdad de los datos del crate. -/
theorem aDatos_beq (a b : tipos.AttestationData) :
    (aDatos a == aDatos b) = true ↔ a = b := by
  rw [datos_beq_def]
  simp only [Bool.and_eq_true]
  unfold aDatos
  simp only [aCheckpoint_beq, aSlot_beq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    cases a
    cases b
    simp_all
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/- ====================================================================
   Cuantos datos distintos, en el modelo.
   ==================================================================== -/

open Classical in
/-- `eraseDups` sobre una lista traducida: queda una lista sin repetidos
    con los mismos elementos, traducida. -/
theorem eraseDups_traducida {α β : Type} [BEq β] (f : α → β)
    (hbeq : ∀ a b, (f a == f b) = true ↔ a = b) :
    ∀ (n : ℕ) (L : List α), L.length ≤ n →
      ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ L) ∧ (L.map f).eraseDups = l.map f := by
  intro n
  induction n with
  | zero =>
    intro L hL
    have e : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e
    exact ⟨[], List.nodup_nil, fun _ => Iff.rfl, rfl⟩
  | succ n ih =>
    intro L hL
    cases L with
    | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl, rfl⟩
    | cons a rest =>
      have hfil : (rest.map f).filter (fun b => !b == f a) =
          (rest.filter (fun x => decide (x ≠ a))).map f := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro x _
        by_cases hx : x = a
        · simp [hx, (hbeq a a).mpr rfl]
        · have hne : ¬ (f x == f a) = true := fun h => hx ((hbeq x a).mp h)
          simp [hx, hne]
      obtain ⟨l', hnd, hmem, heq⟩ := ih (rest.filter (fun x => decide (x ≠ a)))
        (by
          have := List.length_filter_le (fun x => decide (x ≠ a)) rest
          simp only [List.length_cons] at hL
          omega)
      refine ⟨a :: l', ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hnd⟩
        intro ha
        have := (hmem a).mp ha
        simp at this
      · intro x
        simp only [List.mem_cons, hmem, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · by_cases hx : x = a
            · exact Or.inl hx
            · exact Or.inr ⟨h, hx⟩
      · rw [List.map_cons, List.eraseDups_cons, hfil, heq, List.map_cons]

/-- La cantidad de datos distintos que cuenta el modelo es la que cuenta el
    crate. -/
theorem distintos_modelo (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (c : Std.Usize) (h : stf.contar_datos_distintos atts = ok c) :
    (((aAtts atts).map (·.data)).eraseDups).length = c.val := by
  have e : (aAtts atts).map (·.data) = (DAT.datosDe atts).map aDatos := by
    unfold aAtts DAT.datosDe
    rw [List.map_map, List.map_map]
    rfl
  obtain ⟨l, hnd, hmem, heq⟩ :=
    eraseDups_traducida aDatos aDatos_beq _ (DAT.datosDe atts) (Nat.le_refl _)
  rw [e, heq, List.length_map]
  exact (DAT.contar_datos_cualquiera atts c h l hnd hmem).symm

/- ====================================================================
   El diccionario con que arranca el modelo.
   ==================================================================== -/

/-- El tramo de votos que el modelo saca de la lista plana para la raiz `i`
    es `segmento`. -/
theorem tramo_modelo (bits : List Bool) (i vc : ℕ) (h : (i + 1) * vc ≤ bits.length) :
    bits.toArray.extract (i * vc) ((i + 1) * vc) = (SEG.segmento bits i vc).toArray := by
  apply Array.ext'
  apply List.ext_getElem?
  intro k
  have hmul : (i + 1) * vc = i * vc + vc := by rw [Nat.add_mul, Nat.one_mul]
  by_cases hk : k < vc
  · have hin : i * vc + k < bits.length := by omega
    simp [SEG.segmento, hk, hmul, hin]
  · simp [SEG.segmento, hk, hmul]

/-- El diccionario con que arranca el modelo representa al nuestro. -/
theorem rep_inicial (roots : List tipos.H256) (bits : List Bool) (vc : ℕ) (D : Dic)
    (hnd : roots.Nodup) (hlen : bits.length = roots.length * vc)
    (h1 : ∀ i r, roots[i]? = some r → D r = some (SEG.segmento bits i vc))
    (h2 : ∀ r, r ∉ roots → D r = none) :
    Rep D (LeanSpec.Forks.Lstar.State.unpackJustifications (aHist roots) bits.toArray vc) := by
  have hsz : (aHist roots).size = roots.length := by simp [aHist]
  have hmem : ∀ p, p ∈ LeanSpec.Forks.Lstar.State.unpackJustifications (aHist roots)
      bits.toArray vc ↔
      ∃ i, ∃ hi : i < roots.length,
        p = (aRaiz roots[i], (SEG.segmento bits i vc).toArray) := by
    intro p
    unfold LeanSpec.Forks.Lstar.State.unpackJustifications
    simp only [List.mem_map, List.mem_range, hsz]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      have hg : (aHist roots)[i]! = aRaiz roots[i] := by simp [aHist, hi]
      rw [hg, tramo_modelo bits i vc (by rw [hlen]; exact Nat.mul_le_mul_right _ hi)]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      have hg : (aHist roots)[i]! = aRaiz roots[i] := by simp [aHist, hi]
      rw [hg, tramo_modelo bits i vc (by rw [hlen]; exact Nat.mul_le_mul_right _ hi)]
  refine ⟨?_, ?_, ?_⟩
  · have hk : (LeanSpec.Forks.Lstar.State.unpackJustifications (aHist roots) bits.toArray
        vc).map (·.1) = roots.map aRaiz := by
      unfold LeanSpec.Forks.Lstar.State.unpackJustifications
      apply List.ext_getElem?
      intro k
      by_cases hk : k < roots.length
      · simp [hk, aHist]
      · simp [hsz, hk]
    rw [hk]
    exact hnd.map (fun a b h => aRaiz_inj a b h)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := (hmem p).mp hp
    exact ⟨roots[i], SEG.segmento bits i vc, rfl, h1 i _ (List.getElem?_eq_getElem hi)⟩
  · intro r v hD
    have hr : r ∈ roots := by
      by_contra hno
      rw [h2 r hno] at hD
      cases hD
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have e := h1 i r hi
    rw [e] at hD
    cases hD
    refine (hmem _).mpr ⟨i, hil, ?_⟩
    have e2 : roots[i] = r := (List.getElem?_eq_some_iff.mp hi).2
    rw [e2]

/- ====================================================================
   El estado del modelo y el del crate, y el arranque.
   ==================================================================== -/

/-- El estado del modelo `s` corresponde al estado `st` del crate, en lo que
    mira `process_attestations`: la cantidad de validadores, el historial,
    la ventana, los dos checkpoints y las dos listas de justificaciones
    pendientes. -/
def Corresponde (st : tipos.State) (s : LeanSpec.Forks.Lstar.State) : Prop :=
  s.validators.size = st.validators.items.val.length ∧
  s.historicalBlockHashes = aHist st.historical_block_hashes.items.val ∧
  s.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  s.latestJustified = aCheckpoint st.latest_justified ∧
  s.latestFinalized = aCheckpoint st.latest_finalized ∧
  s.justificationsRoots = aHist st.justifications_roots.items.val ∧
  s.justificationsValidators = st.justifications_validators.bits.val.toArray

/-- El estado que el modelo escribe al final, a partir del acumulador que
    deja el lazo. Es el final de `processAttestations`, copiado. -/
def cierre (s : LeanSpec.Forks.Lstar.State) (acc : LeanSpec.Forks.Lstar.State.JFAcc) :
    LeanSpec.Forks.Lstar.State :=
  let sortedRoots := (acc.justifications.map (·.1)).mergeSort LeanSpec.Forks.Lstar.Root.lexLe
  { s with
    latestJustified := acc.latestJustified
    latestFinalized := acc.latestFinalized
    justifiedSlots := acc.justifiedSlots
    justificationsRoots := sortedRoots.toArray
    justificationsValidators := sortedRoots.foldl
      (fun a r => a ++ ((LeanSpec.Forks.Lstar.State.lookupVotes acc.justifications r).getD #[]))
      #[] }

/-- El arranque: si el crate pasa sus cuatro guardas previas al lazo, el
    modelo pasa las suyas; el acumulador con que arranca corresponde al
    estado y al diccionario del crate; y lo que el modelo calcula es plegar
    las attestations desde ahi y cerrar. -/
theorem arranque_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (vc c : Std.Usize) (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (hco : Corresponde st s)
    (hc : stf.contar_datos_distintos atts = ok c) (hc8 : c.val ≤ 8)
    (hvc : vc.val = st.validators.items.val.length)
    (hvc0 : st.validators.items.val.length ≠ 0)
    (hlen : st.justifications_validators.bits.val.length =
      st.justifications_roots.items.val.length * st.validators.items.val.length)
    (hz : tipos.H256.ZERO ∉ st.justifications_roots.items.val)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj0 : stf.construir_mapa_de_votos st vc = ok j0)
    (hrts : stf.construir_root_to_slot st = ok rts) :
    ∃ (init : LeanSpec.Forks.Lstar.State.JFAcc) (rootSlot : LeanSpec.Root → Option ℕ),
      Bien j0 ∧ Acum st (dic j0) init ∧ Raices rootSlot rts ∧
      LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) =
        (match (aAtts atts).foldlM
            (LeanSpec.Forks.Lstar.State.processAttestation vc.val
              (aHist st.historical_block_hashes.items.val) rootSlot) init with
         | .error e => .error e
         | .ok acc => .ok (cierre s acc)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hco
  obtain ⟨hb0, hd1, hd2⟩ := dic_inicial st vc j0 hj0 hnd
  refine ⟨{ justifications := LeanSpec.Forks.Lstar.State.unpackJustifications
              s.justificationsRoots s.justificationsValidators s.validators.size
            latestJustified := s.latestJustified
            latestFinalized := s.latestFinalized
            justifiedSlots := s.justifiedSlots },
    LeanSpec.Forks.Lstar.State.rootToSlot s.historicalBlockHashes
      (s.latestFinalized.slot.toNat + 1), hb0, ?_, ?_, ?_⟩
  · refine ⟨c3, c5, c4, ?_⟩
    show Rep (dic j0) (LeanSpec.Forks.Lstar.State.unpackJustifications
      s.justificationsRoots s.justificationsValidators s.validators.size)
    rw [c6, c7, c1, ← hvc]
    exact rep_inicial _ _ _ _ hnd (by rw [hlen, hvc]) hd1 hd2
  · intro fs r
    rw [c2, c5]
    show (match LeanSpec.Forks.Lstar.State.rootToSlot
        (aHist st.historical_block_hashes.items.val)
        ((aSlot st.latest_finalized.slot).toNat + 1) (aRaiz r) with
      | some sl => decide (fs.val < sl)
      | none => false) = true ↔ quedaB rts fs r = true
    rw [aSlot_toNat]
    exact (queda_modelo _ _ _ _).trans (RTS.quedaB_pura h64 st rts hrts fs r).symm
  · have g1 : ¬ LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA <
        (((aAtts atts).map (·.data)).eraseDups).length := by
      rw [distintos_modelo atts c hc]
      unfold LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA
      omega
    have g2 : ¬ s.validators.size = 0 := by
      rw [c1]
      exact hvc0
    have g3 : ¬ s.justificationsValidators.size ≠
        s.justificationsRoots.size * s.validators.size := by
      rw [c7, c6, c1]
      simp [aHist, hlen]
    have g4 : ¬ s.justificationsRoots.any (· == LeanSpec.SSZ.Bytes32.zero) = true := by
      rw [c6]
      intro h
      obtain ⟨x, hx, hxz⟩ := Array.any_eq_true'.mp h
      simp only [aHist, List.mem_toArray, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact hz (((es_cero_modelo r).mp hxz) ▸ hr)
    have hvs : vc.val = s.validators.size := by rw [c1, hvc]
    rw [← c2, hvs]
    unfold LeanSpec.Forks.Lstar.State.processAttestations
    simp only [g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte]
    rfl

end MOD

/- ===========================================================================
   Teorema 55 — la segunda punta: el estado que se escribe al final

   Octavo tramo del puente. Lo que el modelo hace DESPUES del lazo (`cierre`,
   teorema 54): ordenar las raices del diccionario y empaquetar los votos en
   la lista plana. Del lado del crate eso es `serialize_justifications`, que
   el teorema 45 dejo dicho con el diccionario (`DIC.EscribeD`).

   Que se prueba:

   - `lexLe_modelo`: el orden con que el modelo ordena las raices
     (`Root.lexLe`, comparacion de bytes), sobre raices traducidas, es el
     orden con que las ordena el crate (`ORD.MenorIgual`, teorema 25).
   - `ordenadas_modelo`: el `mergeSort` del modelo sobre las raices de su
     diccionario da la lista que escribe el crate. No se compara un
     algoritmo con el otro: los dos resultados estan ordenados, no repiten y
     tienen las mismas raices, y una lista asi es unica. Para eso hubo que
     probar que `lexLe` es transitivo, total y antisimetrico sobre TODA
     raiz del modelo, no solo sobre las traducidas.
   - `exacto_inicial`, `corre_exacto`: en el crate, cada lista de votos
     tiene EXACTAMENTE tantos votos como validadores, al arrancar y despues
     de cada attestation. El teorema 45 solo tenia la cota (`Acotado`), que
     alcanzaba para serializar. Para comparar con el modelo no alcanza: el
     modelo pega las listas como vienen, sin rellenar.
   - `corre_validadores`: el lazo no toca los validadores.
   - `empaquetar_modelo`: pegar los votos de cada raiz en ese orden da la
     lista plana que escribe el crate.
   - `cierre_modelo`: la segunda punta. Si el acumulador del modelo
     corresponde al estado y al diccionario con que el crate sale del lazo,
     el estado que escribe el modelo corresponde (`Corresponde`) al que
     escribe el crate.

   Lo que NO esta: juntar las tres partes (arranque, lazo, cierre) en el
   enunciado sobre `process_attestations` entera.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   El orden del modelo es un orden total, y es el del crate.
   ==================================================================== -/

theorem byteListLe_trans : ∀ (a b c : List UInt8),
    LeanSpec.Forks.Lstar.byteListLe a b = true →
    LeanSpec.Forks.Lstar.byteListLe b c = true →
    LeanSpec.Forks.Lstar.byteListLe a c = true
  | [], _, _, _, _ => by simp [LeanSpec.Forks.Lstar.byteListLe]
  | _ :: _, [], _, h, _ => by simp [LeanSpec.Forks.Lstar.byteListLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [LeanSpec.Forks.Lstar.byteListLe] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [LeanSpec.Forks.Lstar.byteListLe, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨rfl, h2⟩
      · exact Or.inl (UInt8.lt_trans h1 h2)
      · exact Or.inl h1
    · rcases h2 with h2 | ⟨rfl, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, byteListLe_trans xs ys zs h1 h2⟩

theorem byteListLe_total : ∀ (a b : List UInt8),
    LeanSpec.Forks.Lstar.byteListLe a b = true ∨
    LeanSpec.Forks.Lstar.byteListLe b a = true
  | [], _ => Or.inl (by simp [LeanSpec.Forks.Lstar.byteListLe])
  | _ :: _, [] => Or.inr (by simp [LeanSpec.Forks.Lstar.byteListLe])
  | x :: xs, y :: ys => by
    simp only [LeanSpec.Forks.Lstar.byteListLe, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq]
    rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
    · exact Or.inl (Or.inl (UInt8.lt_iff_toNat_lt.mpr h))
    · have e : x = y := UInt8.toNat_inj.mp h
      subst e
      rcases byteListLe_total xs ys with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl (UInt8.lt_iff_toNat_lt.mpr h))

theorem byteListLe_antisimetrica : ∀ (a b : List UInt8),
    LeanSpec.Forks.Lstar.byteListLe a b = true →
    LeanSpec.Forks.Lstar.byteListLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [LeanSpec.Forks.Lstar.byteListLe] at h
  | _ :: _, [], h, _ => by simp [LeanSpec.Forks.Lstar.byteListLe] at h
  | x :: xs, y :: ys, h1, h2 => by
    simp only [LeanSpec.Forks.Lstar.byteListLe, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with h1 | ⟨rfl, h1⟩
    · exfalso
      rcases h2 with h2 | ⟨e, h2⟩
      · rw [UInt8.lt_iff_toNat_lt] at h1 h2
        omega
      · subst e
        rw [UInt8.lt_iff_toNat_lt] at h1
        omega
    · rcases h2 with h2 | ⟨-, h2⟩
      · exfalso
        rw [UInt8.lt_iff_toNat_lt] at h2
        omega
      · rw [byteListLe_antisimetrica xs ys h1 h2]

theorem lexLe_trans (a b c : LeanSpec.Root)
    (h1 : LeanSpec.Forks.Lstar.Root.lexLe a b = true)
    (h2 : LeanSpec.Forks.Lstar.Root.lexLe b c = true) :
    LeanSpec.Forks.Lstar.Root.lexLe a c = true :=
  byteListLe_trans _ _ _ h1 h2

theorem lexLe_total (a b : LeanSpec.Root) :
    (LeanSpec.Forks.Lstar.Root.lexLe a b || LeanSpec.Forks.Lstar.Root.lexLe b a) = true := by
  rw [Bool.or_eq_true]
  exact byteListLe_total _ _

theorem lexLe_antisimetrica (a b : LeanSpec.Root)
    (h1 : LeanSpec.Forks.Lstar.Root.lexLe a b = true)
    (h2 : LeanSpec.Forks.Lstar.Root.lexLe b a = true) : a = b := by
  have h := byteListLe_antisimetrica _ _ h1 h2
  apply Subtype.ext
  apply ByteArray.ext
  exact Array.ext' h

theorem byteListLe_traducida : ∀ (a b : List Std.U8),
    LeanSpec.Forks.Lstar.byteListLe (a.map (fun x => UInt8.ofNat x.val))
      (b.map (fun x => UInt8.ofNat x.val)) = true ↔
      ¬ (b.map (·.val) < a.map (·.val))
  | [], b => by simp [LeanSpec.Forks.Lstar.byteListLe]
  | x :: xs, [] => by simp [LeanSpec.Forks.Lstar.byteListLe]
  | x :: xs, y :: ys => by
    have ih := byteListLe_traducida xs ys
    have hx : x.val < 256 := by scalar_tac
    have hy : y.val < 256 := by scalar_tac
    have e1 : (UInt8.ofNat x.val < UInt8.ofNat y.val) ↔ x.val < y.val := by
      rw [UInt8.lt_iff_toNat_lt]
      simp only [UInt8.toNat_ofNat']
      omega
    have e2 : (UInt8.ofNat x.val = UInt8.ofNat y.val) ↔ x.val = y.val := by
      constructor
      · intro h
        have h' := congrArg UInt8.toNat h
        simp only [UInt8.toNat_ofNat'] at h'
        omega
      · intro h
        rw [h]
    simp only [List.map_cons, LeanSpec.Forks.Lstar.byteListLe, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, List.cons_lt_cons_iff, ih, e1, e2]
    constructor
    · rintro (h | ⟨h, hn⟩)
      · rintro (h' | ⟨h', -⟩) <;> omega
      · rintro (h' | ⟨-, h'⟩)
        · omega
        · exact hn h'
    · intro h
      rcases Nat.lt_trichotomy x.val y.val with g | g | g
      · exact Or.inl g
      · exact Or.inr ⟨g, fun hp => h (Or.inr ⟨g.symm, hp⟩)⟩
      · exact absurd (Or.inl g) h

/-- El orden con que el modelo ordena las raices, sobre raices traducidas,
    es el orden con que las ordena el crate. -/
theorem lexLe_modelo (a b : tipos.H256) :
    LeanSpec.Forks.Lstar.Root.lexLe (aRaiz a) (aRaiz b) = true ↔ ORD.MenorIgual a b := by
  unfold LeanSpec.Forks.Lstar.Root.lexLe ORD.MenorIgual ORD.Menor ORD.bytes
  exact byteListLe_traducida a.val b.val

/-- Las raices del diccionario del modelo, ordenadas por el modelo, son las
    que escribe el crate: una lista ordenada sin repetidos es unica. -/
theorem ordenadas_modelo (D : Dic) (js : List (LeanSpec.Root × Array Bool))
    (l : List tipos.H256) (hrep : Rep D js)
    (hord : l.Pairwise ORD.MenorIgual) (hnd : l.Nodup)
    (hmem : ∀ r, r ∈ l ↔ D r ≠ none) :
    (js.map (·.1)).mergeSort LeanSpec.Forks.Lstar.Root.lexLe = l.map aRaiz := by
  have hperm : ((js.map (·.1)).mergeSort LeanSpec.Forks.Lstar.Root.lexLe).Perm
      (l.map aRaiz) := by
    refine (List.mergeSort_perm _ _).trans ?_
    apply (List.perm_ext_iff_of_nodup hrep.1
      (hnd.map (fun a b h => aRaiz_inj a b h))).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, v, rfl, hD⟩ := hrep.2.1 p hp
      exact List.mem_map.mpr ⟨r, (hmem r).mpr (by rw [hD]; simp), rfl⟩
    · intro hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hne := (hmem r).mp hr
      cases hD : D r with
      | none => exact absurd hD hne
      | some v => exact List.mem_map.mpr ⟨_, hrep.2.2 r v hD, rfl⟩
  have hs1 : ((js.map (·.1)).mergeSort LeanSpec.Forks.Lstar.Root.lexLe).Pairwise
      (fun a b => LeanSpec.Forks.Lstar.Root.lexLe a b = true) :=
    List.pairwise_mergeSort (fun a b c => lexLe_trans a b c) (fun a b => lexLe_total a b) _
  have hs2 : (l.map aRaiz).Pairwise
      (fun a b => LeanSpec.Forks.Lstar.Root.lexLe a b = true) := by
    rw [List.pairwise_map]
    exact hord.imp (fun h => (lexLe_modelo _ _).mpr h)
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => lexLe_antisimetrica a b h1 h2) hs1 hs2

/- ====================================================================
   Cada lista de votos tiene exactamente `vc` votos.
   ==================================================================== -/

/-- Hay una lista de votos por raiz, y cada una tiene exactamente `vc`
    votos. -/
def Exacto (vc : ℕ) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.length = m.valores.val.length ∧
  ∀ q, q < m.valores.val.length → (votosDe m q).length = vc

theorem exacto_filtrado {m m' : mapa.MapaVotos} {idxs : List ℕ} {vc : ℕ}
    (hf : Filtrado m idxs m') (hr : ∀ i ∈ idxs, i < m.claves.val.length)
    (he : Exacto vc m) : Exacto vc m' := by
  have hc : m'.claves.val.length = idxs.length := by
    rw [hf.1, filterMap_es_map _ _ hr, List.length_map]
  have hv : m'.valores.val.length = idxs.length := by
    have h := congrArg List.length hf.2
    simpa using h
  refine ⟨by rw [hc, hv], fun q hq => ?_⟩
  rw [hv] at hq
  rw [(filtrado_posicion hf hr q idxs[q] (List.getElem?_eq_getElem hq)).2]
  apply he.2
  rw [← he.1]
  exact hr _ (List.getElem_mem hq)

theorem exacto_entrada {j j1 : mapa.MapaVotos} {k : tipos.H256} {vc p : ℕ}
    (hen : Entrada j k vc p j1) (he : Exacto vc j) : Exacto vc j1 := by
  by_cases hk : k ∈ j.claves.val
  · obtain ⟨e, -, -⟩ := hen.1 hk
    rw [e]
    exact he
  · obtain ⟨hc, hv, -⟩ := hen.2 hk
    have hl : j1.valores.val.length = j.valores.val.length + 1 := by
      have h := congrArg List.length hv
      simpa using h
    refine ⟨by rw [hc, hl, List.length_append, he.1]; rfl, fun q hq => ?_⟩
    by_cases hlt : q < j.valores.val.length
    · have hlt' : q < (j.valores.val.map (·.val)).length := by simpa using hlt
      have e : votosDe j1 q = votosDe j q := by
        have h1 : (j1.valores.val.map (·.val))[q]? = (j.valores.val.map (·.val))[q]? := by
          rw [hv, List.getElem?_append_left hlt']
        cases hx : (j.valores.val.map (·.val))[q]? with
        | none => rw [votosDe_fuera j q hx, votosDe_fuera j1 q (by rw [h1, hx])]
        | some v => rw [votosDe_en j q v hx, votosDe_en j1 q v (by rw [h1, hx])]
      rw [e]
      exact he.2 q hlt
    · have heq : q = (j.valores.val.map (·.val)).length := by
        simp only [List.length_map]
        omega
      rw [votosDe_en j1 q (List.replicate vc false) (by rw [hv, heq]; simp)]
      simp

theorem exacto_sumados {j1 j2 : mapa.MapaVotos} {p vc : ℕ} {bits : List Bool}
    (hs : Sumados j1 p bits j2) (he : Exacto vc j1) : Exacto vc j2 := by
  refine ⟨by rw [hs.1, hs.2.1]; exact he.1, fun q hq => ?_⟩
  rw [hs.2.1] at hq
  rw [hs.2.2 q]
  by_cases hqp : q = p
  · rw [if_pos hqp, agregar_length]
    exact he.2 p (hqp ▸ hq)
  · rw [if_neg hqp]
    exact he.2 q hq

/-- Un `Paso` conserva que cada lista tenga `vc` votos. -/
theorem paso_exacto
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) (he : Exacto vc.val j) :
    Exacto vc.val j' := by
  cases h with
  | ya_fallo _ _ e => exact he
  | descartado _ _ h1 h2 => exact he
  | invalida _ _ e he' => exact he
  | sin_participantes _ _ hc hno => exact he
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => exact he
  | suma _ _ j1 _ p hc hsi hd hen hs hm =>
    exact exacto_sumados hs (exacto_entrada hen he)
  | justifica _ _ j1 j2 _ p sb hc hsi hd hen hs hm hbit hsac hnf =>
    have h2 := exacto_sumados hs (exacto_entrada hen he)
    exact exacto_filtrado (m := j2) ⟨hsac.1, hsac.2.1⟩
      (fun i hi => ((mem_distintos _ _ _ _).mp hi).1) h2
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd hen hs hm hbit hsac hf hfin =>
    have h2 := exacto_sumados hs (exacto_entrada hen he)
    have h3 : Exacto vc.val j3 := exacto_filtrado (m := j2) ⟨hsac.1, hsac.2.1⟩
      (fun i hi => ((mem_distintos _ _ _ _).mp hi).1) h2
    exact exacto_filtrado (m := j3) ⟨hfin.2.2.1, hfin.2.2.2⟩
      (fun i hi => by
        obtain ⟨r, hcl, -⟩ := (mem_quedan _ _ _ _).mp hi
        exact (List.getElem?_eq_some_iff.mp hcl).1) h3

/-- El lazo entero conserva que cada lista tenga `vc` votos. -/
theorem corre_exacto
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s) (he : Exacto vc.val s0.2.1) :
    Exacto vc.val s.2.1 := by
  induction h with
  | cero => exact he
  | mas i d s s' hc hd hp ih =>
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    exact paso_exacto hp ih

/-- El mapa que el crate arma desde el estado tiene `vc` votos por raiz. -/
theorem exacto_inicial (st : tipos.State) (vc : Std.Usize) (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup) : Exacto vc.val m := by
  obtain ⟨hk, hv⟩ := SEG.construir_mapa_exacta st vc m h hnd
  have hl : m.valores.val.length = st.justifications_roots.items.val.length := by
    have h' := congrArg List.length hv
    simpa using h'
  refine ⟨by rw [hk, hl], fun q hq => ?_⟩
  rw [hl] at hq
  rw [votosDe_en m q
    (SEG.segmento st.justifications_validators.bits.val q vc.val)
    (by rw [hv]; simp [hq])]
  simp [SEG.segmento]

/-- Con el diccionario: cada entrada tiene `vc` votos. -/
theorem exacto_dic {m : mapa.MapaVotos} {vc : ℕ} (he : Exacto vc m)
    (hnd : m.claves.val.Nodup) (r : tipos.H256) (v : List Bool)
    (hD : dic m r = some v) : v.length = vc := by
  have hb : Bien m := ⟨hnd, he.1⟩
  have hmem : r ∈ m.claves.val := (dic_esta_iff m hb r).mpr (by rw [hD]; simp)
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hmem
  rw [dic_de_posicion m r p hnd hp] at hD
  cases hD
  apply he.2
  rw [← he.1]
  exact (List.getElem?_eq_some_iff.mp hp).1

/- ====================================================================
   El lazo no toca los validadores.
   ==================================================================== -/

theorem paso_validadores
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) :
    st'.validators = st.validators := by
  cases h with
  | ya_fallo _ _ e => rfl
  | descartado _ _ h1 h2 => rfl
  | invalida _ _ e he => rfl
  | sin_participantes _ _ hc hno => rfl
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => rfl
  | suma _ _ j1 _ p hc hsi hd he hs hm => rfl
  | justifica _ _ j1 j2 _ p sb hc hsi hd he hs hm hbit hsac hnf => rfl
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd he hs hm hbit hsac hf hfin =>
    rw [hfin.1]
    rfl

/-- El lazo entero deja los validadores como estaban. -/
theorem corre_validadores
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s) : s.1.validators = s0.1.validators := by
  induction h with
  | cero => rfl
  | mas i d s s' hc hd hp ih =>
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    exact (paso_validadores hp).trans ih

/- ====================================================================
   El empaquetado de los votos.
   ==================================================================== -/

theorem aplanar_tramos (vc : ℕ) : ∀ (vs : List (List Bool)) (bits : List Bool),
    (∀ v ∈ vs, v.length = vc) → bits.length = vs.length * vc →
    (∀ i v, vs[i]? = some v → ∀ k, k < vc → bits[i * vc + k]? = v[k]?) →
    vs.flatten = bits
  | [], bits, _, hl, _ => by
    simp only [List.length_nil, Nat.zero_mul] at hl
    rw [List.length_eq_zero_iff.mp hl]
    rfl
  | v :: vs, bits, hv, hl, hb => by
    have hvl : v.length = vc := hv v (by simp)
    have h1 : bits.take vc = v := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < vc
      · rw [List.getElem?_take_of_lt hk]
        have h := hb 0 v rfl k hk
        simpa using h
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    have h2 : vs.flatten = bits.drop vc := by
      apply aplanar_tramos vc vs (bits.drop vc)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      · rw [List.length_drop, hl, List.length_cons, Nat.add_mul]
        omega
      · intro i w hi k hk
        rw [List.getElem?_drop]
        have h := hb (i + 1) w (by simpa using hi) k hk
        rw [← h]
        congr 1
        rw [Nat.add_mul]
        omega
    rw [List.flatten_cons, h2, ← h1, List.take_append_drop]

/-- Lo que el modelo arma al empaquetar: los votos de cada raiz, uno atras
    del otro. -/
theorem foldl_votos (D : Dic) (js : List (LeanSpec.Root × Array Bool)) (hrep : Rep D js) :
    ∀ (l : List tipos.H256) (a : Array Bool),
      (l.map aRaiz).foldl
        (fun a r => a ++ ((LeanSpec.Forks.Lstar.State.lookupVotes js r).getD #[])) a =
      a ++ ((l.map (fun r => (D r).getD [])).flatten).toArray
  | [], a => by simp
  | r :: l, a => by
    rw [List.map_cons, List.foldl_cons, rep_buscar hrep r, foldl_votos D js hrep l]
    apply Array.ext'
    cases hD : D r <;> simp [hD]

/-- El empaquetado de los votos del modelo es la lista plana que escribe el
    crate. -/
theorem empaquetar_modelo (D : Dic) (js : List (LeanSpec.Root × Array Bool))
    (l : List tipos.H256) (bits : List Bool) (vc : ℕ) (hrep : Rep D js)
    (hmem : ∀ r, r ∈ l ↔ D r ≠ none)
    (hex : ∀ r v, D r = some v → v.length = vc)
    (hlen : bits.length = l.length * vc)
    (hbits : ∀ i r v, l[i]? = some r → D r = some v → ∀ k, k < vc →
      bits[i * vc + k]? = some (decide (v[k]? = some true))) :
    (l.map aRaiz).foldl
      (fun a r => a ++ ((LeanSpec.Forks.Lstar.State.lookupVotes js r).getD #[])) #[] =
    bits.toArray := by
  rw [foldl_votos D js hrep l #[]]
  have e : (l.map (fun r => (D r).getD [])).flatten = bits := by
    apply aplanar_tramos vc
    · intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      have hne := (hmem r).mp hr
      cases hD : D r with
      | none => exact absurd hD hne
      | some w => exact hex r w hD
    · rw [List.length_map, hlen]
    · intro i v hi k hk
      rw [List.getElem?_map] at hi
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
      have hne := (hmem r).mp (List.mem_of_getElem? hr)
      cases hD : D r with
      | none => exact absurd hD hne
      | some w =>
        rw [hbits i r w hr hD k hk]
        have hw : k < w.length := by rw [hex r w hD]; exact hk
        simp [List.getElem?_eq_getElem hw]
  rw [e]
  simp

/- ====================================================================
   La segunda punta.
   ==================================================================== -/

/-- **La segunda punta.** El estado que el modelo escribe al final
    corresponde al que escribe el crate. -/
theorem cierre_modelo (stL st' : tipos.State) (D : Dic) (vc : ℕ)
    (s : LeanSpec.Forks.Lstar.State) (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (hval : s.validators.size = stL.validators.items.val.length)
    (hhist : s.historicalBlockHashes = aHist stL.historical_block_hashes.items.val)
    (hacc : Acum stL D acc) (hesc : EscribeD stL D vc st')
    (hex : ∀ r v, D r = some v → v.length = vc) :
    Corresponde st' (cierre s acc) := by
  obtain ⟨a1, a2, a3, hrep⟩ := hacc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hesc
  have g1 : st'.validators = stL.validators := by rw [e1]
  have g2 : st'.historical_block_hashes = stL.historical_block_hashes := by rw [e1]
  have g3 : st'.justified_slots = stL.justified_slots := by rw [e1]
  have g4 : st'.latest_justified = stL.latest_justified := by rw [e1]
  have g5 : st'.latest_finalized = stL.latest_finalized := by rw [e1]
  clear e1
  have hsort := ordenadas_modelo D acc.justifications
    st'.justifications_roots.items.val hrep e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g1]
    exact hval
  · rw [g2]
    exact hhist
  · rw [g3]
    exact a1
  · rw [g4]
    exact a3
  · rw [g5]
    exact a2
  · show ((acc.justifications.map (·.1)).mergeSort
      LeanSpec.Forks.Lstar.Root.lexLe).toArray = _
    rw [hsort]
    rfl
  · show ((acc.justifications.map (·.1)).mergeSort LeanSpec.Forks.Lstar.Root.lexLe).foldl
      (fun a r => a ++ ((LeanSpec.Forks.Lstar.State.lookupVotes acc.justifications r).getD
        #[])) #[] = _
    rw [hsort]
    exact empaquetar_modelo D acc.justifications _ _ vc hrep e4 hex e5 e6

end MOD

/- ===========================================================================
   Teorema 56 — `process_attestations` entera, contra el modelo

   Noveno tramo del puente: junta el arranque (teorema 54), el lazo
   (teorema 53) y el cierre (teorema 55).

   Que se prueba:

   - `process_attestations_modelo`: sobre estados que se corresponden
     (`Corresponde`), lo que hace el crate con las attestations de un bloque
     es lo que hace el modelo. Si el crate acepta, el modelo acepta y los
     estados que quedan se corresponden. Si el crate rechaza, por
     cualquiera de sus cuatro guardas previas o por un voto dentro del
     lazo, el modelo rechaza.
   - `acepta_modelo`, `rechaza_modelo`: las dos mitades por separado.
   - `modelo_acepta`: la vuelta. Si el modelo acepta y el crate devuelve,
     el crate acepta, y deja un estado que corresponde al del modelo. Sale
     de las dos mitades: el crate no puede rechazar algo que el modelo
     acepta.
   - `process_attestations_modelo_alcanzable`: lo mismo sobre un estado
     alcanzable desde el genesis, donde las dos hipotesis sobre el estado
     (raices pendientes sin repetir, y el justificado marcado en la
     ventana) valen solas.

   Hipotesis que quedan, las tres ya conocidas: `usize` de 64 bits; los
   targets del bloque con slot menor que `2^62` (arriba de eso la regla de
   justificabilidad del crate y la del modelo difieren de verdad); y las dos
   del estado.

   Lo que NO esta:

   - El tipo de error. Se compara aceptar contra rechazar, no con que error.
   - `modelo_acepta` pide que el crate devuelva. Que devuelve siempre, bajo
     sus hipotesis, es el teorema de ausencia de panico; no esta juntado
     aca.
   - El resto de la transicion. Dentro de `state_transition`,
     `process_attestations` corre sobre el estado que deja el header, que
     no es un estado "alcanzable" en el sentido de `GEN.Alcanzable`. Falta
     el puente de `process_block_header` y de `process_slots`.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/-- El largo exacto da la cota que pide la serializacion. -/
theorem exacto_acotado {m : mapa.MapaVotos} {vc : ℕ} (he : Exacto vc m) :
    Acotado vc m := by
  intro q
  by_cases hq : q < m.valores.val.length
  · exact Nat.le_of_eq (he.2 q hq)
  · rw [votosDe_fuera m q (List.getElem?_eq_none (by rw [List.length_map]; omega))]
    simp

/-- **`process_attestations` contra el modelo, entera.** Sobre estados que
    se corresponden, lo que hace el crate con un bloque es lo que hace el
    modelo: si el crate lo acepta, el modelo lo acepta y los estados que
    quedan se corresponden; si el crate lo rechaza, el modelo lo rechaza. -/
theorem process_attestations_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hco : Corresponde st s)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (h : stf.process_attestations st atts = ok (res, st')) :
    (res = .Ok () → ∃ s',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s' ∧
       Corresponde st' s') ∧
    (∀ e, res = .Err e → ∃ e',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .error e') := by
  have hco' := hco
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hco'
  obtain ⟨dist, hdist, hcasos⟩ := CMP.process_attestations_exacta st st' atts res h
  have hdm := distintos_modelo atts dist hdist
  rcases hcasos with ⟨hgt, hres, -⟩ | ⟨hle, hv0, hres, -⟩ |
    ⟨hle, hv0, hne, ⟨ex, ac, -, -, hres⟩, -⟩ |
    ⟨hle, hv0, hlen, hz, hres, -⟩ |
    ⟨hle, hv0, hlen, hz, vc, j0, rts, i1, r, hvc, hj0, hrts, hi1, hloop, hfin⟩
  -- 1. demasiados datos distintos
  · refine ⟨fun hok => (by rw [hres] at hok; cases hok), fun _ _ => ?_⟩
    have g1 : LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA <
        (((aAtts atts).map (·.data)).eraseDups).length := by
      rw [hdm]
      unfold LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA
      omega
    unfold LeanSpec.Forks.Lstar.State.processAttestations
    simp only [g1, ↓reduceIte]
    exact ⟨_, rfl⟩
  -- 2. no hay validadores
  · refine ⟨fun hok => (by rw [hres] at hok; cases hok), fun _ _ => ?_⟩
    have g1 : ¬ LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA <
        (((aAtts atts).map (·.data)).eraseDups).length := by
      rw [hdm]
      unfold LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA
      omega
    have g2 : s.validators.size = 0 := by
      rw [c1]
      exact hv0
    unfold LeanSpec.Forks.Lstar.State.processAttestations
    simp only [g1, g2, ↓reduceIte]
    exact ⟨_, rfl⟩
  -- 3. la lista plana de votos no mide lo que tiene que medir
  · refine ⟨fun hok => (by rw [hres] at hok; cases hok), fun _ _ => ?_⟩
    have g1 : ¬ LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA <
        (((aAtts atts).map (·.data)).eraseDups).length := by
      rw [hdm]
      unfold LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA
      omega
    have g2 : ¬ s.validators.size = 0 := by
      rw [c1]
      exact hv0
    have g3 : s.justificationsValidators.size ≠
        s.justificationsRoots.size * s.validators.size := by
      rw [c7, c6, c1]
      simpa [aHist] using hne
    unfold LeanSpec.Forks.Lstar.State.processAttestations
    simp only [g1, g2, g3, ne_eq, not_false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  -- 4. hay una raiz pendiente en cero
  · refine ⟨fun hok => (by rw [hres] at hok; cases hok), fun _ _ => ?_⟩
    have g1 : ¬ LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA <
        (((aAtts atts).map (·.data)).eraseDups).length := by
      rw [hdm]
      unfold LeanSpec.Forks.Lstar.MAX_ATTESTATIONS_DATA
      omega
    have g2 : ¬ s.validators.size = 0 := by
      rw [c1]
      exact hv0
    have g3 : ¬ s.justificationsValidators.size ≠
        s.justificationsRoots.size * s.validators.size := by
      rw [c7, c6, c1]
      simp [aHist, hlen]
    have g4 : s.justificationsRoots.any (· == LeanSpec.SSZ.Bytes32.zero) = true := by
      rw [c6]
      apply Array.any_eq_true'.mpr
      refine ⟨aRaiz tipos.H256.ZERO, ?_, (es_cero_modelo _).mpr rfl⟩
      simp only [aHist, List.mem_toArray, List.mem_map]
      exact ⟨_, hz, rfl⟩
    unfold LeanSpec.Forks.Lstar.State.processAttestations
    simp only [g1, g2, g3, g4, ↓reduceIte]
    exact ⟨_, rfl⟩
  -- 5. pasan las cuatro guardas: el lazo
  · have hcorre := lazo_corre h64 atts vc i1 rts st j0 r hi1 hloop
    obtain ⟨init, rootSlot, hb0, hacc0, hraices, hproc⟩ :=
      arranque_modelo h64 st s atts vc dist j0 rts hco hdist hle hvc hv0 hlen hz hnd
        hj0 hrts
    obtain ⟨hhist, hbL, -, hok, herr⟩ :=
      corre_modelo h64 hcorre init rootSlot (Nat.le_refl _) rfl hb0 hacc0 hraices hj hcota
    have htake : (aAtts atts).take atts.items.val.length = aAtts atts := by
      apply List.take_of_length_le
      simp [aAtts]
    rw [htake] at hok herr
    have hhist' : r.1.historical_block_hashes = st.historical_block_hashes := hhist
    have hbL' : Bien r.2.2.1 := hbL
    rcases hfin with ⟨e, hfe, hres, -⟩ | ⟨hnone, hres, hser⟩
    · refine ⟨fun hok' => (by rw [hres] at hok'; cases hok'), fun _ _ => ?_⟩
      obtain ⟨e', he'⟩ := herr e hfe
      have he'' : (aAtts atts).foldlM
          (LeanSpec.Forks.Lstar.State.processAttestation vc.val
            (aHist st.historical_block_hashes.items.val) rootSlot) init = .error e' := he'
      rw [hproc, he'']
      exact ⟨e', rfl⟩
    · refine ⟨fun _ => ?_, fun e he => by rw [hres] at he; cases he⟩
      obtain ⟨acc, hacc', hAcum⟩ := hok hnone
      have hacc'' : (aAtts atts).foldlM
          (LeanSpec.Forks.Lstar.State.processAttestation vc.val
            (aHist st.historical_block_hashes.items.val) rootSlot) init = .ok acc := hacc'
      have hAcum' : Acum r.1 (dic r.2.2.1) acc := hAcum
      refine ⟨cierre s acc, by rw [hproc, hacc''], ?_⟩
      have hval : r.1.validators = st.validators := corre_validadores hcorre
      have hex0 := exacto_inicial st vc j0 hj0 hnd
      have hexL : Exacto vc.val r.2.2.1 := corre_exacto hcorre hex0
      have haL : Acotado vc.val r.2.2.1 := exacto_acotado hexL
      have hesc := serializa_dic r.1 st' r.2.2.1 vc hser hbL' haL
      exact cierre_modelo r.1 st' (dic r.2.2.1) vc.val s acc
        (by rw [hval]; exact c1) (by rw [hhist']; exact c2) hAcum' hesc
        (fun r' v hD => exacto_dic hexL hbL'.1 r' v hD)

/-- Si el crate acepta el bloque, el modelo lo acepta, y los estados que
    quedan se corresponden. -/
theorem acepta_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hco : Corresponde st s)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (h : stf.process_attestations st atts = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s' ∧
      Corresponde st' s' :=
  (process_attestations_modelo h64 st st' s atts _ hco hnd hj hcota h).1 rfl

/-- Si el crate rechaza el bloque, el modelo lo rechaza. -/
theorem rechaza_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (e : stf.Error)
    (hco : Corresponde st s)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (h : stf.process_attestations st atts = ok (.Err e, st')) :
    ∃ e', LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .error e' :=
  (process_attestations_modelo h64 st st' s atts _ hco hnd hj hcota h).2 e rfl

/-- **Lo que el modelo acepta, el crate no lo rechaza.** Si el modelo acepta
    el bloque y el crate devuelve, el crate lo acepta, y el estado que deja
    corresponde al del modelo. -/
theorem modelo_acepta (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s s' : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hco : Corresponde st s)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (hm : LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s')
    (h : stf.process_attestations st atts = ok (res, st')) :
    res = .Ok () ∧ Corresponde st' s' := by
  obtain ⟨h1, h2⟩ := process_attestations_modelo h64 st st' s atts res hco hnd hj hcota h
  cases res with
  | Ok u =>
    obtain ⟨s'', hs, hc⟩ := h1 rfl
    rw [hm] at hs
    cases hs
    exact ⟨rfl, hc⟩
  | Err e =>
    obtain ⟨e', he⟩ := h2 e rfl
    rw [hm] at he
    cases he

/-- Lo mismo sobre un estado alcanzable desde el genesis, donde las dos
    hipotesis sobre el estado valen solas. -/
theorem process_attestations_modelo_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (halc : GEN.Alcanzable st)
    (hco : Corresponde st s)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (h : stf.process_attestations st atts = ok (res, st')) :
    (res = .Ok () → ∃ s',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s' ∧
       Corresponde st' s') ∧
    (∀ e, res = .Err e → ∃ e',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .error e') :=
  process_attestations_modelo h64 st st' s atts res hco
    (RZ.alcanzable_raices st halc).1 (JB.alcanzable_just h64 st halc) hcota h

end MOD

/- ===========================================================================
   Teorema 57 — lo que el modelo acepta, el crate lo acepta

   Decimo tramo del puente. Junta el teorema 56 con el de ausencia de panico
   (teoremas 20 y 26: `process_attestations` siempre devuelve, bajo los
   invariantes del estado).

   Que se prueba:

   - `modelo_acepta_crate_acepta`: si el modelo de la especificacion acepta
     las attestations de un bloque, el crate las acepta, y deja un estado
     que corresponde al que deja el modelo. Es la forma del enunciado que
     pide la revision de ethlambda, para esta funcion: "si el bloque cumple
     las condiciones de validez de la especificacion, la transicion lo
     acepta y produce exactamente el estado especificado". El teorema 56
     pedia ademas que el crate devolviera; aca sale solo.
   - `acepta_sii_modelo`: el crate acepta exactamente lo que acepta el
     modelo.
   - `modelo_acepta_crate_acepta_alcanzable`, `acepta_sii_modelo_alcanzable`:
     lo mismo sobre un estado alcanzable desde el genesis. De las
     hipotesis sobre el estado no queda ninguna.

   Hipotesis que quedan en la version alcanzable: `usize` de 64 bits; el
   bloque no trae mas de 4096 attestations; y los targets tienen slot menor
   que `2^62`.

   Lo que NO esta:

   - "Corresponde" es sobre los siete campos que mira la funcion, no una
     igualdad de estados enteros.
   - El resto de la transicion: `process_block_header` y `process_slots`
     contra el modelo. Dentro de `state_transition`, `process_attestations`
     recibe el estado que deja el header, que no es `GEN.Alcanzable`.
   - El modelo es el de `formal-leanSpec`. Que ese modelo sea fiel al
     leanSpec en Python no es algo que se pruebe aca.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/-- **Lo que el modelo acepta, el crate lo acepta.** Si el modelo de la
    especificacion acepta las attestations del bloque, el crate las acepta,
    y deja un estado que corresponde al que deja el modelo. Ya no se pide
    que el crate devuelva: sale del teorema de ausencia de panico. -/
theorem modelo_acepta_crate_acepta (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s s' : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hco : Corresponde st s)
    (hval : st.validators.items.val.length ≤ 4096)
    (hatts : atts.items.val.length ≤ 4096)
    (hv : VI.VentanaNoPasa st) (hh : HC.HistorialAcotado st)
    (hrb : RZ.RaicesBuenas st) (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (hm : LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s') :
    ∃ st', stf.process_attestations st atts = ok (.Ok (), st') ∧ Corresponde st' s' := by
  obtain ⟨⟨res, st'⟩, hr⟩ :=
    RZ.process_attestations_devuelve_con_invariante st atts hval hatts hv hh hrb
  obtain ⟨hres, hc⟩ := modelo_acepta h64 st st' s s' atts res hco hrb.1 hj hcota hm hr
  rw [hres] at hr
  exact ⟨st', hr, hc⟩

/-- **El crate acepta exactamente lo que acepta el modelo.** -/
theorem acepta_sii_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hco : Corresponde st s)
    (hval : st.validators.items.val.length ≤ 4096)
    (hatts : atts.items.val.length ≤ 4096)
    (hv : VI.VentanaNoPasa st) (hh : HC.HistorialAcotado st)
    (hrb : RZ.RaicesBuenas st) (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62) :
    (∃ st', stf.process_attestations st atts = ok (.Ok (), st')) ↔
    (∃ s', LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s') := by
  constructor
  · rintro ⟨st', h⟩
    obtain ⟨s', hs, -⟩ := acepta_modelo h64 st st' s atts hco hrb.1 hj hcota h
    exact ⟨s', hs⟩
  · rintro ⟨s', hm⟩
    obtain ⟨st', h, -⟩ :=
      modelo_acepta_crate_acepta h64 st s s' atts hco hval hatts hv hh hrb hj hcota hm
    exact ⟨st', h⟩

/-- Lo mismo sobre un estado alcanzable desde el genesis: de las hipotesis
    sobre el estado no queda ninguna. -/
theorem modelo_acepta_crate_acepta_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s s' : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable st)
    (hco : Corresponde st s)
    (hatts : atts.items.val.length ≤ 4096)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (hm : LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s') :
    ∃ st', stf.process_attestations st atts = ok (.Ok (), st') ∧ Corresponde st' s' := by
  obtain ⟨hv, hh, hval, -⟩ := GEN.alcanzable_cumple st h64 halc
  exact modelo_acepta_crate_acepta h64 st s s' atts hco hval hatts hv hh
    (RZ.alcanzable_raices st halc) (JB.alcanzable_just h64 st halc) hcota hm

theorem acepta_sii_modelo_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable st)
    (hco : Corresponde st s)
    (hatts : atts.items.val.length ≤ 4096)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62) :
    (∃ st', stf.process_attestations st atts = ok (.Ok (), st')) ↔
    (∃ s', LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s') := by
  obtain ⟨hv, hh, hval, -⟩ := GEN.alcanzable_cumple st h64 halc
  exact acepta_sii_modelo h64 st s atts hco hval hatts hv hh
    (RZ.alcanzable_raices st halc) (JB.alcanzable_just h64 st halc) hcota

end MOD

/- ===========================================================================
   Teorema 58 — `process_block_header` contra el modelo

   Undecimo tramo del puente. Sale de `process_attestations` y va a la otra
   mitad de `process_block`.

   El modelo no calcula ningun hash (lo dice su propio encabezado: la
   merkleizacion queda afuera). Por eso su header NO chequea que la raiz
   del padre que trae el bloque sea la del ultimo header del estado, y
   donde la especificacion anota esa raiz, el modelo anota la que trae el
   bloque. El crate si calcula y si chequea.

   Que se prueba:

   - `extender_modelo`: extender la ventana de justificados en el modelo es
     extenderla en el crate.
   - `aBloque`, `CorrespondeH`: el bloque del crate como bloque del modelo,
     y la correspondencia de estados ampliada con lo que mira el header
     (el slot y el slot del ultimo header).
   - `anclado_checkpoints`: el anclaje de los dos checkpoints en el primer
     bloque. El crate les cambia la raiz y les deja el slot; el modelo les
     pone el slot en 0. Coinciden cuando antes del primer bloque los dos
     estaban en el slot 0 (`AnclaBien`, que es la `AnchorWF` del modelo).
   - `header_modelo`: si el crate acepta el header, el modelo lo acepta, y
     los estados que quedan se corresponden.

   Una sola direccion, y no por falta de trabajo: la otra es FALSA. El
   modelo acepta headers que el crate rechaza, porque el crate chequea dos
   cosas que el modelo no tiene: la raiz del padre, y que el historial no
   pase de su capacidad. Lo que hay es un refinamiento: el crate es por lo
   menos tan estricto como el modelo.

   Lo que NO esta: que `AnclaBien` vale en todo estado alcanzable (es una
   hipotesis); `process_slots`; y juntar todo en la transicion entera.
   =========================================================================== -/

namespace MOD
open mini_stf
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   Extender la ventana.
   ==================================================================== -/

/-- Extender la ventana en el modelo es extenderla en el crate. -/
theorem extender_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (slots slots' : ssz.SszBitlist 262144#usize) (f t : Std.U64)
    (h : justified_slots_ops.extend_to_slot slots f t = ok slots') :
    LeanSpec.Forks.Lstar.JustifiedSlots.extendToSlot slots.bits.val.toArray
      (aSlot f) (aSlot t) = slots'.bits.val.toArray := by
  have ht : t.val < 2 ^ 64 := by scalar_tac
  obtain ⟨o, ho, hnone, hval⟩ := JS.relative_index_eq t f
  obtain ⟨hn, hs⟩ := of_triple_mayThrow (VC.extend_to_slot_largo_spec slots f t) h
  have heq := JS.extend_to_slot_eq slots slots' f t h
  unfold LeanSpec.Forks.Lstar.JustifiedSlots.extendToSlot
  rw [indice_modelo]
  by_cases hle : t.val ≤ f.val
  · rw [if_pos hle]
    have e : o = none := hnone.mpr hle
    rw [e] at ho
    rw [hn ho]
  · rw [if_neg hle]
    cases o with
    | none => exact absurd (hnone.mp rfl) hle
    | some idx =>
      have hidx : idx.val = t.val - f.val - 1 := by
        rw [hval idx rfl, h64]
        apply Nat.mod_eq_of_lt
        omega
      have hlen := hs idx ho
      show (if t.val - f.val - 1 + 1 ≤ slots.bits.val.toArray.size then slots.bits.val.toArray
        else slots.bits.val.toArray ++
          Array.replicate (t.val - f.val - 1 + 1 - slots.bits.val.toArray.size) false) = _
      rw [List.size_toArray]
      by_cases hya : t.val - f.val - 1 + 1 ≤ slots.bits.val.length
      · rw [if_pos hya]
        have e : slots'.bits.val.length = slots.bits.val.length := by
          rw [hlen, hidx]
          omega
        rw [heq, e]
        simp
      · rw [if_neg hya]
        have e : slots'.bits.val.length = t.val - f.val - 1 + 1 := by
          rw [hlen, hidx]
          omega
        rw [heq, e]
        apply Array.ext'
        simp

/- ====================================================================
   El bloque y lo que el header mira del estado.
   ==================================================================== -/

/-- Un bloque del crate, como bloque del modelo. -/
def aBloque (b : tipos.Block) : LeanSpec.Forks.Lstar.Block :=
  { slot := aSlot b.slot, proposerIndex := UInt64.ofNat b.proposer_index.val,
    parentRoot := aRaiz b.parent_root, stateRoot := aRaiz b.state_root,
    body := { attestations := (aAtts b.body.attestations).toArray } }

/-- El estado del modelo corresponde al del crate en lo que miran el header
    y las attestations: lo de `Corresponde`, el slot, y el slot del ultimo
    header. -/
def CorrespondeH (st : tipos.State) (s : LeanSpec.Forks.Lstar.State) : Prop :=
  Corresponde st s ∧ s.slot = aSlot st.slot ∧
  s.latestBlockHeader.slot = aSlot st.latest_block_header.slot

/-- Antes del primer bloque, los dos checkpoints estan en el slot 0. Es la
    `AnchorWF` del modelo, del lado del crate. -/
def AnclaBien (st : tipos.State) : Prop :=
  st.latest_block_header.slot.val = 0 →
    st.latest_justified.slot.val = 0 ∧ st.latest_finalized.slot.val = 0

theorem aSlot_cero (x : Std.U64) : aSlot x = 0 ↔ x.val = 0 := by
  constructor
  · intro h
    have h' := congrArg UInt64.toNat h
    rw [aSlot_toNat] at h'
    exact h'
  · intro h
    apply UInt64.toNat_inj.mp
    rw [aSlot_toNat, h]
    rfl

theorem anclado_campos (st : tipos.State) (pr : tipos.H256) :
    (HDR.anclado st pr).validators = st.validators ∧
    (HDR.anclado st pr).justifications_roots = st.justifications_roots ∧
    (HDR.anclado st pr).justifications_validators = st.justifications_validators ∧
    (HDR.anclado st pr).slot = st.slot := by
  unfold HDR.anclado
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Anclar los checkpoints en el crate, con `AnclaBien`, es lo que hace el
    modelo: el crate cambia la raiz y deja el slot, el modelo pone el slot
    en 0. -/
theorem anclado_checkpoints (st : tipos.State) (pr : tipos.H256) (hancla : AnclaBien st) :
    aCheckpoint (HDR.anclado st pr).latest_justified =
      (if st.latest_block_header.slot.val = 0
        then ({ root := aRaiz pr, slot := 0 } : LeanSpec.Forks.Lstar.Checkpoint)
        else aCheckpoint st.latest_justified) ∧
    aCheckpoint (HDR.anclado st pr).latest_finalized =
      (if st.latest_block_header.slot.val = 0
        then ({ root := aRaiz pr, slot := 0 } : LeanSpec.Forks.Lstar.Checkpoint)
        else aCheckpoint st.latest_finalized) := by
  unfold HDR.anclado
  by_cases hz : st.latest_block_header.slot.val = 0
  · have e : st.latest_block_header.slot = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
    obtain ⟨j0, f0⟩ := hancla hz
    rw [if_pos e, if_pos hz, if_pos hz]
    refine ⟨?_, ?_⟩
    · show ({ root := aRaiz pr, slot := aSlot st.latest_justified.slot } :
        LeanSpec.Forks.Lstar.Checkpoint) = _
      rw [(aSlot_cero _).mpr j0]
    · show ({ root := aRaiz pr, slot := aSlot st.latest_finalized.slot } :
        LeanSpec.Forks.Lstar.Checkpoint) = _
      rw [(aSlot_cero _).mpr f0]
  · have e : ¬ st.latest_block_header.slot = 0#u64 := fun e => hz (by rw [e]; rfl)
    rw [if_neg e, if_neg hz, if_neg hz]
    exact ⟨rfl, rfl⟩

/- ====================================================================
   El header.
   ==================================================================== -/

/-- **`process_block_header` contra el modelo.** Si el crate acepta el
    header del bloque, el modelo lo acepta, y los estados que quedan se
    corresponden. -/
theorem header_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (h : stf.process_block_header st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.processBlockHeader s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s' := by
  obtain ⟨pr, br, hpr, hbr, ⟨a1, a2, a3, a4, a5, a6⟩, hd1, hd2, u, hu, hext⟩ :=
    HDR.process_block_header_deja h64 st st' blk h
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, cs, ch⟩ := hco
  obtain ⟨k1, k2, k3, k4⟩ := anclado_campos st pr
  obtain ⟨kj, kf⟩ := anclado_checkpoints st pr hancla
  -- lo que deja el crate, campo por campo
  have f1 : st'.validators = st.validators := by rw [hd1]; exact k1
  have f2 : st'.justifications_roots = st.justifications_roots := by rw [hd1]; exact k2
  have f3 : st'.justifications_validators = st.justifications_validators := by
    rw [hd1]; exact k3
  have f4 : st'.slot = st.slot := by rw [hd1]; exact k4
  have f5 : st'.latest_justified = (HDR.anclado st pr).latest_justified := by rw [hd1]
  have f6 : st'.latest_finalized = (HDR.anclado st pr).latest_finalized := by rw [hd1]
  have f7 : st'.latest_block_header.slot = blk.slot := by rw [hd1]
  clear hd1
  have hcond : s.latestBlockHeader.slot = 0 ↔ st.latest_block_header.slot.val = 0 := by
    rw [ch]
    exact aSlot_cero _
  -- las cuatro guardas del modelo
  have g1 : ¬ (aBloque blk).slot ≠ s.slot := by
    show ¬ aSlot blk.slot ≠ s.slot
    rw [cs, a1]
    simp
  have g2 : ¬ (aBloque blk).slot ≤ s.latestBlockHeader.slot := by
    show ¬ aSlot blk.slot ≤ s.latestBlockHeader.slot
    rw [ch, aSlot_le]
    omega
  have g3 : ¬ s.validators.size = 0 := by
    rw [c1]
    exact a3
  have g4 : ¬ (aBloque blk).proposerIndex ≠
      LeanSpec.Forks.Lstar.ValidatorIndex.proposerForSlot (aBloque blk).slot
        s.validators.size := by
    show ¬ UInt64.ofNat blk.proposer_index.val ≠
      UInt64.ofNat ((aSlot blk.slot).toNat % s.validators.size)
    rw [aSlot_toNat, c1, a4]
    simp
  -- los checkpoints
  have hJ : (if s.latestBlockHeader.slot = 0
      then ({ root := (aBloque blk).parentRoot, slot := 0 } :
        LeanSpec.Forks.Lstar.Checkpoint)
      else s.latestJustified) = aCheckpoint st'.latest_justified := by
    rw [f5, kj]
    by_cases hz : st.latest_block_header.slot.val = 0
    · rw [if_pos hz, if_pos (hcond.mpr hz)]
      show ({ root := aRaiz blk.parent_root, slot := 0 } :
        LeanSpec.Forks.Lstar.Checkpoint) = _
      rw [a5]
    · rw [if_neg hz, if_neg (fun hx => hz (hcond.mp hx))]
      exact c4
  have hF : (if s.latestBlockHeader.slot = 0
      then ({ root := (aBloque blk).parentRoot, slot := 0 } :
        LeanSpec.Forks.Lstar.Checkpoint)
      else s.latestFinalized) = aCheckpoint st'.latest_finalized := by
    rw [f6, kf]
    by_cases hz : st.latest_block_header.slot.val = 0
    · rw [if_pos hz, if_pos (hcond.mpr hz)]
      show ({ root := aRaiz blk.parent_root, slot := 0 } :
        LeanSpec.Forks.Lstar.Checkpoint) = _
      rw [a5]
    · rw [if_neg hz, if_neg (fun hx => hz (hcond.mp hx))]
      exact c5
  -- la ventana
  have hfs : (if s.latestBlockHeader.slot = 0
      then ({ root := (aBloque blk).parentRoot, slot := 0 } :
        LeanSpec.Forks.Lstar.Checkpoint)
      else s.latestFinalized).slot = aSlot st.latest_finalized.slot := by
    by_cases hz : st.latest_block_header.slot.val = 0
    · rw [if_pos (hcond.mpr hz)]
      exact ((aSlot_cero _).mpr (hancla hz).2).symm
    · rw [if_neg (fun hx => hz (hcond.mp hx)), c5]
      rfl
  have hu' : (aBloque blk).slot - 1 = aSlot u := by
    show aSlot blk.slot - 1 = aSlot u
    apply UInt64.toNat_inj.mp
    have h1 : (1 : UInt64) ≤ aSlot blk.slot := by
      rw [UInt64.le_iff_toNat_le, aSlot_toNat]
      show 1 ≤ blk.slot.val
      omega
    rw [UInt64.toNat_sub_of_le _ _ h1, aSlot_toNat, aSlot_toNat]
    show blk.slot.val - 1 = u.val
    omega
  have hW : LeanSpec.Forks.Lstar.JustifiedSlots.extendToSlot s.justifiedSlots
      (if s.latestBlockHeader.slot = 0
        then ({ root := (aBloque blk).parentRoot, slot := 0 } :
          LeanSpec.Forks.Lstar.Checkpoint)
        else s.latestFinalized).slot ((aBloque blk).slot - 1) =
      st'.justified_slots.bits.val.toArray := by
    rw [hfs, hu', c3]
    exact extender_modelo h64 _ _ _ _ hext
  -- el historial
  have hH : (s.historicalBlockHashes.push (aBloque blk).parentRoot) ++
      Array.replicate ((aBloque blk).slot.toNat - s.latestBlockHeader.slot.toNat - 1)
        LeanSpec.SSZ.Bytes32.zero = aHist st'.historical_block_hashes.items.val := by
    show (s.historicalBlockHashes.push (aRaiz blk.parent_root)) ++
      Array.replicate ((aSlot blk.slot).toNat - s.latestBlockHeader.slot.toNat - 1)
        LeanSpec.SSZ.Bytes32.zero = _
    rw [hd2, c2, ch, aSlot_toNat, aSlot_toNat, ← aRaiz_zero, a5]
    apply Array.ext'
    simp [aHist]
  unfold LeanSpec.Forks.Lstar.State.processBlockHeader
  rw [if_neg g1, if_neg g2, if_neg g3, if_neg g4]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show s.validators.size = _
    rw [f1]
    exact c1
  · exact hH
  · exact hW
  · exact hJ
  · exact hF
  · show s.justificationsRoots = _
    rw [f2]
    exact c6
  · show s.justificationsValidators = _
    rw [f3]
    exact c7
  · show s.slot = _
    rw [f4]
    exact cs
  · show (aBloque blk).slot = _
    rw [f7]
    rfl

end MOD

/- ===========================================================================
   Teorema 59 — la transicion entera contra el modelo

   Duodecimo tramo del puente. Junta `process_slots`, el header (teorema 58)
   y las attestations (teorema 56) en `state_transition`.

   Que se prueba:

   - `process_block_acepta`, `state_transition_acepta`: del lado del crate,
     que una transicion aceptada es `process_slots`, el header y las
     attestations, cada uno aceptando, uno atras del otro; y que el estado
     que queda es el que dejan las attestations. El chequeo final de la
     raiz del estado no lo toca.
   - `atts_no_toca`: un bloque que `process_attestations` acepta deja el
     slot y el ultimo header como estaban.
   - `slots_modelo`: `process_slots` contra el modelo. En el modelo solo
     cambia el slot; en el crate ademas guarda la raiz del estado en el
     ultimo header, que la correspondencia no mira.
   - `bloque_modelo`: `process_block` contra el modelo.
   - `transicion_modelo`: si el crate acepta el bloque, el modelo de la
     especificacion lo acepta, y los estados que quedan se corresponden.
   - `transicion_modelo_alcanzable`: lo mismo sobre un estado alcanzable.

   Es un refinamiento, en una direccion: todo lo que el crate acepta es una
   transicion valida del modelo, con el mismo resultado. La otra direccion
   es falsa (teorema 58): el modelo no calcula hashes y acepta bloques que
   el crate rechaza por la raiz del padre, por la raiz del estado o por la
   capacidad del historial.

   La correspondencia que queda al final (`CorrespondeH st' s'`) es la que
   se pide al principio, asi que el enunciado se puede aplicar bloque tras
   bloque.

   Hipotesis: `usize` de 64 bits; targets del bloque con slot menor que
   `2^62`; raices pendientes sin repetir y el justificado marcado (valen en
   todo estado alcanzable); y `AnclaBien`.

   Lo que NO esta: que `AnclaBien` vale en todo estado alcanzable. La
   correspondencia no mira la config, el contenido de los validadores, ni
   las raices y el proponente del ultimo header.
   =========================================================================== -/

namespace MOD
open mini_stf
open Std.Tactic
open ST3 NP EX FIN SER VOT ESP DIC

set_option mvcgen.warning false

theorem header_refleja (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.process_block_header state block = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem atts_refleja (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.process_attestations state atts = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem slots_refleja (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.process_slots state t = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem block_refleja (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.process_block state block = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

section
attribute [local spec] HDR.branch_exacta_spec HDR.from_residual_exacta_spec
  ST3T.time_block_spec header_refleja atts_refleja

theorem process_block_acepta_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1 = .Ok () → ∃ st1,
        stf.process_block_header state block = ok (.Ok (), st1) ∧
        stf.process_attestations st1 block.body.attestations = ok (.Ok (), r.2) ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  -- el header y las attestations siguieron: los dos devolvieron `Ok`
  · rename_i g p1 hh cf1 u1 x1 p2 ha cf2 u2 x2 b1 b2
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Err e => cases b2.2 e rfl
      | Ok v2 => exact ⟨st1, hh, ha⟩
  -- las attestations cortaron: lo que se devuelve no es `Ok`
  · rename_i g p1 hh cf1 u1 x1 p2 ha cf2 res x2 b2 rr hr b1 hok
    obtain ⟨res2, st2⟩ := p2
    cases res2 with
    | Ok v => cases b2.1 v rfl
    | Err e =>
      have e1 := b2.2 e rfl
      cases e1
      have e2 := hr e rfl
      rw [e2] at hok
      cases hok
  -- el header corto: lo que se devuelve no es `Ok`
  · rename_i g p1 hh cf1 res x1 b1 rr hr hok
    obtain ⟨res1, st1⟩ := p1
    cases res1 with
    | Ok v => cases b1.1 v rfl
    | Err e =>
      have e1 := b1.2 e rfl
      cases e1
      have e2 := hr e rfl
      rw [e2] at hok
      cases hok
end

section
attribute [local spec] HDR.branch_exacta_spec HDR.from_residual_exacta_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_refleja block_refleja

theorem state_transition_acepta_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1 = .Ok () → ∃ st1,
        stf.process_slots state block.slot = ok (.Ok (), st1) ∧
        stf.process_block st1 block = ok (.Ok (), r.2) ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  -- la raiz del estado no coincide: lo que se devuelve no es `Ok`
  · rename_i hbad
    cases hbad
  -- todo siguio
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 u2 x2 raiz bb hnb b1 b2
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Err e => cases b2.2 e rfl
      | Ok v2 => exact ⟨st1, hs, hb⟩
  -- `process_block` corto
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 res x2 b2 rr hr b1 hok
    obtain ⟨res2, st2⟩ := p2
    cases res2 with
    | Ok v => cases b2.1 v rfl
    | Err e =>
      have e1 := b2.2 e rfl
      cases e1
      have e2 := hr e rfl
      rw [e2] at hok
      cases hok
  -- `process_slots` corto
  · rename_i g p1 hs cf1 res x1 b1 rr hr hok
    obtain ⟨res1, st1⟩ := p1
    cases res1 with
    | Ok v => cases b1.1 v rfl
    | Err e =>
      have e1 := b1.2 e rfl
      cases e1
      have e2 := hr e rfl
      rw [e2] at hok
      cases hok
end

/-- Cuando `process_block` acepta, el header acepto y las attestations
    aceptaron, una atras de la otra. -/
theorem process_block_acepta (state st' : tipos.State) (block : tipos.Block)
    (h : stf.process_block state block = ok (.Ok (), st')) :
    ∃ st1, stf.process_block_header state block = ok (.Ok (), st1) ∧
      stf.process_attestations st1 block.body.attestations = ok (.Ok (), st') :=
  of_triple_mayThrow (process_block_acepta_spec state block) h rfl

/-- Cuando `state_transition` acepta, aceptaron `process_slots`, el header
    y las attestations, en ese orden, y el estado que queda es el que dejan
    las attestations: el chequeo de la raiz del estado no lo toca. -/
theorem state_transition_acepta (state st' : tipos.State) (block : tipos.Block)
    (h : stf.state_transition state block = ok (.Ok (), st')) :
    ∃ st1 st2, stf.process_slots state block.slot = ok (.Ok (), st1) ∧
      stf.process_block_header st1 block = ok (.Ok (), st2) ∧
      stf.process_attestations st2 block.body.attestations = ok (.Ok (), st') := by
  obtain ⟨st1, hs, hb⟩ := of_triple_mayThrow (state_transition_acepta_spec state block) h rfl
  obtain ⟨st2, hh, ha⟩ := process_block_acepta st1 st' block hb
  exact ⟨st1, st2, hs, hh, ha⟩

/- ====================================================================
   Lo que las attestations no tocan: el slot y el ultimo header.
   ==================================================================== -/

theorem paso_slot_header
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) :
    st'.slot = st.slot ∧ st'.latest_block_header = st.latest_block_header := by
  cases h with
  | ya_fallo _ _ e => exact ⟨rfl, rfl⟩
  | descartado _ _ h1 h2 => exact ⟨rfl, rfl⟩
  | invalida _ _ e he => exact ⟨rfl, rfl⟩
  | sin_participantes _ _ hc hno => exact ⟨rfl, rfl⟩
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => exact ⟨rfl, rfl⟩
  | suma _ _ j1 _ p hc hsi hd he hs hm => exact ⟨rfl, rfl⟩
  | justifica _ _ j1 j2 _ p sb hc hsi hd he hs hm hbit hsac hnf => exact ⟨rfl, rfl⟩
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd he hs hm hbit hsac hf hfin =>
    rw [hfin.1]
    exact ⟨rfl, rfl⟩

theorem corre_slot_header
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s) :
    s.1.slot = s0.1.slot ∧ s.1.latest_block_header = s0.1.latest_block_header := by
  induction h with
  | cero => exact ⟨rfl, rfl⟩
  | mas i d s s' hc hd hp ih =>
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    obtain ⟨p1, p2⟩ := paso_slot_header hp
    exact ⟨p1.trans ih.1, p2.trans ih.2⟩

/-- Un bloque que `process_attestations` acepta deja el slot y el ultimo
    header como estaban. -/
theorem atts_no_toca (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hnd : st.justifications_roots.items.val.Nodup)
    (h : stf.process_attestations st atts = ok (.Ok (), st')) :
    st'.slot = st.slot ∧ st'.latest_block_header = st.latest_block_header := by
  obtain ⟨vc, j0, rts, stL, jL, hvc, hj0, hrts, hcorre, hser⟩ :=
    process_attestations_acepta_es_correr h64 st st' atts h
  obtain ⟨hb0, -, -⟩ := dic_inicial st vc j0 hj0 hnd
  obtain ⟨hbL, -⟩ := corre_a_dic hcorre hb0
  have hexL : Exacto vc.val jL := corre_exacto hcorre (exacto_inicial st vc j0 hj0 hnd)
  obtain ⟨e1, -⟩ := serializa_dic stL st' jL vc hser hbL (exacto_acotado hexL)
  obtain ⟨q1, q2⟩ := corre_slot_header hcorre
  have q1' : stL.slot = st.slot := q1
  have q2' : stL.latest_block_header = st.latest_block_header := q2
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact q1'
  · rw [e1]
    exact q2'

/-- Lo mismo en el modelo, para el slot. Para el header ya lo tiene el
    modelo (`processAttestations_header`). -/
theorem atts_modelo_slot (s s' : LeanSpec.Forks.Lstar.State)
    (atts : List LeanSpec.Forks.Lstar.AggregatedAttestation)
    (h : LeanSpec.Forks.Lstar.State.processAttestations s atts = .ok s') :
    s'.slot = s.slot := by
  unfold LeanSpec.Forks.Lstar.State.processAttestations at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · injection h with h'
            subst h'
            rfl

/- ====================================================================
   `process_slots`.
   ==================================================================== -/

/-- `processSlots` del modelo solo cambia el slot. -/
theorem processSlots_solo_slot (s : LeanSpec.Forks.Lstar.State) (target : LeanSpec.Slot) :
    LeanSpec.Forks.Lstar.State.processSlots s target =
      { s with slot := (LeanSpec.Forks.Lstar.State.processSlots s target).slot } := by
  induction s using LeanSpec.Forks.Lstar.State.processSlots.induct (target := target) with
  | case1 s hlt ih =>
    rw [LeanSpec.Forks.Lstar.State.processSlots, dif_pos hlt]
    exact ih
  | case2 s hnlt =>
    rw [LeanSpec.Forks.Lstar.State.processSlots, dif_neg hnlt]

/-- Lo que deja `process_slots` del crate cuando acepta. -/
theorem slots_deja (st st1 : tipos.State) (t : Std.U64)
    (h : stf.process_slots st t = ok (.Ok (), st1)) :
    st.slot.val < t.val ∧ ∃ raiz, st1 = PS.conRaiz st raiz t := by
  obtain ⟨h1, h2⟩ := PS.process_slots_exacta st t _ h
  by_cases hlt : st.slot.val < t.val
  · obtain ⟨raiz, -, -, e⟩ := h2 hlt
    cases e
    exact ⟨hlt, raiz, rfl⟩
  · have e := h1 (by omega)
    cases e

/-- **`process_slots` contra el modelo.** -/
theorem slots_modelo (st st1 : tipos.State) (s : LeanSpec.Forks.Lstar.State) (t : Std.U64)
    (hco : CorrespondeH st s)
    (h : stf.process_slots st t = ok (.Ok (), st1)) :
    CorrespondeH st1 (LeanSpec.Forks.Lstar.State.processSlots s (aSlot t)) := by
  obtain ⟨hlt, raiz, rfl⟩ := slots_deja st st1 t h
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, cs, ch⟩ := hco
  have hadv : (LeanSpec.Forks.Lstar.State.processSlots s (aSlot t)).slot = aSlot t := by
    apply LeanSpec.Forks.Lstar.State.process_slots_advances
    rw [cs, aSlot_le]
    omega
  rw [processSlots_solo_slot]
  exact ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, hadv, ch⟩

/- ====================================================================
   `process_block` y la transicion entera.
   ==================================================================== -/

/-- El header, cuando acepta, no toca las raices pendientes. -/
theorem header_no_toca_raices (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (blk : tipos.Block)
    (h : stf.process_block_header st blk = ok (.Ok (), st')) :
    st'.justifications_roots = st.justifications_roots := by
  obtain ⟨pr, br, -, -, -, hd1, -, -⟩ := HDR.process_block_header_deja h64 st st' blk h
  rw [hd1]
  exact (anclado_campos st pr).2.1

/-- **`process_block` contra el modelo.** Si el crate acepta el bloque, el
    modelo lo acepta, y los estados que quedan se corresponden. -/
theorem bloque_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (hnd : st.justifications_roots.items.val.Nodup) (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.process_block st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.processBlock s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s' := by
  obtain ⟨st1, hh, ha⟩ := process_block_acepta st st' blk h
  obtain ⟨s1, hs1, hc1, hsl1, hhd1⟩ := header_modelo h64 st st1 s blk hco hancla hh
  have hnd1 : st1.justifications_roots.items.val.Nodup := by
    rw [header_no_toca_raices h64 st st1 blk hh]
    exact hnd
  have hj1 : JB.JustBien st1 := JB.header_conserva h64 st st1 blk _ hh hj
  obtain ⟨s', hs', hc'⟩ :=
    acepta_modelo h64 st1 st' s1 blk.body.attestations hc1 hnd1 hj1 hcota ha
  obtain ⟨n1, n2⟩ := atts_no_toca h64 st1 st' blk.body.attestations hnd1 ha
  have m1 := atts_modelo_slot s1 s' _ hs'
  have m2 := LeanSpec.Forks.Lstar.State.processAttestations_header s1 s' _ hs'
  refine ⟨s', ?_, hc', ?_, ?_⟩
  · unfold LeanSpec.Forks.Lstar.State.processBlock
    rw [hs1]
    exact hs'
  · rw [m1, n1]
    exact hsl1
  · rw [m2, n2]
    exact hhd1

/-- **La transicion entera contra el modelo.** Si el crate acepta el bloque,
    el modelo de la especificacion lo acepta, y los estados que quedan se
    corresponden. -/
theorem transicion_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (hnd : st.justifications_roots.items.val.Nodup) (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s' := by
  obtain ⟨st1, hs, hb⟩ := of_triple_mayThrow (state_transition_acepta_spec st blk) h rfl
  have hco1 := slots_modelo st st1 s blk.slot hco hs
  have hj1 : JB.JustBien st1 := JB.slots_conserva st st1 blk.slot _ hs hj
  obtain ⟨hlt, raiz, e⟩ := slots_deja st st1 blk.slot hs
  have hnd1 : st1.justifications_roots.items.val.Nodup := by
    rw [e]
    exact hnd
  have hancla1 : AnclaBien st1 := by
    rw [e]
    exact hancla
  have g : ¬ (aBloque blk).slot ≤ s.slot := by
    show ¬ aSlot blk.slot ≤ s.slot
    rw [hco.2.1, aSlot_le]
    omega
  unfold LeanSpec.Forks.Lstar.State.transition
  rw [if_neg g]
  exact bloque_modelo h64 st1 st' _ blk hco1 hancla1 hnd1 hj1 hcota hb

/-- Lo mismo sobre un estado alcanzable desde el genesis. De las hipotesis
    sobre el estado queda una: `AnclaBien`. -/
theorem transicion_modelo_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (halc : GEN.Alcanzable st)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s' :=
  transicion_modelo h64 st st' s blk hco hancla (RZ.alcanzable_raices st halc).1
    (JB.alcanzable_just h64 st halc) hcota h

end MOD

/- ===========================================================================
   Teorema 60 — `AnclaBien` vale en todo estado alcanzable

   Cierra la hipotesis que le quedaba al teorema 59 sobre estados
   alcanzables. Es un hecho del crate solo; esta en este archivo porque
   `AnclaBien` se definio aca.

   Que se prueba:

   - `process_block_hizo`, `state_transition_hizo`: que estado dejan esas
     dos funciones, acepten o rechacen. El de la ultima parte que corrio.
   - `header_ancla`: el header conserva `AnclaBien`, acepte o rechace; y si
     acepta, el ultimo header queda en un slot mayor que 0.
   - `transicion_ancla`: la transicion de un bloque conserva `AnclaBien`,
     acepte el bloque o lo rechace.
   - `alcanzable_ancla`: en todo estado alcanzable desde el genesis, si el
     ultimo header esta en el slot 0, los dos checkpoints estan en el slot
     0.
   - `transicion_modelo_desde_genesis`: el teorema 59 sobre un estado
     alcanzable, ya sin hipotesis sobre el estado. Quedan `usize` de 64
     bits y los targets con slot menor que `2^62`.

   Por que no es inmediato. Las attestations, solas, NO conservan
   `AnclaBien`: con el ultimo header en el slot 0 pueden justificar un slot
   mayor. Dentro de `process_block` corren despues de un header aceptado, y
   un header aceptado deja el ultimo header en el slot del bloque, que es
   mayor que 0; las attestations no tocan el header, asi que la condicion
   queda vacia. Y un header rechazado no mueve los slots de los
   checkpoints.

   Lo que NO esta: la correspondencia entre el genesis del crate y el del
   modelo. Con eso el enunciado arrancaria del genesis y no de un par de
   estados que ya se corresponden.
   =========================================================================== -/

namespace MOD
open mini_stf
open Std.Tactic
open ST3 NP EX FIN SER VOT ESP DIC

set_option mvcgen.warning false

/- ====================================================================
   Que hace una transicion, acepte o rechace.
   ==================================================================== -/

section
attribute [local spec] HDR.branch_exacta_spec HDR.from_residual_exacta_spec
  ST3T.time_block_spec header_refleja atts_refleja

theorem process_block_hizo_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ ∃ p1,
        stf.process_block_header state block = ok p1 ∧
        (r.2 = p1.2 ∨
         (p1.1 = .Ok () ∧ ∃ p2,
            stf.process_attestations p1.2 block.body.attestations = ok p2 ∧
            r.2 = p2.2)) ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  · rename_i g p1 hh cf1 u1 x1 p2 ha cf2 u2 x2 b1 b2
    have hp1 : p1.1 = .Ok () := by
      cases hres : p1.1 with
      | Ok v => rfl
      | Err e => cases b1.2 e hres
    exact ⟨p1, hh, Or.inr ⟨hp1, p2, ha, rfl⟩⟩
  · rename_i g p1 hh cf1 u1 x1 p2 ha cf2 res x2 b2 rr hr b1
    have hp1 : p1.1 = .Ok () := by
      cases hres : p1.1 with
      | Ok v => rfl
      | Err e => cases b1.2 e hres
    exact ⟨p1, hh, Or.inr ⟨hp1, p2, ha, rfl⟩⟩
  · rename_i g p1 hh cf1 res x1 b1 rr hr
    exact ⟨p1, hh, Or.inl rfl⟩
end

section
attribute [local spec] HDR.branch_exacta_spec HDR.from_residual_exacta_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_refleja block_refleja

theorem state_transition_hizo_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ ∃ p1,
        stf.process_slots state block.slot = ok p1 ∧
        (r.2 = p1.2 ∨ ∃ p2, stf.process_block p1.2 block = ok p2 ∧ r.2 = p2.2) ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 u2 x2 raiz bb hbt b1 b2
    exact ⟨p1, hs, Or.inr ⟨p2, hb, rfl⟩⟩
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 u2 x2 raiz bb hbt b1 b2
    exact ⟨p1, hs, Or.inr ⟨p2, hb, rfl⟩⟩
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 res x2 b2 rr hr b1
    exact ⟨p1, hs, Or.inr ⟨p2, hb, rfl⟩⟩
  · rename_i g p1 hs cf1 res x1 b1 rr hr
    exact ⟨p1, hs, Or.inl rfl⟩
end

/-- Que estado deja `process_block`, acepte o rechace: el del header, si el
    header rechazo; el de las attestations, si el header acepto. -/
theorem process_block_hizo (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_block state block = ok (res, st')) :
    ∃ p1, stf.process_block_header state block = ok p1 ∧
      (st' = p1.2 ∨
       (p1.1 = .Ok () ∧ ∃ p2,
          stf.process_attestations p1.2 block.body.attestations = ok p2 ∧ st' = p2.2)) :=
  of_triple_mayThrow (process_block_hizo_spec state block) h

/-- Que estado deja `state_transition`, acepte o rechace: el de
    `process_slots`, o el de `process_block` corrido despues. -/
theorem state_transition_hizo (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition state block = ok (res, st')) :
    ∃ p1, stf.process_slots state block.slot = ok p1 ∧
      (st' = p1.2 ∨ ∃ p2, stf.process_block p1.2 block = ok p2 ∧ st' = p2.2) :=
  of_triple_mayThrow (state_transition_hizo_spec state block) h

/- ====================================================================
   `AnclaBien` a lo largo de la transicion.
   ==================================================================== -/

theorem slots_ancla (st st' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots st t = ok (res, st')) (ha : AnclaBien st) : AnclaBien st' := by
  obtain ⟨h1, h2⟩ := PS.process_slots_exacta st t _ h
  by_cases hlt : st.slot.val < t.val
  · obtain ⟨raiz, -, -, e⟩ := h2 hlt
    cases e
    exact ha
  · have e := h1 (by omega)
    cases e
    exact ha

/-- El header conserva `AnclaBien`, acepte o rechace; y si acepta, el
    ultimo header queda en un slot mayor que 0. -/
theorem header_ancla (h64 : UScalarTy.Usize.numBits = 64) (st st' : tipos.State)
    (blk : tipos.Block) (res : core.result.Result Unit stf.Error)
    (h : stf.process_block_header st blk = ok (res, st')) (ha : AnclaBien st) :
    AnclaBien st' ∧ (res = .Ok () → st'.latest_block_header.slot.val ≠ 0) := by
  cases res with
  | Err e =>
    refine ⟨?_, fun hx => (by cases hx)⟩
    rcases HDR.process_block_header_rechaza h64 st st' blk e h with e1 | ⟨pr, g, l, -, -, e1⟩
    · rw [e1]
      exact ha
    · rw [e1]
      obtain ⟨a1, a2, -⟩ := JB.anclado_slots st pr
      have hh : (HDR.anclado st pr).latest_block_header = st.latest_block_header := by
        unfold HDR.anclado
        split <;> rfl
      unfold AnclaBien
      intro hz
      rw [hh] at hz
      rw [a1, a2]
      exact ha hz
  | Ok u =>
    cases u
    obtain ⟨pr, br, -, -, ⟨-, a2, -⟩, hd1, -⟩ :=
      HDR.process_block_header_deja h64 st st' blk h
    have f7 : st'.latest_block_header.slot = blk.slot := by rw [hd1]
    have hne : st'.latest_block_header.slot.val ≠ 0 := by
      rw [f7]
      omega
    exact ⟨fun hz => absurd hz hne, fun _ => hne⟩

/-- `process_block` conserva `AnclaBien`, acepte o rechace. Las attestations
    solas no la conservan; aca corren despues de un header aceptado, que
    deja el slot del ultimo header mayor que 0, y no lo tocan. -/
theorem block_ancla (h64 : UScalarTy.Usize.numBits = 64) (st st' : tipos.State)
    (blk : tipos.Block) (res : core.result.Result Unit stf.Error)
    (h : stf.process_block st blk = ok (res, st')) (ha : AnclaBien st) : AnclaBien st' := by
  obtain ⟨⟨r1, st1⟩, hh, hcase⟩ := process_block_hizo st st' blk res h
  obtain ⟨ha1, hne⟩ := header_ancla h64 st st1 blk r1 hh ha
  rcases hcase with e | ⟨hok, ⟨r2, st2⟩, hat, e⟩
  · rw [e]
    exact ha1
  · have hhd : st2.latest_block_header = st1.latest_block_header :=
      of_triple_mayThrow (ST2.process_attestations_header_spec st1 blk.body.attestations) hat
    rw [e]
    unfold AnclaBien
    intro hz
    have hz' : st2.latest_block_header.slot.val = 0 := hz
    rw [hhd] at hz'
    exact absurd hz' (hne hok)

/-- La transicion de un bloque conserva `AnclaBien`, acepte el bloque o lo
    rechace. -/
theorem transicion_ancla (h64 : UScalarTy.Usize.numBits = 64) (st st' : tipos.State)
    (blk : tipos.Block) (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition st blk = ok (res, st')) (ha : AnclaBien st) : AnclaBien st' := by
  obtain ⟨⟨r1, st1⟩, hs, hcase⟩ := state_transition_hizo st st' blk res h
  have ha1 : AnclaBien st1 := slots_ancla st st1 blk.slot r1 hs ha
  rcases hcase with e | ⟨⟨r2, st2⟩, hb, e⟩
  · rw [e]
    exact ha1
  · rw [e]
    exact block_ancla h64 st1 st2 blk r2 hb ha1

/-- **En todo estado alcanzable desde el genesis vale `AnclaBien`.** -/
theorem alcanzable_ancla (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (halc : GEN.Alcanzable st) : AnclaBien st := by
  induction halc with
  | genesis t vs st h =>
    obtain ⟨-, -, -, -, hlj, hlf, -⟩ := of_triple_mayThrow (GEN.from_genesis_spec t vs) h
    intro _
    rw [hlf, hlj]
    exact ⟨rfl, rfl⟩
  | paso st st' block res _ h ih =>
    exact transicion_ancla h64 st st' block res h ih

/-- **La transicion entera contra el modelo, sobre un estado alcanzable.**
    Ya sin hipotesis sobre el estado. -/
theorem transicion_modelo_desde_genesis (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (halc : GEN.Alcanzable st)
    (hco : CorrespondeH st s)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s' :=
  transicion_modelo_alcanzable h64 st st' s blk halc hco (alcanzable_ancla h64 st halc) hcota h

end MOD

/- ===========================================================================
   Teorema 61 — desde el genesis: una secuencia de bloques contra el modelo

   Ultimo tramo del puente. Con esto el enunciado deja de partir de "dos
   estados que se corresponden".

   Que se prueba:

   - `genesis_modelo`: el estado que arma `from_genesis` en el crate
     corresponde (`CorrespondeH`) al que arma `generateGenesis` en el
     modelo, con la misma cantidad de validadores.
   - `Acepta st blks st'`: el crate acepta los bloques de la lista, uno
     atras del otro.
   - `secuencia_modelo`: desde un estado alcanzable, toda secuencia de
     bloques que el crate acepta, el modelo la acepta, y los estados finales
     se corresponden.
   - `desde_genesis_modelo`: lo mismo arrancando del genesis de cada lado.

   Hipotesis: `usize` de 64 bits; los targets de todos los bloques con slot
   menor que `2^62`; y `hraiz`, de la que habla el punto que sigue.

   Lo que NO esta: `hraiz`. `genesis_modelo` pide que la raiz del checkpoint
   con que arranca el crate sea la raiz cero. Es lo que da
   `Checkpoint::default()` en Rust, pero la descripcion del genesis que
   tiene el paquete (`GEN.EsGenesis`, teorema 23) solo dice el slot, no la
   raiz, y la traduccion del arreglo por defecto no se reduce sola. Va como
   hipotesis explicita. Y sigue valiendo lo del teorema 59: es una
   direccion, y la correspondencia mira los campos que usan las funciones.
   =========================================================================== -/

namespace MOD
open mini_stf
open Std.Tactic
open ST3 NP EX FIN SER VOT ESP DIC

/- ====================================================================
   El genesis.
   ==================================================================== -/

/-- **El genesis del crate corresponde al del modelo.** Pide un dato que la
    descripcion del genesis del crate (`GEN.EsGenesis`) no trae: que la raiz
    del checkpoint por defecto es la raiz cero. -/
theorem genesis_modelo (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator)
    (st : tipos.State) (vsm : LeanSpec.Forks.Lstar.Validators)
    (hvs : vsm.size = vs.val.length)
    (hraiz : st.latest_justified.root = tipos.H256.ZERO)
    (h : tipos.State.from_genesis t vs = ok st) :
    CorrespondeH st
      (LeanSpec.Forks.Lstar.State.generateGenesis (UInt64.ofNat t.val) vsm) := by
  obtain ⟨hs, hhs, hhist, hjs, hlj, hlf, hval, hroots, hjv, -⟩ :=
    of_triple_mayThrow (GEN.from_genesis_spec t vs) h
  have hck : aCheckpoint st.latest_justified =
      ({ root := LeanSpec.SSZ.Bytes32.zero, slot := 0 } :
        LeanSpec.Forks.Lstar.Checkpoint) := by
    show ({ root := aRaiz st.latest_justified.root, slot := aSlot st.latest_justified.slot } :
      LeanSpec.Forks.Lstar.Checkpoint) = _
    rw [hraiz, aRaiz_zero, (aSlot_cero _).mpr (by rw [hlj]; rfl)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show vsm.size = _
    rw [hval]
    exact hvs
  · show (#[] : Array LeanSpec.Root) = aHist st.historical_block_hashes.items.val
    rw [hhist]
    rfl
  · show (#[] : Array Bool) = st.justified_slots.bits.val.toArray
    rw [hjs]
  · exact hck.symm
  · rw [hlf]
    exact hck.symm
  · show (#[] : Array LeanSpec.Root) = aHist st.justifications_roots.items.val
    rw [hroots]
    rfl
  · show (#[] : Array Bool) = st.justifications_validators.bits.val.toArray
    rw [hjv]
  · show (0 : LeanSpec.Slot) = aSlot st.slot
    exact ((aSlot_cero _).mpr (by rw [hs]; rfl)).symm
  · show (0 : LeanSpec.Slot) = aSlot st.latest_block_header.slot
    exact ((aSlot_cero _).mpr (by rw [hhs]; rfl)).symm

/- ====================================================================
   Una secuencia de bloques.
   ==================================================================== -/

/-- El crate acepta los bloques de la lista, uno atras del otro, y queda en
    el ultimo estado. -/
inductive Acepta : tipos.State → List tipos.Block → tipos.State → Prop
  | nada (st : tipos.State) : Acepta st [] st
  | mas (st st1 st' : tipos.State) (blk : tipos.Block) (resto : List tipos.Block) :
      stf.state_transition st blk = ok (.Ok (), st1) → Acepta st1 resto st' →
      Acepta st (blk :: resto) st'

/-- **Una secuencia de bloques.** Desde un estado alcanzable, toda secuencia
    de bloques que el crate acepta, el modelo la acepta, y los estados
    finales se corresponden. -/
theorem secuencia_modelo (h64 : UScalarTy.Usize.numBits = 64)
    {st st' : tipos.State} {blks : List tipos.Block} (hac : Acepta st blks st')
    (s : LeanSpec.Forks.Lstar.State) (halc : GEN.Alcanzable st) (hco : CorrespondeH st s)
    (hcota : ∀ blk ∈ blks, ∀ d ∈ DAT.datosDe blk.body.attestations,
      d.target.slot.val < 2 ^ 62) :
    ∃ s', (blks.map aBloque).foldlM LeanSpec.Forks.Lstar.State.transition s = .ok s' ∧
      CorrespondeH st' s' ∧ GEN.Alcanzable st' := by
  induction hac generalizing s with
  | nada st => exact ⟨s, rfl, hco, halc⟩
  | mas st st1 st' blk resto h hresto ih =>
    obtain ⟨s1, hs1, hco1⟩ := transicion_modelo_desde_genesis h64 st st1 s blk halc hco
      (hcota blk (by simp)) h
    have halc1 : GEN.Alcanzable st1 := GEN.Alcanzable.paso st st1 blk _ halc h
    obtain ⟨s', hs', hco', halc'⟩ := ih s1 halc1 hco1
      (fun b hb => hcota b (List.mem_cons_of_mem _ hb))
    refine ⟨s', ?_, hco', halc'⟩
    rw [List.map_cons, List.foldlM_cons, hs1]
    exact hs'

/-- **Desde el genesis.** Toda secuencia de bloques que el crate acepta desde
    el genesis, el modelo la acepta desde el suyo, y los estados finales se
    corresponden. -/
theorem desde_genesis_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) (st0 st' : tipos.State)
    (vsm : LeanSpec.Forks.Lstar.Validators) (blks : List tipos.Block)
    (hvs : vsm.size = vs.val.length)
    (hraiz : st0.latest_justified.root = tipos.H256.ZERO)
    (hg : tipos.State.from_genesis t vs = ok st0)
    (hac : Acepta st0 blks st')
    (hcota : ∀ blk ∈ blks, ∀ d ∈ DAT.datosDe blk.body.attestations,
      d.target.slot.val < 2 ^ 62) :
    ∃ s', (blks.map aBloque).foldlM LeanSpec.Forks.Lstar.State.transition
        (LeanSpec.Forks.Lstar.State.generateGenesis (UInt64.ofNat t.val) vsm) = .ok s' ∧
      CorrespondeH st' s' := by
  obtain ⟨s', hs', hco', -⟩ := secuencia_modelo h64 hac _
    (GEN.Alcanzable.genesis t vs st0 hg) (genesis_modelo t vs st0 vsm hvs hraiz hg) hcota
  exact ⟨s', hs', hco'⟩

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
#print axioms MOD.sumar_modelo
#print axioms MOD.contar_modelo
#print axioms MOD.rep_buscar
#print axioms MOD.rep_insertar
#print axioms MOD.paso_sin_participantes_modelo
#print axioms MOD.paso_bit_fuera_modelo
#print axioms MOD.paso_suma_modelo
#print axioms MOD.sin_justificable_modelo
#print axioms MOD.rep_borrar
#print axioms MOD.sin_empate
#print axioms MOD.justificar_modelo
#print axioms MOD.paso_justifica_modelo
#print axioms MOD.rootToSlot_exacta
#print axioms MOD.queda_modelo
#print axioms MOD.rep_filtrar
#print axioms MOD.finalizar_modelo
#print axioms MOD.paso_finaliza_modelo
#print axioms MOD.paso_modelo
#print axioms MOD.att_en
#print axioms MOD.paso_historial
#print axioms MOD.corre_modelo
#print axioms MOD.aDatos_beq
#print axioms MOD.distintos_modelo
#print axioms MOD.tramo_modelo
#print axioms MOD.rep_inicial
#print axioms MOD.arranque_modelo
#print axioms MOD.lexLe_modelo
#print axioms MOD.ordenadas_modelo
#print axioms MOD.exacto_inicial
#print axioms MOD.corre_exacto
#print axioms MOD.corre_validadores
#print axioms MOD.empaquetar_modelo
#print axioms MOD.cierre_modelo
#print axioms MOD.process_attestations_modelo
#print axioms MOD.acepta_modelo
#print axioms MOD.rechaza_modelo
#print axioms MOD.modelo_acepta
#print axioms MOD.process_attestations_modelo_alcanzable
#print axioms MOD.modelo_acepta_crate_acepta
#print axioms MOD.acepta_sii_modelo
#print axioms MOD.modelo_acepta_crate_acepta_alcanzable
#print axioms MOD.acepta_sii_modelo_alcanzable
#print axioms MOD.extender_modelo
#print axioms MOD.anclado_checkpoints
#print axioms MOD.header_modelo
#print axioms MOD.process_block_acepta
#print axioms MOD.state_transition_acepta
#print axioms MOD.atts_no_toca
#print axioms MOD.slots_modelo
#print axioms MOD.bloque_modelo
#print axioms MOD.transicion_modelo
#print axioms MOD.transicion_modelo_alcanzable
#print axioms MOD.process_block_hizo
#print axioms MOD.state_transition_hizo
#print axioms MOD.header_ancla
#print axioms MOD.transicion_ancla
#print axioms MOD.alcanzable_ancla
#print axioms MOD.transicion_modelo_desde_genesis
#print axioms MOD.genesis_modelo
#print axioms MOD.secuencia_modelo
#print axioms MOD.desde_genesis_modelo
