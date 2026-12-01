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

#print axioms MOD.indice_modelo
#print axioms MOD.consulta_modelo
#print axioms MOD.justificado_modelo
#print axioms MOD.sin_justificar_modelo
#print axioms MOD.fuera_modelo
#print axioms MOD.aRaiz_inj
#print axioms MOD.aRaiz_beq
