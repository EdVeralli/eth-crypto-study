/- Parte de `ProofObligations`: los teoremas escritos a mano sobre las
   definiciones extraidas. El indice, con todos los modulos y los
   `#print axioms`, esta en `../ProofObligations.lean`.
-/
-- Importa la extraccion, NO el modulo raiz `MiniStf`: ese importa a
-- `Verification`, asi que `import MiniStf` aca es un ciclo
-- ("bad import 'MiniStf'").
import MiniStf.Extraction
-- `Hax` trae `loop_spec` via Aeneas, `mvcgen` y `PostCond.mayThrow`.
import Hax
import MiniStf.Verification.ProofObligations.Checkpoints

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 9: la ventana de slots justificados (17 nov 2026)

   Los cuatro teoremas con los que empezo el analisis, sobre
   `justified_slots_ops`: la lista de bits que guarda que slots estan
   justificados, con indices relativos al slot finalizado. Todo lo anterior
   de este archivo la esquivo a proposito; aca se entra.

     1. `extend_to_slot` no pierde bits. Forma exacta: solo agrega ceros al
        final.
     2. Ida y vuelta: despues de `set_justified(s)`, `is_slot_justified(s)`
        devuelve `Ok(true)`.
     3. `shift_window` corre sin deformar. Forma exacta: la lista nueva es la
        vieja sin sus primeros `delta` bits.
     4. El compuesto: cuando la finalidad avanza y la ventana se corre, todo
        slot que sigue por encima del limite nuevo se reporta igual que antes.

   Como esta armado:

     - Una capa base con lo que hacen `get`, `set`, `len`, `with_length` y
       `relative_index`, como ECUACIONES: `get s i = ok (s.bits[i]?)`. Para
       eso hubo que desarmar los modelos de `core` hasta el fondo (indices de
       slice, `vec![false; n]`, la resta con desborde). A diferencia de los
       teoremas anteriores, estas ecuaciones dicen que la operacion DEVUELVE,
       no "si devuelve".
     - Dos invariantes sobre listas, `Copiado` y `Desplazado`, con sus lemas
       de paso demostrados en Lean puro, sin nada de Rust.
     - Los dos loops de copia, con el mismo `loop_spec` de siempre: tres
       objetivos cada uno (bit en uno, bit en cero, fin del rango), cerrados
       con los lemas de paso.

   Dos cosas a tener presentes al leer los enunciados:

     - Los puntos 2 y 4 concluyen que `is_slot_justified` DEVUELVE `Ok`: no
       son condicionales en esa segunda llamada. Si lo son en la primera
       (`set_justified`, `shift_window`), como todo lo demas.
     - Hasta el 16 dic 2026 el punto 4 pedia que la distancia entre el slot
       y el finalizado entrara en un `usize`. El codigo original hacia
       `idx as usize`, que en 32 bits trunca: dos slots a distancia 2^32
       compartian bit. Desde el parche de ethlambda la conversion es
       chequeada, y si no entra `is_slot_justified` responde con un error:
       que haya respondido `Ok` ya dice que entra (`entra_si_responde`).
   =========================================================================== -/

namespace JS
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

theorem get_eq {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) :
    ssz.SszBitlist.get s i = ok (s.bits.val[i.val]?) := by
  unfold ssz.SszBitlist.get
  simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]
  by_cases h : i.val < s.bits.val.length
  · simp [h, core.Slice.Insts.CoreOpsIndexIndex.index,
      core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
      Slice.index_usize]
  · simp [h]

theorem len_eq {N : Std.Usize} (s : ssz.SszBitlist N) :
    ∃ n : Std.Usize, ssz.SszBitlist.len s = ok n ∧ n.val = s.bits.val.length := by
  unfold ssz.SszBitlist.len
  simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len]

theorem set_eq {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ∃ r, ssz.SszBitlist.set s i v = ok r ∧
      r.2.bits.val = s.bits.val.set i.val v ∧
      (r.1 = core.result.Result.Ok () ↔ i.val < s.bits.val.length) := by
  unfold ssz.SszBitlist.set
  simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut,
    core.slice.Slice.get_mut, alloc.vec.Vec.as_mut_slice,
    rust_primitives.sequence.seq_to_slice_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.bits.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize]
  · simp [h]
    first
      | exact (List.set_eq_of_length_le (by omega)).symm
      | (apply List.ext_getElem?; intro k; simp [List.getElem?_set]; intro hk; omega)

theorem mapM_ok {α : Type} (l : List α) :
    List.mapM (fun x : α => (ok x : RustM α)) l = ok l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.mapM_cons, ih]; rfl

theorem with_length_eq (N l : Std.Usize) (b : ssz.SszBitlist N)
    (h : ssz.SszBitlist.with_length N l = ok (core.result.Result.Ok b)) :
    b.bits.val = List.replicate l.val false := by
  have hclone : (core.Bool.Insts.CoreCloneClone.clone) = fun x : Bool => (ok x : RustM Bool) := by
    funext x; rfl
  unfold ssz.SszBitlist.with_length at h
  simp [alloc.vec.from_elem, rust_primitives.sequence.seq_create, hclone, mapM_ok] at h
  by_cases hN : N.val < l.val
  · simp [hN] at h
  · by_cases h0 : l.val = 0
    · simp [hN, h0] at h
      rw [← h]
      simp [Slice.new, h0]
    · have hlt : l.val - 1 < Usize.max := by scalar_tac
      simp [hN, h0, hlt] at h
      rw [← h]
      show List.replicate (l.val - 1) false ++ [false] = List.replicate l.val false
      have e : l.val = (l.val - 1) + 1 := by omega
      rw [e, List.replicate_succ']
      simp

theorem sub_val (x y : Std.U64) (h : y.val ≤ x.val) :
    ((⟨x.bv - y.bv⟩ : Std.U64)).val = x.val - y.val := by
  show (x.bv - y.bv).toNat = x.bv.toNat - y.bv.toNat
  exact BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h)

theorem checked_sub_eq (x y : Std.U64) :
    core.num.U64.checked_sub x y =
      ok (if x.val < y.val then none else some (⟨x.bv - y.bv⟩ : Std.U64)) := by
  simp [core.num.U64.checked_sub, core.num.U64.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_u64, uoverflowing_sub]
  split <;> simp_all

/-- `out_of_range` arma el error con el largo de la lista; devuelve siempre. -/
theorem out_of_range_eq (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64) :
    ∃ n : Std.Usize, n.val = slots.bits.val.length ∧
      justified_slots_ops.out_of_range slots f t =
        ok (stf.Error.JustifiedSlotOutOfRange t f n) := by
  obtain ⟨n, hn, hval⟩ := len_eq slots
  refine ⟨n, hval, ?_⟩
  unfold justified_slots_ops.out_of_range
  rw [hn]
  rfl

/-- `relative_index`: nunca entra en panico; da `none` exactamente cuando el
    slot no esta por encima del finalizado, y si no el indice es la distancia
    menos uno. Desde dic 2026 lo devuelve como `u64`, sin pasarlo por
    `as usize`: la conversion la hace despues `a_usize`, chequeada. -/
theorem relative_index_eq (t f : Std.U64) :
    ∃ o, justified_slots_ops.relative_index t f = ok o ∧
      (o = none ↔ t.val ≤ f.val) ∧
      (∀ i : Std.U64, o = some i → i.val = t.val - f.val - 1) := by
  unfold justified_slots_ops.relative_index
  rw [checked_sub_eq]
  by_cases h1 : t.val < f.val
  · refine ⟨none, ?_, ?_, ?_⟩
    · simp [h1, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · simp; omega
    · intro i hi; cases hi
  · have hv := sub_val t f (by omega)
    by_cases h2 : t.val = f.val
    · refine ⟨none, ?_, ?_, ?_⟩
      · simp [h1, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          checked_sub_eq, hv, h2]
      · simp; omega
      · intro i hi; cases hi
    · have h3 : ¬ ((⟨t.bv - f.bv⟩ : Std.U64)).val < (1#u64).val := by
        rw [hv]; simp; omega
      have hv2 := sub_val (⟨t.bv - f.bv⟩ : Std.U64) 1#u64 (by rw [hv]; simp; omega)
      have h4 : ¬ ((⟨t.bv - f.bv⟩ : Std.U64)).val = 0 := by rw [hv]; omega
      refine ⟨some (⟨(⟨t.bv - f.bv⟩ : Std.U64).bv - (1#u64).bv⟩ : Std.U64), ?_, ?_, ?_⟩
      · simp [h1, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          checked_sub_eq, h3, h4]
      · simp; omega
      · intro i hi
        injection hi with hi
        rw [← hi, hv2, hv]
        first | rfl | scalar_tac

/-- El indice relativo de `t`, ya convertido a `usize`: lo que da
    `relative_index` pasado por `a_usize`. Es la forma en que las cuatro
    operaciones de la ventana llegan a una posicion de la lista. -/
def IndiceEs (t f : Std.U64) (idx : Std.Usize) : Prop :=
  ∃ k : Std.U64, justified_slots_ops.relative_index t f = ok (some k) ∧
    justified_slots_ops.a_usize k = ok (some idx)

/- ====================================================================
   Punto 2: ida y vuelta. Despues de `set_justified(s)`,
   `is_slot_justified(s)` devuelve `Ok(true)`.
   ==================================================================== -/

/-- Lo que hace `set_justified` con la lista. Tres casos: no la toca porque
    el slot ya esta finalizado; prende el bit del indice relativo, que estaba
    en rango; o devuelve un error y la deja como estaba. Hasta dic 2026 el
    tercer caso era un panico. -/
theorem set_justified_eq (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (r : core.result.Result Unit stf.Error)
    (h : justified_slots_ops.set_justified slots f t = ok (r, slots')) :
    (justified_slots_ops.relative_index t f = ok none ∧
       r = core.result.Result.Ok () ∧ slots' = slots) ∨
    (∃ idx : Std.Usize, IndiceEs t f idx ∧ r = core.result.Result.Ok () ∧
       idx.val < slots.bits.val.length ∧
       slots'.bits.val = slots.bits.val.set idx.val true) ∨
    ((∃ e, r = core.result.Result.Err e) ∧ slots'.bits.val = slots.bits.val) := by
  unfold justified_slots_ops.set_justified at h
  obtain ⟨o, ho, h⟩ := bind_da_ok h
  cases o with
  | none =>
    left
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    exact ⟨ho, h.1.symm, h.2.symm⟩
  | some k =>
    right
    obtain ⟨o1, ha, h⟩ := bind_da_ok h
    cases o1 with
    | none =>
      right
      obtain ⟨e, -, h⟩ := bind_da_ok h
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      exact ⟨⟨e, h.1.symm⟩, by rw [← h.2]⟩
    | some i =>
      obtain ⟨⟨r0, s1⟩, hset, h⟩ := bind_da_ok h
      obtain ⟨r', hr', hbits, hok⟩ := set_eq slots i true
      rw [hset] at hr'
      simp only [RustM.ok.injEq] at hr'
      subst hr'
      cases r0 with
      | Ok u =>
        left
        have h : (ok (core.result.Result.Ok (), s1) :
            RustM (core.result.Result Unit stf.Error × ssz.SszBitlist 262144#usize)) =
            ok (r, slots') := h
        simp only [RustM.ok.injEq, Prod.mk.injEq] at h
        exact ⟨i, ⟨k, ho, ha⟩, h.1.symm, hok.mp rfl, by rw [← h.2]; exact hbits⟩
      | Err u =>
        right
        obtain ⟨e, -, h⟩ := bind_da_ok h
        simp only [RustM.ok.injEq, Prod.mk.injEq] at h
        refine ⟨⟨e, h.1.symm⟩, ?_⟩
        have hno : ¬ i.val < slots.bits.val.length := fun hl => by
          have := hok.mpr hl
          cases this
        rw [← h.2]
        show s1.bits.val = slots.bits.val
        rw [hbits]
        exact List.set_eq_of_length_le (by omega)

theorem set_luego_is_justified (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64)
    (h : justified_slots_ops.set_justified slots f t =
           ok (core.result.Result.Ok (), slots')) :
    justified_slots_ops.is_slot_justified slots' f t =
      ok (core.result.Result.Ok true) := by
  rcases set_justified_eq slots slots' f t _ h with
    ⟨ho, -, -⟩ | ⟨idx, ⟨k, ho, ha⟩, -, hlt, hbits⟩ | ⟨⟨e, he⟩, -⟩
  · unfold justified_slots_ops.is_slot_justified
    rw [ho]
    rfl
  · unfold justified_slots_ops.is_slot_justified
    rw [ho]
    simp [ha, get_eq, hbits, hlt]
  · cases he

/-- Invariante del loop de `extend_to_slot`: los primeros `k` bits de la lista
    nueva ya son los de la original, y de `k` en adelante siguen en `false`. -/
def Copiado (orig ext : List Bool) (k : Nat) : Prop :=
  orig.length ≤ ext.length ∧
  (∀ j, j < k → ext[j]? = orig[j]?) ∧
  (∀ j, k ≤ j → j < ext.length → ext[j]? = some false)

theorem copiado_ini (orig : List Bool) (c : Nat) (h : orig.length ≤ c) :
    Copiado orig (List.replicate c false) 0 := by
  refine ⟨by simpa using h, ?_, ?_⟩
  · intro j hj; omega
  · intro j _ hj
    simp at hj
    simp [List.getElem?_replicate, hj]

theorem copiado_true {orig ext : List Bool} {k : Nat}
    (h : Copiado orig ext k) (hk : k < orig.length) (ht : orig[k]? = some true) :
    Copiado orig (ext.set k true) (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [ht]
      simp [List.getElem?_set]
      omega
    · rw [List.getElem?_set]
      simp [Ne.symm hjk]
      exact h2 j (by omega)
  · intro j hj hlen
    simp at hlen
    rw [List.getElem?_set]
    have : ¬ k = j := by omega
    simp [this]
    exact h3 j (by omega) hlen

theorem copiado_false {orig ext : List Bool} {k : Nat}
    (h : Copiado orig ext k) (hk : k < orig.length) (hf : ¬ orig[k]? = some true) :
    Copiado orig ext (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [h3 j (Nat.le_refl _) (by omega)]
      have hget : orig[j]? = some orig[j] := List.getElem?_eq_getElem hk
      rw [hget] at hf ⊢
      cases hb : orig[j] <;> simp_all
    · exact h2 j (by omega)
  · intro j hj hlen
    exact h3 j (by omega) hlen

theorem copiado_fin {orig ext : List Bool}
    (h : Copiado orig ext orig.length) :
    ext = orig ++ List.replicate (ext.length - orig.length) false := by
  obtain ⟨h1, h2, h3⟩ := h
  apply List.ext_getElem?
  intro j
  by_cases hj : j < orig.length
  · rw [h2 j hj, List.getElem?_append_left hj]
  · by_cases hj2 : j < ext.length
    · rw [h3 j (by omega) hj2, List.getElem?_append_right (by omega),
        List.getElem?_replicate]
      simp
      omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- Invariante del loop de `shift_window`: los primeros `k` bits de la lista
    nueva son los de la original corridos `d` lugares. -/
def Desplazado (orig nuevo : List Bool) (d k : Nat) : Prop :=
  (∀ j, j < k → nuevo[j]? = orig[j + d]?) ∧
  (∀ j, k ≤ j → j < nuevo.length → nuevo[j]? = some false)

theorem desplazado_ini (orig : List Bool) (d c : Nat) :
    Desplazado orig (List.replicate c false) d 0 := by
  refine ⟨?_, ?_⟩
  · intro j hj; omega
  · intro j _ hj
    simp at hj
    simp [List.getElem?_replicate, hj]

theorem desplazado_true {orig nuevo : List Bool} {d k : Nat}
    (h : Desplazado orig nuevo d k) (hk : k < nuevo.length)
    (ht : orig[k + d]? = some true) :
    Desplazado orig (nuevo.set k true) d (k + 1) := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [ht]
      simp [List.getElem?_set]
      omega
    · rw [List.getElem?_set]
      simp [Ne.symm hjk]
      exact h2 j (by omega)
  · intro j hj hlen
    simp at hlen
    rw [List.getElem?_set]
    have : ¬ k = j := by omega
    simp [this]
    exact h3 j (by omega) hlen

theorem desplazado_false {orig nuevo : List Bool} {d k : Nat}
    (h : Desplazado orig nuevo d k) (hk : k < nuevo.length)
    (hkd : k + d < orig.length) (hf : orig[k + d]?.getD false = false) :
    Desplazado orig nuevo d (k + 1) := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [h3 j (Nat.le_refl _) hk]
      have hget : orig[j + d]? = some orig[j + d] := List.getElem?_eq_getElem hkd
      rw [hget] at hf ⊢
      simp at hf
      simp [hf]
    · exact h2 j (by omega)
  · intro j hj hlen
    exact h3 j (by omega) hlen

theorem desplazado_fin {orig nuevo : List Bool} {d : Nat}
    (hlen : nuevo.length = orig.length - d)
    (h : Desplazado orig nuevo d nuevo.length) :
    nuevo = orig.drop d := by
  obtain ⟨h2, -⟩ := h
  apply List.ext_getElem?
  intro j
  by_cases hj : j < nuevo.length
  · rw [h2 j hj, List.getElem?_drop, Nat.add_comm]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/- ====================================================================
   Lemas `@[spec]` con contenido para la lista de bits.
   ==================================================================== -/

theorem bl_get_spec {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.get s i
    ⦃ PostCond.mayThrow (fun r => ⌜ r = s.bits.val[i.val]? ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    rw [get_eq] at hv
    simp only [RustM.ok.injEq] at hv
    exact hv.symm)

theorem bl_set_spec {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.set s i v
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.bits.val = s.bits.val.set i.val v ∧
        (r.1 = core.result.Result.Ok () ↔ i.val < s.bits.val.length) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    obtain ⟨r', hr', h1, h2⟩ := set_eq s i v
    rw [hr] at hr'
    simp only [RustM.ok.injEq] at hr'
    subst hr'
    exact ⟨h1, h2⟩)

theorem opt_eq_true_spec (o : core.option.Option Bool) :
    ⦃ ⌜ True ⌝ ⦄
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.Bool.Insts.CoreCmpPartialEqBool o (core.option.Option.Some true)
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ o = some true ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hr
    cases o with
    | none =>
      simp at hr
      subst hr
      simp
    | some a =>
      simp [core.Bool.Insts.CoreCmpPartialEqBool] at hr
      subst hr
      cases a <;> simp)

section
attribute [local spec] bl_get_spec bl_set_spec opt_eq_true_spec
  ST7.expect_modelo_spec

theorem extend_loop_spec (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) (hn : n.val = slots.bits.val.length)
    (h0 : Copiado slots.bits.val ext0.bits.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ Copiado slots.bits.val r.bits.val slots.bits.val.length ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       Copiado slots.bits.val x.2.bits.val x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, h0⟩
  · intro x hinv
    obtain ⟨iter, ext⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcop⟩ := hinv
    simp only at hend hle hcop
    subst hend
    unfold justified_slots_ops.extend_to_slot_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
    -- Rama 1: el bit original esta en uno y se copia.
    · rename_i hlt s hs o ho b hb hbo r hr u hu
      refine ⟨by omega, ?_⟩
      rw [hs, hr.1]
      exact copiado_true hcop (by omega) (by rw [← ho]; exact hbo.mp hb)
    -- Rama 2: el bit original esta en cero y no se toca nada.
    · rename_i hlt s hs o ho b hb hbo
      refine ⟨by omega, ?_⟩
      rw [hs]
      exact copiado_false hcop (by omega) (by rw [← ho]; exact fun h => hb (hbo.mpr h))
    -- Rama 3: se termino el rango.
    · rename_i hge
      simp only [PostCond.okAssertion]
      have hfin : desde.val = slots.bits.val.length := by omega
      rw [← hfin]
      exact hcop
end

theorem extend_loop_spec' (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ n.val = slots.bits.val.length →
                    Copiado slots.bits.val ext0.bits.val 0 →
                    Copiado slots.bits.val r.bits.val slots.bits.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv hn h0 =>
    of_triple_mayThrow (extend_loop_spec slots ext0 n hn h0) hv)

theorem bl_len_spec {N : Std.Usize} (s : ssz.SszBitlist N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.len s
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = s.bits.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨n, hn, hval⟩ := len_eq s
    rw [hv] at hn
    simp only [RustM.ok.injEq] at hn
    subst hn
    exact hval)

theorem bl_with_length_spec (N l : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.with_length N l
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ b, r = core.result.Result.Ok b →
        b.bits.val = List.replicate l.val false ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr b hb => by
    subst hb
    exact with_length_eq N l b hr)

theorem relative_index_trivial_spec (t f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.relative_index t f
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

theorem out_of_range_trivial_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.out_of_range b x y
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

theorem suma_chequeada_trivial_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add a b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

section
attribute [local spec] relative_index_trivial_spec bl_len_spec
  bl_with_length_spec extend_loop_spec' out_of_range_trivial_spec
  suma_chequeada_trivial_spec ST3H.a_usize_spec

/-- Desde dic 2026 `extend_to_slot` devuelve tambien un `Result`. Si es un
    error, la lista sale como entro, asi que el enunciado vale igual. -/
theorem extend_to_slot_spec (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot slots f t
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.bits.val = slots.bits.val ++
        List.replicate (r.2.bits.val.length - slots.bits.val.length) false ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp; done)
  -- Queda la rama que arma la lista nueva y corre el loop de copia.
  · rename_i n hnge hn r ext hext hwl res hloop
    have hbits := hwl ext rfl
    have h0 : Copiado slots.bits.val ext.bits.val 0 := by
      rw [hbits]
      exact copiado_ini _ _ (by scalar_tac)
    exact copiado_fin (hloop hn h0)
end

/- ====================================================================
   El loop de `shift_window`.
   ==================================================================== -/

theorem unwrap_or_spec {T : Type} (o : core.option.Option T) (d : T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.unwrap_or o d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = o.getD d ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold core.option.Option.unwrap_or at hr
    cases o with
    | none => simp only [RustM.ok.injEq] at hr; subst hr; rfl
    | some a => simp only [RustM.ok.injEq] at hr; subst hr; rfl)

theorem unwrap_modelo_spec {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.unwrap inst r
    ⦃ PostCond.mayThrow (fun t => ⌜ r = core.result.Result.Ok t ⌝) ⦄ :=
  triple_mayThrow_of (fun t ht => by
    unfold core.result.Result.unwrap at ht
    cases r with
    | Ok x =>
      simp only [RustM.ok.injEq] at ht
      subst ht; rfl
    | Err e => simp [core.panicking.internal.panic] at ht)

section
attribute [local spec] bl_get_spec bl_set_spec unwrap_or_spec unwrap_modelo_spec

theorem shift_loop_spec (slots nb0 : ssz.SszBitlist 262144#usize)
    (delta rem : Std.Usize)
    (hlen0 : nb0.bits.val.length = rem.val)
    (hsum : rem.val + delta.val = slots.bits.val.length)
    (h0 : Desplazado slots.bits.val nb0.bits.val delta.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window_loop { start := 0#usize, «end» := rem } slots delta nb0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.bits.val.length = rem.val ∧
                    Desplazado slots.bits.val r.bits.val delta.val rem.val ⌝) ⦄ := by
  unfold justified_slots_ops.shift_window_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = rem ∧ x.1.start.val ≤ rem.val ∧
       x.2.bits.val.length = rem.val ∧
       Desplazado slots.bits.val x.2.bits.val delta.val x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, hlen0, h0⟩
  · intro x hinv
    obtain ⟨iter, nb⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen, hdes⟩ := hinv
    simp only at hend hle hlen hdes
    subst hend
    unfold justified_slots_ops.shift_window_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
    -- Rama 1: el bit corrido esta en uno y se copia.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo r hr u hu
      refine ⟨by omega, ?_, ?_⟩
      · rw [hr.1]; simpa using hlen
      · rw [hs, hr.1]
        refine desplazado_true hdes (by omega) ?_
        have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
        rw [ho']
        subst hbo
        cases o with
        | none => simp at hb
        | some a => simp at hb; rw [hb]
    -- Rama 2: el bit corrido esta en cero.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo
      refine ⟨by omega, hlen, ?_⟩
      rw [hs]
      refine desplazado_false hdes (by omega) (by omega) ?_
      have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
      rw [ho', ← hbo]
      simpa using hb
    -- Rama 3: se termino el rango.
    · rename_i hge
      simp only [PostCond.okAssertion]
      have hfin : desde.val = hasta.val := by omega
      rw [← hfin]
      exact ⟨by omega, hdes⟩
end

theorem shift_loop_spec' (slots nb0 : ssz.SszBitlist 262144#usize)
    (delta rem : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window_loop { start := 0#usize, «end» := rem } slots delta nb0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ nb0.bits.val.length = rem.val →
                    rem.val + delta.val = slots.bits.val.length →
                    Desplazado slots.bits.val nb0.bits.val delta.val 0 →
                    (r.bits.val.length = rem.val ∧
                     Desplazado slots.bits.val r.bits.val delta.val rem.val) ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h1 h2 h3 =>
    of_triple_mayThrow (shift_loop_spec slots nb0 delta rem h1 h2 h3) hv)

theorem bl_new_spec (N : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.new N
    ⦃ PostCond.mayThrow (fun r => ⌜ r.bits.val = [] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    simp [ssz.SszBitlist.new, alloc.vec.Vec.new,
      rust_primitives.sequence.seq_empty] at hr
    rw [← hr]
    rfl)

section
attribute [local spec] bl_len_spec bl_with_length_spec bl_new_spec
  ST7.expect_modelo_spec shift_loop_spec'

theorem shift_window_spec (slots : ssz.SszBitlist 262144#usize) (delta : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window slots delta
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.bits.val = slots.bits.val.drop delta.val ⌝) ⦄ := by
  unfold justified_slots_ops.shift_window
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all; done)
  -- Queda la rama que arma la lista nueva y corre el loop de copia.
  · rename_i hne n hnge hn rem hrem hle r hwl nb hnb res hloop
    have hbits := hwl nb hnb
    have h1 : nb.bits.val.length = rem.val := by rw [hbits]; simp
    have h2 : rem.val + delta.val = slots.bits.val.length := by omega
    have h3 : Desplazado slots.bits.val nb.bits.val delta.val 0 := by
      rw [hbits]; exact desplazado_ini _ _ _
    obtain ⟨hl, hd⟩ := hloop h1 h2 h3
    refine desplazado_fin (by omega) ?_
    rw [hl]; exact hd
end

/- ====================================================================
   Los enunciados, como ecuaciones.
   ==================================================================== -/

/-- Punto 1, forma exacta: `extend_to_slot` solo agrega bits en cero al
    final. -/
theorem extend_to_slot_eq (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (r : core.result.Result Unit stf.Error)
    (h : justified_slots_ops.extend_to_slot slots f t = ok (r, slots')) :
    slots'.bits.val = slots.bits.val ++
      List.replicate (slots'.bits.val.length - slots.bits.val.length) false :=
  of_triple_mayThrow (extend_to_slot_spec slots f t) h

/-- Punto 1: `extend_to_slot` no pierde bits. Todo bit que estaba en uno
    sigue en uno, en la misma posicion. -/
theorem extend_to_slot_no_pierde_bits (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (r : core.result.Result Unit stf.Error)
    (h : justified_slots_ops.extend_to_slot slots f t = ok (r, slots'))
    (j : Nat) (b : Bool) (hj : slots.bits.val[j]? = some b) :
    slots'.bits.val[j]? = some b := by
  rw [extend_to_slot_eq slots slots' f t r h]
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem?_append_left hlt]
  exact hj

/-- Punto 3: `shift_window` corre sin deformar. La lista nueva es la vieja
    sin sus primeros `delta` bits. -/
theorem shift_window_eq (slots slots' : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize)
    (h : justified_slots_ops.shift_window slots delta = ok slots') :
    slots'.bits.val = slots.bits.val.drop delta.val :=
  of_triple_mayThrow (shift_window_spec slots delta) h

/-- Punto 3, bit a bit: el bit en `i + delta` antes es el bit en `i`
    despues. -/
theorem shift_window_corre (slots slots' : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize)
    (h : justified_slots_ops.shift_window slots delta = ok slots') (i : Nat) :
    slots'.bits.val[i]? = slots.bits.val[i + delta.val]? := by
  rw [shift_window_eq slots slots' delta h, List.getElem?_drop, Nat.add_comm]

/-- Lo que `is_slot_justified` lee: si el slot esta por encima del finalizado
    y responde `Ok b`, es porque el bit de su indice relativo vale `b`. -/
theorem is_slot_justified_lee (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize) (b : Bool)
    (ho : IndiceEs s f idx)
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    slots.bits.val[idx.val]? = some b := by
  obtain ⟨k, hk, ha⟩ := ho
  obtain ⟨n, -, he⟩ := out_of_range_eq slots f s
  unfold justified_slots_ops.is_slot_justified at hj
  rw [hk] at hj
  cases hg : slots.bits.val[idx.val]? with
  | none => simp [ha, get_eq, hg, he] at hj
  | some v =>
    simp [ha, get_eq, hg] at hj
    rw [hj]

/-- Y al reves: si el bit del indice relativo vale `b`, responde `Ok b`. -/
theorem is_slot_justified_de_bit (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize) (b : Bool)
    (ho : IndiceEs s f idx)
    (hbit : slots.bits.val[idx.val]? = some b) :
    justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Ok b) := by
  obtain ⟨k, hk, ha⟩ := ho
  unfold justified_slots_ops.is_slot_justified
  rw [hk]
  simp [ha, get_eq, hbit]

/-- Por encima del finalizado hay indice, y si la distancia entra en un
    `usize` el indice es la distancia menos uno. -/
theorem relative_index_arriba (s f : Std.U64) (hfs : f.val < s.val)
    (hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ idx : Std.Usize, IndiceEs s f idx ∧ idx.val = s.val - f.val - 1 := by
  obtain ⟨o, ho, hnone, hval⟩ := relative_index_eq s f
  cases o with
  | none => have := hnone.mp rfl; omega
  | some k =>
    have hk := hval k rfl
    obtain ⟨ha, hv⟩ := a_usize_entra k (by rw [hk]; exact hfit)
    exact ⟨_, ⟨k, ho, ha⟩, by rw [hv, hk]⟩

/-- Lo que pasa cuando hay indice relativo pero no entra en un `usize`
    (solo puede pasar con `usize` de menos de 64 bits): `is_slot_justified`
    rechaza. -/
theorem is_slot_justified_sin_indice (slots : ssz.SszBitlist 262144#usize)
    (f s k : Std.U64) (b : Bool)
    (hk : justified_slots_ops.relative_index s f = ok (some k))
    (ha : justified_slots_ops.a_usize k = ok none) :
    justified_slots_ops.is_slot_justified slots f s ≠
      ok (core.result.Result.Ok b) := by
  obtain ⟨n, -, he⟩ := out_of_range_eq slots f s
  unfold justified_slots_ops.is_slot_justified
  rw [hk]
  simp [ha, he]

/-- Un numero que no entra en un `usize` no tiene indice. -/
theorem a_usize_no_entra (k : Std.U64)
    (h : ¬ k.val < 2 ^ UScalarTy.Usize.numBits) :
    justified_slots_ops.a_usize k = ok none := by
  rcases a_usize_da k _ (a_usize_eq k) with ⟨e, -⟩ | ⟨-, hc⟩
  · rw [a_usize_eq]; exact congrArg ok e
  · exfalso
    simp at hc
    scalar_tac

/-- Si `is_slot_justified` respondio `Ok` sobre un slot posterior al
    finalizado, la distancia entra en un `usize`. -/
theorem entra_si_responde (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (b : Bool) (hfs : f.val < s.val)
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits := by
  by_contra hno
  obtain ⟨o, ho, hnone, hval⟩ := relative_index_eq s f
  cases o with
  | none => have := hnone.mp rfl; omega
  | some k =>
    have hk := hval k rfl
    exact is_slot_justified_sin_indice slots f s k b ho
      (a_usize_no_entra k (by rw [hk]; exact hno)) hj

/-- Y si la distancia no entra, responde con un error. -/
theorem rechaza_si_no_entra (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (hfs : f.val < s.val)
    (hno : ¬ s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ e, justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Err e) := by
  obtain ⟨o, ho, hnone, hval⟩ := relative_index_eq s f
  cases o with
  | none => have := hnone.mp rfl; omega
  | some k =>
    have hk := hval k rfl
    have ha := a_usize_no_entra k (by rw [hk]; exact hno)
    obtain ⟨n, -, he⟩ := out_of_range_eq slots f s
    refine ⟨stf.Error.JustifiedSlotOutOfRange s f n, ?_⟩
    unfold justified_slots_ops.is_slot_justified
    simp [ho, ha, he]

/-- `extend_to_slot` no cambia ninguna respuesta que ya se podia leer. -/
theorem extend_to_slot_conserva_respuestas
    (slots slots' : ssz.SszBitlist 262144#usize) (f t s : Std.U64) (b : Bool)
    (r : core.result.Result Unit stf.Error)
    (hext : justified_slots_ops.extend_to_slot slots f t = ok (r, slots'))
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    justified_slots_ops.is_slot_justified slots' f s =
      ok (core.result.Result.Ok b) := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq s f
  cases o with
  | none =>
    unfold justified_slots_ops.is_slot_justified at hj ⊢
    rw [ho] at hj ⊢
    exact hj
  | some k =>
    cases ha : justified_slots_ops.a_usize k with
    | ok o1 =>
      cases o1 with
      | none => exact absurd hj (is_slot_justified_sin_indice slots f s k b ho ha)
      | some idx =>
        have hbit := is_slot_justified_lee slots f s idx b ⟨k, ho, ha⟩ hj
        exact is_slot_justified_de_bit slots' f s idx b ⟨k, ho, ha⟩
          (extend_to_slot_no_pierde_bits slots slots' f t r hext idx.val b hbit)
    | fail e => rw [a_usize_eq] at ha; cases ha
    | div => rw [a_usize_eq] at ha; cases ha

/-- Punto 4, el compuesto. Cuando la finalidad avanza de `f` a `f'` y la
    ventana se corre esa distancia, todo slot que sigue por encima del limite
    nuevo se reporta igual que antes: justificado si lo estaba, no justificado
    si no. Involucra `relative_index`, `is_slot_justified` y `shift_window`, y
    los dos sistemas de indices (relativo a `f` y relativo a `f'`). -/
theorem finalizar_conserva_justificados
    (slots slots' : ssz.SszBitlist 262144#usize) (f f' s : Std.U64)
    (delta : Std.Usize) (b : Bool)
    (hff : f.val ≤ f'.val) (hfs : f'.val < s.val)
    (hdelta : delta.val = f'.val - f.val)
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b))
    (hsh : justified_slots_ops.shift_window slots delta = ok slots') :
    justified_slots_ops.is_slot_justified slots' f' s =
      ok (core.result.Result.Ok b) := by
  have hfit := entra_si_responde slots f s b (by omega) hj
  obtain ⟨idx, ho, hidx⟩ := relative_index_arriba s f (by omega) hfit
  obtain ⟨idx', ho', hidx'⟩ := relative_index_arriba s f' hfs (by omega)
  have hbit := is_slot_justified_lee slots f s idx b ho hj
  refine is_slot_justified_de_bit slots' f' s idx' b ho' ?_
  rw [shift_window_corre slots slots' delta hsh]
  have e : idx'.val + delta.val = idx.val := by omega
  rw [e]
  exact hbit

end JS

/- ===========================================================================
   Teorema 10: la ventana de slots no entra en panico (17 nov 2026)

   Todo lo anterior dice "si la funcion devuelve, entonces...". Esto es lo
   otro: que DEVUELVE. Para las cuatro funciones de `justified_slots_ops`:

     - `is_slot_justified` nunca entra en panico, sin condiciones.
     - `set_justified` entra en panico EXACTAMENTE cuando `is_slot_justified`
       rechaza el slot (`Err`: esta fuera de la ventana). Son dos lemas: si
       responde `Ok`, `set_justified` devuelve; si responde `Err`,
       `set_justified = fail panic`. Es el `expect("index out of bounds")`.
     - `extend_to_slot` devuelve si el slot pedido esta a lo sumo 262144 por
       encima del finalizado. Cubre el `expect("capacity limit exceeded")`,
       el `expect("index within capacity")` del loop y el desborde de
       `required_idx + 1`.
     - `shift_window` devuelve si la lista no pasa de 262144. Cubre el
       `expect`, el `unwrap` del loop y el desborde de `i + delta`.

   Y en el punto de uso: despues de un voto que `is_valid_vote` acepta,
   `set_justified` sobre su target no entra en panico. Es la llamada que hace
   el loop de `process_attestations`, con el mismo estado entre las dos, asi
   que ese `expect` no se puede disparar ahi.

   Como esta armado. Las ternas de antes usaban `PostCond.mayThrow`, que
   tolera el panico y la divergencia. Estas usan `⇓`, que no tolera ninguna
   de las dos, asi que cada punto donde el codigo podria abortar aparece como
   un objetivo a demostrar: que el indice esta en rango, que la suma no
   desborda, que lo pedido entra en la capacidad. Y `loop_spec` recibe una
   medida de terminacion de verdad (`end - start`) en vez de la constante de
   antes. Dos puentes nuevos, `triple_total_of` y `of_triple_total`, van y
   vienen entre "devuelve `v` y vale `P v`" y la terna total.

   Con esto el punto 4 del teorema 9 queda sin condicional de panico
   (`finalizar_conserva_justificados_total`), y se despeja la duda de si los
   enunciados del teorema 9 eran vacios: `shift_window` y `extend_to_slot`
   devuelven.

   Lo que NO esta aca: que las hipotesis de capacidad valgan en todo estado
   alcanzable (que la ventana nunca pase de 262144, que el slot nunca este
   mas lejos que eso del finalizado). Son invariantes del estado, no de este
   modulo: estan en los teoremas 12 y 13, y desde el genesis en el 23.
   =========================================================================== -/

namespace NP
open mini_stf
open Std.Tactic
open ST3 JS

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- De "devuelve `v` y vale `P v`" a terna de correccion TOTAL. -/
theorem triple_total_of {α : Type} {x : RustM α} {P : α → Prop}
    (h : ∃ v, x = ok v ∧ P v) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ⌝ ⦄ := by
  obtain ⟨v, rfl, hv⟩ := h
  simp [Triple, WP.wp, PredTrans.apply, hv]

/-- Y de vuelta: una terna total dice que la funcion DEVUELVE. -/
theorem of_triple_total {α : Type} {x : RustM α} {P : α → Prop}
    (h : ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ⌝ ⦄) : ∃ v, x = ok v ∧ P v := by
  cases x with
  | ok v => exact ⟨v, rfl, by simpa [Triple, WP.wp, PredTrans.apply] using h⟩
  | fail e => simp [Triple, WP.wp, PredTrans.apply] at h
  | div => simp [Triple, WP.wp, PredTrans.apply] at h

theorem bl_get_total {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.get s i ⦃ ⇓ r => ⌜ r = s.bits.val[i.val]? ⌝ ⦄ :=
  triple_total_of ⟨_, get_eq s i, rfl⟩

theorem bl_set_total {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.set s i v
    ⦃ ⇓ r => ⌜ r.2.bits.val = s.bits.val.set i.val v ∧
        (r.1 = core.result.Result.Ok () ↔ i.val < s.bits.val.length) ⌝ ⦄ :=
  triple_total_of (set_eq s i v)

theorem unwrap_or_total {T : Type} (o : core.option.Option T) (d : T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.unwrap_or o d ⦃ ⇓ r => ⌜ r = o.getD d ⌝ ⦄ :=
  triple_total_of ⟨o.getD d, by cases o <;> rfl, rfl⟩

theorem unwrap_total {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) :
    ⦃ ⌜ ∃ t, r = core.result.Result.Ok t ⌝ ⦄ core.result.Result.unwrap inst r
    ⦃ ⇓ v => ⌜ r = core.result.Result.Ok v ⌝ ⦄ := by
  cases r with
  | Ok x => simp [core.result.Result.unwrap, Triple, WP.wp, PredTrans.apply]
  | Err e => simp [Triple, WP.wp, PredTrans.apply]

theorem expect_total {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) (msg : Str) :
    ⦃ ⌜ ∃ t, r = core.result.Result.Ok t ⌝ ⦄ core.result.Result.expect inst r msg
    ⦃ ⇓ v => ⌜ r = core.result.Result.Ok v ⌝ ⦄ := by
  cases r with
  | Ok x => simp [core.result.Result.expect, Triple, WP.wp, PredTrans.apply]
  | Err e => simp [Triple, WP.wp, PredTrans.apply]

theorem opt_eq_true_total (o : core.option.Option Bool) :
    ⦃ ⌜ True ⌝ ⦄
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.Bool.Insts.CoreCmpPartialEqBool o (core.option.Option.Some true)
    ⦃ ⇓ r => ⌜ r = true ↔ o = some true ⌝ ⦄ :=
  triple_total_of (by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq
    cases o with
    | none => exact ⟨false, rfl, by simp⟩
    | some a => exact ⟨a == true, rfl, by cases a <;> simp⟩)

theorem bl_len_total {N : Std.Usize} (s : ssz.SszBitlist N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.len s ⦃ ⇓ r => ⌜ r.val = s.bits.val.length ⌝ ⦄ :=
  triple_total_of (len_eq s)

/-- `with_length` nunca entra en panico: devuelve `Err` si no entra en la
    capacidad, y si entra devuelve la lista de ceros. -/
theorem with_length_total_eq (N l : Std.Usize) :
    ∃ r, ssz.SszBitlist.with_length N l = ok r ∧
      (l.val ≤ N.val → ∃ b, r = core.result.Result.Ok b ∧
         b.bits.val = List.replicate l.val false) := by
  have hclone : (core.Bool.Insts.CoreCloneClone.clone) =
      fun x : Bool => (ok x : RustM Bool) := by
    funext x; rfl
  by_cases hN : N.val < l.val
  · refine ⟨core.result.Result.Err (), ?_, fun h => by omega⟩
    unfold ssz.SszBitlist.with_length
    simp [hN]
  · have hex : ∃ b : ssz.SszBitlist N,
        ssz.SszBitlist.with_length N l = ok (core.result.Result.Ok b) := by
      unfold ssz.SszBitlist.with_length
      simp [alloc.vec.from_elem, rust_primitives.sequence.seq_create, hclone, mapM_ok]
      by_cases h0 : l.val = 0
      · simp [hN, h0]
      · have hlt : l.val - 1 < Usize.max := by scalar_tac
        simp [hN, h0, hlt]
    obtain ⟨b, hb⟩ := hex
    exact ⟨_, hb, fun _ => ⟨b, rfl, with_length_eq N l b hb⟩⟩

theorem bl_with_length_total (N l : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.with_length N l
    ⦃ ⇓ r => ⌜ l.val ≤ N.val → ∃ b, r = core.result.Result.Ok b ∧
        b.bits.val = List.replicate l.val false ⌝ ⦄ :=
  triple_total_of (with_length_total_eq N l)

section
attribute [local spec] bl_get_total bl_set_total unwrap_or_total unwrap_total

/-- El loop de `shift_window` TERMINA y no entra en panico, y deja lo que
    dice el teorema 3. -/
theorem shift_loop_total (slots nb0 : ssz.SszBitlist 262144#usize)
    (delta rem : Std.Usize)
    (hlen0 : nb0.bits.val.length = rem.val)
    (hsum : rem.val + delta.val = slots.bits.val.length)
    (h0 : Desplazado slots.bits.val nb0.bits.val delta.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window_loop { start := 0#usize, «end» := rem } slots delta nb0
    ⦃ ⇓ r => ⌜ r.bits.val.length = rem.val ∧
               Desplazado slots.bits.val r.bits.val delta.val rem.val ⌝ ⦄ := by
  unfold justified_slots_ops.shift_window_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = rem ∧ x.1.start.val ≤ rem.val ∧
       x.2.bits.val.length = rem.val ∧
       Desplazado slots.bits.val x.2.bits.val delta.val x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, hlen0, h0⟩
  · intro x hinv
    obtain ⟨iter, nb⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen, hdes⟩ := hinv
    simp only at hend hle hlen hdes
    subst hend
    unfold justified_slots_ops.shift_window_loop.body
    hax_mvcgen
    -- 1. El `unwrap` del `set` no entra en panico: el indice esta en rango.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo r hr
      exact ⟨(), hr.2.mpr (by omega)⟩
    -- 2. Bit en uno: se copia, y el contador baja.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo r hr u hu
      refine ⟨⟨trivial, by omega, ?_, ?_⟩, Or.inl (by omega)⟩
      · rw [hr.1]; simpa using hlen
      · rw [hs, hr.1]
        refine desplazado_true hdes (by omega) ?_
        have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
        rw [ho']
        subst hbo
        cases o with
        | none => simp at hb
        | some a => simp at hb; rw [hb]
    -- 3. Bit en cero: no se toca nada, y el contador baja.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo
      refine ⟨⟨trivial, by omega, hlen, ?_⟩, Or.inl (by omega)⟩
      rw [hs]
      refine desplazado_false hdes (by omega) (by omega) ?_
      have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
      rw [ho', ← hbo]
      simpa using hb
    -- 4. `i + delta` no desborda: queda adentro de la lista original.
    · rename_i hlt s hs hov
      exfalso
      have := slots.bits.property
      scalar_tac
    -- 5. Se termino el rango.
    · rename_i hge
      have hfin : desde.val = hasta.val := by omega
      show nb.bits.val.length = hasta.val ∧
        Desplazado slots.bits.val nb.bits.val delta.val hasta.val
      rw [← hfin]
      exact ⟨by omega, hdes⟩
end

section
attribute [local spec] bl_get_total bl_set_total opt_eq_true_total expect_total

/-- El loop de `extend_to_slot` TERMINA y no entra en panico, y deja lo que
    dice el teorema 1. -/
theorem extend_loop_total (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) (hn : n.val = slots.bits.val.length)
    (h0 : Copiado slots.bits.val ext0.bits.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ ⇓ r => ⌜ Copiado slots.bits.val r.bits.val slots.bits.val.length ⌝ ⦄ := by
  unfold justified_slots_ops.extend_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       Copiado slots.bits.val x.2.bits.val x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, h0⟩
  · intro x hinv
    obtain ⟨iter, ext⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcop⟩ := hinv
    simp only at hend hle hcop
    subst hend
    unfold justified_slots_ops.extend_to_slot_loop.body
    hax_mvcgen
    -- 1. El `expect` del `set` no entra en panico: el indice esta en rango.
    · rename_i hlt s hs o ho b hb hbo r hr
      have := hcop.1
      exact ⟨(), hr.2.mpr (by omega)⟩
    -- 2. Bit en uno: se copia, y el contador baja.
    · rename_i hlt s hs o ho b hb hbo r hr u hu
      refine ⟨⟨trivial, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hs, hr.1]
      exact copiado_true hcop (by omega) (by rw [← ho]; exact hbo.mp hb)
    -- 3. Bit en cero: no se toca nada, y el contador baja.
    · rename_i hlt s hs o ho b hb hbo
      refine ⟨⟨trivial, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hs]
      exact copiado_false hcop (by omega) (by rw [← ho]; exact fun h => hb (hbo.mpr h))
    -- 4. Se termino el rango.
    · rename_i hge
      have hfin : desde.val = slots.bits.val.length := by omega
      show Copiado slots.bits.val ext.bits.val slots.bits.val.length
      rw [← hfin]
      exact hcop
end

theorem bl_new_total (N : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.new N ⦃ ⇓ r => ⌜ r.bits.val = [] ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨{ bits := Slice.new Bool }, ?_, rfl⟩
    simp [ssz.SszBitlist.new, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty])

theorem relative_index_total (t f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.relative_index t f
    ⦃ ⇓ o => ⌜ justified_slots_ops.relative_index t f = ok o ∧
        ∀ i : Std.U64, o = some i → i.val = t.val - f.val - 1 ⌝ ⦄ :=
  triple_total_of (by
    obtain ⟨o, ho, -, hval⟩ := relative_index_eq t f
    exact ⟨o, ho, ho, hval⟩)

section
attribute [local spec] bl_len_total bl_with_length_total bl_new_total
  expect_total shift_loop_total

/-- `shift_window` no entra en panico ni se cuelga, si la lista no pasa de
    su capacidad. Y devuelve lo que dice el teorema 3. -/
theorem shift_window_total_spec (slots : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize) (hcap : slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window slots delta
    ⦃ ⇓ r => ⌜ r.bits.val = slots.bits.val.drop delta.val ⌝ ⦄ := by
  unfold justified_slots_ops.shift_window
  hax_mvcgen
  -- delta = 0: no se toca nada.
  · rename_i h
    subst h
    simp
  -- delta >= largo: queda vacia.
  · rename_i hne n hge hn hnew
    rw [hnew]
    exact (List.drop_eq_nil_of_le (by scalar_tac)).symm
  -- el `expect` de `with_length`: lo que queda entra en la capacidad.
  · rename_i hne n hnge hn rem hrem hle r hwl
    obtain ⟨b, hb, -⟩ := hwl (by scalar_tac)
    exact ⟨b, hb⟩
  -- lo que deja el loop es `drop delta`.
  · rename_i hne n hnge hn rem hrem hle r hwl nb hnb res hl hd
    refine desplazado_fin (by omega) ?_
    rw [hl]; exact hd
  -- las tres hipotesis del loop.
  all_goals try (
    rename_i hne n hnge hn rem hrem hle r hwl nb hnb
    have hbits : nb.bits.val = List.replicate rem.val false := by
      obtain ⟨b, hb, hbb⟩ := hwl (by scalar_tac)
      rw [hnb] at hb
      injection hb with hb
      subst hb
      exact hbb
    first
      | (rw [hbits]; simp; done)
      | omega
      | (rw [hbits]; exact desplazado_ini _ _ _))
  -- `largo - delta` no desborda por abajo.
  all_goals (exfalso; scalar_tac)
end

/-- `extend_to_slot` no entra en panico ni se cuelga, y si el slot pedido
    esta a lo sumo 262144 por encima del finalizado devuelve `Ok` y lo que
    dice el teorema 1. Desde dic 2026 se demuestra como ecuacion, paso por
    paso: la funcion tiene mas ramas de error que antes y todas devuelven. -/
theorem extend_to_slot_total_eq (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (hcap : t.val - f.val ≤ 262144) :
    ∃ slots', justified_slots_ops.extend_to_slot slots f t =
        ok (core.result.Result.Ok (), slots') ∧
      slots'.bits.val = slots.bits.val ++
        List.replicate (slots'.bits.val.length - slots.bits.val.length) false := by
  obtain ⟨o, ho, -, hval⟩ := relative_index_eq t f
  unfold justified_slots_ops.extend_to_slot
  rw [bind_de_ok ho]
  cases o with
  | none => exact ⟨slots, rfl, by simp⟩
  | some k =>
    have hk := hval k rfl
    obtain ⟨c, hc, hcv⟩ := suma_chequeada_u64_eq k 1#u64 (by scalar_tac)
    have hcv' : c.val = k.val + 1 := by rw [hcv]; rfl
    obtain ⟨ha, hav⟩ := a_usize_entra c (by
      have hb : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 :=
        System.Platform.numBits_eq
      rcases hb with hb | hb <;> rw [hb] <;> omega)
    obtain ⟨n, hn, hnv⟩ := len_eq slots
    try dsimp only
    rw [bind_de_ok hc]
    try dsimp only
    rw [bind_de_ok ha]
    try dsimp only
    rw [bind_de_ok hn]
    by_cases hge : n ≥ UScalar.cast .Usize c
    · simp only [hge, ↓reduceIte]
      exact ⟨slots, rfl, by simp⟩
    · simp only [hge, ↓reduceIte]
      obtain ⟨r, hr, hrb⟩ := with_length_total_eq 262144#usize (UScalar.cast .Usize c)
      obtain ⟨ext, hext, hbits⟩ := hrb (by rw [hav]; scalar_tac)
      subst hext
      rw [bind_de_ok hr]
      try dsimp only
      have h0 : Copiado slots.bits.val ext.bits.val 0 := by
        rw [hbits]
        exact copiado_ini _ _ (by scalar_tac)
      obtain ⟨res, hres, hcop⟩ := of_triple_total (extend_loop_total slots ext n hnv h0)
      rw [bind_de_ok hres]
      exact ⟨res, rfl, copiado_fin hcop⟩

/-- Lo mismo como terna total, que es la forma que compone `mvcgen`. -/
theorem extend_to_slot_total_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (hcap : t.val - f.val ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot slots f t
    ⦃ ⇓ r => ⌜ r.1 = core.result.Result.Ok () ∧
        r.2.bits.val = slots.bits.val ++
          List.replicate (r.2.bits.val.length - slots.bits.val.length) false ⌝ ⦄ :=
  triple_total_of (by
    obtain ⟨s', h, hb⟩ := extend_to_slot_total_eq slots f t hcap
    exact ⟨_, h, rfl, hb⟩)

/-- `extend_to_slot` DEVUELVE siempre, sin pedir nada (15 dic 2026): si la
    ventana no cabe devuelve un error. Es lo que usa el header. -/
theorem extend_to_slot_siempre (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ∃ r, justified_slots_ops.extend_to_slot slots f t = ok r := by
  by_cases hcap : t.val - f.val ≤ 262144
  · obtain ⟨s', h, -⟩ := extend_to_slot_total_eq slots f t hcap
    exact ⟨_, h⟩
  · obtain ⟨o, ho, -, hval⟩ := relative_index_eq t f
    obtain ⟨m, -, hoor⟩ := out_of_range_eq slots f t
    unfold justified_slots_ops.extend_to_slot
    rw [bind_de_ok ho]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some k =>
      have hk := hval k rfl
      obtain ⟨c, hc, hcv⟩ := suma_chequeada_u64_eq k 1#u64 (by scalar_tac)
      have hcv' : c.val = k.val + 1 := by rw [hcv]; rfl
      try dsimp only
      rw [bind_de_ok hc]
      try dsimp only
      rw [bind_de_ok (a_usize_eq c)]
      generalize hg : (if c ≤ UScalar.cast .U64 core.num.Usize.MAX
        then some (UScalar.cast .Usize c) else none) = o1
      cases o1 with
      | none =>
        try dsimp only
        rw [bind_de_ok hoor]
        exact ⟨_, rfl⟩
      | some i =>
        have hi : i.val = c.val :=
          a_usize_some_val c i (by rw [a_usize_eq]; exact congrArg ok hg)
        obtain ⟨n, hn, -⟩ := len_eq slots
        try dsimp only
        rw [bind_de_ok hn]
        by_cases hge : n ≥ i
        · simp only [hge, ↓reduceIte]
          exact ⟨_, rfl⟩
        · simp only [hge, ↓reduceIte]
          have hno : (262144#usize : Std.Usize) < i := by scalar_tac
          have hw : ssz.SszBitlist.with_length 262144#usize i =
              ok (core.result.Result.Err ()) := by
            unfold ssz.SszBitlist.with_length
            simp [hno]
          rw [bind_de_ok hw]
          try dsimp only
          rw [bind_de_ok hoor]
          exact ⟨_, rfl⟩

theorem extend_to_slot_siempre_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.extend_to_slot slots f t
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := extend_to_slot_siempre slots f t
  exact triple_total_of ⟨r, hr, trivial⟩

/-- `is_slot_justified` nunca entra en panico. -/
theorem is_slot_justified_total (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) :
    ∃ r, justified_slots_ops.is_slot_justified slots f s = ok r := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq s f
  obtain ⟨n, -, he⟩ := out_of_range_eq slots f s
  unfold justified_slots_ops.is_slot_justified
  rw [bind_de_ok ho]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some k =>
    try dsimp only
    have ha := a_usize_eq k
    generalize (if k ≤ UScalar.cast .U64 core.num.Usize.MAX
      then some (UScalar.cast .Usize k) else none) = o1 at ha
    rw [bind_de_ok ha]
    cases o1 with
    | none =>
      try dsimp only
      rw [bind_de_ok he]
      exact ⟨_, rfl⟩
    | some i =>
      try dsimp only
      rw [bind_de_ok (get_eq slots i)]
      split
      · rw [bind_de_ok he]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- `set_justified` tampoco entra en panico: desde dic 2026, donde antes
    habia un `expect` ahora devuelve un error. -/
theorem set_justified_devuelve (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ∃ r slots', justified_slots_ops.set_justified slots f t = ok (r, slots') := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq t f
  unfold justified_slots_ops.set_justified
  rw [bind_de_ok ho]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some k =>
    try dsimp only
    have ha := a_usize_eq k
    generalize (if k ≤ UScalar.cast .U64 core.num.Usize.MAX
      then some (UScalar.cast .Usize k) else none) = o1 at ha
    rw [bind_de_ok ha]
    cases o1 with
    | none =>
      obtain ⟨n, -, he⟩ := out_of_range_eq slots f t
      try dsimp only
      rw [bind_de_ok he]
      exact ⟨_, _, rfl⟩
    | some i =>
      obtain ⟨⟨r1, s1⟩, hset, -, -⟩ := set_eq slots i true
      obtain ⟨n, -, he⟩ := out_of_range_eq s1 f t
      try dsimp only
      rw [bind_de_ok hset]
      cases r1 with
      | Ok u => exact ⟨_, _, rfl⟩
      | Err u =>
        refine ⟨core.result.Result.Err (stf.Error.JustifiedSlotOutOfRange t f n), s1, ?_⟩
        show (justified_slots_ops.out_of_range s1 f t >>=
          fun e => ok (core.result.Result.Err e, s1)) = _
        rw [bind_de_ok he]

/-- Si `is_slot_justified` responde (`Ok`), `set_justified` devuelve `Ok`. -/
theorem set_justified_total (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (b : Bool)
    (h : justified_slots_ops.is_slot_justified slots f t =
           ok (core.result.Result.Ok b)) :
    ∃ slots', justified_slots_ops.set_justified slots f t =
      ok (core.result.Result.Ok (), slots') := by
  obtain ⟨r, slots', hs⟩ := set_justified_devuelve slots f t
  rcases set_justified_eq slots slots' f t r hs with
    ⟨-, hr, -⟩ | ⟨idx, -, hr, -, -⟩ | ⟨⟨e, he⟩, -⟩
  · subst hr; exact ⟨slots', hs⟩
  · subst hr; exact ⟨slots', hs⟩
  · -- `set_justified` no puede rechazar si `is_slot_justified` respondio.
    exfalso
    subst he
    obtain ⟨o, ho, -, -⟩ := relative_index_eq t f
    obtain ⟨n, -, hoor⟩ := out_of_range_eq slots f t
    unfold justified_slots_ops.set_justified at hs
    rw [bind_de_ok ho] at hs
    cases o with
    | none => simp at hs
    | some k =>
      try dsimp only at hs
      by_cases hc : k ≤ UScalar.cast .U64 core.num.Usize.MAX
      · have ha : justified_slots_ops.a_usize k =
            ok (some (UScalar.cast .Usize k)) := by
          rw [a_usize_eq]; simp only [hc, ↓reduceIte]
        have hbit := is_slot_justified_lee slots f t _ b ⟨k, ho, ha⟩ h
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hbit
        obtain ⟨⟨r1, s1⟩, hset, -, hok⟩ := set_eq slots (UScalar.cast .Usize k) true
        have hr1 : r1 = core.result.Result.Ok () := hok.mpr hlt
        subst hr1
        rw [bind_de_ok ha] at hs
        try dsimp only at hs
        rw [bind_de_ok hset] at hs
        simp at hs
      · have ha : justified_slots_ops.a_usize k = ok none := by
          rw [a_usize_eq]; simp only [hc, ↓reduceIte]
        exact is_slot_justified_sin_indice slots f t k b ho ha h

/-- Y si `is_slot_justified` rechaza (`Err`: el slot esta fuera de la
    ventana), `set_justified` tambien rechaza, y deja la lista como estaba.
    Hasta dic 2026 este era el caso en que `set_justified` entraba en
    panico; el teorema se llamaba `set_justified_panico`. -/
theorem set_justified_rechaza (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (e : stf.Error)
    (h : justified_slots_ops.is_slot_justified slots f t =
           ok (core.result.Result.Err e)) :
    ∃ e' slots', justified_slots_ops.set_justified slots f t =
        ok (core.result.Result.Err e', slots') ∧
      slots'.bits.val = slots.bits.val := by
  obtain ⟨r, slots', hs⟩ := set_justified_devuelve slots f t
  rcases set_justified_eq slots slots' f t r hs with
    ⟨ho, -, -⟩ | ⟨idx, hidx, -, hlt, -⟩ | ⟨⟨e', he⟩, hb⟩
  · exfalso
    unfold justified_slots_ops.is_slot_justified at h
    rw [bind_de_ok ho] at h
    simp at h
  · exfalso
    have hok := is_slot_justified_de_bit slots f t idx _ hidx
      (List.getElem?_eq_getElem hlt)
    rw [hok] at h
    simp at h
  · subst he
    exact ⟨e', slots', hs, hb⟩

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- `shift_window` DEVUELVE, y devuelve la lista sin sus primeros `delta`
    bits. Sin condicional de panico. -/
theorem shift_window_devuelve (slots : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize) (hcap : slots.bits.val.length ≤ 262144) :
    ∃ slots', justified_slots_ops.shift_window slots delta = ok slots' ∧
      slots'.bits.val = slots.bits.val.drop delta.val :=
  of_triple_total (shift_window_total_spec slots delta hcap)

/-- `extend_to_slot` DEVUELVE, y devuelve la lista vieja mas ceros al final.
    Sin condicional de panico. -/
theorem extend_to_slot_devuelve (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (hcap : t.val - f.val ≤ 262144) :
    ∃ slots', justified_slots_ops.extend_to_slot slots f t =
        ok (core.result.Result.Ok (), slots') ∧
      slots'.bits.val = slots.bits.val ++
        List.replicate (slots'.bits.val.length - slots.bits.val.length) false :=
  extend_to_slot_total_eq slots f t hcap

/-- El compuesto (punto 4 del teorema 9), ahora sin condicional: `shift_window` devuelve
    y la respuesta se conserva. -/
theorem finalizar_conserva_justificados_total
    (slots : ssz.SszBitlist 262144#usize) (f f' s : Std.U64)
    (delta : Std.Usize) (b : Bool)
    (hff : f.val ≤ f'.val) (hfs : f'.val < s.val)
    (hdelta : delta.val = f'.val - f.val)
    (hcap : slots.bits.val.length ≤ 262144)
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    ∃ slots', justified_slots_ops.shift_window slots delta = ok slots' ∧
      justified_slots_ops.is_slot_justified slots' f' s =
        ok (core.result.Result.Ok b) := by
  obtain ⟨slots', hsh, -⟩ := shift_window_devuelve slots delta hcap
  exact ⟨slots', hsh,
    finalizar_conserva_justificados slots slots' f f' s delta b hff hfs hdelta hj hsh⟩

/- ====================================================================
   En el punto de uso: `set_justified` no falla en `process_attestations`.
   Hasta dic 2026 la falla era el panico de un `expect`; ahora es un error.
   ==================================================================== -/

theorem is_slot_justified_eco_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.is_slot_justified b x y
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.is_slot_justified b x y = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

/-- `branch` sobre un `Result`: si sigue (`Continue v`), el resultado era
    `Ok v`. -/
theorem branch_modelo_spec {T E : Type} (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    ⦃ PostCond.mayThrow (fun cf => ⌜ ∀ v,
        cf = core.ops.control_flow.ControlFlow.Continue v →
        r = core.result.Result.Ok v ⌝) ⦄ :=
  triple_mayThrow_of (fun cf hcf v hv => by
    subst hv
    cases r with
    | Ok x =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf
      rw [hcf]
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf)

section
attribute [local spec] ST7.ssz_deref_spec is_slot_justified_eco_spec
  ST7.justifiable_spec ST7.from_residual_err_spec ST7.matches_chain_spec
  branch_modelo_spec

/-- Un voto que `is_valid_vote` acepta tiene su target DENTRO de la ventana:
    `is_slot_justified` respondio `Ok(false)` sobre el. -/
theorem is_valid_vote_ventana_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        justified_slots_ops.is_slot_justified st.justified_slots
          st.latest_finalized.slot d.target.slot =
          ok (core.result.Result.Ok false) ⌝) ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | grind
end

/-- Despues de un voto valido, `set_justified` sobre su target devuelve
    `Ok`: ni entra en panico (como podia hasta dic 2026) ni devuelve el
    error que lo reemplazo. Es la llamada que hace el loop de
    `process_attestations`, con el mismo estado entre las dos. -/
theorem set_justified_tras_voto_valido (st : tipos.State) (d : tipos.AttestationData)
    (h : stf.is_valid_vote st d = ok (core.result.Result.Ok true)) :
    ∃ slots', justified_slots_ops.set_justified st.justified_slots
        st.latest_finalized.slot d.target.slot =
        ok (core.result.Result.Ok (), slots') :=
  set_justified_total _ _ _ false
    (of_triple_mayThrow (is_valid_vote_ventana_spec st d) h rfl)

end NP

/- ===========================================================================
   Teorema 11: que cubre la ventana despues del header (17 nov 2026)

   El comentario de `is_valid_vote` en el codigo de ethlambda dice:

       After `process_block_header` the window covers up to
       `block.slot - 1`, so this is exactly a vote whose source or target
       slot is at or beyond the importing block's own slot.

   Es una afirmacion sobre el codigo que nadie habia verificado. Aca esta,
   en dos mitades:

     - `tras_header_cubre`: si `process_block_header` acepta, sobre todo
       slot anterior al del bloque `is_slot_justified` responde `Ok`. Vale
       para cualquier estado de entrada.
     - `tras_header_rechaza`: y del slot del bloque en adelante responde
       `Err` (es el `JustifiedSlotOutOfRange`). Esta es la mitad del
       "exactly", y NO vale para cualquier estado: pide que la ventana de
       entrada no llegara ya mas alla del slot anterior al bloque. Con una
       ventana mas larga de lo debido, un voto con slot posterior al bloque
       no se rechazaria.

   Lo que hizo falta: el largo EXACTO que deja `extend_to_slot` (el maximo
   entre el que tenia y el pedido), que no estaba en el teorema 9, y que
   ventana deja `process_block_header`: la de entrada pasada por
   `extend_to_slot` hasta `block.slot - 1`, con el mismo slot finalizado.

   Hasta el 16 dic 2026 las dos pedian que las distancias entraran en un
   `usize`, por el mismo `as usize` del teorema 9. Ya no hace falta.

   Lo que NO esta aca: que la hipotesis de `tras_header_rechaza` se conserve
   a lo largo de la transicion. Es el invariante "la ventana llega
   exactamente hasta el ultimo slot materializado", y hay que seguirlo a
   traves de `process_attestations`, donde `shift_window` la acorta. Es el
   teorema 12.
   =========================================================================== -/

namespace VC
open mini_stf
open Std.Tactic
open ST3 JS NP

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

section
attribute [local spec] bl_get_spec bl_set_spec opt_eq_true_spec
  ST7.expect_modelo_spec

/-- El loop de copia de `extend_to_slot` no cambia el largo de la lista
    nueva. -/
theorem extend_loop_largo_spec (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.bits.val.length = ext0.bits.val.length ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.2.bits.val.length = ext0.bits.val.length)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · rfl
  · intro x hinv
    obtain ⟨iter, ext⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold justified_slots_ops.extend_to_slot_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion]; done)
end

theorem relative_index_eco_spec (t f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.relative_index t f
    ⦃ PostCond.mayThrow (fun o =>
        ⌜ justified_slots_ops.relative_index t f = ok o ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

/-- El largo exacto que deja `extend_to_slot` cuando devuelve `Ok`. Desde
    dic 2026 se demuestra como ecuacion, abriendo los binds: la funcion tiene
    cuatro salidas con error y ninguna llega aca. -/
theorem extend_to_slot_largo (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64)
    (h : justified_slots_ops.extend_to_slot slots f t =
           ok (core.result.Result.Ok (), slots')) :
    (justified_slots_ops.relative_index t f = ok none → slots' = slots) ∧
    (∀ k : Std.U64,
       justified_slots_ops.relative_index t f = ok (some k) →
       slots'.bits.val.length = max slots.bits.val.length (k.val + 1)) := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq t f
  unfold justified_slots_ops.extend_to_slot at h
  rw [bind_de_ok ho] at h
  cases o with
  | none =>
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    exact ⟨fun _ => h.2.symm, fun k hk => by rw [ho] at hk; simp at hk⟩
  | some k =>
    refine ⟨fun hn => by rw [ho] at hn; simp at hn, fun k' hk' => ?_⟩
    rw [ho] at hk'
    simp only [RustM.ok.injEq, Option.some.injEq] at hk'
    subst hk'
    try dsimp only at h
    obtain ⟨o1, hc, h⟩ := bind_da_ok h
    rcases suma_chequeada_u64_da _ _ _ hc with ⟨e1, -⟩ | ⟨c, e1, hcv⟩
    · subst e1
      try dsimp only at h
      obtain ⟨e, -, h⟩ := bind_da_ok h
      simp at h
    subst e1
    have hcv' : c.val = k.val + 1 := by rw [hcv]; rfl
    try dsimp only at h
    obtain ⟨o2, ha, h⟩ := bind_da_ok h
    cases o2 with
    | none =>
      try dsimp only at h
      obtain ⟨e, -, h⟩ := bind_da_ok h
      simp at h
    | some c1 =>
      have hc1 := a_usize_some_val c c1 ha
      try dsimp only at h
      obtain ⟨n, hn, h⟩ := bind_da_ok h
      have hnv : n.val = slots.bits.val.length := by
        obtain ⟨n', hn', hv⟩ := len_eq slots
        rw [hn] at hn'
        simp only [RustM.ok.injEq] at hn'
        subst hn'
        exact hv
      split at h
      · rename_i hge
        simp only [RustM.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        have : c1.val ≤ n.val := by scalar_tac
        exact (Nat.max_eq_left (by omega)).symm
      · rename_i hnge
        have hlt : n.val < c1.val := by scalar_tac
        obtain ⟨r, hr, h⟩ := bind_da_ok h
        cases r with
        | Err u =>
          try dsimp only at h
          obtain ⟨e, -, h⟩ := bind_da_ok h
          simp at h
        | Ok e =>
          try dsimp only at h
          obtain ⟨res, hres, h⟩ := bind_da_ok h
          simp only [RustM.ok.injEq, Prod.mk.injEq] at h
          have hbits := with_length_eq _ _ e hr
          have hlen := of_triple_mayThrow (extend_loop_largo_spec slots e n) hres
          rw [← h.2, hlen, hbits, List.length_replicate,
            Nat.max_eq_right (by omega)]
          omega

/-- Y cuando devuelve un error, la lista sale como entro. -/
theorem extend_to_slot_error (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (e : stf.Error)
    (h : justified_slots_ops.extend_to_slot slots f t =
           ok (core.result.Result.Err e, slots')) :
    slots' = slots := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq t f
  unfold justified_slots_ops.extend_to_slot at h
  rw [bind_de_ok ho] at h
  cases o with
  | none => simp at h
  | some k =>
    try dsimp only at h
    obtain ⟨o1, hc, h⟩ := bind_da_ok h
    cases o1 with
    | none =>
      try dsimp only at h
      obtain ⟨e', -, h⟩ := bind_da_ok h
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    | some c =>
      try dsimp only at h
      obtain ⟨o2, ha, h⟩ := bind_da_ok h
      cases o2 with
      | none =>
        try dsimp only at h
        obtain ⟨e', -, h⟩ := bind_da_ok h
        simp only [RustM.ok.injEq, Prod.mk.injEq] at h
        exact h.2.symm
      | some c1 =>
        try dsimp only at h
        obtain ⟨n, hn, h⟩ := bind_da_ok h
        split at h
        · simp at h
        · obtain ⟨r, hr, h⟩ := bind_da_ok h
          cases r with
          | Ok e0 =>
            try dsimp only at h
            obtain ⟨res, -, h⟩ := bind_da_ok h
            simp at h
          | Err u =>
            try dsimp only at h
            obtain ⟨e', -, h⟩ := bind_da_ok h
            simp only [RustM.ok.injEq, Prod.mk.injEq] at h
            exact h.2.symm

/-- La forma de terna del mismo enunciado, sobre el par que devuelve. -/
theorem extend_to_slot_largo_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot slots f t
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1 = core.result.Result.Ok () →
        (justified_slots_ops.relative_index t f = ok none → r.2 = slots) ∧
        (∀ k : Std.U64,
           justified_slots_ops.relative_index t f = ok (some k) →
           r.2.bits.val.length = max slots.bits.val.length (k.val + 1)) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hr => by
    obtain ⟨r, s'⟩ := v
    simp only at hr
    subst hr
    exact extend_to_slot_largo slots s' f t hv)

theorem extend_eco_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.extend_to_slot b x y
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.extend_to_slot b x y = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

/-- El slot finalizado con el que queda el estado despues del header. Desde
    dic 2026 el primer bloque (header anterior en el slot 0) ancla los dos
    checkpoints en el slot 0, y la ventana se extiende contando desde ahi;
    en cualquier otro bloque es el finalizado que ya tenia. -/
def FinTrasHeader (state : tipos.State) : Std.U64 :=
  if state.latest_block_header.slot = 0#u64 then 0#u64
  else state.latest_finalized.slot

/-- Cierre de las ramas del header que llegan al final: el testigo es el
    slot hasta el que se extendio la ventana. -/
theorem header_cierre (state : tipos.State) (block : tipos.Block)
    (F u c : Std.U64)
    (r8 : core.result.Result Unit stf.Error × ssz.SszBitlist 262144#usize)
    (h1 : r8.1 = core.result.Result.Ok ())
    (h2 : justified_slots_ops.extend_to_slot state.justified_slots F u = ok r8)
    (hF : F = FinTrasHeader state) (hu : u.val + 1 = block.slot.val)
    (hc : c = FinTrasHeader state) :
    ∃ ultimo : Std.U64, ultimo.val + 1 = block.slot.val ∧
      justified_slots_ops.extend_to_slot state.justified_slots
        (FinTrasHeader state) ultimo = ok (core.result.Result.Ok (), r8.2) ∧
      c = FinTrasHeader state :=
  ⟨u, hu, by rw [← hF, h2]; exact congrArg ok (Prod.ext h1 rfl), hc⟩

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  branch_modelo_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.take_spec
  ST3H.into_inner_spec ST3H.push_spec ST3H.header_loop_spec ST3H.try_from_spec
  ST3H.expect_spec ST3H.body_hash_spec ST7.from_residual_err_spec
  extend_eco_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec

/-- Que ventana deja `process_block_header` cuando acepta: la que tenia,
    pasada por `extend_to_slot` hasta `block.slot - 1`, contando desde
    `FinTrasHeader`, que es tambien el slot finalizado con que queda. -/
theorem header_ventana_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1 = core.result.Result.Ok () →
        ∃ ultimo : Std.U64, ultimo.val + 1 = block.slot.val ∧
          justified_slots_ops.extend_to_slot state.justified_slots
            (FinTrasHeader state) ultimo =
            ok (core.result.Result.Ok (), r.2.justified_slots) ∧
          r.2.latest_finalized.slot = FinTrasHeader state ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Las dos ramas que llegan al final (con y sin anclaje del genesis):
  -- el testigo es `block.slot - 1`.
  all_goals (
    have h1 := (by assumption : ∀ v : Unit, _ = core.result.Result.Ok v) ()
    have h2 := (by assumption : justified_slots_ops.extend_to_slot _ _ _ = ok _)
    exact header_cierre state block _ _ _ _ h1 h2
      (by
        unfold FinTrasHeader
        first
          | rw [if_pos (by assumption : state.latest_block_header.slot = 0#u64)]
          | rw [if_neg (by assumption : ¬ state.latest_block_header.slot = 0#u64)])
      (by scalar_tac)
      (by
        unfold FinTrasHeader
        first
          | rw [if_pos (by assumption : state.latest_block_header.slot = 0#u64)]
          | rw [if_neg (by assumption : ¬ state.latest_block_header.slot = 0#u64)]))
end

/-- Indice dentro de la lista: `is_slot_justified` responde. -/
theorem is_slot_justified_dentro (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize)
    (ho : IndiceEs s f idx)
    (hlt : idx.val < slots.bits.val.length) :
    ∃ b, justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Ok b) :=
  ⟨_, is_slot_justified_de_bit slots f s idx _ ho (List.getElem?_eq_getElem hlt)⟩

/-- Indice fuera de la lista: `is_slot_justified` rechaza. -/
theorem is_slot_justified_fuera (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize)
    (ho : IndiceEs s f idx)
    (hge : slots.bits.val.length ≤ idx.val) :
    ∃ e, justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Err e) := by
  obtain ⟨k, hk, ha⟩ := ho
  obtain ⟨n, -, he⟩ := out_of_range_eq slots f s
  unfold justified_slots_ops.is_slot_justified
  rw [bind_de_ok hk]
  simp [ha, get_eq, List.getElem?_eq_none hge, he]

/-- Despues de `process_block_header`, la ventana cubre todos los slots
    anteriores al del bloque: `is_slot_justified` responde `Ok` sobre cada
    uno. Es la primera mitad del comentario de `is_valid_vote`. -/
theorem tras_header_cubre (state state' : tipos.State) (block : tipos.Block)
    (s : Std.U64)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state'))
    (hs : s.val < block.slot.val) :
    ∃ b, justified_slots_ops.is_slot_justified state'.justified_slots
        state'.latest_finalized.slot s = ok (core.result.Result.Ok b) := by
  obtain ⟨ult, hult, hext, hfin⟩ :=
    of_triple_mayThrow (header_ventana_spec state block) h rfl
  rw [hfin]
  obtain ⟨-, hsome⟩ := extend_to_slot_largo _ _ _ _ hext
  obtain ⟨os, hos, hosnone, hosval⟩ :=
    relative_index_eq s (FinTrasHeader state)
  cases os with
  | none =>
    refine ⟨true, ?_⟩
    unfold justified_slots_ops.is_slot_justified
    rw [bind_de_ok hos]
  | some k =>
    have hsf : (FinTrasHeader state).val < s.val := by
      by_contra hle
      have := hosnone.mpr (by omega)
      simp at this
    have hk := hosval k rfl
    obtain ⟨ou, hou, hounone, houval⟩ :=
      relative_index_eq ult (FinTrasHeader state)
    cases ou with
    | none => have := hounone.mp rfl; omega
    | some iu =>
      have hiu := houval iu rfl
      have hlen := hsome iu hou
      have hge : iu.val + 1 ≤ state'.justified_slots.bits.val.length := by
        rw [hlen]; exact Nat.le_max_right _ _
      have hcap : state'.justified_slots.bits.val.length ≤ Usize.max :=
        state'.justified_slots.bits.property
      obtain ⟨ha, hav⟩ := a_usize_entra k (by scalar_tac)
      exact is_slot_justified_dentro _ _ _ _ ⟨k, hos, ha⟩ (by rw [hav]; omega)

/-- Y si la ventana de entrada no llegaba mas alla del slot anterior al
    bloque, del slot del bloque en adelante `is_slot_justified` rechaza. Es
    la segunda mitad: "exactamente". -/
theorem tras_header_rechaza (state state' : tipos.State) (block : tipos.Block)
    (s : Std.U64)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state'))
    (hlen : state.justified_slots.bits.val.length +
              (FinTrasHeader state).val + 1 ≤ block.slot.val)
    (hs : block.slot.val ≤ s.val) :
    ∃ e, justified_slots_ops.is_slot_justified state'.justified_slots
        state'.latest_finalized.slot s = ok (core.result.Result.Err e) := by
  obtain ⟨ult, hult, hext, hfin⟩ :=
    of_triple_mayThrow (header_ventana_spec state block) h rfl
  rw [hfin]
  obtain ⟨hnone, hsome⟩ := extend_to_slot_largo _ _ _ _ hext
  by_cases hfit : s.val - (FinTrasHeader state).val - 1 <
      2 ^ UScalarTy.Usize.numBits
  swap
  · exact rechaza_si_no_entra _ _ s (by omega) hfit
  obtain ⟨idx, hos, hidx⟩ :=
    relative_index_arriba s (FinTrasHeader state) (by omega) hfit
  obtain ⟨ou, hou, hounone, houval⟩ :=
    relative_index_eq ult (FinTrasHeader state)
  cases ou with
  | none =>
    have hule := hounone.mp rfl
    rw [hnone hou]
    exact is_slot_justified_fuera _ _ _ idx hos (by omega)
  | some iu =>
    have hfu : (FinTrasHeader state).val < ult.val := by
      by_contra hle
      have := hounone.mpr (by omega)
      simp at this
    have hiu := houval iu rfl
    have hle : state.justified_slots.bits.val.length ≤ iu.val + 1 := by omega
    have hl' : state'.justified_slots.bits.val.length = iu.val + 1 := by
      rw [hsome iu hou]; exact Nat.max_eq_right hle
    exact is_slot_justified_fuera _ _ _ idx hos (by omega)

end VC

/- ===========================================================================
   Teorema 12: donde termina la ventana, a lo largo de la transicion
   (17 nov 2026)

   El teorema 11 dejo una hipotesis suelta: que la ventana de entrada no
   llegara mas alla del slot anterior al bloque. Aca esta como invariante de
   la transicion entera.

     - `VentanaNoPasa st`: largo de la ventana + slot finalizado <= slot del
       ultimo header. Vale en el genesis (ventana vacia, finalizado en cero).
     - `VentanaJusta st`: largo + finalizado + 1 = slot del ultimo header. Es
       decir, la ventana cubre exactamente del finalizado + 1 al slot del
       header - 1.

   Lo demostrado:

     - `state_transition_conserva_ventana`: si `VentanaNoPasa` vale antes de
       un bloque, vale despues, lo acepte o lo rechace.
     - `state_transition_ventana_justa`: y si lo acepta, queda `VentanaJusta`.
     - `tras_header_rechaza_inv`: el "exactly" del comentario de
       `is_valid_vote`, con el invariante en lugar de la hipotesis suelta.

   Por que vale. `process_block_header` extiende la ventana hasta
   `block.slot - 1`, y con eso la deja justa. Despues, en el loop de
   attestations, `set_justified` no cambia el largo, y `try_finalize` mueve
   las dos cosas a la vez: la finalidad avanza `source.slot - finalizado` y
   `shift_window` acorta la ventana esa misma cantidad. La suma no cambia.
   Para que la cuenta cierre hace falta que el source este dentro de la
   ventana, y eso lo da `is_valid_vote`: solo acepta el voto si
   `is_slot_justified` respondio `Ok(true)` sobre el source.

   Hasta el 16 dic 2026 todo el teorema pedia que `usize` fuera de 64 bits,
   por tres `as usize` (el indice del source, el `delta` de `shift_window`,
   el indice del ultimo slot en el header) que en 32 bits truncaban. Con el
   parche de ethlambda las tres conversiones son chequeadas. La unica que
   podria no entrar es el `delta`, y no pasa: el source esta justificado, asi
   que su indice cae adentro de la ventana.

   Lo que NO esta aca: que la ventana no pase de 262144 bits. De
   `VentanaNoPasa` sale que no pasa del slot del header; falta acotar ese
   slot, y eso depende del tope de `historical_block_hashes`. Es el teorema
   13.
   =========================================================================== -/

namespace VI
open mini_stf
open Std.Tactic
open ST3 JS NP VC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Pasar un `u64` a `usize` no cambia el valor, si entra. -/
theorem cast_usize_entra (x : Std.U64) (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem serialize_no_toca_ventana
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.justified_slots = state.justified_slots := by
  unfold stf.serialize_justifications at h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  simp only [RustM.ok.injEq] at h
  subst h
  rfl

theorem process_slots_no_toca_ventana
    (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, state')) :
    state'.justified_slots = state.justified_slots := by
  unfold stf.process_slots at h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  split at h
  · simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    rfl
  · obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    rfl

theorem set_justified_largo_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.set_justified slots f t
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.2.bits.val.length = slots.bits.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun v hr => by
    obtain ⟨r, s'⟩ := v
    rcases set_justified_eq slots s' f t r hr with
      ⟨-, -, h⟩ | ⟨idx, -, -, -, hbits⟩ | ⟨-, hbits⟩
    · rw [h]
    · show s'.bits.val.length = _
      rw [hbits]; simp
    · show s'.bits.val.length = _
      rw [hbits])

theorem shift_eco_spec (b : ssz.SszBitlist 262144#usize) (d : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.shift_window b d
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.shift_window b d = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

theorem trivial_spec {α : Type} (x : RustM α) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

theorem hay_slot_spec (a b c : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_slot_justificable a b c
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem inc_fin_spec (s : Str) :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.inc_finalizations s
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem vec_new_spec (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.new T
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem largo_spec (m : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.largo m
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem tf_loop_spec (it : core.ops.range.Range Std.Usize) (s : Std.U64)
    (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (c : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize_loop it s j rts c
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem vec_deref_spec {T : Type} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem filtrado_spec (m : mapa.MapaVotos) (s : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m s
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

/-- `a_usize`, sin suponer el tamano de `usize`: si no devuelve un indice,
    el numero no entra; si lo devuelve, vale lo mismo. -/
theorem a_usize_valor_spec (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.a_usize x
    ⦃ PostCond.mayThrow (fun r => ⌜ (r = none → Usize.max < x.val) ∧
        (∀ d : Std.Usize, r = some d → d.val = x.val) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    refine ⟨fun hn => ?_, fun d hd => a_usize_some_val x d (by rw [hv, hd])⟩
    by_contra hle
    have he := (a_usize_entra x (by scalar_tac)).1
    rw [hv, hn] at he
    simp at he)

theorem usize_max_val : core.num.Usize.MAX.val = Usize.max := by
  simp [core.num.Usize.MAX]

/-- La suma chequeada de `usize`: si devuelve algo, es la suma. -/
theorem suma_usize_exacta_spec (a b : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ core.num.Usize.checked_add a b
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ s, r = some s → s.val = a.val + b.val ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv s hs => by
    rcases suma_chequeada_usize_da a b v hv with ⟨e, -⟩ | ⟨s', e, hval⟩
    · rw [e] at hs; cases hs
    · rw [e] at hs; injection hs with hs; rw [← hs]; exact hval)

theorem suma_u64_trivial_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add a b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_spec shift_eco_spec a_usize_valor_spec
  suma_u64_trivial_spec

/-- Que le hace `try_finalize` a la ventana: o no toca nada, o pone la
    finalidad en el `source` y corre la ventana esa distancia. La distancia
    pasa por `a_usize` desde dic 2026: es la resta tal cual, o el maximo de
    un `usize` si la resta no entra. -/
theorem try_finalize_ventana_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r => ⌜
        (r.1.justified_slots = state.justified_slots ∧
         r.1.latest_finalized = state.latest_finalized) ∨
        (r.1.latest_finalized = source ∧
         state.latest_finalized.slot.val < source.slot.val ∧
         ∃ delta : Std.Usize,
           (delta.val = source.slot.val - state.latest_finalized.slot.val ∨
            Usize.max < source.slot.val - state.latest_finalized.slot.val) ∧
           justified_slots_ops.shift_window state.justified_slots delta =
             ok r.1.justified_slots) ⌝) ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  all_goals try first
    | exact Or.inl trivial
    | exact Or.inl ⟨rfl, rfl⟩
  -- se finaliza: la ventana se corre `source.slot - finalizado`.
  all_goals (
    refine Or.inr ⟨trivial, ?_, _, ?_, by assumption⟩
    · scalar_tac
    · obtain ⟨hnada, hda⟩ := (by assumption :
        (_ → Usize.max < _) ∧ (∀ d : Std.Usize, _ = some d → d.val = _))
      first
        | (left; have hd := hda _ (by assumption); simp_all; done)
        | (left; have hd := hda _ (by assumption); simp_all; scalar_tac)
        | (right; have hd := hnada (by assumption); simp_all; done)
        | (right; have hd := hnada (by assumption); simp_all; scalar_tac))
end

section
attribute [local spec] ST7.ssz_deref_spec is_slot_justified_eco_spec
  ST7.justifiable_spec ST7.from_residual_err_spec ST7.matches_chain_spec
  branch_modelo_spec

/-- Un voto que `is_valid_vote` acepta tiene su SOURCE justificado segun la
    ventana: `is_slot_justified` respondio `Ok(true)` sobre el. -/
theorem is_valid_vote_fuente_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        justified_slots_ops.is_slot_justified st.justified_slots
          st.latest_finalized.slot d.source.slot =
          ok (core.result.Result.Ok true) ⌝) ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | grind
end

/-- La cuenta. Si la ventana `js` (del mismo largo que `js0`) llegaba justo
    hasta `L`, el source estaba justificado en `js0`, y la ventana se corre
    `src - f`, la ventana nueva sigue llegando justo hasta `L` medida desde
    `src`. -/
theorem ventana_tras_finalizar (js0 js js' : ssz.SszBitlist 262144#usize)
    (f src : Std.U64) (delta : Std.Usize) (L : Nat)
    (hlen : js.bits.val.length = js0.bits.val.length)
    (hq : js0.bits.val.length + f.val + 1 = L)
    (hlt : f.val < src.val)
    (hsrc : justified_slots_ops.is_slot_justified js0 f src =
              ok (core.result.Result.Ok true))
    (hdelta : delta.val = src.val - f.val ∨ Usize.max < src.val - f.val)
    (hsh : justified_slots_ops.shift_window js delta = ok js') :
    js'.bits.val.length + src.val + 1 = L := by
  have hlargo : js0.bits.val.length ≤ Usize.max := js0.bits.property
  -- El source esta justificado, asi que su indice entra en un `usize` y cae
  -- adentro de la ventana.
  have hfit := entra_si_responde js0 f src true hlt hsrc
  obtain ⟨idx, ho, hidx⟩ := relative_index_arriba src f hlt hfit
  have hbit := is_slot_justified_lee js0 f src idx true ho hsrc
  obtain ⟨hin, -⟩ := List.getElem?_eq_some_iff.mp hbit
  have hdelta : delta.val = src.val - f.val := by
    rcases hdelta with h | h
    · exact h
    · omega
  rw [shift_window_eq js js' _ hsh, List.length_drop, hdelta, hlen]
  omega

/-- Cierre de las dos ramas de la justificacion: `set_justified` no cambia
    el largo, y `try_finalize` o no toca nada o corre la ventana justo lo que
    avanza la finalidad. -/
theorem cierre_ventana (st r : tipos.State) (sb : ssz.SszBitlist 262144#usize)
    (src : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error) (L : Nat)
    (hinv : st.justified_slots.bits.val.length +
              st.latest_finalized.slot.val + 1 = L)
    (hvoto : res = core.result.Result.Ok true →
       justified_slots_ops.is_slot_justified st.justified_slots
         st.latest_finalized.slot src.slot = ok (core.result.Result.Ok true))
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hset : sb.bits.val.length = st.justified_slots.bits.val.length)
    (hfin : (r.justified_slots = sb ∧
             r.latest_finalized = st.latest_finalized) ∨
            (r.latest_finalized = src ∧
             st.latest_finalized.slot.val < src.slot.val ∧
             ∃ delta : Std.Usize,
               (delta.val = src.slot.val - st.latest_finalized.slot.val ∨
                Usize.max < src.slot.val - st.latest_finalized.slot.val) ∧
               justified_slots_ops.shift_window sb delta =
                 ok r.justified_slots)) :
    r.justified_slots.bits.val.length + r.latest_finalized.slot.val + 1 = L := by
  rcases hfin with ⟨e1, e2⟩ | ⟨e1, hlt, delta, hdelta, hsh⟩
  · rw [e1, e2, hset]; exact hinv
  · rw [e1]
    exact ventana_tras_finalizar st.justified_slots sb r.justified_slots
      st.latest_finalized.slot src.slot delta L hset hinv hlt
      (hvoto (by rw [hres, hv])) hdelta hsh

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec
  set_justified_largo_spec is_valid_vote_fuente_spec try_finalize_ventana_spec

/-- El loop de attestations conserva "la ventana llega justo hasta `L`". -/
theorem process_attestations_loop_ventana
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (L : Nat)
    (h0 : s0.justified_slots.bits.val.length +
            s0.latest_finalized.slot.val + 1 = L) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.justified_slots.bits.val.length +
                      r.1.latest_finalized.slot.val + 1 = L ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.justified_slots.bits.val.length +
                x.2.1.latest_finalized.slot.val + 1 = L)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact h0
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    all_goals first
      | exact cierre_ventana _ _ _ _ _ _ _ hinv (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption)
      -- Dic 2026: `set_justified` devolvio error. No se llega a
      -- `try_finalize`; la ventana tiene el mismo largo y la finalidad no
      -- se movio.
      | (have hl := (by assumption :
           (_ : ssz.SszBitlist 262144#usize).bits.val.length =
             st.justified_slots.bits.val.length)
         simp only []
         omega)
end

/-- Lo mismo sin `L`: el loop conserva la suma "largo de la ventana + slot
    finalizado". Es la forma que `mvcgen` puede componer. -/
theorem process_attestations_loop_ventana_spec
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.justified_slots.bits.val.length + r.1.latest_finalized.slot.val =
            s0.justified_slots.bits.val.length + s0.latest_finalized.slot.val ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => by
    have := of_triple_mayThrow
      (process_attestations_loop_ventana s0 attestations validator_count n j0 rts
        _ rfl) hv
    omega)

theorem serialize_ventana_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.justified_slots = st.justified_slots ∧
                    r.latest_finalized = st.latest_finalized ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv =>
    ⟨serialize_no_toca_ventana st v j vc hv,
     serialize_no_toca_finalized st v j vc hv⟩)

section
attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec serialize_ventana_spec process_attestations_loop_ventana_spec

/-- `process_attestations` conserva "largo de la ventana + slot finalizado". -/
theorem process_attestations_ventana (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.justified_slots.bits.val.length +
                      r.2.latest_finalized.slot.val =
                    state.justified_slots.bits.val.length +
                      state.latest_finalized.slot.val ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | assumption
    | (have a := (by assumption : _ + _ = state.justified_slots.bits.val.length +
         state.latest_finalized.slot.val)
       obtain ⟨b1, b2⟩ := (by assumption : _ = _ ∧ _ = _)
       rw [b1, b2]; exact a)
end

/-- `extend_to_slot`, con lo que hace falta para seguir las dos salidas del
    header: lo que devolvio, y que si es un error la lista no cambio. -/
theorem extend_dos_salidas_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.extend_to_slot b x y
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.extend_to_slot b x y = ok r ∧
          (r.1 ≠ core.result.Result.Ok () → r.2 = b) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨r, s'⟩ := v
    refine ⟨hv, fun hne => ?_⟩
    cases r with
    | Ok u => exact absurd rfl hne
    | Err e => exact extend_to_slot_error b s' x y e hv)

/-- `branch` sobre un `Result`, las dos salidas: si sigue era `Ok`, y si
    corta era `Err`. -/
theorem branch_dos_salidas_spec {T E : Type} (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    ⦃ PostCond.mayThrow (fun cf => ⌜
        (∀ v, cf = core.ops.control_flow.ControlFlow.Continue v →
           r = core.result.Result.Ok v) ∧
        (∀ res, cf = core.ops.control_flow.ControlFlow.Break res →
           ∀ v, r ≠ core.result.Result.Ok v) ⌝) ⦄ :=
  triple_mayThrow_of (fun cf hcf => by
    cases r with
    | Ok x =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf
      subst hcf
      exact ⟨fun v hv => (by injection hv with hv; rw [hv]),
             fun res hres => (by cases hres)⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf
      subst hcf
      exact ⟨fun v hv => (by cases hv), fun res _ v hv => (by cases hv)⟩)

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  branch_dos_salidas_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.take_spec
  ST3H.into_inner_spec ST3H.push_spec ST3H.header_loop_spec ST3H.try_from_spec
  ST3H.expect_spec ST3H.body_hash_spec ST7.from_residual_err_spec
  extend_dos_salidas_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec

/-- Todo lo que `process_block_header` le hace a la ventana, al slot
    finalizado y al slot del header, acepte o rechace. -/
theorem header_todo_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜
        (r.1 = core.result.Result.Ok () →
          ∃ ultimo : Std.U64, ultimo.val + 1 = block.slot.val ∧
            justified_slots_ops.extend_to_slot state.justified_slots
              (FinTrasHeader state) ultimo =
              ok (core.result.Result.Ok (), r.2.justified_slots) ∧
            r.2.latest_finalized.slot = FinTrasHeader state ∧
            r.2.latest_block_header.slot = block.slot ∧
            state.latest_block_header.slot.val < block.slot.val) ∧
        (r.1 ≠ core.result.Result.Ok () →
          r.2.justified_slots = state.justified_slots ∧
          r.2.latest_finalized.slot = state.latest_finalized.slot ∧
          r.2.latest_block_header.slot = state.latest_block_header.slot) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Las ramas que llegan al final, con y sin anclaje del genesis.
  all_goals try (
    have h1 := (by assumption :
      (∀ v : Unit, _ = core.result.Result.Ok v) ∧ _).1 ()
    have h2 := (by assumption :
      justified_slots_ops.extend_to_slot _ _ _ = ok _ ∧ _).1
    obtain ⟨u, hu, hext, hc⟩ := header_cierre state block _ _ _ _ h1 h2
      (by
        unfold FinTrasHeader
        first
          | rw [if_pos (by assumption : state.latest_block_header.slot = 0#u64)]
          | rw [if_neg (by assumption : ¬ state.latest_block_header.slot = 0#u64)])
      (by scalar_tac)
      (by
        unfold FinTrasHeader
        first
          | rw [if_pos (by assumption : state.latest_block_header.slot = 0#u64)]
          | rw [if_neg (by assumption : ¬ state.latest_block_header.slot = 0#u64)])
    exact ⟨⟨u, hu, hext, hc, trivial, by scalar_tac⟩, fun h => absurd rfl h⟩)
end

/-- Si la ventana no pasa, `FinTrasHeader` vale lo mismo que el finalizado:
    con el header en el slot 0 el invariante obliga al finalizado a estar en
    el slot 0. -/
theorem fin_tras_header_val (st : tipos.State)
    (hp : st.justified_slots.bits.val.length + st.latest_finalized.slot.val ≤
            st.latest_block_header.slot.val) :
    (FinTrasHeader st).val = st.latest_finalized.slot.val := by
  unfold FinTrasHeader
  split
  · rename_i h0
    rw [h0] at hp
    have : (0#u64 : Std.U64).val = 0 := rfl
    omega
  · rfl

/-- La ventana no pasa del ultimo slot materializado. Vale en el genesis. -/
def VentanaNoPasa (st : tipos.State) : Prop :=
  st.justified_slots.bits.val.length + st.latest_finalized.slot.val ≤
    st.latest_block_header.slot.val

/-- La ventana termina JUSTO en el ultimo slot materializado: cubre del
    finalizado + 1 al slot del header - 1. -/
def VentanaJusta (st : tipos.State) : Prop :=
  st.justified_slots.bits.val.length + st.latest_finalized.slot.val + 1 =
    st.latest_block_header.slot.val

theorem ventanaJusta_noPasa {st : tipos.State} (h : VentanaJusta st) :
    VentanaNoPasa st := by
  unfold VentanaJusta at h
  unfold VentanaNoPasa
  omega

/-- `process_block_header`: si la ventana no pasaba, sigue sin pasar; y si
    acepta el bloque, queda justa. -/
theorem header_ventana (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hp : VentanaNoPasa state)
    (h : stf.process_block_header state block = ok (res, state')) :
    VentanaNoPasa state' ∧
    (res = core.result.Result.Ok () → VentanaJusta state') := by
  unfold VentanaNoPasa at hp
  obtain ⟨hok, hfail⟩ := of_triple_mayThrow (header_todo_spec state block) h
  have hF := fin_tras_header_val state hp
  by_cases hres : res = core.result.Result.Ok ()
  · obtain ⟨ult, hult, hext, hf, hhs, hlt⟩ := hok hres
    obtain ⟨hnone, hsome⟩ := extend_to_slot_largo _ _ _ _ hext
    have hjusta : VentanaJusta state' := by
      unfold VentanaJusta
      rw [hf, hhs]
      obtain ⟨ou, hou, hounone, houval⟩ :=
        relative_index_eq ult (FinTrasHeader state)
      cases ou with
      | none =>
        have hule := hounone.mp rfl
        rw [hnone hou]
        omega
      | some iu =>
        have hfu : (FinTrasHeader state).val < ult.val := by
          by_contra hle
          have := hounone.mpr (by omega)
          simp at this
        have hiu := houval iu rfl
        have hle : state.justified_slots.bits.val.length ≤ iu.val + 1 := by omega
        have hl' : state'.justified_slots.bits.val.length = iu.val + 1 := by
          rw [hsome iu hou]; exact Nat.max_eq_right hle
        omega
    exact ⟨ventanaJusta_noPasa hjusta, fun _ => hjusta⟩
  · obtain ⟨e1, e2, e3⟩ := hfail hres
    refine ⟨?_, fun h => absurd h hres⟩
    unfold VentanaNoPasa
    rw [e1, e2, e3]
    exact hp

/-- `process_attestations` conserva "la ventana es justa". -/
theorem atts_ventana (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hj : VentanaJusta state)
    (h : stf.process_attestations state atts = ok (res, state')) :
    VentanaJusta state' := by
  unfold VentanaJusta at hj ⊢
  have hs := of_triple_mayThrow (process_attestations_ventana state atts) h
  have hh := of_triple_mayThrow (ST2.process_attestations_header_spec state atts) h
  simp only at hs hh
  rw [hh]
  omega

/-- `process_slots` no toca nada de lo que mira el invariante. -/
theorem slots_ventana (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (hp : VentanaNoPasa state)
    (h : stf.process_slots state t = ok (res, state')) :
    VentanaNoPasa state' := by
  unfold VentanaNoPasa at hp ⊢
  obtain ⟨-, e2, -, e4⟩ := ST7.process_slots_no_toca state state' t res h
  rw [process_slots_no_toca_ventana state state' t res h, e2, e4]
  exact hp

theorem header_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ VentanaNoPasa state →
        (VentanaNoPasa r.2 ∧
         (r.1 = core.result.Result.Ok () → VentanaJusta r.2)) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hp => by
    obtain ⟨res, st'⟩ := v
    exact header_ventana state st' block res hp hv)

theorem atts_inv_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ VentanaJusta state → VentanaJusta r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hj => by
    obtain ⟨res, st'⟩ := v
    exact atts_ventana state st' atts res hj hv)

theorem slots_inv_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ VentanaNoPasa state → VentanaNoPasa r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hp => by
    obtain ⟨res, st'⟩ := v
    exact slots_ventana state st' t res hp hv)

section
attribute [local spec] branch_modelo_spec ST7.from_residual_err_spec
  ST3T.time_block_spec header_inv_spec atts_inv_spec

theorem process_block_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ VentanaNoPasa state →
        (VentanaNoPasa r.2 ∧
         (r.1 = core.result.Result.Ok () → VentanaJusta r.2)) ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals (
    have hp := (by assumption : VentanaNoPasa state)
    obtain ⟨hnp, hju⟩ :=
      (by assumption : VentanaNoPasa state → _) hp
    first
      -- el header acepto: la ventana quedo justa y attestations la conserva.
      | (have hj1 := hju ((by assumption :
           ∀ v : Unit, _ = core.result.Result.Ok v) ())
         have hj2 := (by assumption :
           VentanaJusta _ → VentanaJusta _) hj1
         first
           | exact ⟨ventanaJusta_noPasa hj2, hj2⟩
           | exact ⟨ventanaJusta_noPasa hj2, fun _ => hj2⟩)
      -- el header rechazo: no pasa, y el resultado no es `Ok`.
      | exact ⟨hnp, fun h => absurd h ((by assumption :
          ∀ v : Unit, _ ≠ core.result.Result.Ok v) ())⟩)
end

section
attribute [local spec] branch_modelo_spec ST7.from_residual_err_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_inv_spec process_block_inv_spec

theorem state_transition_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ VentanaNoPasa state →
        (VentanaNoPasa r.2 ∧
         (r.1 = core.result.Result.Ok () → VentanaJusta r.2)) ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  -- 1. `process_block` acepto y la raiz del estado no coincide: se devuelve
  --    `Err`, con la ventana como la dejo `process_block`.
  · have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    have hb := (by assumption : VentanaNoPasa _ → _ ∧ _) hs
    refine ⟨hb.1, fun h => ?_⟩
    cases h
  -- 2. `process_block` acepto y la raiz coincide: se devuelve `Ok`.
  · have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    have hb := (by assumption : VentanaNoPasa _ → _ ∧ _) hs
    exact ⟨hb.1, hb.2 ((by assumption :
      ∀ v : Unit, _ = core.result.Result.Ok v) ())⟩
  -- 3. `process_block` rechazo.
  · have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    have hb := (by assumption : VentanaNoPasa _ → _ ∧ _) hs
    exact ⟨hb.1, fun h => absurd h ((by assumption :
      ∀ v : Unit, _ ≠ core.result.Result.Ok v) ())⟩
  -- 4. `process_slots` rechazo.
  · have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    exact ⟨hs, fun h => absurd h ((by assumption :
      ∀ v : Unit, _ ≠ core.result.Result.Ok v) ())⟩
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- El caso inicial: con la ventana vacia y el finalizado en cero, la
    ventana no pasa. Es como arranca el estado del genesis. -/
theorem ventanaNoPasa_inicial (st : tipos.State)
    (hv : st.justified_slots.bits.val = [])
    (hf : st.latest_finalized.slot.val = 0) : VentanaNoPasa st := by
  unfold VentanaNoPasa
  rw [hv, hf]
  simp

/-- La transicion de un bloque conserva "la ventana no pasa del ultimo slot
    materializado", acepte el bloque o lo rechace. -/
theorem state_transition_conserva_ventana
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hp : VentanaNoPasa state)
    (h : stf.state_transition state block = ok (res, state')) :
    VentanaNoPasa state' :=
  (of_triple_mayThrow (state_transition_inv_spec state block) h hp).1

/-- Y si acepta el bloque, la ventana queda JUSTA: termina exactamente en el
    slot anterior al del bloque. -/
theorem state_transition_ventana_justa
    (state state' : tipos.State) (block : tipos.Block)
    (hp : VentanaNoPasa state)
    (h : stf.state_transition state block =
           ok (core.result.Result.Ok (), state')) :
    VentanaJusta state' :=
  (of_triple_mayThrow (state_transition_inv_spec state block) h hp).2 rfl

/-- El "exactly" del comentario de `is_valid_vote`, ahora con el invariante
    en lugar de la hipotesis suelta sobre el largo: si la ventana no pasaba,
    despues del header se rechaza todo slot del bloque en adelante. -/
theorem tras_header_rechaza_inv (state state' : tipos.State) (block : tipos.Block)
    (s : Std.U64)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state'))
    (hp : VentanaNoPasa state)
    (hs : block.slot.val ≤ s.val) :
    ∃ e, justified_slots_ops.is_slot_justified state'.justified_slots
        state'.latest_finalized.slot s = ok (core.result.Result.Err e) := by
  obtain ⟨-, -, -, -, -, hlt⟩ :=
    (of_triple_mayThrow (header_todo_spec state block) h).1 rfl
  unfold VentanaNoPasa at hp
  have hF := fin_tras_header_val state hp
  exact tras_header_rechaza state state' block s h (by omega) hs

end VI

/- ===========================================================================
   Teorema 13: la ventana no pasa de su capacidad (17 nov 2026)

   El teorema 12 dejo la ventana acotada por el slot del ultimo header. Aca
   se acota ese slot, y con eso la ventana.

   El invariante nuevo, `HistorialAcotado`:

     - `historical_block_hashes` tiene exactamente un hash por slot: su largo
       es el slot del ultimo header;
     - y ese slot no pasa de 262144, que es `HISTORICAL_ROOTS_LIMIT`.

   Vale en el genesis (historial vacio, header en el slot cero) y se conserva
   por `state_transition`, acepte el bloque o lo rechace.

   Por que vale. `process_block_header` le agrega al historial la raiz del
   padre y un cero por cada slot vacio entre el padre y el bloque: en total
   `block.slot - parent.slot` elementos, asi que si antes tenia uno por slot,
   despues tambien. Y antes de agregarlos chequea que el total no pase de
   `HISTORICAL_ROOTS_LIMIT`; si pasa, rechaza con `SlotGapTooLarge`. Ese total
   ES el slot del bloque. El resto de la transicion no toca el historial.

   De ahi salen dos cosas:

     - `header_acepta_slot_acotado`: `process_block_header` no acepta ningun
       bloque con slot mayor que 262144. No es una diferencia con la
       especificacion: el tope es el mismo en leanSpec (`2**18`) y en el
       codigo de ethlambda. Es una consecuencia del tope que conviene tener
       escrita: con un hash por slot desde el genesis, la cadena de bloques no
       pasa del slot 262144.
     - `ventana_en_capacidad` y `shift_window_no_falla`: con los dos
       invariantes (este y el del teorema 12), la ventana no pasa de 262144
       bits, y `shift_window` sobre ella devuelve. Es la hipotesis de
       capacidad del teorema 10, descargada.

   Hizo falta: el largo EXACTO que deja el loop que rellena los slots vacios
   (hasta ahora solo estaba que agrega al final), y que `process_attestations`
   no toca el historial sin ninguna hipotesis.

   Como el teorema 12, hasta el 16 dic 2026 pedia `usize` de 64 bits, por la
   cantidad de slots vacios. Ya no.
   =========================================================================== -/

namespace HC
open mini_stf
open Std.Tactic
open ST3 JS NP VC VI

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

theorem limite_val : tipos.HISTORICAL_ROOTS_LIMIT.val = 262144 := by
  first
    | (simp [tipos.HISTORICAL_ROOTS_LIMIT]; done)
    | (unfold tipos.HISTORICAL_ROOTS_LIMIT; rfl)
    | scalar_tac

theorem ssz_len_eq {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ∃ n : Std.Usize, ssz.SszList.len l = ok n ∧ n.val = l.items.val.length := by
  unfold ssz.SszList.len
  simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len]

theorem ssz_len_modelo_spec {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.len l
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = l.items.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨n, hn, hval⟩ := ssz_len_eq l
    rw [hv] at hn
    simp only [RustM.ok.injEq] at hn
    subst hn
    exact hval)

/-- `Vec::push` agrega exactamente un elemento al final. -/
theorem push_exacto_spec {T : Type} (v : alloc.vec.Vec T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = v.val ++ [x] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold alloc.vec.Vec.push at hr
    obtain ⟨s, hs, hr⟩ := bind_da_ok hr
    simp only [RustM.ok.injEq] at hr
    subst hr
    unfold rust_primitives.sequence.seq_push at hs
    try dsimp only at hs
    split at hs
    · simp only [RustM.ok.injEq] at hs
      subst hs
      rfl
    · simp at hs)

section
attribute [local spec] push_exacto_spec

/-- El loop que rellena los slots vacios agrega exactamente `n` elementos. -/
theorem header_loop_largo_spec (n : Std.Usize) (v0 : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header_loop { start := 0#usize, «end» := n } v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.length = v0.val.length + n.val ⌝) ⦄ := by
  unfold stf.process_block_header_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val.length = v0.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen⟩ := hinv
    simp only at hend hle hlen
    subst hend
    unfold stf.process_block_header_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
    -- se agrega un cero y el contador avanza uno.
    · rename_i hlt s hs r hr
      refine ⟨by omega, ?_⟩
      rw [hr]
      simp
      omega
    -- se termino el rango.
    · rename_i hge
      show v.val.length = v0.val.length + hasta.val
      omega
end

section
attribute [local spec] ssz_len_modelo_spec ST3H.current_proposer_spec
  ST3H.ok_or_spec ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec
  ST7.take_modelo_spec ST7.into_inner_modelo_spec push_exacto_spec
  header_loop_largo_spec ST7.try_from_modelo_spec ST7.expect_modelo_spec
  ST3H.extend_spec a_usize_valor_spec suma_usize_exacta_spec ST3H.body_hash_spec
  ST7.from_residual_err_spec

/-- Lo que `process_block_header` le hace al historial y al slot del header. -/
theorem header_historial_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ state.historical_block_hashes.items.val.length =
          state.latest_block_header.slot.val →
        (r.1 = core.result.Result.Ok () →
           r.2.historical_block_hashes.items.val.length = block.slot.val ∧
           r.2.latest_block_header.slot = block.slot ∧
           block.slot.val ≤ 262144) ∧
        (r.1 ≠ core.result.Result.Ok () →
           r.2.historical_block_hashes = state.historical_block_hashes ∧
           r.2.latest_block_header.slot = state.latest_block_header.slot) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Las dos ramas que llegan al final, con y sin anclaje del genesis.
  -- El historial nuevo es el viejo, mas la raiz del padre, mas un cero por
  -- cada slot vacio: en total queda del largo `block.slot`.
  all_goals (
    have e1 := (by assumption :
      ∀ l : ssz.SszList tipos.H256 262144#usize,
        _ = core.result.Result.Ok l → l.items = _) _ (by assumption)
    have e2 := congrArg List.length (by assumption : _ = _ ++ [_])
    have e3 := congrArg (fun v : alloc.vec.Vec tipos.H256 => v.val.length)
      (by assumption : (_ : alloc.vec.Vec tipos.H256) =
        ssz.SszList.items (Prod.fst (_ :
          ssz.SszList tipos.H256 262144#usize ×
          ssz.SszList tipos.H256 262144#usize)))
    have e4 := (by assumption : Prod.fst _ = state.historical_block_hashes)
    have hlim := limite_val
    have hdv := (by assumption :
      (_ → Usize.max < _) ∧ (∀ d : Std.Usize, some _ = some d → d.val = _)).2 _ rfl
    have s1 := (by assumption :
      ∀ s : Std.Usize, some _ = some s → s.val = _ + (1#usize : Std.Usize).val) _ rfl
    have s2 := (by assumption :
      ∀ s : Std.Usize, some _ = some s →
        s.val = (_ : Std.Usize).val + (_ : Std.Usize).val) _ rfl
    rw [e4] at e3
    simp at e2 e3
    refine ⟨⟨?_, trivial, ?_⟩, fun h => absurd rfl h⟩
    · rw [e1]; scalar_tac
    · scalar_tac)
end

/- ====================================================================
   `process_attestations` no toca el historial.
   ==================================================================== -/

theorem try_finalize_historial_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.1.historical_block_hashes = state.historical_block_hashes ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact (ST7.try_finalize_adelante state st' source target j j' rts hv).2)

theorem serialize_historial_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.historical_block_hashes = st.historical_block_hashes ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => ST7.serialize_no_toca_historial st v j vc hv)

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  is_valid_vote_spec primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec
  try_finalize_historial_spec

theorem process_attestations_loop_historial_spec
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.1.historical_block_hashes = s0.historical_block_hashes ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.historical_block_hashes = s0.historical_block_hashes)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · rfl
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
end

section
attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec serialize_historial_spec
  process_attestations_loop_historial_spec

theorem process_attestations_historial_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.2.historical_block_hashes = state.historical_block_hashes ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
end

/- ====================================================================
   El invariante y su conservacion.
   ==================================================================== -/

/-- El historial tiene exactamente un hash por slot, y el slot del ultimo
    header no pasa del tope del historial. Vale en el genesis. -/
def HistorialAcotado (st : tipos.State) : Prop :=
  st.historical_block_hashes.items.val.length =
    st.latest_block_header.slot.val ∧
  st.latest_block_header.slot.val ≤ 262144

theorem header_historial (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hh : HistorialAcotado state)
    (h : stf.process_block_header state block = ok (res, state')) :
    HistorialAcotado state' := by
  obtain ⟨hok, hfail⟩ :=
    of_triple_mayThrow (header_historial_spec state block) h hh.1
  by_cases hres : res = core.result.Result.Ok ()
  · obtain ⟨e1, e2, e3⟩ := hok hres
    exact ⟨by rw [e1, e2], by rw [e2]; exact e3⟩
  · obtain ⟨e1, e2⟩ := hfail hres
    exact ⟨by rw [e1, e2]; exact hh.1, by rw [e2]; exact hh.2⟩

theorem atts_historial (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hh : HistorialAcotado state)
    (h : stf.process_attestations state atts = ok (res, state')) :
    HistorialAcotado state' := by
  have e1 := of_triple_mayThrow (process_attestations_historial_spec state atts) h
  have e2 := of_triple_mayThrow (ST2.process_attestations_header_spec state atts) h
  simp only at e1 e2
  exact ⟨by rw [e1, e2]; exact hh.1, by rw [e2]; exact hh.2⟩

theorem slots_historial (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (hh : HistorialAcotado state)
    (h : stf.process_slots state t = ok (res, state')) :
    HistorialAcotado state' := by
  obtain ⟨-, -, e3, e4⟩ := ST7.process_slots_no_toca state state' t res h
  exact ⟨by rw [e3, e4]; exact hh.1, by rw [e4]; exact hh.2⟩

theorem header_hist_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hh => by
    obtain ⟨res, st'⟩ := v
    exact header_historial state st' block res hh hv)

theorem atts_hist_inv_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hh => by
    obtain ⟨res, st'⟩ := v
    exact atts_historial state st' atts res hh hv)

theorem slots_hist_inv_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hh => by
    obtain ⟨res, st'⟩ := v
    exact slots_historial state st' t res hh hv)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3T.time_block_spec header_hist_inv_spec atts_hist_inv_spec

theorem process_block_hist_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals solve_by_elim
end

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_hist_inv_spec process_block_hist_inv_spec

theorem state_transition_hist_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals solve_by_elim
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- El caso inicial: historial vacio y header en el slot cero. -/
theorem historialAcotado_inicial (st : tipos.State)
    (hh : st.historical_block_hashes.items.val = [])
    (hs : st.latest_block_header.slot.val = 0) : HistorialAcotado st := by
  unfold HistorialAcotado
  rw [hh, hs]
  simp

/-- La transicion de un bloque conserva "un hash por slot, y el slot no pasa
    del tope", acepte el bloque o lo rechace. -/
theorem state_transition_conserva_historial
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hh : HistorialAcotado state)
    (h : stf.state_transition state block = ok (res, state')) :
    HistorialAcotado state' :=
  of_triple_mayThrow (state_transition_hist_inv_spec state block) h hh

/-- Si el historial tiene un hash por slot, `process_block_header` no acepta
    ningun bloque con slot mayor que 262144. -/
theorem header_acepta_slot_acotado
    (state state' : tipos.State) (block : tipos.Block)
    (hlen : state.historical_block_hashes.items.val.length =
              state.latest_block_header.slot.val)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state')) :
    block.slot.val ≤ 262144 :=
  ((of_triple_mayThrow (header_historial_spec state block) h hlen).1 rfl).2.2

/-- Con los dos invariantes, la ventana no pasa de su capacidad. -/
theorem ventana_en_capacidad (st : tipos.State)
    (hv : VentanaNoPasa st) (hh : HistorialAcotado st) :
    st.justified_slots.bits.val.length ≤ 262144 := by
  unfold VentanaNoPasa at hv
  have := hh.2
  omega

/-- Y entonces `shift_window` sobre la ventana de un estado asi no entra en
    panico: devuelve, y devuelve la ventana corrida. Es la hipotesis de
    capacidad del teorema 10, descargada. -/
theorem shift_window_no_falla (st : tipos.State) (delta : Std.Usize)
    (hv : VentanaNoPasa st) (hh : HistorialAcotado st) :
    ∃ slots', justified_slots_ops.shift_window st.justified_slots delta = ok slots' ∧
      slots'.bits.val = st.justified_slots.bits.val.drop delta.val :=
  shift_window_devuelve st.justified_slots delta (ventana_en_capacidad st hv hh)

/-- Los dos invariantes juntos se conservan a lo largo de la transicion. -/
theorem state_transition_conserva_acotado
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (h : stf.state_transition state block = ok (res, state')) :
    VentanaNoPasa state' ∧ HistorialAcotado state' :=
  ⟨state_transition_conserva_ventana state state' block res hv h,
   state_transition_conserva_historial state state' block res hh h⟩

end HC
