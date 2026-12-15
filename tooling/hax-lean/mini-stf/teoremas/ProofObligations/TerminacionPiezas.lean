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
import MiniStf.Verification.ProofObligations.Ventana

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 14: cinco funciones de la transicion no entran en panico
   (17 nov 2026)

   El teorema 10 lo hizo para el modulo auxiliar de la ventana. Aca empieza
   la transicion propiamente dicha, por las cinco funciones chicas de
   `stf.rs`:

     - `current_proposer`: devuelve siempre. Sin validadores, `None`; con
       validadores, `Some(slot % n)`. El enunciado dice QUE VALOR devuelve,
       no solo que devuelve.
     - `is_proposer`: devuelve siempre.
     - `slot_is_justifiable_after`: devuelve siempre. La unica cuenta que
       podria desbordar es el cuadrado de la raiz entera, y no desborda
       porque no supera al numero del que se saco la raiz.
     - `attestation_data_matches_chain`: devuelve siempre. Cada indice se
       chequea contra el largo antes de leer.
     - `is_valid_vote`: devuelve siempre, para cualquier estado y cualquier
       voto.

   Ninguna lleva hipotesis: valen para toda entrada.

   Hizo falta que `core.bool.Bool.then` dejara de ser un axioma (ver
   supuestos/FunsExternal.lean), porque `current_proposer` es
   `(n > 0).then(|| slot % n)`. Y que la igualdad de `H256` termine: el loop
   de 32 bytes, ahora con medida de terminacion y con los dos indices en
   rango.

   Los cinco resultados dependen solo de los tres axiomas estandar de Lean:
   ni un axioma nativo ni una declaracion sin contenido. No son los primeros
   (algunos de los teoremas 6 a 10 tampoco los arrastran), pero aca vale
   para funciones enteras. Siguen apoyandose en dos modelos nuestros,
   `bool::then` e `isqrt`, que son definiciones y por eso no aparecen en
   `#print axioms`.
   =========================================================================== -/

namespace NP2
open mini_stf
open Std.Tactic
open ST3 JS NP

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- El resto de la division devuelve, si el divisor no es cero. -/
theorem rem_eq (x n : Std.U64) (h : n.val ≠ 0) :
    ∃ r : Std.U64, (x % n : RustM Std.U64) = ok r ∧ r.val = x.val % n.val :=
  WP.spec_imp_exists (UScalar.rem_spec x h)

/-- `current_proposer`: nunca entra en panico. Sin validadores devuelve
    `None`; con validadores, `Some(slot % n)`. -/
theorem current_proposer_eq (slot n : Std.U64) :
    (n.val = 0 → stf.current_proposer slot n = ok none) ∧
    (n.val ≠ 0 → ∃ r : Std.U64,
       stf.current_proposer slot n = ok (some r) ∧ r.val = slot.val % n.val) := by
  unfold stf.current_proposer
  constructor
  · intro h0
    have hn : ¬ (n > 0#u64) := by scalar_tac
    simp [core.bool.Bool.then, hn]
  · intro hne
    have hn : n > 0#u64 := by scalar_tac
    obtain ⟨r, hr, hv⟩ := rem_eq slot n hne
    refine ⟨r, ?_, hv⟩
    simp [core.bool.Bool.then, hn,
      stf.current_proposer.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once, hr]

theorem current_proposer_total (slot n : Std.U64) :
    ∃ o, stf.current_proposer slot n = ok o := by
  obtain ⟨h0, hne⟩ := current_proposer_eq slot n
  by_cases h : n.val = 0
  · exact ⟨_, h0 h⟩
  · obtain ⟨r, hr, -⟩ := hne h
    exact ⟨_, hr⟩

/-- `is_proposer` nunca entra en panico. -/
theorem is_proposer_total (v slot n : Std.U64) :
    ∃ b, stf.is_proposer v slot n = ok b := by
  obtain ⟨o, ho⟩ := current_proposer_total slot n
  unfold stf.is_proposer
  rw [ho]
  cases o <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.U64.Insts.CoreCmpPartialEqU64]

theorem isqrt_total (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.isqrt x ⦃ ⇓ r => ⌜ r.val = Nat.sqrt x.val ⌝ ⦄ :=
  triple_total_of ⟨_, rfl, rfl⟩

theorem pow_total (x : Std.U64) (e : Std.U32) :
    ⦃ ⌜ x.val ^ e.val ≤ U64.max ⌝ ⦄ core.num.U64.pow x e
    ⦃ ⇓ r => ⌜ r.val = x.val ^ e.val ⌝ ⦄ := by
  by_cases hp : x.val ^ e.val ≤ U64.max
  · simp [core.num.U64.pow, rust_primitives.arithmetic.pow_u64, UScalar.tryMk,
      UScalar.tryMkOpt, RustM.ofOption, hp, Triple, WP.wp, PredTrans.apply]
    have hlt : x.val ^ e.val < 18446744073709551616 := by scalar_tac
    simp [hlt]
  · simp [hp, Triple, WP.wp, PredTrans.apply]

theorem checked_sub_total (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_sub x y ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨_, checked_sub_eq x y, trivial⟩

theorem checked_mul_devuelve (x y : Std.U64) :
    ∃ o, core.num.U64.checked_mul x y = ok o := by
  simp [core.num.U64.checked_mul, core.num.U64.overflowing_mul,
    rust_primitives.arithmetic.overflowing_mul_u64, uoverflowing_mul]
  split <;> simp

theorem checked_add_devuelve (x y : Std.U64) :
    ∃ o, core.num.U64.checked_add x y = ok o := by
  simp [core.num.U64.checked_add, core.num.U64.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_u64]
  generalize UScalar.overflowing_add x y = p
  obtain ⟨r, ov⟩ := p
  cases ov <;> simp

theorem checked_mul_total (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_mul x y ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨o, ho⟩ := checked_mul_devuelve x y
  exact triple_total_of ⟨o, ho, trivial⟩

theorem checked_add_total (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add x y ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨o, ho⟩ := checked_add_devuelve x y
  exact triple_total_of ⟨o, ho, trivial⟩

section
attribute [local spec] checked_sub_total isqrt_total pow_total
  checked_mul_total checked_add_total

/-- `slot_is_justifiable_after` nunca entra en panico. La unica cuenta que
    podria desbordar es el cuadrado de la raiz entera, y no desborda porque
    no supera al numero del que se saco la raiz. -/
theorem slot_is_justifiable_total_spec (s f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_is_justifiable_after s f ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.slot_is_justifiable_after
  simp only [core.option.Option.and_then, core.option.Option.is_some_and,
    stf.slot_is_justifiable_after.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
    stf.slot_is_justifiable_after.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool,
    stf.slot_is_justifiable_after.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    stf.slot_is_justifiable_after.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]
  hax_mvcgen
  -- Los dos lugares donde se eleva al cuadrado una raiz entera.
  all_goals (
    rename_i r hr
    rw [hr]
    have h2 : (2#u32 : Std.U32).val = 2 := rfl
    rw [h2]
    refine le_trans (Nat.sqrt_le' _) ?_
    scalar_tac)
end

theorem slot_is_justifiable_total (s f : Std.U64) :
    ∃ b, stf.slot_is_justifiable_after s f = ok b := by
  obtain ⟨b, hb, -⟩ := of_triple_total (slot_is_justifiable_total_spec s f)
  exact ⟨b, hb⟩

/- ====================================================================
   La igualdad de `H256` termina y no entra en panico.
   ==================================================================== -/

theorem array_eq_loop_total (a b : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreCmpPartialEqArray.eq_loop
      core.U8.Insts.CoreCmpPartialEqU8 a b 0#usize
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  apply Aeneas.Std.loop_spec
    (inv := fun i : Std.Usize => i.val ≤ 32)
    (γ := Nat) (rel := (· < ·)) (termination := fun i => 32 - i.val)
  · exact Nat.lt_wfRel.wf
  · simp
  · intro i hinv
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    simp only [core.U8.Insts.CoreCmpPartialEqU8]
    hax_mvcgen
    all_goals first
      -- el byte coincide: el indice avanza y lo que falta baja.
      | (refine ⟨?_, Or.inl ?_⟩ <;> scalar_tac)
      -- `i + 1` no desborda, y los dos indices estan en rango.
      | (exfalso; scalar_tac)
      | (exfalso; simp [Array.to_slice] at *; scalar_tac)

theorem h256_eq_total (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold tipos.H256.Insts.CoreCmpPartialEqH256.eq
  exact array_eq_loop_total a b

/-- `a_usize` devuelve siempre (dic 2026): es la conversion chequeada que
    reemplazo a los `as usize`. Si da un indice, vale lo mismo que el numero. -/
theorem a_usize_total (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.a_usize x
    ⦃ ⇓ r => ⌜ ∀ i, r = some i → i.val = x.val ⌝ ⦄ :=
  triple_total_of ⟨_, a_usize_eq x, fun i hi =>
    a_usize_some_val x i (by rw [a_usize_eq]; exact congrArg ok hi)⟩

/-- La suma chequeada de `usize` devuelve siempre: o nada, o la suma. -/
theorem suma_usize_devuelve (x y : Std.Usize) :
    ∃ r, core.num.Usize.checked_add x y = ok r := by
  unfold core.num.Usize.checked_add core.num.Usize.overflowing_add
    rust_primitives.arithmetic.overflowing_add_usize
  generalize UScalar.overflowing_add x y = p
  obtain ⟨a, b⟩ := p
  cases b <;> exact ⟨_, rfl⟩

theorem suma_usize_total (x y : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ core.num.Usize.checked_add x y
    ⦃ ⇓ r => ⌜ ∀ s, r = some s → s.val = x.val + y.val ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := suma_usize_devuelve x y
  refine triple_total_of ⟨r, hr, fun s hs => ?_⟩
  rcases suma_chequeada_usize_da x y r hr with ⟨e, -⟩ | ⟨s', e, hval⟩
  · rw [e] at hs; cases hs
  · rw [e] at hs; injection hs with hs; rw [← hs]; exact hval

/-- Lo mismo para la suma chequeada de `u64`. -/
theorem suma_u64_devuelve (x y : Std.U64) :
    ∃ r, core.num.U64.checked_add x y = ok r := by
  unfold core.num.U64.checked_add core.num.U64.overflowing_add
    rust_primitives.arithmetic.overflowing_add_u64
  generalize UScalar.overflowing_add x y = p
  obtain ⟨a, b⟩ := p
  cases b <;> exact ⟨_, rfl⟩

theorem suma_u64_total (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add x y
    ⦃ ⇓ r => ⌜ ∀ s, r = some s → s.val = x.val + y.val ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := suma_u64_devuelve x y
  refine triple_total_of ⟨r, hr, fun s hs => ?_⟩
  rcases suma_chequeada_u64_da x y r hr with ⟨e, -⟩ | ⟨s', e, hval⟩
  · rw [e] at hs; cases hs
  · rw [e] at hs; injection hs with hs; rw [← hs]; exact hval

section
attribute [local spec] h256_eq_total a_usize_total

/-- `attestation_data_matches_chain` nunca entra en panico: cada indice se
    chequea contra el largo antes de leer. -/
theorem matches_chain_total_spec (s : Slice tipos.H256) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.attestation_data_matches_chain s d ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.attestation_data_matches_chain
  simp only [core.slice.Slice.len]
  hax_mvcgen
end

theorem matches_chain_total (s : Slice tipos.H256) (d : tipos.AttestationData) :
    ∃ b, stf.attestation_data_matches_chain s d = ok b := by
  obtain ⟨b, hb, -⟩ := of_triple_total (matches_chain_total_spec s d)
  exact ⟨b, hb⟩

/- ====================================================================
   `is_valid_vote` nunca entra en panico.
   ==================================================================== -/

theorem is_slot_justified_total_spec (b : ssz.SszBitlist 262144#usize)
    (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.is_slot_justified b x y
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := is_slot_justified_total b x y
  exact triple_total_of ⟨r, hr, trivial⟩

/-- `branch` sobre un `Result` devuelve siempre, y si corta (`Break`) lo que
    lleva adentro es un `Err`. -/
theorem branch_total {T E : Type} (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    ⦃ ⇓ cf => ⌜ ∀ res, cf = core.ops.control_flow.ControlFlow.Break res →
        ∃ e, res = core.result.Result.Err e ⌝ ⦄ :=
  triple_total_of (by
    cases r with
    | Ok x =>
      refine ⟨core.ops.control_flow.ControlFlow.Continue x, ?_, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      · intro res h; cases h
    | Err e =>
      refine ⟨core.ops.control_flow.ControlFlow.Break
                (core.result.Result.Err e), ?_, ?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
      · intro res h
        injection h with h
        exact ⟨e, h.symm⟩)

/-- `from_residual` devuelve si el residuo es un `Err`. -/
theorem from_residual_total (T : Type) {E : Type}
    (r : core.result.Result core.convert.Infallible E) :
    ⦃ ⌜ ∃ e, r = core.result.Result.Err e ⌝ ⦄
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual
      T (core.convert.From.Blanket E) r
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  cases r with
  | Ok x => simp [Triple, WP.wp, PredTrans.apply]
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from, Triple, WP.wp, PredTrans.apply]

theorem ssz_deref_total {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref l
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨l.items, ?_, trivial⟩
    simp [ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice])

section
attribute [local spec] is_slot_justified_total_spec branch_total
  from_residual_total ssz_deref_total matches_chain_total_spec
  slot_is_justifiable_total_spec

/-- `is_valid_vote` nunca entra en panico, para cualquier estado y cualquier
    voto. -/
theorem is_valid_vote_total_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  -- Los dos `?`: cuando `branch` corta, lo que lleva es un `Err`, y con eso
  -- `from_residual` devuelve.
  all_goals (
    rename_i h
    exact h _ rfl)
end

theorem is_valid_vote_total (st : tipos.State) (d : tipos.AttestationData) :
    ∃ r, stf.is_valid_vote st d = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (is_valid_vote_total_spec st d)
  exact ⟨r, hr⟩

end NP2

/- ===========================================================================
   Teorema 15 — `process_slots` y `process_block_header` no entran en panico

   Siguen las dos funciones de `stf.rs` que hashean. El hash de este crate es
   un sustituto del de ustedes (ver la propuesta), asi que no probamos que
   termine: "el hash devuelve" va escrito como hipotesis en cada enunciado,
   una por cada llamada.

   `process_slots` no lleva ninguna otra hipotesis. Su unica resta,
   `target_slot - state.slot`, esta protegida por el chequeo de arriba.

   `process_block_header` lleva dos mas:

   - `usize` de 64 bits, por el `as usize` de `num_empty_slots`.
   - que el historial tenga tantas entradas como el slot del ultimo header.
     Es la primera mitad de `HC.HistorialAcotado`, que el teorema 13 prueba
     que la transicion conserva.

   La segunda hace falta de verdad. El largo nuevo se calcula como
   `current_len + 1 + num_empty_slots` ANTES de compararlo contra
   `HISTORICAL_ROOTS_LIMIT`. Con el historial alineado esa suma vale
   exactamente `block.slot` y entra en un `u64`. Sin esa hipotesis la prueba
   no cierra: quedan abiertas esas dos sumas y la capacidad de la ventana
   (control negativo en la bitacora). No es un estado alcanzable segun el
   teorema 13; es la precondicion que el codigo da por sentada.

   Con esas hipotesis, todo lo demas sale: las dos restas, el `push`, el loop
   que rellena los slots vacios (ahora con medida de terminacion), el
   `try_from` cuyo `expect` dice "pre-validated", y `extend_to_slot`, que
   recibe una ventana que entra en la capacidad.
   =========================================================================== -/

namespace NP3
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Un lema para usar "esta llamada devuelve" como hipotesis. -/
theorem devuelve_spec {α : Type} (x : RustM α) (h : ∃ r, x = ok r) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := h
  exact triple_total_of ⟨r, hr, trivial⟩

theorem state_hash_total (s : tipos.State)
    (h : ∃ r, tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s = ok r) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := devuelve_spec _ h

theorem time_slots_total :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_slots_processing ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

theorem inc_slots_total (c : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.inc_slots_processed c ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

section
attribute [local spec] h256_eq_total state_hash_total time_slots_total
  inc_slots_total

/-- `process_slots` no entra en panico, si el hash del estado devuelve. -/
theorem process_slots_total_spec (state : tipos.State) (t : Std.U64)
    (hhash : ∃ r, tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok r) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.process_slots
  hax_mvcgen
  -- `target_slot - state.slot` no desborda por abajo: el chequeo de arriba
  -- ya descarto `state.slot >= target_slot`.
  all_goals (exfalso; scalar_tac)
end

theorem process_slots_devuelve (state : tipos.State) (t : Std.U64)
    (hhash : ∃ r, tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok r) :
    ∃ r, stf.process_slots state t = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (process_slots_total_spec state t hhash)
  exact ⟨r, hr⟩

/- ====================================================================
   Las piezas de `process_block_header`, ahora totales.
   ==================================================================== -/

theorem ssz_len_total {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.len l ⦃ ⇓ r => ⌜ r.val = l.items.val.length ⌝ ⦄ :=
  triple_total_of (ssz_len_eq l)

theorem current_proposer_total_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.current_proposer a b ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  devuelve_spec _ (current_proposer_total a b)

theorem ok_or_total {T E : Type} (o : core.option.Option T) (e : E) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.ok_or o e ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of (by cases o <;> exact ⟨_, rfl, trivial⟩)

theorem ne_default_total (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialEq.ne.default tipos.H256.Insts.CoreCmpPartialEqH256 a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨b', hb, -⟩ := of_triple_total (h256_eq_total a b)
  refine triple_total_of ⟨decide (b' = false), ?_, trivial⟩
  unfold core.cmp.PartialEq.ne.default
  show (do let b ← tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
           ok (decide (b = false))) = _
  rw [hb]
  rfl

theorem header_hash_total (h : tipos.BlockHeader)
    (hd : ∃ r, tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root h = ok r) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root h
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := devuelve_spec _ hd

theorem body_hash_total (b : tipos.BlockBody)
    (hd : ∃ r, tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b = ok r) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := devuelve_spec _ hd

/-- `mem::take` sobre el historial devuelve, y devuelve lo que habia. -/
theorem take_ssz_total (x : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.mem.take (ssz.SszList.Insts.CoreDefaultDefault tipos.H256 262144#usize) x
    ⦃ ⇓ r => ⌜ r.1.items.val.length = x.items.val.length ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨(x, { items := Slice.new tipos.H256 }), ?_, rfl⟩
    simp [core.mem.take, ssz.SszList.Insts.CoreDefaultDefault.default, ssz.SszList.new,
      alloc.vec.Vec.new, rust_primitives.sequence.seq_empty])

theorem into_inner_total {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.into_inner l ⦃ ⇓ r => ⌜ r = l.items ⌝ ⦄ :=
  triple_total_of ⟨l.items, rfl, rfl⟩

/-- `Vec::push` devuelve si hay lugar para un elemento mas. -/
theorem push_total {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ ⇓ r => ⌜ r.val.length = v.val.length + 1 ⌝ ⦄ := by
  have hle : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  refine triple_total_of ⟨⟨v.val ++ [x], hle⟩, ?_, by simp⟩
  simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push]
  rw [dif_pos hle]
  rfl

/-- El `try_from` de un vector que entra en la capacidad da `Ok`. -/
theorem try_from_total {T : Type} (N : Std.Usize) (v : alloc.vec.Vec T)
    (h : v.val.length ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄
    ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from N v
    ⦃ ⇓ r => ⌜ ∃ t, r = core.result.Result.Ok t ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨core.result.Result.Ok { items := v }, ?_, _, rfl⟩
    have : ¬ N.val < v.val.length := by omega
    simp [ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, this])

section
attribute [local spec] push_total

/-- El loop que rellena los slots vacios termina y no entra en panico, si
    lo que va a quedar entra en un `Vec`. -/
theorem header_loop_total (n : Std.Usize) (v0 : alloc.vec.Vec tipos.H256)
    (hcap : v0.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header_loop { start := 0#usize, «end» := n } v0
    ⦃ ⇓ r => ⌜ r.val.length = v0.val.length + n.val ⌝ ⦄ := by
  unfold stf.process_block_header_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val.length = v0.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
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
    -- 1. El `push` tiene lugar.
    · omega
    -- 2. Se agrego un cero, y el contador baja.
    · rename_i hlt s hs r hr
      exact ⟨⟨trivial, by omega, by omega⟩, Or.inl (by omega)⟩
    -- 3. Se termino el rango.
    · rename_i hge
      show v.val.length = v0.val.length + hasta.val
      omega
end

/- Cuentas sueltas que usa la prueba de abajo. Van aparte porque dentro de
   la prueba, con todo el contexto a la vista, `scalar_tac` no termina. -/
theorem uno_u64 : (1#u64 : Std.U64).val = 1 := rfl
theorem cero_u64 : (0#u64 : Std.U64).val = 0 := rfl
theorem uno_usize : (1#usize : Std.Usize).val = 1 := by
  first | rfl | scalar_tac
theorem capacidad_usize : (262144#usize : Std.Usize).val = 262144 := by
  first | rfl | scalar_tac
theorem usize_max_grande : (1073741824 : Nat) ≤ Usize.max := by scalar_tac
theorem slot_mayor (a b : Std.U64) (h : ¬ a ≤ b) : b.val < a.val := by scalar_tac
theorem no_pasa_val (i l : Std.Usize) (h : ¬ i > l) : i.val ≤ l.val := by scalar_tac

section
attribute [local spec] ssz_len_total current_proposer_total_spec ok_or_total
  branch_total header_hash_total ne_default_total take_ssz_total
  into_inner_total push_total header_loop_total try_from_total expect_total
  extend_to_slot_total_spec body_hash_total from_residual_total
  a_usize_total suma_usize_total

theorem process_block_header_total_spec (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hlen : state.historical_block_hashes.items.val.length =
      state.latest_block_header.slot.val)
    (hpadre : ∃ r, tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
      state.latest_block_header = ok r)
    (hcuerpo : ∃ r, tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
      block.body = ok r) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals (have hlim := limite_val)
  all_goals try subst_vars
  all_goals try simp only [cast_usize_64 h64] at *
  all_goals try simp only [Option.some.injEq, forall_eq'] at *
  -- Lo que queda es aritmetica: ninguna resta baja de cero, ninguna suma
  -- desborda, y lo que se arma entra en la capacidad. La ultima meta es el
  -- error de `ok_or`, que se propaga tal cual.
  all_goals (
    have h1 := uno_u64
    have h0 := cero_u64
    have h1s := uno_usize
    have hk := capacidad_usize
    have hmax := usize_max_grande
    have hs := slot_mayor _ _
      (by assumption : ¬ block.slot ≤ state.latest_block_header.slot))
  all_goals first
    | omega
    | (exact (by assumption :
        ∀ res, core.ops.control_flow.ControlFlow.Break _ =
          core.ops.control_flow.ControlFlow.Break res → ∃ e, res = _) _ rfl)
    | (have hi := no_pasa_val _ _ (by assumption); omega)
    | (exfalso; omega)
    | (exfalso; have hi := no_pasa_val _ _ (by assumption); omega)
end

/-- `process_block_header` no entra en panico. -/
theorem process_block_header_devuelve (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hlen : state.historical_block_hashes.items.val.length =
      state.latest_block_header.slot.val)
    (hpadre : ∃ r, tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
      state.latest_block_header = ok r)
    (hcuerpo : ∃ r, tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
      block.body = ok r) :
    ∃ r, stf.process_block_header state block = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (process_block_header_total_spec state block h64 hlen hpadre hcuerpo)
  exact ⟨r, hr⟩

end NP3

/- ===========================================================================
   Teorema 16 — `serialize_justifications` no entra en panico

   Es la que vuelve a escribir el mapa de votos en los dos campos del estado.
   Ordena las raices, pide un bitlist de `raices * validator_count` bits,
   vuelca los votos de cada raiz en su tramo, y guarda las raices.

   Lleva tres hipotesis, todas escritas en el enunciado. Hasta el 19 nov
   2026 eran cuatro: la cuarta pedia que la comparacion de `H256`
   devolviera, porque la comparacion de arrays
   (`core.Array.Insts.CoreCmpOrd.cmp`) era una declaracion sin contenido.
   Ahora es una definicion y eso esta demostrado: `h256_cmp_devuelve`.

   - que el mapa no tenga mas de 262144 raices (`HISTORICAL_ROOTS_LIMIT`).
     Es lo que hace que el `expect("justifications_roots limit exceeded")`
     no aborte.
   - que `validator_count` no pase de 4096 (`VALIDATOR_REGISTRY_LIMIT`). Con
     la anterior, es lo que hace que `raices * validator_count` no desborde
     y que el `expect("maximum validator justifications reached")` no aborte.
   - que ninguna lista de votos sea mas larga que `validator_count`. Es lo
     que hace cierto el `expect("we just updated the capacity")`: el bit
     `base + k` cae adentro del tramo de su raiz.

   De paso queda probado que el ordenamiento por insercion escrito a mano
   termina y no cambia la cantidad de raices (`claves_ordenadas_devuelve`).
   Que ademas ORDENA no esta probado aca: es el teorema 25, y hizo falta
   que la comparacion fuera una definicion.

   Controles negativos, en la bitacora: sin la hipotesis de los votos queda
   abierta la meta del tramo; sin la cota de validadores quedan abiertas la
   capacidad del bitlist y el producto.
   =========================================================================== -/

namespace NP4
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

theorem slice_get_eq {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i =
      ok (s.val[i.val]?) := by
  simp [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.val.length
  · simp [h, rust_primitives.slice.slice_index, Slice.index_usize]
  · simp [h]

theorem vec_deref_eq {T : Type} (v : alloc.vec.Vec T) :
    ∃ s : Slice T, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = ok s ∧
      s.val = v.val := by
  simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]

theorem vec_deref_mut_eq {T : Type} (v : alloc.vec.Vec T) :
    ∃ r, alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v = ok r ∧
      r.1.val = v.val ∧ ∀ s' : Slice T, (r.2 s').val = s'.val := by
  simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut,
    alloc.vec.Vec.as_mut_slice, rust_primitives.sequence.seq_to_slice_mut]

theorem slice_get_mut_eq {T : Type} (s : Slice T) (i : Std.Usize) :
    ∃ r, core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
        = ok r ∧
      ∀ o, (r.2 o).val.length = s.val.length := by
  simp [core.slice.Slice.get_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize]
  · simp [h]

/- Las mismas, como ternas totales. -/

theorem vec_deref_total {T : Type} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v
    ⦃ ⇓ r => ⌜ r.val = v.val ⌝ ⦄ :=
  triple_total_of (vec_deref_eq v)

theorem slice_get_total {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ r = s.val[i.val]? ⌝ ⦄ :=
  triple_total_of ⟨_, slice_get_eq s i, rfl⟩

theorem vec_deref_mut_total {T : Type} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v
    ⦃ ⇓ r => ⌜ r.1.val = v.val ∧ ∀ s' : Slice T, (r.2 s').val = s'.val ⌝ ⦄ :=
  triple_total_of (vec_deref_mut_eq v)

theorem slice_get_mut_total {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ ∀ o, (r.2 o).val.length = s.val.length ⌝ ⦄ :=
  triple_total_of (slice_get_mut_eq s i)

theorem vec_len_total {T : Type} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.len v ⦃ ⇓ r => ⌜ r.val = v.val.length ⌝ ⦄ :=
  triple_total_of (by simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len])

theorem vec_new_total (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.new T ⦃ ⇓ r => ⌜ r.val.length = 0 ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨Slice.new T, ?_, rfl⟩
    simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty])

/-- `get_mut` y la escritura de vuelta: escribir `Some y` es `set`, escribir
    `None` no cambia nada. -/
theorem get_mut_pone {T : Type} (s : Slice T) (i : Std.Usize) :
    ∃ r, core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
        = ok r ∧
      r.1 = s.val[i.val]? ∧
      ∀ o, (r.2 o).val = match o with
                          | some y => s.val.set i.val y
                          | none => s.val := by
  simp [core.slice.Slice.get_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize]
    intro o
    cases o <;> simp
  · simp [h]
    intro o
    cases o <;> simp [List.set_eq_of_length_le (Nat.le_of_not_lt h)]

theorem get_mut_pone_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ r.1 = s.val[i.val]? ∧
        ∀ o, (r.2 o).val = match o with
                            | some y => s.val.set i.val y
                            | none => s.val ⌝ ⦄ :=
  triple_total_of (get_mut_pone s i)

/-- `mem::replace` devuelve el valor viejo y deja el nuevo en su lugar. -/
theorem replace_total {T : Type} (x y : T) :
    ⦃ ⌜ True ⌝ ⦄ core.mem.replace x y ⦃ ⇓ r => ⌜ r = (x, y) ⌝ ⦄ :=
  triple_total_of ⟨(x, y), rfl, rfl⟩

section
attribute [local spec] vec_deref_mut_total get_mut_pone_spec vec_new_total replace_total

/-- **`tomar_votos` no entra en panico**, devuelve la lista de votos de la
    entrada `i` (vacia si no hay tal entrada) y deja en su lugar una lista
    vacia. Las claves no cambian. -/
theorem tomar_votos_total (m : mapa.MapaVotos) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.tomar_votos m i
    ⦃ ⇓ r => ⌜ r.2.claves = m.claves ∧
        r.1.val = ((m.valores.val[i.val]?).map (·.val)).getD [] ∧
        r.2.valores.val.map (·.val) = (m.valores.val.map (·.val)).set i.val [] ⌝ ⦄ := by
  unfold mapa.MapaVotos.tomar_votos
  hax_mvcgen
  -- 1. No hay entrada `i`: sale una lista vacia y el mapa queda como estaba.
  · rename_i db hdb gm hnone hgm w hw
    obtain ⟨hd1, hd2⟩ := hdb
    obtain ⟨hg1, hg2⟩ := hgm
    have hn : m.valores.val[i.val]? = none := by
      rw [← hd1, ← hg1]
      exact hnone
    have hlen : m.valores.val.length ≤ i.val := List.getElem?_eq_none_iff.mp hn
    refine ⟨trivial, ?_, ?_⟩
    · rw [hn]
      simpa using List.length_eq_zero_iff.mp hw
    · have eg := hg2 core.option.Option.None
      rw [hd2, eg]
      show List.map (fun x => x.val) db.1.val = _
      rw [hd1, List.set_eq_of_length_le (by simpa using hlen)]
  -- 2. La hay: sale esa lista, y en su lugar queda una vacia.
  · rename_i db hdb gm v hsome hgm e he r hr
    subst hr
    obtain ⟨hd1, hd2⟩ := hdb
    obtain ⟨hg1, hg2⟩ := hgm
    have hs : m.valores.val[i.val]? = some v := by
      rw [← hd1, ← hg1]
      exact hsome
    have e0 : e.val = [] := List.length_eq_zero_iff.mp he
    refine ⟨trivial, ?_, ?_⟩
    · rw [hs]
      rfl
    · have eg := hg2 (core.option.Option.Some e)
      rw [hd2, eg]
      show List.map (fun x => x.val) (db.1.val.set i.val e) = _
      rw [hd1, List.map_set, e0]
end

/-- La comparacion lexicografica de dos listas de bytes devuelve siempre. -/
theorem cmp_listas_u8_devuelve (a b : List Std.U8) :
    ∃ o, core.Array.Insts.CoreCmpOrd.cmp_listas core.U8.Insts.CoreCmpOrd a b = ok o := by
  induction a generalizing b with
  | nil => cases b <;> exact ⟨_, rfl⟩
  | cons x xs ih =>
    cases b with
    | nil => exact ⟨_, rfl⟩
    | cons y ys =>
      obtain ⟨o, ho⟩ := ih ys
      simp only [core.Array.Insts.CoreCmpOrd.cmp_listas, core.U8.Insts.CoreCmpOrd,
        core.mkUOrd]
      cases compare x.val y.val <;> simp
      exact ⟨o, ho⟩

/-- La comparacion de dos `H256` devuelve siempre. Hasta el 19 nov 2026 esto
    era una hipotesis: la comparacion de arrays era una declaracion sin
    contenido (ver supuestos/FunsExternal.lean). -/
theorem h256_cmp_devuelve (x y : tipos.H256) :
    ∃ o, tipos.H256.Insts.CoreCmpOrd.cmp x y = ok o := by
  unfold tipos.H256.Insts.CoreCmpOrd.cmp core.Array.Insts.CoreCmpOrd.cmp
  exact cmp_listas_u8_devuelve x.val y.val

/-- `<` sobre `H256` devuelve. -/
theorem lt_default_total (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨o, ho⟩ := h256_cmp_devuelve a b
  refine devuelve_spec _ ?_
  unfold core.cmp.PartialOrd.lt.default
  show ∃ r, (do
      let o ← tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp a b
      _) = ok r
  unfold tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp
  rw [ho]
  cases o <;> exact ⟨_, rfl⟩

section
attribute [local spec] vec_deref_total slice_get_total

theorem clave_total (m : mapa.MapaVotos) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.clave m i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.MapaVotos.clave
  hax_mvcgen

theorem raiz_de_total (v : alloc.vec.Vec tipos.H256) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.raiz_de v i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.raiz_de
  hax_mvcgen

theorem posicion_en_total (v : alloc.vec.Vec (core.option.Option Std.Usize))
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.posicion_en v i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.posicion_en
  hax_mvcgen

/-- Lo que hay en el lugar `i` de una lista de posiciones; nada si el lugar
    no existe. -/
def posDe (ps : alloc.vec.Vec (core.option.Option Std.Usize)) (i : Std.Usize) :
    core.option.Option Std.Usize :=
  match ps.val[i.val]? with
  | none => none
  | some p => p

/-- `posicion_en`, como funcion. -/
theorem posicion_en_eq (v : alloc.vec.Vec (core.option.Option Std.Usize))
    (i : Std.Usize) : stf.posicion_en v i = ok (posDe v i) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq v
  unfold stf.posicion_en posDe
  rw [bind_de_ok hs, bind_de_ok (slice_get_eq s i), hv]
  cases v.val[i.val]? <;> rfl

/-- De una especificacion total y de lo que devolvio la funcion, lo que
    dice la especificacion de ese valor. -/
theorem de_total {α : Type} {x : RustM α} {P : α → Prop}
    (h : ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ⌝ ⦄) {a : α} (ha : x = ok a) : P a := by
  obtain ⟨r, hr, hp⟩ := of_triple_total h
  rw [hr] at ha
  simp only [RustM.ok.injEq] at ha
  subst ha
  exact hp

theorem voto_total (m : mapa.MapaVotos) (p i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.voto m p i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.MapaVotos.voto
  hax_mvcgen
end

section
attribute [local spec] vec_deref_total slice_get_total vec_len_total

theorem largo_votos_cota (m : mapa.MapaVotos) (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.largo_votos m p
    ⦃ ⇓ r => ⌜ r.val = 0 ∨ ∃ v ∈ m.valores.val, r.val = v.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.largo_votos
  hax_mvcgen
  · left; simp
  · rename_i s hs o v ho hget r hr
    right
    refine ⟨v, ?_, hr⟩
    rw [hs] at hget
    exact List.mem_of_getElem? hget.symm
end

section
attribute [local spec] raiz_de_total lt_default_total vec_deref_mut_total
  slice_get_mut_total

theorem burbujear_loop_total (v0 : alloc.vec.Vec tipos.H256) (j0 : Std.Usize)
    (s0 : Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.burbujear_loop v0 j0 s0
    ⦃ ⇓ r => ⌜ r.val.length = v0.val.length ⌝ ⦄ := by
  unfold mapa.burbujear_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec tipos.H256) × Std.Usize × Bool =>
       x.1.val.length = v0.val.length)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => 2 * x.2.1.val + (if x.2.2 then 1 else 0))
  · exact Nat.lt_wfRel.wf
  · rfl
  · intro x hinv
    obtain ⟨v, j, seguir⟩ := x
    simp only at hinv
    unfold mapa.burbujear_loop.body
    hax_mvcgen
    -- Si intercambia, `j` baja; si no, apaga `seguir`. En los dos casos la
    -- medida `2 * j + seguir` baja, y el largo no cambia. La resta `j - 1`
    -- esta protegida por `j > 0`.
    all_goals first
      | (exfalso; scalar_tac)
      | (refine ⟨?_, Or.inl ?_⟩
         · simp_all
         · simp [*] <;> scalar_tac)
end

theorem burbujear_total (v : alloc.vec.Vec tipos.H256) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.burbujear v i ⦃ ⇓ r => ⌜ r.val.length = v.val.length ⌝ ⦄ :=
  burbujear_loop_total v i true

section
attribute [local spec] clave_total push_total burbujear_total

/-- El loop que copia las claves. -/
theorem claves_loop0_total (n : Std.Usize) (c : alloc.vec.Vec tipos.H256)
    (vs : alloc.vec.Vec (alloc.vec.Vec Bool)) (s0 : alloc.vec.Vec tipos.H256)
    (hcap : s0.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.claves_ordenadas_loop0 { start := 0#usize, «end» := n } c vs s0
    ⦃ ⇓ r => ⌜ r.val.length = s0.val.length + n.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.claves_ordenadas_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val.length = s0.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen⟩ := hinv
    simp only at hend hle hlen
    subst hend
    unfold mapa.MapaVotos.claves_ordenadas_loop0.body
    hax_mvcgen
    -- 1. El `push` tiene lugar.
    · omega
    -- 2. Se copio una clave, y el contador baja.
    · exact ⟨⟨trivial, by omega, by omega⟩, Or.inl (by omega)⟩
    -- 3. Se termino el rango.
    · show v.val.length = s0.val.length + hasta.val
      omega

/-- El loop del ordenamiento por insercion. No cambia el largo. -/
theorem claves_loop1_total (d n : Std.Usize) (s0 : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.claves_ordenadas_loop1 { start := d, «end» := n } s0
    ⦃ ⇓ r => ⌜ r.val.length = s0.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.claves_ordenadas_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.2.val.length = s0.val.length)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · rfl
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold mapa.MapaVotos.claves_ordenadas_loop1.body
    hax_mvcgen
    exact ⟨by omega, Or.inl (by omega)⟩
end

section
attribute [local spec] vec_new_total vec_len_total claves_loop0_total
  claves_loop1_total

/-- `claves_ordenadas` devuelve, y devuelve tantas raices como claves hay. -/
theorem claves_ordenadas_total (m : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.claves_ordenadas m
    ⦃ ⇓ r => ⌜ r.val.length = m.claves.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.claves_ordenadas
  hax_mvcgen
  · scalar_tac
  · omega
end

theorem is_none_total {T : Type} (o : core.option.Option T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.is_none o ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of (by
    cases o <;> simp [core.option.Option.is_none, core.option.Option.is_some])

/-- `clave_es`, como funcion de lo que hay en la posicion. -/
theorem clave_es_eq (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256) :
    mapa.MapaVotos.clave_es m p k =
      (match m.claves.val[p.val]? with
       | none => ok false
       | some c => tipos.H256.Insts.CoreCmpPartialEqH256.eq c k) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq m.claves
  unfold mapa.MapaVotos.clave_es
  rw [bind_de_ok hs, bind_de_ok (slice_get_eq s p), hv]
  cases m.claves.val[p.val]? <;> rfl

theorem clave_es_total (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.clave_es m p k ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  rw [clave_es_eq]
  cases m.claves.val[p.val]? with
  | none => exact triple_total_of ⟨false, rfl, trivial⟩
  | some c => exact h256_eq_total c k

section
attribute [local spec] vec_len_total is_none_total clave_es_total

/-- La busqueda lineal termina y no entra en panico. -/
theorem posicion_loop_total (m : mapa.MapaVotos) (k : tipos.H256)
    (i0 : Std.Usize) (e0 : core.option.Option Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.posicion_loop m k i0 e0 ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.MapaVotos.posicion_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : Std.Usize × (core.option.Option Std.Usize) => True)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => m.claves.val.length - x.1.val)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro x _
    obtain ⟨i, enc⟩ := x
    unfold mapa.MapaVotos.posicion_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | (exfalso; scalar_tac)
      | (refine ⟨trivial, Or.inl ?_⟩; scalar_tac)
end

/-- `largo_votos` devuelve cero, o el largo de alguna lista de votos. -/
theorem largo_votos_total (m : mapa.MapaVotos) (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.largo_votos m p
    ⦃ ⇓ r => ⌜ r.val = 0 ∨ ∃ v ∈ m.valores.val, r.val = v.val.length ⌝ ⦄ := by
  have h := largo_votos_cota m p
  exact h

section
attribute [local spec] voto_total bl_set_total expect_total

/-- El loop que vuelca los votos de una raiz. -/
theorem volcar_loop_total (n : Std.Usize) (d0 : ssz.SszBitlist 1073741824#usize)
    (m : mapa.MapaVotos) (base p : Std.Usize)
    (hbase : base.val + n.val ≤ d0.bits.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    stf.volcar_votos_loop { start := 0#usize, «end» := n } d0 m p base
    ⦃ ⇓ r => ⌜ r.bits.val.length = d0.bits.val.length ⌝ ⦄ := by
  unfold stf.volcar_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
              (ssz.SszBitlist 1073741824#usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.bits.val.length = d0.bits.val.length)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, rfl⟩
  · intro x hinv
    obtain ⟨iter, d⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen⟩ := hinv
    simp only at hend hle hlen
    subst hend
    have hprop := d0.bits.property
    unfold stf.volcar_votos_loop.body
    hax_mvcgen
    -- 1. El `expect` del `set`: el indice `base + k` esta en rango.
    · rename_i hlt s hs b hb i hi r hr
      exact ⟨(), hr.2.mpr (by omega)⟩
    -- 2. Se marco el bit: el largo no cambia, y el contador baja.
    · rename_i hlt s hs b hb i hi r hr u hu
      refine ⟨⟨trivial, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hr.1, List.length_set]
      exact hlen
    -- 3. `base + k` no desborda.
    · exfalso; scalar_tac
    -- 4. No habia voto: no se toca nada.
    · exact ⟨⟨trivial, by omega, hlen⟩, Or.inl (by omega)⟩
end

section
attribute [local spec] largo_votos_total volcar_loop_total

/-- `volcar_votos` no entra en panico si cada lista de votos, puesta a partir
    de `base`, entra en el destino. No cambia el largo del destino. -/
theorem volcar_votos_total (d : ssz.SszBitlist 1073741824#usize)
    (m : mapa.MapaVotos) (o : core.option.Option Std.Usize) (base : Std.Usize)
    (h0 : base.val ≤ d.bits.val.length)
    (hv : ∀ v ∈ m.valores.val, base.val + v.val.length ≤ d.bits.val.length) :
    ⦃ ⌜ True ⌝ ⦄ stf.volcar_votos d m o base
    ⦃ ⇓ r => ⌜ r.bits.val.length = d.bits.val.length ⌝ ⦄ := by
  unfold stf.volcar_votos
  hax_mvcgen
  rename_i n hn
  rcases hn with h | ⟨v, hmem, h⟩
  · omega
  · have := hv v hmem
    omega
end

section
attribute [local spec] posicion_en_total volcar_votos_total

/-- El loop de `serialize_justifications`: una vuelta por raiz, y cada vuelta
    vuelca en su propio tramo de `validator_count` bits. -/
theorem serialize_loop_total (n vc : Std.Usize) (m : mapa.MapaVotos)
    (ps : alloc.vec.Vec (core.option.Option Std.Usize))
    (jv0 : ssz.SszBitlist 1073741824#usize)
    (hv : ∀ v ∈ m.valores.val, v.val.length ≤ vc.val)
    (hlen : jv0.bits.val.length = n.val * vc.val) :
    ⦃ ⌜ True ⌝ ⦄
    stf.serialize_justifications_loop { start := 0#usize, «end» := n } m vc jv0 ps
      0#usize
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.serialize_justifications_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
              (ssz.SszBitlist 1073741824#usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.1.bits.val.length = n.val * vc.val ∧
       x.2.2.val = x.1.start.val * vc.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, hlen, by simp⟩
  · intro x hinv
    obtain ⟨iter, jv, base⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl, hb⟩ := hinv
    simp only at hend hle hl hb
    subst hend
    have hprop := jv.bits.property
    have tramo : ∀ a b c : Nat, a < b → a * c + c ≤ b * c := by
      intro a b c h
      have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      exact this
    unfold stf.serialize_justifications_loop.body
    hax_mvcgen
    · rename_i hlt s hs r
      have := tramo _ _ vc.val hlt
      omega
    · rename_i hlt s hs r v hmem
      have := tramo _ _ vc.val hlt
      have := hv v hmem
      omega
    · rename_i hlt s hs r jv' hjv b hbb
      refine ⟨⟨trivial, by omega, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hbb, hb, hs, Nat.add_mul, Nat.one_mul]
    · rename_i hlt s hs r jv' hjv hov
      have := tramo _ _ vc.val hlt
      exfalso
      scalar_tac
end

/-- `with_length` con un largo que entra en la capacidad da `Ok`. -/
theorem with_length_cabe_total (N l : Std.Usize) (h : l.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.with_length N l
    ⦃ ⇓ r => ⌜ ∃ b, r = core.result.Result.Ok b ∧ b.bits.val.length = l.val ⌝ ⦄ := by
  obtain ⟨r, hr, hok⟩ := with_length_total_eq N l
  obtain ⟨b, hb, hbits⟩ := hok h
  exact triple_total_of ⟨r, hr, b, hb, by rw [hbits]; simp⟩

section
attribute [local spec] raiz_de_total clave_es_total posicion_loop_total push_total
  vec_new_total vec_len_total

theorem posiciones_de_loop_total (n : Std.Usize) (m : mapa.MapaVotos)
    (bs : alloc.vec.Vec tipos.H256)
    (s0 : alloc.vec.Vec (core.option.Option Std.Usize)) (hs0 : s0.val.length = 0) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.posiciones_de_loop { start := 0#usize, «end» := n } m bs s0 0#usize
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.posiciones_de_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
              (alloc.vec.Vec (core.option.Option Std.Usize)) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.1.val.length = x.1.start.val ∧ x.2.2.val ≤ x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [hs0]
  · intro x hinv
    obtain ⟨iter, sal, pista⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl, hp⟩ := hinv
    simp only at hend hle hl hp
    subst hend
    unfold mapa.MapaVotos.posiciones_de_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (exfalso; scalar_tac)
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (show sal.val.length = hasta.val; scalar_tac)

/-- Averiguar donde esta cada raiz no entra en panico, y devuelve una
    posicion por raiz buscada. -/
theorem posiciones_de_total (m : mapa.MapaVotos) (bs : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.posiciones_de m bs
    ⦃ ⇓ r => ⌜ r.val.length = bs.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.posiciones_de
  hax_mvcgen [posiciones_de_loop_total]
  all_goals first
    | omega
    | scalar_tac
    | simp_all
end

section
attribute [local spec] claves_ordenadas_total vec_len_total with_length_cabe_total
  expect_total serialize_loop_total try_from_total posiciones_de_total

theorem serialize_justifications_total_spec (state : tipos.State)
    (m : mapa.MapaVotos) (vc : Std.Usize)
    (hroots : m.claves.val.length ≤ 262144)
    (hvc : vc.val ≤ 4096)
    (hv : ∀ v ∈ m.valores.val, v.val.length ≤ vc.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications state m vc ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hprod : ∀ a : Nat, a ≤ 262144 → a * vc.val ≤ 1073741824 := by
    intro a ha
    have := Nat.mul_le_mul ha hvc
    omega
  unfold stf.serialize_justifications
  hax_mvcgen
  · rename_i roots hr n hn i hi
    have := hprod n.val (by omega)
    scalar_tac
  · rename_i roots hr n hn i hi r hex
    obtain ⟨b, hb, -⟩ := hex
    exact ⟨b, hb⟩
  · rename_i roots hr n hn i hi r hex b hb ps hps
    obtain ⟨b', hb', hlen⟩ := hex
    rw [hb'] at hb
    cases hb
    omega
  · rename_i roots hr n hn i hi r hex b hb ps hps jv
    scalar_tac
  · rename_i roots hr n hn hov
    have := hprod n.val (by omega)
    exfalso
    scalar_tac
end

/-- `serialize_justifications` no entra en panico. -/
theorem serialize_justifications_devuelve (state : tipos.State)
    (m : mapa.MapaVotos) (vc : Std.Usize)
    (hroots : m.claves.val.length ≤ 262144)
    (hvc : vc.val ≤ 4096)
    (hv : ∀ v ∈ m.valores.val, v.val.length ≤ vc.val) :
    ∃ r, stf.serialize_justifications state m vc = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (serialize_justifications_total_spec state m vc hroots hvc hv)
  exact ⟨r, hr⟩

/-- `claves_ordenadas` no entra en panico, y devuelve tantas raices como
    claves tiene el mapa. -/
theorem claves_ordenadas_devuelve (m : mapa.MapaVotos) :
    ∃ r, mapa.MapaVotos.claves_ordenadas m = ok r ∧
      r.val.length = m.claves.val.length :=
  of_triple_total (claves_ordenadas_total m)

end NP4
