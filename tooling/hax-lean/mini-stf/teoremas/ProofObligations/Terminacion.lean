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
import MiniStf.Verification.ProofObligations.MapaDeVotos

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 18 — `try_finalize` no entra en panico

   Es la funcion que, cuando una justificacion cierra un tramo sin slots
   justificables en el medio, avanza la finalidad, corre la ventana y saca
   del mapa de votos las raices que quedaron atras.

   Lleva dos hipotesis, todas escritas en el enunciado. Hasta el 19 nov 2026
   eran tres: la tercera pedia que la consulta al `HashMap` devolviera,
   porque `HashMap::get` era una declaracion sin contenido. Ahora es una
   definicion y esta demostrado: `slot_de_raiz_devuelve`.

   - que el `source` sea anterior al `target`. Es lo que impide que desborde
     `source.slot + 1`, la precondicion no enunciada que la propuesta ya
     listaba en sus limites. El llamador lo garantiza: `is_valid_vote` lo
     chequea (teorema 8, `ST4.is_valid_vote_orden_spec`).
   - que la ventana no pase de 262144 bits. Con eso `shift_window` no aborta
     (teorema 10). `try_finalize_devuelve_inv` la saca de los dos invariantes
     que la transicion conserva (teorema 13).

   Lo nuevo que hizo falta:

   - `filtrado` termina y no aborta, sin hipotesis. Sus dos `push` tienen
     lugar porque lo agregado no pasa de lo recorrido.
   - `Vec::clone` termina y no aborta. Esta modelado como un loop sobre un
     iterador de slice; la medida de terminacion es lo que le queda al
     iterador.
   - el avance de un rango de `u64`. La biblioteca de hax trae ese lema para
     `usize` y para `i32`, no para `u64`. Lo usaba `hay_slot_justificable`
     hasta que paso a cortar al encontrar; lo sigue usando
     `construir_root_to_slot`. Tiene un paso mas: convierte el `1` de `usize`.

   Controles negativos, en la bitacora: sin "source anterior al target" queda
   abierto el desborde de `source.slot + 1`; sin la capacidad de la ventana
   queda abierta la precondicion de `shift_window`.
   =========================================================================== -/

namespace NP5
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- El iterador de slice devuelve siempre, y si entrega un elemento queda
    uno mas corto. -/
theorem iter_next_total {T : Type} (it : core.slice.iter.Iter T) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it
    ⦃ ⇓ r => ⌜ ∀ x, r.1 = some x → r.2.val.length + 1 ≤ it.val.length ⌝ ⦄ :=
  triple_total_of (by
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
    simp [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove]
    by_cases h0 : Slice.len it = 0#usize
    · simp [h0]
    · have h : 0 < it.val.length := by
        rcases Nat.eq_zero_or_pos it.val.length with hz | hp
        · exfalso
          apply h0
          scalar_tac
        · exact hp
      simp [h0, h])

theorem bool_clone_total (b : Bool) :
    ⦃ ⌜ True ⌝ ⦄ core.Bool.Insts.CoreCloneClone.clone b ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨b, rfl, trivial⟩

section
attribute [local spec] iter_next_total bool_clone_total

/-- El loop de `clone` termina y no entra en panico. -/
theorem clone_loop_total (it : core.slice.iter.Iter Bool)
    (nv : rust_primitives.sequence.Seq Bool)
    (hcap : nv.val.length + it.val.length ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreCloneClone.clone_loop core.Bool.Insts.CoreCloneClone it nv
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.slice.iter.Iter Bool) × (rust_primitives.sequence.Seq Bool) =>
       x.2.val.length + x.1.val.length ≤ Usize.max)
    (γ := Nat) (rel := (· < ·)) (termination := fun x => x.1.val.length)
  · exact Nat.lt_wfRel.wf
  · exact hcap
  · intro x hinv
    obtain ⟨it1, nv1⟩ := x
    simp only at hinv
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    hax_mvcgen
    -- se copio un elemento: el destino crece uno, el iterador baja uno.
    · rename_i r b hb hnext c ext hext
      have h1 := hnext b hb
      have h2 : ext.length = nv1.val.length + 1 := by simp [ext]
      exact ⟨by omega, Or.inl (by omega)⟩
    -- el `push` tiene lugar: lo copiado mas lo que falta no pasa del original.
    · rename_i r b hb hnext c ext hext
      have h1 := hnext b hb
      have h2 : ext.length = nv1.val.length + 1 := by simp [ext]
      exfalso
      omega
end

section
attribute [local spec] seq_empty_spec vec_deref_total slice_iter_spec
  clone_loop_total

/-- Copiar una lista de votos no entra en panico. -/
theorem clone_total (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreCloneClone.clone core.Bool.Insts.CoreCloneClone v
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hprop := v.property
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  hax_mvcgen
  rename_i e he s hs it hit
  rw [he, hit, hs]
  omega
end

section
attribute [local spec] vec_deref_total slice_get_total vec_new_total clone_total

theorem votos_total (m : mapa.MapaVotos) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votos m i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.MapaVotos.votos
  hax_mvcgen

theorem bandera_total (v : Slice Bool) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.bandera v i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.bandera
  hax_mvcgen
end

theorem nuevo_total :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.nuevo
    ⦃ ⇓ r => ⌜ r.claves.val.length = 0 ∧ r.valores.val.length = 0 ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨{ claves := Slice.new tipos.H256,
              valores := Slice.new (alloc.vec.Vec Bool) }, ?_, rfl, rfl⟩
    simp [mapa.MapaVotos.nuevo, alloc.vec.Vec.new,
      rust_primitives.sequence.seq_empty])

section
attribute [local spec] bandera_total clave_total push_total tomar_votos_total

/-- El loop de `filtrado` termina y no entra en panico. -/
theorem filtrado_loop_total (n : Std.Usize) (s : mapa.MapaVotos)
    (cons : Slice Bool) (m0 : mapa.MapaVotos)
    (hc : m0.claves.val.length + n.val ≤ Usize.max)
    (hv : m0.valores.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.filtrado_loop { start := 0#usize, «end» := n } s cons m0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold mapa.MapaVotos.filtrado_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.2.claves.val.length ≤ m0.claves.val.length + x.1.start.val ∧
       x.2.2.valores.val.length ≤ m0.valores.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, h1, h2⟩ := hinv
    simp only at hend hle h1 h2
    subst hend
    unfold mapa.MapaVotos.filtrado_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
end

section
attribute [local spec] nuevo_total vec_len_total filtrado_loop_total

/-- `filtrado` no entra en panico. -/
theorem filtrado_total (m : mapa.MapaVotos) (cons : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m cons ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hprop := m.claves.property
  unfold mapa.MapaVotos.filtrado
  hax_mvcgen
  all_goals (
    rename_i n hn i hi
    obtain ⟨ha, hb⟩ := hn
    omega)
end

/- El `HashMap`. Desde el 19 nov 2026 `new`, `get` e `insert` son
   definiciones sobre una lista de pares (supuestos/FunsExternal.lean), y
   que devuelven se demuestra. Antes eran declaraciones sin contenido y se
   pedia como hipotesis. -/

theorem h256_eq_devuelve (a b : tipos.H256) :
    ∃ r, tipos.H256.Insts.CoreCmpPartialEqH256.eq a b = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (h256_eq_total a b)
  exact ⟨r, hr⟩

/-- Buscar una raiz en la lista de pares devuelve siempre. -/
theorem hm_buscar_devuelve {V : Type} (l : List (tipos.H256 × V)) (q : tipos.H256) :
    ∃ o, std.collections.hash.map.HashMap.buscar
           (core.borrow.Borrow.Blanket tipos.H256) tipos.H256.Insts.CoreCmpEq l q
         = ok o := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons p resto ih =>
    obtain ⟨k, v⟩ := p
    obtain ⟨o, ho⟩ := ih
    obtain ⟨b, hb⟩ := h256_eq_devuelve k q
    simp only [std.collections.hash.map.HashMap.buscar, core.borrow.Borrow.Blanket]
    simp [hb]
    cases b
    · simpa [core.borrow.Borrow.Blanket] using ⟨o, ho⟩
    · simp

/-- Poner un par en la lista de pares devuelve siempre. -/
theorem hm_poner_devuelve {V : Type} (l : List (tipos.H256 × V)) (k : tipos.H256)
    (v : V) :
    ∃ r, std.collections.hash.map.HashMap.poner tipos.H256.Insts.CoreCmpEq l k v
         = ok r := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons p resto ih =>
    obtain ⟨k', v'⟩ := p
    obtain ⟨⟨viejo, resto'⟩, hr⟩ := ih
    obtain ⟨b, hb⟩ := h256_eq_devuelve k' k
    simp only [std.collections.hash.map.HashMap.poner]
    simp [hb]
    cases b <;> simp [hr]

/-- La consulta al `HashMap` de raices a slots devuelve siempre. -/
theorem slot_de_raiz_devuelve
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (root : tipos.H256) :
    ∃ o, stf.slot_de_raiz rts root = ok o := by
  obtain ⟨o, ho⟩ := hm_buscar_devuelve rts.entradas root
  cases o <;>
    simp [stf.slot_de_raiz, std.collections.hash.map.HashMap.get, ho]

/-- La consulta al `HashMap`, como terna. -/
theorem slot_de_raiz_total
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (root : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_de_raiz rts root ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  devuelve_spec _ (slot_de_raiz_devuelve rts root)

section
attribute [local spec] clave_total slot_de_raiz_total push_total

/-- El loop que decide que raices quedan. -/
theorem tf_loop_total (n : Std.Usize) (fs : Std.U64) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (c0 : alloc.vec.Vec Bool)
    (hcap : c0.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize_loop { start := 0#usize, «end» := n } fs j rts c0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.try_finalize_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val.length = c0.val.length + x.1.start.val)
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
    unfold stf.try_finalize_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
end

/- El rango de `u64`. La biblioteca de hax trae este lema para `usize` y
   para `i32`; para `u64` no, y `construir_root_to_slot` recorre slots. -/

theorem u64_max_en_usize : (UScalar.cast UScalarTy.Usize core.num.U64.MAX).val ≠ 0 := by
  rw [UScalar.cast_val_eq]
  simp [core.num.U64.MAX]
  rcases System.Platform.numBits_eq with h | h <;> simp [h, U64.rMax]

theorem u64_min_en_usize : (UScalar.cast UScalarTy.Usize core.num.U64.MIN).val = 0 := by
  rw [UScalar.cast_val_eq]
  simp [core.num.U64.MIN]

theorem uno_en_u64 : (UScalar.cast UScalarTy.U64 (1#usize)).val = 1 := by
  rw [UScalar.cast_val_eq]
  simp

theorem IteratorRange_next_spec_u64 (i e : Std.U64) {Q}
    (h_lt : (h : i.val < e.val) →
      ∀ (s : Std.U64), s.val = i.val + 1 →
        (Q.1 (some i, { start := s, «end» := e })).down)
    (h_ge : i.val ≥ e.val →
      (Q.1 (none, { start := i, «end» := e })).down) :
    ⦃ ⌜ True ⌝ ⦄
    core.IteratorRange.next core.U64.Insts.CoreIterRangeStep
      { start := i, «end» := e }
    ⦃ Q ⦄ := by
  unfold core.IteratorRange.next core.U64.Insts.CoreIterRangeStep
  have hmax := u64_max_en_usize
  have hmin := u64_min_en_usize
  have hone := uno_en_u64
  by_cases h : i.val < e.val
  · simp_all [compare, compareOfLessAndEq,
      core.U64.Insts.CoreCmpPartialOrdU64, core.mkUPartialOrd,
      core.U64.Insts.CoreCloneClone.clone,
      core.U64.Insts.CoreIterRangeStep.forward_checked,
      core.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
      core.num.U64.checked_add, core.num.U64.overflowing_add,
      rust_primitives.arithmetic.overflowing_add_u64]
    mvcgen [uncurry]
    all_goals (
      have hmax' := u64_max_en_usize
      have hmin' := u64_min_en_usize
      have hone' := uno_en_u64
      subst_vars
      first
        | (exfalso; omega)
        | grind [UScalar.overflowing_add_eq i (UScalar.cast UScalarTy.U64 (1#usize))])
  · have h_ge' := h_ge (Nat.le_of_not_lt h)
    simp_all [core.U64.Insts.CoreCmpPartialOrdU64, core.mkUPartialOrd]
    mvcgen; grind


section
attribute [local spec] slot_is_justifiable_total_spec

/-- El loop que busca un slot justificable en el medio. -/
theorem hay_slot_loop_total (hasta f : Std.U64) (h0 : Bool) (s0 : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    stf.hay_slot_justificable_loop hasta f h0 s0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.hay_slot_justificable_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : Bool × Std.U64 => True)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => hasta.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro x _
    obtain ⟨hay, slot⟩ := x
    unfold stf.hay_slot_justificable_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | (exfalso; scalar_tac)
      | (refine ⟨trivial, Or.inl ?_⟩; scalar_tac)
end

theorem inc_fin_total (s : Str) :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.inc_finalizations s ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

theorem largo_total (m : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.largo m
    ⦃ ⇓ r => ⌜ r.val = m.claves.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.largo
  exact vec_len_total m.claves

section
attribute [local spec] hay_slot_loop_total inc_fin_total shift_window_total_spec
  vec_new_total largo_total tf_loop_total vec_deref_total filtrado_total
  suma_u64_total a_usize_total

theorem try_finalize_total_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  -- Tres cuentas: la lista de banderas entra en un `Vec`; la resta
  -- `source.slot - finalizado` esta protegida por el chequeo de arriba; y
  -- `source.slot + 1` no desborda porque el source es anterior al target.
  -- Desde dic 2026 esa suma es chequeada y la resta pasa por `a_usize`.
  all_goals try simp only [Option.some.injEq, forall_eq'] at *
  all_goals first
    | scalar_tac
    | trivial
end

/-- `try_finalize` no entra en panico. -/
theorem try_finalize_devuelve (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ∃ r, stf.try_finalize state source target j rts = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (try_finalize_total_spec state source target j rts horden hcap)
  exact ⟨r, hr⟩

/-- Lo mismo, con la capacidad de la ventana sacada de los dos invariantes
    que la transicion conserva. -/
theorem try_finalize_devuelve_inv (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ∃ r, stf.try_finalize state source target j rts = ok r :=
  try_finalize_devuelve state source target j rts horden
    (ventana_en_capacidad state hv hh)

/-- `filtrado` no entra en panico, para cualquier mapa y cualquier lista de
    banderas. -/
theorem filtrado_devuelve (m : mapa.MapaVotos) (cons : Slice Bool) :
    ∃ r, mapa.MapaVotos.filtrado m cons = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (filtrado_total m cons)
  exact ⟨r, hr⟩

end NP5

/- ===========================================================================
   Teorema 19 — las piezas de `process_attestations` no entran en panico

   `process_attestations` es la funcion grande. Antes de recorrerla entera
   hace falta saber que cada funcion auxiliar que llama devuelve. Son estas:

   - de lectura y busqueda, sin hipotesis: `contar_datos_distintos`,
     `hay_raiz_cero`, `primer_bit_fuera_de_rango`, y las chicas que leen un
     dato o un bit.
   - sobre el mapa de votos: `votos_vacios`, `poner_si_falta`,
     `marcar_votos`, `cuenta_votos` y `sin`. La unica con hipotesis es
     `poner_si_falta`, que pide lugar para una entrada mas.
   - las dos que arman lo que el loop usa: `construir_mapa_de_votos` y
     `construir_root_to_slot`. Desde el 20 nov 2026 la primera usa `poner`,
     que hace lo que `HashMap::insert`; su lema es `poner_total`, y queda
     cubierta por `construir_mapa_devuelve`.

   Donde aparecen hipotesis, y por que:

   - `construir_mapa_de_votos` pide que `raices * validator_count` no
     desborde. Cada segmento se lee de `i * validator_count` a
     `(i + 1) * validator_count`.
   - `construir_root_to_slot` pide una cosa. Que `finalizado + 1` no
     desborde. Hasta el 19 nov 2026 pedia ademas que las tres operaciones
     del `HashMap` (`new`, `get`, `insert`) devolvieran, para todo mapa
     porque el mapa cambia en cada vuelta. Ahora son definiciones y eso esta
     demostrado: `hashmap_devuelve`.

   Varios resultados dicen ademas algo sobre el tamano de lo que devuelven
   (cuantas entradas quedan en el mapa, cuanto mide una lista de votos). No
   es adorno: es lo que va a hacer falta para encadenarlos en el loop.

   Controles negativos, en la bitacora: sin el producto acotado queda abierto
   el desborde de `(i + 1) * validator_count`; sin `finalizado + 1` acotado
   queda abierto ese desborde; sin lugar en las claves no cierra el `push`.
   =========================================================================== -/

namespace NP6
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 NP5 MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

section
attribute [local spec] vec_deref_total slice_get_total

theorem ssz_get_total {T : Type} {N : Std.Usize} (l : ssz.SszList T N)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.get l i
    ⦃ ⇓ r => ⌜ r = l.items.val[i.val]? ⌝ ⦄ := by
  unfold ssz.SszList.get
  hax_mvcgen
  rename_i s hs r hr
  rw [hr, hs]
end

theorem attdata_default_total :
    ⦃ ⌜ True ⌝ ⦄ tipos.AttestationData.Insts.CoreDefaultDefault.default
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold tipos.AttestationData.Insts.CoreDefaultDefault.default
    tipos.Checkpoint.Insts.CoreDefaultDefault.default
    tipos.H256.Insts.CoreDefaultDefault.default
  hax_mvcgen

section
attribute [local spec] ssz_get_total bl_get_total opt_eq_true_total bl_len_total
  attdata_default_total

theorem bit_en_total
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bit_en a i j ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.bit_en
  hax_mvcgen

theorem bits_largo_total
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bits_largo_en a i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.bits_largo_en
  hax_mvcgen

theorem raiz_justificacion_total (r : ssz.SszList tipos.H256 262144#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raiz_justificacion_en r i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.raiz_justificacion_en
  hax_mvcgen

theorem hash_historico_total (st : tipos.State) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.hash_historico_en st i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.hash_historico_en
  hax_mvcgen

theorem dato_en_total
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_en a i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.dato_en
  hax_mvcgen
end

section
attribute [local spec] h256_eq_total

theorem checkpoint_eq_total (a b : tipos.Checkpoint) :
    ⦃ ⌜ True ⌝ ⦄ tipos.Checkpoint.Insts.CoreCmpPartialEqCheckpoint.eq a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold tipos.Checkpoint.Insts.CoreCmpPartialEqCheckpoint.eq
  hax_mvcgen

theorem attdata_eq_total (a b : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄
    tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq
  hax_mvcgen [checkpoint_eq_total]
end

/-- Leer un `Vec` por indice, con el indice en rango. -/
theorem vec_index_total {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of (by
    simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice,
      core.Slice.Insts.CoreOpsIndexIndex.index]
    simp [h, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
      Slice.index_usize])

section
attribute [local spec] vec_len_total vec_index_total

theorem count_ones_loop_total (n : Std.Usize) (v : alloc.vec.Vec Bool)
    (hn : n.val ≤ v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    ssz.SszBitlist.count_ones_loop { start := 0#usize, «end» := n } v 0#usize
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ssz.SszBitlist.count_ones_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val ≤ x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, c⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    have hprop := v.property
    unfold ssz.SszBitlist.count_ones_loop.body
    hax_mvcgen
    -- el indice esta en rango, el contador no pasa de lo recorrido, y por
    -- eso `n + 1` no desborda.
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)

theorem count_ones_total {N : Std.Usize} (b : ssz.SszBitlist N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.count_ones b ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold ssz.SszBitlist.count_ones
  hax_mvcgen [count_ones_loop_total]
  rename_i r hr
  omega
end

section
attribute [local spec] ssz_get_total count_ones_total

theorem bits_en_uno_total
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bits_en_uno_en a i ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.bits_en_uno_en
  hax_mvcgen
end

section
attribute [local spec] vec_deref_total slice_get_total attdata_eq_total

theorem dato_es_total (v : alloc.vec.Vec tipos.AttestationData) (j : Std.Usize)
    (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_es v j d ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.dato_es
  hax_mvcgen
end

section
attribute [local spec] vec_len_total dato_es_total

/-- Buscar un dato entre los ya vistos termina y no entra en panico. -/
theorem dato_visto_loop_total (v : alloc.vec.Vec tipos.AttestationData)
    (d : tipos.AttestationData) (e0 : Bool) (j0 : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_visto_loop v d e0 j0 ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.dato_visto_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : Bool × Std.Usize => True)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => v.val.length - x.2.val)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro x _
    obtain ⟨esta, j⟩ := x
    unfold stf.dato_visto_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | (exfalso; scalar_tac)
      | (refine ⟨trivial, Or.inl ?_⟩; scalar_tac)
end

section
attribute [local spec] dato_en_total dato_visto_loop_total push_total ssz_len_total
  vec_new_total vec_len_total

theorem contar_loop_total (n : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (v0 : alloc.vec.Vec tipos.AttestationData) (hv0 : v0.val.length = 0) :
    ⦃ ⌜ True ⌝ ⦄
    stf.contar_buscando_loop { start := 0#usize, «end» := n } atts v0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_buscando_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
              (alloc.vec.Vec tipos.AttestationData) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val.length ≤ x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [hv0]⟩
  · intro x hinv
    obtain ⟨iter, vistos⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    unfold stf.contar_buscando_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)

/-- Contar los datos distintos buscando cada uno entre los ya vistos no
    entra en panico. -/
theorem contar_buscando_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.contar_buscando atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_buscando
  hax_mvcgen [contar_loop_total]
  all_goals first
    | trivial
    | assumption
    | simp_all
end

section
attribute [local spec] raiz_justificacion_total h256_eq_total ssz_len_total

theorem hay_raiz_cero_loop_total (roots : ssz.SszList tipos.H256 262144#usize)
    (h0 : Bool) (i0 : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_raiz_cero_loop roots h0 i0 ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.hay_raiz_cero_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : Bool × Std.Usize => True)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => roots.items.val.length - x.2.val)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro x _
    obtain ⟨hay, i⟩ := x
    unfold stf.hay_raiz_cero_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | (exfalso; scalar_tac)
      | (refine ⟨trivial, Or.inl ?_⟩; scalar_tac)
end

/-- Buscar la raiz cero no entra en panico. -/
theorem hay_raiz_cero_total (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_raiz_cero roots ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  hay_raiz_cero_loop_total roots false 0#usize

section
attribute [local spec] raiz_justificacion_total lt_default_total ssz_len_total

theorem raices_en_orden_loop_total (roots : ssz.SszList tipos.H256 262144#usize)
    (e0 : Bool) (i0 : Std.Usize) (hi : 1 ≤ i0.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.raices_en_orden_loop roots e0 i0 ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.raices_en_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Bool × Std.Usize => 1 ≤ x.2.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => roots.items.val.length - x.2.val)
  · exact Nat.lt_wfRel.wf
  · exact hi
  · intro x hinv
    obtain ⟨eo, i⟩ := x
    simp only at hinv
    unfold stf.raices_en_orden_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | (exfalso; scalar_tac)
      | (refine ⟨?_, Or.inl ?_⟩ <;> scalar_tac)
end

/-- Mirar si las raices vienen en orden no entra en panico. -/
theorem raices_en_orden_total (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raices_en_orden roots ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  raices_en_orden_loop_total roots true 1#usize (by decide)

section
attribute [local spec] is_none_total bit_en_total bits_largo_total

theorem primer_bit_loop_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (idx largo : Std.Usize) (e0 : core.option.Option Std.Usize) (i0 : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.primer_bit_fuera_de_rango_loop atts idx largo e0 i0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.primer_bit_fuera_de_rango_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : (core.option.Option Std.Usize) × Std.Usize => True)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => largo.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro x _
    obtain ⟨enc, i⟩ := x
    unfold stf.primer_bit_fuera_de_rango_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | (exfalso; scalar_tac)
      | (refine ⟨trivial, Or.inl ?_⟩; scalar_tac)

/-- Buscar el primer bit fuera de rango no entra en panico. -/
theorem primer_bit_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (idx desde : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.primer_bit_fuera_de_rango atts idx desde
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.primer_bit_fuera_de_rango
  hax_mvcgen [primer_bit_loop_total]
end

section
attribute [local spec] push_total vec_new_total bl_get_total opt_eq_true_total

/-- Un loop que agrega un voto por vuelta, sobre el rango `a..b`. -/
theorem votos_vacios_loop_total (a b : Std.Usize) (v0 : alloc.vec.Vec Bool)
    (hcap : v0.val.length + (b.val - a.val) ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_vacios_loop { start := a, «end» := b } v0
    ⦃ ⇓ r => ⌜ r.val.length = v0.val.length + (b.val - a.val) ⌝ ⦄ := by
  unfold stf.votos_vacios_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = b ∧
       x.2.val.length + (b.val - x.1.start.val) = v0.val.length + (b.val - a.val))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, rfl⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hlen⟩ := hinv
    simp only at hend hlen
    subst hend
    unfold stf.votos_vacios_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (show v.val.length = v0.val.length + (hasta.val - a.val); omega)

/-- `votos_vacios` devuelve `n` votos. -/
theorem votos_vacios_total (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_vacios n ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.votos_vacios
  hax_mvcgen [votos_vacios_loop_total]
  all_goals scalar_tac

theorem segmento_loop_total (a b : Std.Usize) (st : tipos.State)
    (v0 : alloc.vec.Vec Bool)
    (hcap : v0.val.length + (b.val - a.val) ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_del_segmento_loop { start := a, «end» := b } st v0
    ⦃ ⇓ r => ⌜ r.val.length = v0.val.length + (b.val - a.val) ⌝ ⦄ := by
  unfold stf.votos_del_segmento_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = b ∧
       x.2.val.length + (b.val - x.1.start.val) = v0.val.length + (b.val - a.val))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, rfl⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hlen⟩ := hinv
    simp only at hend hlen
    subst hend
    unfold stf.votos_del_segmento_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (show v.val.length = v0.val.length + (hasta.val - a.val); omega)

/-- El segmento de votos de la raiz `i` mide `validator_count`, si el
    producto `(i + 1) * validator_count` no desborda. -/
theorem votos_del_segmento_total (st : tipos.State) (i vc : Std.Usize)
    (hi : i.val < Usize.max)
    (hprod : (i.val + 1) * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_del_segmento st i vc
    ⦃ ⇓ r => ⌜ r.val.length = vc.val ⌝ ⦄ := by
  have h1 : i.val * vc.val ≤ (i.val + 1) * vc.val :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h2 : (i.val + 1) * vc.val = i.val * vc.val + vc.val := by
    rw [Nat.add_mul, Nat.one_mul]
  unfold stf.votos_del_segmento
  hax_mvcgen [segmento_loop_total]
  all_goals first
    | (simp_all <;> omega)
    | (exfalso; simp_all <;> omega)
    | scalar_tac
    | (exfalso; scalar_tac)
end

section
attribute [local spec] posicion_loop_total push_total vec_len_total

/-- `poner_si_falta` no entra en panico si hay lugar para una entrada mas, y
    agrega a lo sumo una. -/
theorem poner_si_falta_total (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool)
    (hc : m.claves.val.length < Usize.max)
    (hv : m.valores.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_si_falta m k v
    ⦃ ⇓ r => ⌜ r.2.claves.val.length ≤ m.claves.val.length + 1 ∧
                r.2.valores.val.length ≤ m.valores.val.length + 1 ⌝ ⦄ := by
  unfold mapa.MapaVotos.poner_si_falta
  hax_mvcgen
  all_goals first
    | omega
    | scalar_tac
    | (exfalso; scalar_tac)
    | (refine ⟨?_, ?_⟩ <;> simp_all <;> omega)
end

section
attribute [local spec] posicion_loop_total push_total vec_deref_mut_total
  slice_get_mut_total

/-- `poner` no entra en panico si hay lugar para una entrada mas, y agrega a
    lo sumo una. Si la clave ya estaba, no cambia cuantas hay. -/
theorem poner_total (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool)
    (hc : m.claves.val.length < Usize.max)
    (hv : m.valores.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner m k v
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m.claves.val.length + 1 ∧
                r.valores.val.length ≤ m.valores.val.length + 1 ⌝ ⦄ := by
  unfold mapa.MapaVotos.poner
  hax_mvcgen
  -- 1. No estaba: una clave y una lista mas.
  · refine ⟨?_, ?_⟩ <;> omega
  -- 2 y 3. Estaba: escribir por la referencia no cambia cuantas listas hay.
  · rename_i o p hp d hd g hgx hg
    refine ⟨by omega, ?_⟩
    rw [hd.2, hg, hd.1]
    omega
  · rename_i o p hp d hd g w hgx hg
    refine ⟨by omega, ?_⟩
    rw [hd.2, hg, hd.1]
    omega
end

section
attribute [local spec] vec_deref_mut_total slice_get_mut_total

/-- `votar` no entra en panico, y no cambia cuantas entradas hay. -/
theorem votar_total (m : mapa.MapaVotos) (p j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votar m p j
    ⦃ ⇓ r => ⌜ r.claves = m.claves ∧
                r.valores.val.length = m.valores.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.votar
  hax_mvcgen
  all_goals first
    | (refine ⟨trivial, ?_⟩; simp_all)
end

section
attribute [local spec] bit_en_total bits_largo_total votar_total

theorem marcar_votos_loop_total (a b : Std.Usize) (m0 : mapa.MapaVotos)
    (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos_loop { start := a, «end» := b } m0 p atts idx
    ⦃ ⇓ r => ⌜ r.claves = m0.claves ∧
                r.valores.val.length = m0.valores.val.length ⌝ ⦄ := by
  unfold stf.marcar_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.2.claves = m0.claves ∧
       x.2.valores.val.length = m0.valores.val.length)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, rfl⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨h1, h2⟩ := hinv
    simp only at h1 h2
    unfold stf.marcar_votos_loop.body
    hax_mvcgen
    all_goals first
      | exact ⟨h1, h2⟩
      | (refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩ <;> simp_all <;> omega)

/-- `marcar_votos` no entra en panico, y no cambia cuantas entradas hay. -/
theorem marcar_votos_total (m : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos m p atts idx
    ⦃ ⇓ r => ⌜ r.claves = m.claves ∧
                r.valores.val.length = m.valores.val.length ⌝ ⦄ := by
  unfold stf.marcar_votos
  hax_mvcgen [marcar_votos_loop_total]
end

section
attribute [local spec] voto_total largo_votos_total

theorem cuenta_votos_loop_total (n : Std.Usize) (m : mapa.MapaVotos)
    (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.cuenta_votos_loop { start := 0#usize, «end» := n } m p 0#usize
    ⦃ ⇓ r => ⌜ r.val ≤ n.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.cuenta_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val ≤ x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, c⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    unfold mapa.MapaVotos.cuenta_votos_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (show c.val ≤ hasta.val; omega)

/-- `cuenta_votos` no entra en panico, y no cuenta mas votos que los que
    tiene la lista. -/
theorem cuenta_votos_total (m : mapa.MapaVotos) (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.cuenta_votos m p
    ⦃ ⇓ r => ⌜ r.val = 0 ∨ ∃ v ∈ m.valores.val, r.val ≤ v.val.length ⌝ ⦄ := by
  unfold mapa.MapaVotos.cuenta_votos
  hax_mvcgen [cuenta_votos_loop_total]
  rename_i n hn r hr
  rcases hn with h | ⟨v, hv, h⟩
  · left
    omega
  · right
    exact ⟨v, hv, by omega⟩
end

section
attribute [local spec] clave_total ne_default_total push_total tomar_votos_total
  nuevo_total vec_len_total

theorem sin_loop_total (n : Std.Usize) (s : mapa.MapaVotos)
    (k : tipos.H256) (m0 : mapa.MapaVotos)
    (hc : m0.claves.val.length + n.val ≤ Usize.max)
    (hv : m0.valores.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.sin_loop { start := 0#usize, «end» := n } s k m0
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m0.claves.val.length + n.val ∧
                r.valores.val.length ≤ m0.valores.val.length + n.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.sin_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.2.claves.val.length ≤ m0.claves.val.length + x.1.start.val ∧
       x.2.2.valores.val.length ≤ m0.valores.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, h1, h2⟩ := hinv
    simp only at hend hle h1 h2
    subst hend
    unfold mapa.MapaVotos.sin_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (refine ⟨?_, ?_⟩ <;> omega)

/-- `sin` no entra en panico, y no deja mas entradas que las que habia. -/
theorem sin_total (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin m k
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m.claves.val.length ∧
                r.valores.val.length ≤ m.claves.val.length ⌝ ⦄ := by
  have hprop := m.claves.property
  unfold mapa.MapaVotos.sin
  hax_mvcgen [sin_loop_total]
  all_goals first
    | omega
    | (rename_i n hn i hi; obtain ⟨ha, hb⟩ := hn; omega)
    | (rename_i n hn i hi r hr; obtain ⟨ha, hb⟩ := hn; obtain ⟨hr1, hr2⟩ := hr;
       refine ⟨?_, ?_⟩ <;> omega)
end

section
attribute [local spec] raiz_justificacion_total votos_del_segmento_total
  poner_total nuevo_total ssz_len_total

theorem construir_mapa_buscando_loop_total (n : Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos)
    (hprod : n.val * vc.val ≤ Usize.max)
    (hc : m0.claves.val.length + n.val ≤ Usize.max)
    (hv : m0.valores.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_buscando_loop { start := 0#usize, «end» := n }
      sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m0.claves.val.length + n.val ∧
                r.valores.val.length ≤ m0.valores.val.length + n.val ⌝ ⦄ := by
  have tramo : ∀ a b k : Nat, a < b → (a + 1) * k ≤ b * k := by
    intro a b k h
    exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
  unfold stf.construir_mapa_buscando_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves.val.length ≤ m0.claves.val.length + x.1.start.val ∧
       x.2.valores.val.length ≤ m0.valores.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, h1, h2⟩ := hinv
    simp only at hend hle h1 h2
    subst hend
    unfold stf.construir_mapa_buscando_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (refine ⟨?_, ?_⟩ <;> omega)
      | (rename_i hlt s hs r; have := tramo _ _ vc.val hlt; omega)

/-- Armar el mapa de votos desde el estado no entra en panico, si
    `raices * validator_count` no desborda. -/
theorem construir_mapa_buscando_total (st : tipos.State) (vc : Std.Usize)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_buscando st vc
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ st.justifications_roots.items.val.length ∧
                r.valores.val.length ≤ st.justifications_roots.items.val.length ⌝ ⦄ := by
  unfold stf.construir_mapa_buscando
  hax_mvcgen [construir_mapa_buscando_loop_total]
  all_goals first
    | (rename_i n hn i hi; rw [hi]; exact hprod)
    | (rename_i n hn i hi; obtain ⟨ha, hb⟩ := hn; scalar_tac)
    | (rename_i n hn i hi r hr; obtain ⟨ha, hb⟩ := hn; obtain ⟨hr1, hr2⟩ := hr;
       refine ⟨?_, ?_⟩ <;> omega)
end

section
attribute [local spec] push_total

/-- `agregar` no entra en panico si hay lugar para una entrada mas, y agrega
    exactamente una. -/
theorem agregar_total (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool)
    (hc : m.claves.val.length < Usize.max)
    (hv : m.valores.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.agregar m k v
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m.claves.val.length + 1 ∧
                r.valores.val.length ≤ m.valores.val.length + 1 ⌝ ⦄ := by
  unfold mapa.MapaVotos.agregar
  hax_mvcgen
  all_goals first
    | omega
    | scalar_tac
    | (refine ⟨?_, ?_⟩ <;> simp_all <;> omega)
end

section
attribute [local spec] raiz_justificacion_total votos_del_segmento_total
  agregar_total nuevo_total ssz_len_total

theorem construir_mapa_directo_loop_total (n : Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos)
    (hprod : n.val * vc.val ≤ Usize.max)
    (hc : m0.claves.val.length + n.val ≤ Usize.max)
    (hv : m0.valores.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_directo_loop { start := 0#usize, «end» := n }
      sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m0.claves.val.length + n.val ∧
                r.valores.val.length ≤ m0.valores.val.length + n.val ⌝ ⦄ := by
  have tramo : ∀ a b k : Nat, a < b → (a + 1) * k ≤ b * k := by
    intro a b k h
    exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
  unfold stf.construir_mapa_directo_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves.val.length ≤ m0.claves.val.length + x.1.start.val ∧
       x.2.valores.val.length ≤ m0.valores.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, h1, h2⟩ := hinv
    simp only at hend hle h1 h2
    subst hend
    unfold stf.construir_mapa_directo_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (refine ⟨?_, ?_⟩ <;> omega)
      | (rename_i hlt s hs r; have := tramo _ _ vc.val hlt; omega)

theorem construir_mapa_directo_total (st : tipos.State) (vc : Std.Usize)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_directo st vc
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ st.justifications_roots.items.val.length ∧
                r.valores.val.length ≤ st.justifications_roots.items.val.length ⌝ ⦄ := by
  unfold stf.construir_mapa_directo
  hax_mvcgen [construir_mapa_directo_loop_total]
  all_goals first
    | (rename_i n hn i hi; rw [hi]; exact hprod)
    | (rename_i n hn i hi; obtain ⟨ha, hb⟩ := hn; scalar_tac)
    | (rename_i n hn i hi r hr; obtain ⟨ha, hb⟩ := hn; obtain ⟨hr1, hr2⟩ := hr;
       refine ⟨?_, ?_⟩ <;> omega)
end

/- ===========================================================================
   Teorema 66 — el mapa de votos sin el caso cuadratico

   Responde a lo que quedaba del hallazgo 2 de la revision de ethlambda: con
   las raices pendientes desordenadas, armar el mapa de votos buscaba cada
   raiz antes de ponerla, y eso es cuadratico. El teorema 63 demostro que ese
   camino no corre en estados alcanzables; un ancla de checkpoint-sync mal
   formada podia traerlo igual.

   Que cambio en el Rust. `construir_mapa_de_votos` tiene ahora tres caminos.
   Con las raices en orden estricto, el de una pasada, como antes. Si no,
   ordena los INDICES de las raices con un ordenamiento por mezcla
   (`ordenar_indices`: `mezclar`, `pasada`), chequea el resultado
   (`orden_valido`) y arma el mapa recorriendo las raices en ese orden
   (`construir_mapa_desde_orden`), comparando cada una solo con la ultima
   clave del mapa (`poner_al_final`). El camino que busca queda para cuando
   el chequeo falla.

   Aca el orden no se demuestra correcto: se chequea al correr. Lo que se
   demuestra es que si el chequeo dice que si, el orden sirve. Asi lo
   demostrado en este teorema no depende de que el ordenamiento por mezcla
   este bien escrito. Que lo esta, y que el chequeo no falla nunca, es el
   teorema 67.

   Que se prueba, y donde esta:

   - En MV (mas arriba): `poner_al_final_formas_spec`, las dos formas en que
     `poner_al_final` puede dejar el mapa; y que el mapa armado desde un
     orden tiene sus listas de votos acotadas.
   - Aca, en NP6:
       `ordenar_indices_total`: ordenar no entra en panico y devuelve un
       indice por raiz. Vale para `mezclar` y `pasada`, con sus sumas y sus
       restas.
       `orden_valido_total`: el chequeo no entra en panico, y si dice que si
       vale `OrdenBien`: un indice por raiz, todos en rango, ninguno
       repetido, y ninguna raiz menor que la anterior.
       `construir_mapa_desde_orden_total`: armar el mapa desde un orden con
       los indices en rango no entra en panico.
   - En RZ: `construir_mapa_desde_orden_buenas`, las claves quedan en orden
     estrictamente creciente, asi que no se repiten, y son raices del estado.
   - En SEG: `construir_mapa_desde_orden_exacta` y `construir_mapa_entradas`,
     que contiene el mapa por cualquiera de los tres caminos.

   Con eso estan vueltos a demostrar, con el mismo enunciado, los teoremas
   que abrian `construir_mapa_de_votos`: las listas acotadas, que no entra en
   panico y que no repite claves.

   Que cambio de enunciado. `ATA.construir_mapa_es_buscando` decia que
   `construir_mapa_de_votos` era el mismo programa que el camino que busca.
   Ya no lo es, y esta sacado: con las raices desordenadas el mapa nuevo
   tiene las claves en otro orden. `SEG.construir_mapa_exacta`, que da las
   claves en el orden del estado, pide ahora que las raices esten en orden.
   Lo que vale siempre que no se repitan es `SEG.construir_mapa_entradas`,
   que no habla del orden de las claves, y de ahi salen el diccionario
   (teorema 47) y lo que sigue.

   Lo que NO esta aca: que el chequeo siempre diga que si, es decir que el
   ordenamiento por mezcla ordena. Eso es el teorema 67, al final del
   archivo. Y el caso con raices repetidas sigue sin enunciado exacto, como
   antes: gana la ultima aparicion, hay un test que lo compara con el camino
   que busca.
   =========================================================================== -/

theorem indice_en_eq (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
    stf.indice_en v i = ok ((v.val[i.val]?).getD 0#usize) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq v
  unfold stf.indice_en
  rw [bind_de_ok hs, bind_de_ok (slice_get_eq s i), hv]
  cases v.val[i.val]? <;> rfl

/-- El indice que hay en la posicion `k` de un orden, o cero si no hay. -/
def indiceDe (o : List Std.Usize) (k : Nat) : Nat := ((o[k]?).getD 0#usize).val

theorem indice_en_total (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.indice_en v i
    ⦃ ⇓ r => ⌜ r.val = indiceDe v.val i.val ⌝ ⦄ :=
  triple_total_of ⟨_, indice_en_eq v i, rfl⟩

theorem visto_en_eq (v : alloc.vec.Vec Bool) (i : Std.Usize) :
    stf.visto_en v i = ok (decide (v.val[i.val]? = some true)) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq v
  unfold stf.visto_en
  rw [bind_de_ok hs, bind_de_ok (slice_get_eq s i), hv]
  rcases v.val[i.val]? with _ | b
  · rfl
  · cases b <;> rfl

theorem visto_en_total (v : alloc.vec.Vec Bool) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.visto_en v i
    ⦃ ⇓ r => ⌜ r = true ↔ v.val[i.val]? = some true ⌝ ⦄ :=
  triple_total_of ⟨_, visto_en_eq v i, by simp⟩

section
attribute [local spec] vec_deref_mut_total get_mut_pone_spec

/-- `marcar_visto` pone `true` en la posicion `i`, si existe. -/
theorem marcar_visto_total (v : alloc.vec.Vec Bool) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_visto v i
    ⦃ ⇓ r => ⌜ r.val = v.val.set i.val true ⌝ ⦄ := by
  unfold stf.marcar_visto
  hax_mvcgen
  · rename_i d hd g hgx hg
    have e := hg.2 none
    simp only at e
    have hn : v.val[i.val]? = none := by rw [← hd.1, ← hg.1]; exact hgx
    rw [hd.2, e, hd.1]
    exact (List.set_eq_of_length_le (by simpa using hn)).symm
  · rename_i d hd g w hgx hg
    have e := hg.2 (some true)
    simp only at e
    rw [hd.2, e, hd.1]
end

section
attribute [local spec] push_total

theorem orden_valido_loop0_total (n : Std.Usize) (v0 : alloc.vec.Vec Bool)
    (h0 : v0.val.length = 0) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_valido_loop0 { start := 0#usize, «end» := n } v0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.orden_valido_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val.length = x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [h0]⟩
  · intro x hinv
    obtain ⟨iter, a⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl⟩ := hinv
    simp only at hend hle hl
    subst hend
    unfold stf.orden_valido_loop0.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
end

section
attribute [local spec] indice_en_total visto_en_total marcar_visto_total

theorem orden_valido_loop1_total (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize)
    (ok0 : Bool) (v0 : alloc.vec.Vec Bool)
    (hv : v0.val.length = n.val) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_valido_loop1 { start := 0#usize, «end» := n } orden n ok0 v0
    ⦃ ⇓ r => ⌜ r = true → ok0 = true ∧
        (∀ k, k < n.val → indiceDe orden.val k < n.val) ∧
        ∀ k1 k2, k1 < k2 → k2 < n.val →
          indiceDe orden.val k1 ≠ indiceDe orden.val k2 ⌝ ⦄ := by
  unfold stf.orden_valido_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.2.val.length = n.val ∧
       (x.2.1 = true → ok0 = true ∧
         (∀ k, k < x.1.start.val → indiceDe orden.val k < n.val ∧
            x.2.2.val[indiceDe orden.val k]? = some true) ∧
         ∀ k1 k2, k1 < k2 → k2 < x.1.start.val →
           indiceDe orden.val k1 ≠ indiceDe orden.val k2))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, hv, fun h => ⟨h, ?_, ?_⟩⟩
    · intro k hk
      simp at hk
    · intro k1 k2 _ hk
      simp at hk
  · intro x hinv
    obtain ⟨iter, eo, vis⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl, hinv⟩ := hinv
    simp only at hend hle hl hinv
    subst hend
    unfold stf.orden_valido_loop1.body
    hax_mvcgen
    -- 1. El indice se sale de rango: la bandera se apaga.
    · exact ⟨⟨trivial, by scalar_tac, hl, fun h => by cases h⟩, Or.inl (by scalar_tac)⟩
    -- 2. El indice ya estaba visto: la bandera se apaga.
    · exact ⟨⟨trivial, by scalar_tac, hl, fun h => by cases h⟩, Or.inl (by scalar_tac)⟩
    -- 3. Indice nuevo y en rango: se marca.
    · rename_i hlt s hs i hige hi b hb hbv vis1 hvis1
      have hin : i.val < hasta.val := by scalar_tac
      have hnov : vis.val[i.val]? ≠ some true := fun h => hb (hbv.mpr h)
      refine ⟨⟨trivial, by scalar_tac, ?_, fun heo => ?_⟩, Or.inl (by scalar_tac)⟩
      · rw [hvis1, List.length_set]
        exact hl
      · obtain ⟨h0, hA, hB⟩ := hinv heo
        refine ⟨h0, ?_, ?_⟩
        · intro k hk
          by_cases hkd : k < desde.val
          · obtain ⟨hk1, hk2⟩ := hA k hkd
            refine ⟨hk1, ?_⟩
            rw [hvis1, List.getElem?_set]
            split
            · rw [if_pos (by rw [hl]; exact hin)]
            · exact hk2
          · have e : k = desde.val := by scalar_tac
            rw [e, ← hi]
            refine ⟨hin, ?_⟩
            rw [hvis1, List.getElem?_set, if_pos rfl, if_pos (by rw [hl]; exact hin)]
        · intro k1 k2 h12 hk2
          by_cases hkd : k2 < desde.val
          · exact hB k1 k2 h12 hkd
          · have e : k2 = desde.val := by scalar_tac
            intro heq
            apply hnov
            have h := (hA k1 (by omega)).2
            rw [heq, e, ← hi] at h
            exact h
    -- 4. Se recorrieron todos.
    · rename_i hge
      show eo = true → _
      intro heo
      obtain ⟨h0, hA, hB⟩ := hinv heo
      have e : desde.val = hasta.val := by scalar_tac
      exact ⟨h0, fun k hk => (hA k (by omega)).1,
        fun k1 k2 h12 hk2 => hB k1 k2 h12 (by omega)⟩
end

section
attribute [local spec] ssz_get_total

theorem raiz_en_contenido (roots : ssz.SszList tipos.H256 262144#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raiz_justificacion_en roots i
    ⦃ ⇓ r => ⌜ ∀ x, roots.items.val[i.val]? = some x → r = x ⌝ ⦄ := by
  unfold stf.raiz_justificacion_en
  hax_mvcgen
  all_goals simp_all
end

/-- `<` sobre `H256` devuelve, y devuelve lo que devuelve. -/
theorem lt_default_es (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 a b
    ⦃ ⇓ r => ⌜ core.cmp.PartialOrd.lt.default
                 tipos.H256.Insts.CoreCmpPartialOrdH256 a b = ok r ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := of_triple_total (lt_default_total a b)
  exact triple_total_of ⟨r, hr, hr⟩

/-- Un par mas en orden: el paso del tercer lazo de `orden_valido` cuando
    no apaga la bandera. -/
theorem paso_en_orden (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize) (ok0 eo : Bool) (desde s p i0 i1 : Std.Usize)
    (x0 y0 : tipos.H256) (b : Bool)
    (hinv : eo = true → ok0 = true ∧
      ∀ k, 1 ≤ k → k < desde.val → ∀ x y,
        roots.items.val[indiceDe orden.val (k - 1)]? = some x →
        roots.items.val[indiceDe orden.val k]? = some y →
        core.cmp.PartialOrd.lt.default
          tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false)
    (hs : s.val = desde.val + 1) (hp : p.val = desde.val - (1#usize).val)
    (hi0 : i0.val = indiceDe orden.val p.val)
    (hi1 : i1.val = indiceDe orden.val desde.val)
    (hx0 : ∀ x, roots.items.val[i0.val]? = some x → x0 = x)
    (hy0 : ∀ x, roots.items.val[i1.val]? = some x → y0 = x)
    (hb : ¬ b = true)
    (hbl : core.cmp.PartialOrd.lt.default
             tipos.H256.Insts.CoreCmpPartialOrdH256 y0 x0 = ok b) :
    eo = true → ok0 = true ∧
      ∀ k, 1 ≤ k → k < s.val → ∀ x y,
        roots.items.val[indiceDe orden.val (k - 1)]? = some x →
        roots.items.val[indiceDe orden.val k]? = some y →
        core.cmp.PartialOrd.lt.default
          tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false := by
  intro heo
  obtain ⟨h0, hA⟩ := hinv heo
  refine ⟨h0, ?_⟩
  intro k hk1 hk x y hx hy
  by_cases hkd : k < desde.val
  · exact hA k hk1 hkd x y hx hy
  · have e : k = desde.val := by omega
    have ep : p.val = k - 1 := by rw [e]; scalar_tac
    rw [← ep, ← hi0] at hx
    rw [e, ← hi1] at hy
    have ex := hx0 x hx
    have ey := hy0 y hy
    have eb : b = false := by cases b <;> simp_all
    rw [← ex, ← ey, ← eb]
    exact hbl

section
attribute [local spec] indice_en_total raiz_en_contenido lt_default_es h256_eq_total

theorem orden_valido_loop2_total (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize) (ok0 : Bool) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_valido_loop2 { start := 1#usize, «end» := n } roots orden ok0
    ⦃ ⇓ r => ⌜ r = true → ok0 = true ∧
        ∀ k, 1 ≤ k → k < n.val → ∀ x y,
          roots.items.val[indiceDe orden.val (k - 1)]? = some x →
          roots.items.val[indiceDe orden.val k]? = some y →
          core.cmp.PartialOrd.lt.default
            tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false ⌝ ⦄ := by
  unfold stf.orden_valido_loop2
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool =>
       x.1.«end» = n ∧ 1 ≤ x.1.start.val ∧
       (x.2 = true → ok0 = true ∧
         ∀ k, 1 ≤ k → k < x.1.start.val → ∀ x y,
           roots.items.val[indiceDe orden.val (k - 1)]? = some x →
           roots.items.val[indiceDe orden.val k]? = some y →
           core.cmp.PartialOrd.lt.default
             tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, fun h => ⟨h, ?_⟩⟩
    intro k hk1 hk
    simp at hk
    omega
  · intro x hinv
    obtain ⟨iter, eo⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, h1, hinv⟩ := hinv
    simp only at hend h1 hinv
    subst hend
    unfold stf.orden_valido_loop2.body
    hax_mvcgen
    -- 1. El par esta al reves: la bandera se apaga.
    · exact ⟨⟨trivial, by scalar_tac, fun h => by cases h⟩, Or.inl (by scalar_tac)⟩
    -- 2. Raices iguales con los indices en orden: un par mas.
    · rename_i hlt s hs p hp hp1 i0 hi0 i1 hi1 x0 hx0 y0 hy0 b hb hbl b1 hb1 htie
      exact ⟨⟨trivial, by scalar_tac,
        paso_en_orden roots orden ok0 eo desde s p i0 i1 x0 y0 b hinv hs hp hi0 hi1
          hx0 hy0 hb hbl⟩, Or.inl (by scalar_tac)⟩
    -- 3. Raices iguales con los indices al reves: la bandera se apaga.
    · exact ⟨⟨trivial, by scalar_tac, fun h => by cases h⟩, Or.inl (by scalar_tac)⟩
    -- 4. Raices distintas y en orden: un par mas.
    · rename_i hlt s hs p hp hp1 i0 hi0 i1 hi1 x0 hx0 y0 hy0 b hb hbl b1 hb1
      exact ⟨⟨trivial, by scalar_tac,
        paso_en_orden roots orden ok0 eo desde s p i0 i1 x0 y0 b hinv hs hp hi0 hi1
          hx0 hy0 hb hbl⟩, Or.inl (by scalar_tac)⟩
    -- 5. `k - 1` no desborda: `k` empieza en 1.
    · exfalso
      scalar_tac
    -- 6. Se recorrieron todos.
    · rename_i hge
      show eo = true → _
      intro heo
      obtain ⟨h0, hA⟩ := hinv heo
      exact ⟨h0, fun k hk1 hk => hA k hk1 (by omega)⟩
end

/-- Lo que `orden_valido` comprueba de un orden de indices: que tiene un
    indice por raiz, todos en rango y sin repetir, y que recorridas en ese
    orden ninguna raiz es menor que la anterior. -/
def OrdenBien (roots : List tipos.H256) (o : List Std.Usize) : Prop :=
  o.length = roots.length ∧
  (∀ k, k < roots.length → indiceDe o k < roots.length) ∧
  (∀ k1 k2, k1 < k2 → k2 < roots.length → indiceDe o k1 ≠ indiceDe o k2) ∧
  ∀ k, 1 ≤ k → k < roots.length → ∀ x y,
    roots[indiceDe o (k - 1)]? = some x → roots[indiceDe o k]? = some y →
    core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false

section
attribute [local spec] ssz_len_total vec_len_total vec_new_total

/-- **`orden_valido` no entra en panico, y si dice que si, el orden esta
    bien.** -/
theorem orden_valido_total (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.orden_valido roots orden
    ⦃ ⇓ r => ⌜ r = true → OrdenBien roots.items.val orden.val ⌝ ⦄ := by
  unfold stf.orden_valido
  hax_mvcgen [orden_valido_loop0_total, orden_valido_loop1_total,
    orden_valido_loop2_total]
  -- Las tres pasadas dijeron que si.
  rename_i n hn i hi v hv v1 hv1 b1 hb1 b2 hb2 hr
  obtain ⟨hb1t, hC⟩ := hb2 hr
  obtain ⟨hdec, hA, hB⟩ := hb1 hb1t
  have hin : i = n := of_decide_eq_true hdec
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hi, ← hn, hin]
  · rw [← hn]
    exact hA
  · rw [← hn]
    exact hB
  · rw [← hn]
    exact hC
end

section
attribute [local spec] indice_en_total raiz_justificacion_total lt_default_total

theorem toma_izquierda_total (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (i mid j hi : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.toma_izquierda roots a i mid j hi
    ⦃ ⇓ r => ⌜ (r = true → i.val < mid.val) ∧
                (r = false → mid.val ≤ i.val ∨ j.val < hi.val) ⌝ ⦄ := by
  unfold stf.toma_izquierda
  hax_mvcgen
  all_goals first
    | scalar_tac
    | (left; scalar_tac)
    | (right; scalar_tac)
    | (refine ⟨?_, ?_⟩ <;> (try intro _) <;>
        first | scalar_tac | (left; scalar_tac) | (right; scalar_tac))
end

section
attribute [local spec] indice_en_total toma_izquierda_total push_total

theorem mezclar_loop_total (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (lo mid hi : Std.Usize)
    (s0 : alloc.vec.Vec Std.Usize)
    (h1 : lo.val ≤ mid.val) (h2 : mid.val ≤ hi.val)
    (h3 : s0.val.length + (hi.val - lo.val) ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.mezclar_loop { start := lo, «end» := hi } roots a mid hi s0 lo mid
    ⦃ ⇓ r => ⌜ r.val.length = s0.val.length + (hi.val - lo.val) ⌝ ⦄ := by
  unfold stf.mezclar_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Std.Usize) ×
              Std.Usize × Std.Usize =>
       x.1.«end» = hi ∧ lo.val ≤ x.1.start.val ∧ x.1.start.val ≤ hi.val ∧
       x.2.1.val.length = s0.val.length + (x.1.start.val - lo.val) ∧
       x.2.2.1.val ≤ mid.val ∧ x.2.2.2.val ≤ hi.val ∧
       x.2.2.1.val + x.2.2.2.val = mid.val + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · intro x hinv
    obtain ⟨iter, s, i, j⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, ha, hb, hs, hi', hj, hij⟩ := hinv
    simp only at hend ha hb hs hi' hj hij
    subst hend
    unfold stf.mezclar_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)

/-- `mezclar` no entra en panico y agrega `hi - lo` elementos. -/
theorem mezclar_total (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (lo mid hi : Std.Usize)
    (s0 : alloc.vec.Vec Std.Usize)
    (h1 : lo.val ≤ mid.val) (h2 : mid.val ≤ hi.val)
    (h3 : s0.val.length + (hi.val - lo.val) ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.mezclar roots a lo mid hi s0
    ⦃ ⇓ r => ⌜ r.val.length = s0.val.length + (hi.val - lo.val) ⌝ ⦄ :=
  mezclar_loop_total roots a lo mid hi s0 h1 h2 h3
end

theorem pasada_loop_total (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (ancho n : Std.Usize) (h1 : 1 ≤ ancho.val)
    (s0 : alloc.vec.Vec Std.Usize) (lo0 : Std.Usize)
    (hlo : lo0.val ≤ n.val) (hs0 : s0.val.length = lo0.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasada_loop roots a ancho n s0 lo0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.pasada_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec Std.Usize) × Std.Usize =>
       x.2.val ≤ n.val ∧ x.1.val.length = x.2.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => n.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨hlo, hs0⟩
  · intro x hinv
    obtain ⟨s, lo⟩ := x
    obtain ⟨ha, hb⟩ := hinv
    simp only at ha hb
    unfold stf.pasada_loop.body
    hax_mvcgen [mezclar_total]
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)

section
attribute [local spec] vec_len_total vec_new_total

/-- Una pasada de mezclas no entra en panico y conserva el largo. -/
theorem pasada_total (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (ancho : Std.Usize) (h1 : 1 ≤ ancho.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasada roots a ancho
    ⦃ ⇓ r => ⌜ r.val.length = a.val.length ⌝ ⦄ := by
  unfold stf.pasada
  hax_mvcgen [pasada_loop_total]
  all_goals first
    | omega
    | scalar_tac
end

section
attribute [local spec] push_total

theorem ordenar_loop0_total (n : Std.Usize) (a0 : alloc.vec.Vec Std.Usize)
    (h0 : a0.val.length = 0) :
    ⦃ ⌜ True ⌝ ⦄
    stf.ordenar_indices_loop0 { start := 0#usize, «end» := n } a0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.ordenar_indices_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Std.Usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val.length = x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [h0]⟩
  · intro x hinv
    obtain ⟨iter, a⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl⟩ := hinv
    simp only at hend hle hl
    subst hend
    unfold stf.ordenar_indices_loop0.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)
end

theorem ordenar_loop1_total (roots : ssz.SszList tipos.H256 262144#usize)
    (n : Std.Usize) (a0 : alloc.vec.Vec Std.Usize) (w0 : Std.Usize)
    (h0 : a0.val.length = n.val) (hw : 1 ≤ w0.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.ordenar_indices_loop1 roots n a0 w0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.ordenar_indices_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec Std.Usize) × Std.Usize =>
       x.1.val.length = n.val ∧ 1 ≤ x.2.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => n.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨h0, hw⟩
  · intro x hinv
    obtain ⟨a, w⟩ := x
    obtain ⟨ha, hb⟩ := hinv
    simp only at ha hb
    unfold stf.ordenar_indices_loop1.body
    hax_mvcgen [pasada_total]
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)

section
attribute [local spec] ssz_len_total vec_new_total

/-- Ordenar los indices no entra en panico, y devuelve tantos indices como
    raices hay. -/
theorem ordenar_indices_total (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.ordenar_indices roots
    ⦃ ⇓ r => ⌜ r.val.length = roots.items.val.length ⌝ ⦄ := by
  unfold stf.ordenar_indices
  hax_mvcgen [ordenar_loop0_total, ordenar_loop1_total]
  all_goals first
    | omega
    | scalar_tac
end

/- ===========================================================================
   Teorema 69, primera parte: contar los datos distintos ordenando no entra
   en panico

   `contar_datos_distintos` tiene dos caminos. `pasa_el_tope` busca cada dato
   entre los ya vistos y corta apenas los distintos pasan de
   `MAX_ATTESTATIONS_DATA`. Si no pasan, cuenta `contar_buscando`, que es el
   lazo de siempre. Si pasan, el bloque se va a rechazar y hay que decir
   cuantos son: ahi `ordenar_datos` ordena los indices por el contenido del
   dato, `orden_de_datos_valido` revisa ese orden y `contar_corridas` cuenta
   las posiciones donde el dato cambia. Si el chequeo dice que no, cuenta
   `contar_buscando`.

   Que se prueba aca:

   - que ninguna de las piezas entra en panico, sin hipotesis:
     `dato_antes`, `ordenar_datos`, `orden_de_datos_valido`,
     `contar_corridas`, `pasa_el_tope` y `contar_buscando`;
   - `orden_de_datos_valido_total`: si el chequeo dice que si, el orden esta
     bien (`OrdenDatosBien`): los indices estan en rango, cada attestation
     aparece, y cada dato va despues del anterior o es igual;
   - `contar_datos_total`: `contar_datos_distintos` no entra en panico.

   Lo que NO esta aca: que el ordenamiento ordena. No hace falta: lo que se
   usa del orden es lo que el chequeo comprueba, y si el chequeo dice que no
   se cuenta por el otro camino. Que el numero es el correcto es la segunda
   parte, junto al teorema 40.
   =========================================================================== -/

/-- La desigualdad traducida de `AttestationData` devuelve, y devuelve lo
    que devuelve. -/
theorem ne_attdata_es (a b : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialEq.ne.default
      tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a b
    ⦃ ⇓ r => ⌜ core.cmp.PartialEq.ne.default
                 tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a b
                 = ok r ⌝ ⦄ := by
  obtain ⟨b', hb, -⟩ := of_triple_total (attdata_eq_total a b)
  have e : core.cmp.PartialEq.ne.default
      tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a b
      = ok (decide (b' = false)) := by
    unfold core.cmp.PartialEq.ne.default
    show (do let b ← tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq a b
             ok (decide (b = false))) = _
    rw [hb]
    rfl
  exact triple_total_of ⟨_, e, e⟩

theorem ne_attdata_total (a b : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialEq.ne.default
      tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a b
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := of_triple_total (ne_attdata_es a b)
  exact triple_total_of ⟨r, hr, trivial⟩

section
attribute [local spec] ne_default_total lt_default_total

/-- Comparar dos datos por su contenido no entra en panico. -/
theorem dato_antes_total (a b : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_antes a b ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.dato_antes
  hax_mvcgen
end

theorem dato_antes_es (a b : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_antes a b
    ⦃ ⇓ r => ⌜ stf.dato_antes a b = ok r ⌝ ⦄ := by
  obtain ⟨r, hr, -⟩ := of_triple_total (dato_antes_total a b)
  exact triple_total_of ⟨r, hr, hr⟩

section
attribute [local spec] ssz_get_total attdata_default_total

theorem dato_en_cont (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_en atts i
    ⦃ ⇓ r => ⌜ ∀ a, atts.items.val[i.val]? = some a → r = a.data ⌝ ⦄ := by
  unfold stf.dato_en
  hax_mvcgen
  all_goals simp_all
end

/-- `Vec::push`, con lo que deja: la lista de antes y el elemento nuevo. -/
theorem push_cont_total {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ ⇓ r => ⌜ r.val = v.val ++ [x] ⌝ ⦄ := by
  have hle : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  refine triple_total_of ⟨⟨v.val ++ [x], hle⟩, ?_, rfl⟩
  simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push]
  rw [dif_pos hle]
  rfl

section
attribute [local spec] indice_en_total dato_en_total dato_antes_total

theorem toma_izq_datos_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (a : alloc.vec.Vec Std.Usize) (i mid j hi : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.toma_izquierda_datos atts a i mid j hi
    ⦃ ⇓ r => ⌜ (r = true → i.val < mid.val) ∧
                (r = false → mid.val ≤ i.val ∨ j.val < hi.val) ⌝ ⦄ := by
  unfold stf.toma_izquierda_datos
  hax_mvcgen
  all_goals first
    | scalar_tac
    | (left; scalar_tac)
    | (right; scalar_tac)
    | (refine ⟨?_, ?_⟩ <;> (try intro _) <;>
        first | scalar_tac | (left; scalar_tac) | (right; scalar_tac))
end

section
attribute [local spec] indice_en_total toma_izq_datos_total push_total

theorem mezclar_datos_loop_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (a : alloc.vec.Vec Std.Usize) (lo mid hi : Std.Usize)
    (s0 : alloc.vec.Vec Std.Usize)
    (h1 : lo.val ≤ mid.val) (h2 : mid.val ≤ hi.val)
    (h3 : s0.val.length + (hi.val - lo.val) ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.mezclar_datos_loop { start := lo, «end» := hi } atts a mid hi s0 lo mid
    ⦃ ⇓ r => ⌜ r.val.length = s0.val.length + (hi.val - lo.val) ⌝ ⦄ := by
  unfold stf.mezclar_datos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Std.Usize) ×
              Std.Usize × Std.Usize =>
       x.1.«end» = hi ∧ lo.val ≤ x.1.start.val ∧ x.1.start.val ≤ hi.val ∧
       x.2.1.val.length = s0.val.length + (x.1.start.val - lo.val) ∧
       x.2.2.1.val ≤ mid.val ∧ x.2.2.2.val ≤ hi.val ∧
       x.2.2.1.val + x.2.2.2.val = mid.val + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · intro x hinv
    obtain ⟨iter, s, i, j⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, ha, hb, hs, hi', hj, hij⟩ := hinv
    simp only at hend ha hb hs hi' hj hij
    subst hend
    unfold stf.mezclar_datos_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)

/-- `mezclar` no entra en panico y agrega `hi - lo` elementos. -/
theorem mezclar_datos_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (a : alloc.vec.Vec Std.Usize) (lo mid hi : Std.Usize)
    (s0 : alloc.vec.Vec Std.Usize)
    (h1 : lo.val ≤ mid.val) (h2 : mid.val ≤ hi.val)
    (h3 : s0.val.length + (hi.val - lo.val) ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.mezclar_datos atts a lo mid hi s0
    ⦃ ⇓ r => ⌜ r.val.length = s0.val.length + (hi.val - lo.val) ⌝ ⦄ :=
  mezclar_datos_loop_total atts a lo mid hi s0 h1 h2 h3
end

theorem pasada_datos_loop_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (a : alloc.vec.Vec Std.Usize) (ancho n : Std.Usize) (h1 : 1 ≤ ancho.val)
    (s0 : alloc.vec.Vec Std.Usize) (lo0 : Std.Usize)
    (hlo : lo0.val ≤ n.val) (hs0 : s0.val.length = lo0.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasada_datos_loop atts a ancho n s0 lo0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.pasada_datos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec Std.Usize) × Std.Usize =>
       x.2.val ≤ n.val ∧ x.1.val.length = x.2.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => n.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨hlo, hs0⟩
  · intro x hinv
    obtain ⟨s, lo⟩ := x
    obtain ⟨ha, hb⟩ := hinv
    simp only at ha hb
    unfold stf.pasada_datos_loop.body
    hax_mvcgen [mezclar_datos_total]
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)

section
attribute [local spec] vec_len_total vec_new_total

/-- Una pasada de mezclas no entra en panico y conserva el largo. -/
theorem pasada_datos_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (a : alloc.vec.Vec Std.Usize) (ancho : Std.Usize) (h1 : 1 ≤ ancho.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasada_datos atts a ancho
    ⦃ ⇓ r => ⌜ r.val.length = a.val.length ⌝ ⦄ := by
  unfold stf.pasada_datos
  hax_mvcgen [pasada_datos_loop_total]
  all_goals first
    | omega
    | scalar_tac
end

section
attribute [local spec] push_total

theorem ordenar_datos_loop0_total (n : Std.Usize) (a0 : alloc.vec.Vec Std.Usize)
    (h0 : a0.val.length = 0) :
    ⦃ ⌜ True ⌝ ⦄
    stf.ordenar_datos_loop0 { start := 0#usize, «end» := n } a0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.ordenar_datos_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Std.Usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val.length = x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [h0]⟩
  · intro x hinv
    obtain ⟨iter, a⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl⟩ := hinv
    simp only at hend hle hl
    subst hend
    unfold stf.ordenar_datos_loop0.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)
end

theorem ordenar_datos_loop1_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (n : Std.Usize) (a0 : alloc.vec.Vec Std.Usize) (w0 : Std.Usize)
    (h0 : a0.val.length = n.val) (hw : 1 ≤ w0.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.ordenar_datos_loop1 atts n a0 w0
    ⦃ ⇓ r => ⌜ r.val.length = n.val ⌝ ⦄ := by
  unfold stf.ordenar_datos_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec Std.Usize) × Std.Usize =>
       x.1.val.length = n.val ∧ 1 ≤ x.2.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => n.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨h0, hw⟩
  · intro x hinv
    obtain ⟨a, w⟩ := x
    obtain ⟨ha, hb⟩ := hinv
    simp only at ha hb
    unfold stf.ordenar_datos_loop1.body
    hax_mvcgen [pasada_datos_total]
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (simp [PostCond.okAssertion]; done)

section
attribute [local spec] ssz_len_total vec_new_total

/-- Ordenar los indices no entra en panico, y devuelve tantos indices como
    datos hay. -/
theorem ordenar_datos_total (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.ordenar_datos atts
    ⦃ ⇓ r => ⌜ r.val.length = atts.items.val.length ⌝ ⦄ := by
  unfold stf.ordenar_datos
  hax_mvcgen [ordenar_datos_loop0_total, ordenar_datos_loop1_total]
  all_goals first
    | omega
    | scalar_tac
end

/- El verificador del orden de los datos. -/

theorem sin_marca_mas_uno (l : List Bool) (h : ∀ i : Nat, l[i]? ≠ some true) :
    ∀ i : Nat, (l ++ [false])[i]? ≠ some true := by
  intro i hi
  have hm : true ∈ l ++ [false] := List.mem_of_getElem? hi
  rcases List.mem_append.mp hm with h1 | h1
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h1
    exact h j hj
  · simp at h1

section
attribute [local spec] push_cont_total

theorem orden_datos_loop0_total (n : Std.Usize) (v0 : alloc.vec.Vec Bool)
    (h0 : v0.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_de_datos_valido_loop0 { start := 0#usize, «end» := n } v0
    ⦃ ⇓ r => ⌜ ∀ i : Nat, r.val[i]? ≠ some true ⌝ ⦄ := by
  unfold stf.orden_de_datos_valido_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val.length = x.1.start.val ∧
       ∀ i : Nat, x.2.val[i]? ≠ some true)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [h0], by simp [h0]⟩
  · intro x hinv
    obtain ⟨iter, a⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl, hsin⟩ := hinv
    simp only at hend hle hl hsin
    subst hend
    unfold stf.orden_de_datos_valido_loop0.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (exfalso; scalar_tac)
      | (rename_i hlt s hs v1 hv1
         refine ⟨⟨trivial, by scalar_tac, ?_, ?_⟩, Or.inl (by scalar_tac)⟩
         · rw [hv1, List.length_append]
           simp
           scalar_tac
         · rw [hv1]
           exact sin_marca_mas_uno a.val hsin)
      | exact hsin
end

section
attribute [local spec] indice_en_total marcar_visto_total

theorem orden_datos_loop1_total (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize)
    (ok0 : Bool) (v0 : alloc.vec.Vec Bool)
    (h0 : ∀ i : Nat, v0.val[i]? ≠ some true) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_de_datos_valido_loop1 { start := 0#usize, «end» := n } orden n ok0 v0
    ⦃ ⇓ r => ⌜ (r.1 = true → ok0 = true ∧
                  ∀ k, k < n.val → indiceDe orden.val k < n.val) ∧
                ∀ i : Nat, r.2.val[i]? = some true →
                  ∃ k, k < n.val ∧ indiceDe orden.val k = i ⌝ ⦄ := by
  unfold stf.orden_de_datos_valido_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       (x.2.1 = true → ok0 = true ∧
         ∀ k, k < x.1.start.val → indiceDe orden.val k < n.val) ∧
       ∀ i : Nat, x.2.2.val[i]? = some true →
         ∃ k, k < x.1.start.val ∧ indiceDe orden.val k = i)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, fun h => ⟨h, ?_⟩, ?_⟩
    · intro k hk
      simp at hk
    · intro i hi
      exact absurd hi (h0 i)
  · intro x hinv
    obtain ⟨iter, eo, vis⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hinv, hmar⟩ := hinv
    simp only at hend hle hinv hmar
    subst hend
    unfold stf.orden_de_datos_valido_loop1.body
    hax_mvcgen
    -- 1. El indice se sale de rango: la bandera se apaga.
    · rename_i hlt s hs i hige hi
      refine ⟨⟨trivial, by scalar_tac, (fun h => by cases h), ?_⟩, Or.inl (by scalar_tac)⟩
      intro j hj
      obtain ⟨k, hk, ek⟩ := hmar j hj
      exact ⟨k, by scalar_tac, ek⟩
    -- 2. Indice en rango: se marca.
    · rename_i hlt s hs i hige hi vis1 hvis1
      have hin : i.val < hasta.val := by scalar_tac
      refine ⟨⟨trivial, by scalar_tac, fun heo => ?_, ?_⟩, Or.inl (by scalar_tac)⟩
      · obtain ⟨h0', hA⟩ := hinv heo
        refine ⟨h0', ?_⟩
        intro k hk
        by_cases hkd : k < desde.val
        · exact hA k hkd
        · have e : k = desde.val := by scalar_tac
          rw [e, ← hi]
          exact hin
      · intro j hj
        rw [hvis1, List.getElem?_set] at hj
        by_cases hij : i.val = j
        · exact ⟨desde.val, by scalar_tac, by rw [← hi]; exact hij⟩
        · rw [if_neg hij] at hj
          obtain ⟨k, hk, ek⟩ := hmar j hj
          exact ⟨k, by scalar_tac, ek⟩
    -- 3. Se recorrieron todos.
    · rename_i hge
      have e : desde.val = hasta.val := by scalar_tac
      refine ⟨fun heo => ?_, ?_⟩
      · obtain ⟨h0', hA⟩ := hinv heo
        exact ⟨h0', fun k hk => hA k (by omega)⟩
      · intro j hj
        obtain ⟨k, hk, ek⟩ := hmar j hj
        exact ⟨k, by omega, ek⟩
end

section
attribute [local spec] visto_en_total

theorem orden_datos_loop2_total (n : Std.Usize) (ok0 : Bool)
    (vis : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_de_datos_valido_loop2 { start := 0#usize, «end» := n } ok0 vis
    ⦃ ⇓ r => ⌜ r = true → ok0 = true ∧
                ∀ i, i < n.val → vis.val[i]? = some true ⌝ ⦄ := by
  unfold stf.orden_de_datos_valido_loop2
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       (x.2 = true → ok0 = true ∧
         ∀ i, i < x.1.start.val → vis.val[i]? = some true))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, fun h => ⟨h, ?_⟩⟩
    intro i hi
    simp at hi
  · intro x hinv
    obtain ⟨iter, eo⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hinv⟩ := hinv
    simp only at hend hle hinv
    subst hend
    unfold stf.orden_de_datos_valido_loop2.body
    hax_mvcgen
    -- 1. Esta marcado: uno mas.
    · rename_i hlt s hs b hbt hb
      refine ⟨⟨trivial, by scalar_tac, fun heo => ?_⟩, Or.inl (by scalar_tac)⟩
      obtain ⟨h0', hA⟩ := hinv heo
      refine ⟨h0', ?_⟩
      intro i hi
      by_cases hid : i < desde.val
      · exact hA i hid
      · have e : i = desde.val := by scalar_tac
        rw [e]
        exact hb.mp hbt
    -- 2. No esta marcado: la bandera se apaga.
    · exact ⟨⟨trivial, by scalar_tac, fun h => by cases h⟩, Or.inl (by scalar_tac)⟩
    -- 3. Se recorrieron todos.
    · rename_i hge
      show eo = true → _
      intro heo
      obtain ⟨h0', hA⟩ := hinv heo
      exact ⟨h0', fun i hi => hA i (by scalar_tac)⟩
end

/-- Un par mas en orden: el paso del cuarto lazo de `orden_de_datos_valido`
    cuando no apaga la bandera. -/
theorem paso_datos_en_orden (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize) (ok0 eo : Bool) (desde s p i0 i1 : Std.Usize)
    (x0 y0 : tipos.AttestationData)
    (hinv : eo = true → ok0 = true ∧
      ∀ k, 1 ≤ k → k < desde.val → ∀ a b,
        atts.items.val[indiceDe orden.val (k - 1)]? = some a →
        atts.items.val[indiceDe orden.val k]? = some b →
        (stf.dato_antes a.data b.data = ok true ∨
         core.cmp.PartialEq.ne.default
           tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a.data b.data
           = ok false))
    (hs : s.val = desde.val + 1) (hp : p.val = desde.val - (1#usize).val)
    (hi0 : i0.val = indiceDe orden.val p.val)
    (hi1 : i1.val = indiceDe orden.val desde.val)
    (hx0 : ∀ a, atts.items.val[i0.val]? = some a → x0 = a.data)
    (hy0 : ∀ a, atts.items.val[i1.val]? = some a → y0 = a.data)
    (hpar : stf.dato_antes x0 y0 = ok true ∨
         core.cmp.PartialEq.ne.default
           tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData x0 y0
           = ok false) :
    eo = true → ok0 = true ∧
      ∀ k, 1 ≤ k → k < s.val → ∀ a b,
        atts.items.val[indiceDe orden.val (k - 1)]? = some a →
        atts.items.val[indiceDe orden.val k]? = some b →
        (stf.dato_antes a.data b.data = ok true ∨
         core.cmp.PartialEq.ne.default
           tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a.data b.data
           = ok false) := by
  intro heo
  obtain ⟨h0, hA⟩ := hinv heo
  refine ⟨h0, ?_⟩
  intro k hk1 hk a b ha hb
  by_cases hkd : k < desde.val
  · exact hA k hk1 hkd a b ha hb
  · have e : k = desde.val := by omega
    have ep : p.val = k - 1 := by rw [e]; scalar_tac
    rw [← ep, ← hi0] at ha
    rw [e, ← hi1] at hb
    have ex := hx0 a ha
    have ey := hy0 b hb
    rw [← ex, ← ey]
    exact hpar

section
attribute [local spec] indice_en_total dato_en_cont dato_antes_es ne_attdata_es

theorem orden_datos_loop3_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize) (ok0 : Bool) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_de_datos_valido_loop3 { start := 1#usize, «end» := n } atts orden ok0
    ⦃ ⇓ r => ⌜ r = true → ok0 = true ∧
        ∀ k, 1 ≤ k → k < n.val → ∀ a b,
          atts.items.val[indiceDe orden.val (k - 1)]? = some a →
          atts.items.val[indiceDe orden.val k]? = some b →
          (stf.dato_antes a.data b.data = ok true ∨
           core.cmp.PartialEq.ne.default
             tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a.data b.data
             = ok false) ⌝ ⦄ := by
  unfold stf.orden_de_datos_valido_loop3
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool =>
       x.1.«end» = n ∧ 1 ≤ x.1.start.val ∧
       (x.2 = true → ok0 = true ∧
         ∀ k, 1 ≤ k → k < x.1.start.val → ∀ a b,
           atts.items.val[indiceDe orden.val (k - 1)]? = some a →
           atts.items.val[indiceDe orden.val k]? = some b →
           (stf.dato_antes a.data b.data = ok true ∨
            core.cmp.PartialEq.ne.default
              tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a.data b.data
              = ok false)))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, fun h => ⟨h, ?_⟩⟩
    intro k hk1 hk
    simp at hk
    omega
  · intro x hinv
    obtain ⟨iter, eo⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, h1, hinv⟩ := hinv
    simp only at hend h1 hinv
    subst hend
    unfold stf.orden_de_datos_valido_loop3.body
    hax_mvcgen
    -- 1. El anterior va antes: un par mas.
    · rename_i hlt s hs p hp hp1 i0 hi0 x0 hx0 i1 hi1 y0 hy0 b hbt hbl
      exact ⟨⟨trivial, by scalar_tac,
        paso_datos_en_orden atts orden ok0 eo desde s p i0 i1 x0 y0 hinv hs hp hi0 hi1
          hx0 hy0 (Or.inl (by rw [hbl, hbt]))⟩, Or.inl (by scalar_tac)⟩
    -- 2. No va antes y son distintos: la bandera se apaga.
    · exact ⟨⟨trivial, by scalar_tac, fun h => by cases h⟩, Or.inl (by scalar_tac)⟩
    -- 3. No va antes y son iguales: un par mas.
    · rename_i hlt s hs p hp hp1 i0 hi0 x0 hx0 i1 hi1 y0 hy0 b hbf hbl b1 hb1f hb1
      have eb1 : b1 = false := by cases b1 <;> simp_all
      exact ⟨⟨trivial, by scalar_tac,
        paso_datos_en_orden atts orden ok0 eo desde s p i0 i1 x0 y0 hinv hs hp hi0 hi1
          hx0 hy0 (Or.inr (by rw [hb1, eb1]))⟩, Or.inl (by scalar_tac)⟩
    -- 4. `k - 1` no desborda: `k` empieza en 1.
    · exfalso
      scalar_tac
    -- 5. Se recorrieron todos.
    · rename_i hge
      show eo = true → _
      intro heo
      obtain ⟨h0, hA⟩ := hinv heo
      exact ⟨h0, fun k hk1 hk => hA k hk1 (by omega)⟩
end

/-- Lo que `orden_de_datos_valido` comprueba de un orden de indices: que
    todos los indices estan en rango, que cada attestation aparece, y que
    recorridos en ese orden cada dato va despues del anterior o es igual. -/
def OrdenDatosBien (items : List tipos.AggregatedAttestation) (o : List Std.Usize) :
    Prop :=
  (∀ k, k < items.length → indiceDe o k < items.length) ∧
  (∀ i, i < items.length → ∃ k, k < items.length ∧ indiceDe o k = i) ∧
  ∀ k, 1 ≤ k → k < items.length → ∀ a b,
    items[indiceDe o (k - 1)]? = some a → items[indiceDe o k]? = some b →
    (stf.dato_antes a.data b.data = ok true ∨
     core.cmp.PartialEq.ne.default
       tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a.data b.data
       = ok false)

section
attribute [local spec] ssz_len_total vec_len_total vec_new_total

/-- **`orden_de_datos_valido` no entra en panico, y si dice que si, el orden
    esta bien.** -/
theorem orden_de_datos_valido_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.orden_de_datos_valido atts orden
    ⦃ ⇓ r => ⌜ r = true → OrdenDatosBien atts.items.val orden.val ⌝ ⦄ := by
  unfold stf.orden_de_datos_valido
  hax_mvcgen [orden_datos_loop0_total, orden_datos_loop1_total,
    orden_datos_loop2_total, orden_datos_loop3_total]
  · rename_i n hn i hi v hv
    exact List.eq_nil_of_length_eq_zero hv
  · rename_i n hn i hi v hv v1 hv1 r1 hr1 b2 hb2 b3 hb3 hr
    obtain ⟨hb2t, hC⟩ := hb3 hr
    obtain ⟨hb1t, hM⟩ := hb2 hb2t
    obtain ⟨hdec, hA⟩ := hr1.1 hb1t
    refine ⟨?_, ?_, ?_⟩
    · rw [← hn]
      exact hA
    · rw [← hn]
      intro j hj
      exact hr1.2 j (hM j hj)
    · rw [← hn]
      exact hC
end

section
attribute [local spec] indice_en_total dato_en_total ne_attdata_total

theorem contar_corridas_loop_total (n : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.contar_corridas_loop { start := 0#usize, «end» := n } atts orden 0#usize
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_corridas_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val ≤ x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, c⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    unfold stf.contar_corridas_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)

section
attribute [local spec] ssz_len_total

/-- Contar las corridas no entra en panico. -/
theorem contar_corridas_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.contar_corridas atts orden ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_corridas
  hax_mvcgen [contar_corridas_loop_total]
end
end

section
attribute [local spec] dato_en_total dato_visto_loop_total push_total ssz_len_total
  vec_new_total vec_len_total

theorem pasa_el_tope_loop_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (n : Std.Usize)
    (v0 : alloc.vec.Vec tipos.AttestationData) (i0 : Std.Usize)
    (hv0 : v0.val.length ≤ i0.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasa_el_tope_loop atts n v0 i0 ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.pasa_el_tope_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec tipos.AttestationData) × Std.Usize =>
       x.1.val.length ≤ x.2.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => n.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · exact hv0
  · intro x hinv
    obtain ⟨vistos, i⟩ := x
    simp only at hinv
    unfold stf.pasa_el_tope_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | omega
      | scalar_tac
      | (refine ⟨?_, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)

/-- Preguntar si los datos distintos pasan el tope no entra en panico. -/
theorem pasa_el_tope_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasa_el_tope atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.pasa_el_tope
  hax_mvcgen [pasa_el_tope_loop_total]
  all_goals first
    | trivial
    | omega
    | scalar_tac
    | simp_all
end

/-- Contar los datos distintos de un bloque no entra en panico. -/
theorem contar_datos_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.contar_datos_distintos atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_datos_distintos
  hax_mvcgen [pasa_el_tope_total, ordenar_datos_total, orden_de_datos_valido_total,
    contar_corridas_total, contar_buscando_total]

section
attribute [local spec] vec_len_total clave_menor_que_total clave_es_total push_total
  vec_deref_mut_total slice_get_mut_total

/-- `poner_al_final` no entra en panico si hay lugar para una entrada mas, y
    agrega a lo sumo una. -/
theorem poner_al_final_total (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool)
    (hc : m.claves.val.length < Usize.max)
    (hv : m.valores.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_al_final m k v
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m.claves.val.length + 1 ∧
                r.valores.val.length ≤ m.valores.val.length + 1 ⌝ ⦄ := by
  unfold mapa.MapaVotos.poner_al_final
  hax_mvcgen
  all_goals first
    | omega
    | scalar_tac
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (rename_i d hd g hgx hg
       refine ⟨by omega, ?_⟩
       rw [hd.2, hg, hd.1]
       omega)
    | (rename_i d hd g w hgx hg
       refine ⟨by omega, ?_⟩
       rw [hd.2, hg, hd.1]
       omega)
end

section
attribute [local spec] indice_en_total raiz_justificacion_total votos_del_segmento_total
  poner_al_final_total

theorem construir_mapa_desde_orden_loop_total (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize) (m0 : mapa.MapaVotos)
    (hn : n.val = orden.val.length)
    (hran : ∀ k, k < n.val →
      indiceDe orden.val k < st.justifications_roots.items.val.length)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max)
    (hc : m0.claves.val.length = 0) (hv : m0.valores.val.length = 0) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_desde_orden_loop { start := 0#usize, «end» := n } st vc orden m0
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ n.val ∧ r.valores.val.length ≤ n.val ⌝ ⦄ := by
  have tramo : ∀ a b k : Nat, a < b → (a + 1) * k ≤ b * k := by
    intro a b k h
    exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
  have hmax := st.justifications_roots.items.property
  unfold stf.construir_mapa_desde_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves.val.length ≤ x.1.start.val ∧
       x.2.valores.val.length ≤ x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [hc], by simp [hv]⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, h1, h2⟩ := hinv
    simp only at hend hle h1 h2
    subst hend
    unfold stf.construir_mapa_desde_orden_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (refine ⟨?_, ?_⟩ <;> scalar_tac)
      | (simp [PostCond.okAssertion]; scalar_tac)
      | (rename_i hlt s hs i hi r
         have h := hran _ hlt
         omega)
      | (rename_i hlt s hs i hi r
         have h := hran _ hlt
         rw [← hi] at h
         have h' := tramo _ _ vc.val h
         omega)
end

section
attribute [local spec] nuevo_total vec_len_total

/-- Armar el mapa desde un orden no entra en panico, si los indices del
    orden estan en rango y `raices * validator_count` no desborda. -/
theorem construir_mapa_desde_orden_total (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize)
    (hran : ∀ k, k < orden.val.length →
      indiceDe orden.val k < st.justifications_roots.items.val.length)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_desde_orden st vc orden
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ orden.val.length ∧
                r.valores.val.length ≤ orden.val.length ⌝ ⦄ := by
  unfold stf.construir_mapa_desde_orden
  hax_mvcgen [construir_mapa_desde_orden_loop_total]
  all_goals first
    | assumption
    | omega
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (rename_i m0 hm0 n hn; first | exact hm0.1 | exact hm0.2)
    | (rename_i n hn k hk; exact hran k (by omega))
end

/-- Armar el mapa de votos desde el estado no entra en panico, si
    `raices * validator_count` no desborda. Por cualquiera de los tres
    caminos. -/
theorem construir_mapa_total (st : tipos.State) (vc : Std.Usize)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ st.justifications_roots.items.val.length ∧
                r.valores.val.length ≤ st.justifications_roots.items.val.length ⌝ ⦄ := by
  obtain ⟨b, hb, -⟩ := of_triple_total (NP6.raices_en_orden_total st.justifications_roots)
  apply triple_total_of
  unfold stf.construir_mapa_de_votos
  rw [bind_de_ok hb]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho, -⟩ := of_triple_total (ordenar_indices_total st.justifications_roots)
    obtain ⟨b2, hb2, hbien⟩ :=
      of_triple_total (orden_valido_total st.justifications_roots o)
    rw [bind_de_ok ho, bind_de_ok hb2]
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact of_triple_total (NP6.construir_mapa_buscando_total st vc hprod)
    · simp only [↓reduceIte]
      obtain ⟨hlen, hran, -, -⟩ := hbien rfl
      obtain ⟨r, hr, h1, h2⟩ := of_triple_total
        (construir_mapa_desde_orden_total st vc o (by rw [hlen]; exact hran) hprod)
      exact ⟨r, hr, by rw [← hlen]; exact h1, by rw [← hlen]; exact h2⟩
  · simp only [↓reduceIte]
    exact of_triple_total (NP6.construir_mapa_directo_total st vc hprod)

/- El `HashMap` de raices a slots. Que `new`, `get` e `insert` devuelven
   era una hipotesis hasta el 19 nov 2026; ahora es `hashmap_devuelve`. -/

abbrev MapaSlots := std.collections.hash.map.HashMap tipos.H256 Std.U64
  std.hash.random.RandomState alloc.alloc.Global

/-- Las tres operaciones del `HashMap` devuelven. -/
structure HashMapDevuelve : Prop where
  nuevo : ∃ m : MapaSlots,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new tipos.H256 Std.U64 = ok m
  consulta : ∀ (m : MapaSlots) (r : tipos.H256), ∃ o, stf.slot_de_raiz m r = ok o
  inserta : ∀ (m : MapaSlots) (k : tipos.H256) (v : Std.U64), ∃ r,
    std.collections.hash.map.HashMap.insert tipos.H256.Insts.CoreCmpEq
      tipos.H256.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v = ok r

/-- Las tres operaciones del `HashMap` devuelven, para todo mapa. -/
theorem hashmap_devuelve : HashMapDevuelve where
  nuevo := ⟨_, rfl⟩
  consulta := fun m r => slot_de_raiz_devuelve m r
  inserta := fun m k v => by
    obtain ⟨⟨viejo, entradas⟩, hr⟩ := hm_poner_devuelve m.entradas k v
    refine ⟨(viejo, { entradas := entradas }), ?_⟩
    simp [std.collections.hash.map.HashMap.insert, hr]

theorem hm_new_total :
    ⦃ ⌜ True ⌝ ⦄
    std.collections.hash.map.HashMapKVRandomStateGlobal.new tipos.H256 Std.U64
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := devuelve_spec _ hashmap_devuelve.nuevo

theorem hm_get_total (m : MapaSlots) (r : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_de_raiz m r ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  devuelve_spec _ (hashmap_devuelve.consulta m r)

theorem hm_insert_total (m : MapaSlots) (k : tipos.H256) (v : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    std.collections.hash.map.HashMap.insert tipos.H256.Insts.CoreCmpEq
      tipos.H256.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := devuelve_spec _ (hashmap_devuelve.inserta m k v)

section
attribute [local spec] hash_historico_total hm_get_total hm_insert_total
  hm_new_total IteratorRange_next_spec_u64 ssz_len_total

theorem construir_rts_loop_total (a b : Std.U64)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c : tipos.Checkpoint) (h : tipos.H256) (i1 : Std.U64)
    (sl : ssz.SszList tipos.H256 262144#usize) (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (m0 : MapaSlots) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_root_to_slot_loop { start := a, «end» := b }
      sc i bh c h i1 sl sb sl1 sl2 sb1 m0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.construir_root_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : (core.ops.range.Range Std.U64) × MapaSlots => True)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro x _
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    unfold stf.construir_root_to_slot_loop.body
    hax_mvcgen
    all_goals first
      | (refine ⟨trivial, Or.inl ?_⟩; omega)

/-- Armar el `HashMap` de raices a slots no entra en panico, si las tres
    operaciones del `HashMap` devuelven y `finalizado + 1` no desborda. -/
theorem construir_rts_total (st : tipos.State)
    (hfin : st.latest_finalized.slot.val < U64.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_root_to_slot st ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.construir_root_to_slot
  hax_mvcgen [construir_rts_loop_total, suma_u64_total]
  all_goals first
    | trivial
    | scalar_tac
    | (exfalso; scalar_tac)
end

/- ====================================================================
   Los enunciados, en forma de ecuacion.
   ==================================================================== -/

theorem contar_datos_devuelve
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ∃ r, stf.contar_datos_distintos atts = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (contar_datos_total atts)
  exact ⟨r, hr⟩

theorem hay_raiz_cero_devuelve (roots : ssz.SszList tipos.H256 262144#usize) :
    ∃ r, stf.hay_raiz_cero roots = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (hay_raiz_cero_total roots)
  exact ⟨r, hr⟩

theorem primer_bit_devuelve
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (idx desde : Std.Usize) :
    ∃ r, stf.primer_bit_fuera_de_rango atts idx desde = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (primer_bit_total atts idx desde)
  exact ⟨r, hr⟩

theorem votos_vacios_devuelve (n : Std.Usize) :
    ∃ r, stf.votos_vacios n = ok r ∧ r.val.length = n.val :=
  of_triple_total (votos_vacios_total n)

theorem poner_si_falta_devuelve (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool)
    (hc : m.claves.val.length < Usize.max)
    (hv : m.valores.val.length < Usize.max) :
    ∃ r, mapa.MapaVotos.poner_si_falta m k v = ok r ∧
      r.2.claves.val.length ≤ m.claves.val.length + 1 ∧
      r.2.valores.val.length ≤ m.valores.val.length + 1 :=
  of_triple_total (poner_si_falta_total m k v hc hv)

theorem marcar_votos_devuelve (m : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ∃ r, stf.marcar_votos m p atts idx = ok r ∧
      r.claves = m.claves ∧ r.valores.val.length = m.valores.val.length :=
  of_triple_total (marcar_votos_total m p atts idx)

theorem cuenta_votos_devuelve (m : mapa.MapaVotos) (p : Std.Usize) :
    ∃ r, mapa.MapaVotos.cuenta_votos m p = ok r ∧
      (r.val = 0 ∨ ∃ v ∈ m.valores.val, r.val ≤ v.val.length) :=
  of_triple_total (cuenta_votos_total m p)

theorem sin_devuelve (m : mapa.MapaVotos) (k : tipos.H256) :
    ∃ r, mapa.MapaVotos.sin m k = ok r ∧
      r.claves.val.length ≤ m.claves.val.length ∧
      r.valores.val.length ≤ m.claves.val.length :=
  of_triple_total (sin_total m k)

theorem construir_mapa_devuelve (st : tipos.State) (vc : Std.Usize)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ∃ r, stf.construir_mapa_de_votos st vc = ok r ∧
      r.claves.val.length ≤ st.justifications_roots.items.val.length ∧
      r.valores.val.length ≤ st.justifications_roots.items.val.length :=
  of_triple_total (construir_mapa_total st vc hprod)

theorem construir_rts_devuelve (st : tipos.State)
    (hfin : st.latest_finalized.slot.val < U64.max) :
    ∃ r, stf.construir_root_to_slot st = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total (construir_rts_total st hfin)
  exact ⟨r, hr⟩

end NP6

/- ===========================================================================
   Teorema 20 — `process_attestations` no entra en panico

   Es la funcion grande de la transicion: recorre las attestations del
   bloque, cuenta votos, justifica y finaliza, y al final vuelve a escribir
   el mapa de votos en el estado. Junta las piezas de los teoremas 14 y 16 a
   19.

   Hipotesis, todas escritas en el enunciado:

   - (Hasta el 19 nov 2026 se pedia ademas que las tres operaciones del
     `HashMap` y la comparacion de `H256` devolvieran. Las dos cosas estan
     demostradas ahora: `hashmap_devuelve` y `h256_cmp_devuelve`.)
   - a lo sumo 4096 validadores. Con eso `3 * votos` y `2 * validator_count`
     no desbordan, y el bitlist de votos entra en su capacidad.
   - las raices del estado mas las attestations del bloque no pasan de
     262144. Es lo que hace que haya lugar en el mapa de votos y en
     `justifications_roots`. Es una condicion SUFICIENTE sobre las entradas,
     mas fuerte de lo necesario: el loop agrega a lo sumo una raiz por
     attestation. La cota fina (raices distintas y en el historial) es el
     teorema 26.
   - la ventana no pasa de 262144 bits, y `finalizado + 1` no desborda.
     `process_attestations_devuelve_inv` saca las dos de los invariantes que
     la transicion conserva (teorema 13).

   El invariante del loop lleva cuatro cosas: la ventana no crece; ninguna
   lista de votos es mas larga que `validator_count`; el mapa crece a lo sumo
   una entrada por vuelta; y el contador de attestations no pasa de las
   recorridas.

   El punto delicado es `set_justified`, que aborta si el target cae fuera
   de la ventana. No pasa, porque solo se llama despues de un
   `is_valid_vote` que dio `true` sobre el mismo estado, y ese chequeo ya
   leyo ese slot (teorema 10). Del mismo voto sale que el source es anterior
   al target, que es lo que pide `try_finalize` (teorema 18).

   `hax_mvcgen` deja 170 metas para el cuerpo del loop, de ocho clases, y
   cierran con una misma receta por clases. La prueba tarda unos tres
   minutos.

   Controles negativos, en la bitacora: sin la cota de validadores quedan
   abiertos los dos productos; sin la cota de raices quedan el producto
   `raices * validator_count`, el lugar en el mapa y el limite de raices;
   sin lo que dice `is_valid_vote` quedan `set_justified` y el orden
   source/target.
   =========================================================================== -/

namespace NP7
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 NP5 NP6 MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Juntar lo que dice un lema total con lo que dice uno parcial. -/
theorem total_con {α : Type} {x : RustM α} {P Q : α → Prop}
    (ht : ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ⌝ ⦄)
    (hm : ⦃ ⌜ True ⌝ ⦄ x ⦃ PostCond.mayThrow (fun r => ⌜ Q r ⌝) ⦄) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ∧ Q r ⌝ ⦄ := by
  obtain ⟨r, hr, hp⟩ := of_triple_total ht
  exact triple_total_of ⟨r, hr, hp, of_triple_mayThrow hm hr⟩

/-- Lo que el loop necesita saber de un voto valido: el source es anterior
    al target, y `set_justified` sobre ese target devuelve sin cambiar el
    largo de la ventana. -/
theorem is_valid_vote_loop_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ ⇓ r => ⌜ r = core.result.Result.Ok true →
        d.source.slot.val < d.target.slot.val ∧
        ∃ sb, justified_slots_ops.set_justified st.justified_slots
                st.latest_finalized.slot d.target.slot =
                  ok (core.result.Result.Ok (), sb) ∧
              sb.bits.val.length = st.justified_slots.bits.val.length ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := is_valid_vote_total st d
  refine triple_total_of ⟨r, hr, fun h => ?_⟩
  subst h
  have horden := of_triple_mayThrow (ST4.is_valid_vote_orden_spec st d) hr rfl
  obtain ⟨sb, hsb⟩ := set_justified_tras_voto_valido st d hr
  exact ⟨by scalar_tac, sb, hsb,
    of_triple_mayThrow (set_justified_largo_spec _ _ _) hsb⟩

theorem set_justified_dado (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64)
    (h : ∃ sb, justified_slots_ops.set_justified slots f t =
             ok (core.result.Result.Ok (), sb) ∧
           sb.bits.val.length = slots.bits.val.length) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.set_justified slots f t
    ⦃ ⇓ r => ⌜ r.1 = core.result.Result.Ok () ∧
        r.2.bits.val.length = slots.bits.val.length ⌝ ⦄ := by
  obtain ⟨sb, hsb, hl⟩ := h
  exact triple_total_of ⟨_, hsb, rfl, hl⟩

theorem div_ceil_total (a : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ core.num.Usize.div_ceil a 3#usize ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold core.num.Usize.div_ceil
  hax_mvcgen
  all_goals (exfalso; scalar_tac)

section
attribute [local spec] bandera_total clave_total push_total tomar_votos_total
  nuevo_total vec_len_total

theorem filtrado_loop_tam (n : Std.Usize) (s : mapa.MapaVotos)
    (cons : Slice Bool) (m0 : mapa.MapaVotos)
    (hc : m0.claves.val.length + n.val ≤ Usize.max)
    (hv : m0.valores.val.length + n.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.filtrado_loop { start := 0#usize, «end» := n } s cons m0
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m0.claves.val.length + n.val ∧
                r.valores.val.length ≤ m0.valores.val.length + n.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.filtrado_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.2.claves.val.length ≤ m0.claves.val.length + x.1.start.val ∧
       x.2.2.valores.val.length ≤ m0.valores.val.length + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, h1, h2⟩ := hinv
    simp only at hend hle h1 h2
    subst hend
    unfold mapa.MapaVotos.filtrado_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | (refine ⟨⟨trivial, ?_, ?_, ?_⟩, Or.inl ?_⟩ <;> omega)
      | (refine ⟨?_, ?_⟩ <;> omega)

/-- `filtrado` no deja mas entradas que las que habia. -/
theorem filtrado_tam (m : mapa.MapaVotos) (cons : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m cons
    ⦃ ⇓ r => ⌜ r.claves.val.length ≤ m.claves.val.length ∧
                r.valores.val.length ≤ m.claves.val.length ⌝ ⦄ := by
  have hprop := m.claves.property
  unfold mapa.MapaVotos.filtrado
  hax_mvcgen [filtrado_loop_tam]
  all_goals first
    | omega
    | (rename_i n hn i hi; obtain ⟨ha, hb⟩ := hn; omega)
    | (rename_i n hn i hi r hr; obtain ⟨ha, hb⟩ := hn; obtain ⟨hr1, hr2⟩ := hr;
       refine ⟨?_, ?_⟩ <;> omega)
end

section
attribute [local spec] hay_slot_loop_total inc_fin_total shift_window_total_spec
  vec_new_total largo_total tf_loop_total vec_deref_total filtrado_tam
  suma_u64_total a_usize_total

/-- `try_finalize`, con lo que el loop necesita saber de lo que devuelve: la
    ventana no crece, y el mapa no crece. -/
theorem try_finalize_tam_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ ⇓ r => ⌜ r.1.justified_slots.bits.val.length ≤
                  state.justified_slots.bits.val.length ∧
                ∀ c, j.claves.val.length ≤ c → j.valores.val.length ≤ c →
                  r.2.claves.val.length ≤ c ∧ r.2.valores.val.length ≤ c ⌝ ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  all_goals try simp only [Option.some.injEq, forall_eq'] at *
  all_goals first
    | scalar_tac
    | (refine ⟨Nat.le_refl _, ?_⟩; intro c h1 h2; exact ⟨h1, h2⟩)
    | (refine ⟨?_, ?_⟩
       · simp [*, List.length_drop]
       · intro c h1 h2
         omega)
end

/- Los lemas de cada operacion del mapa, juntando lo total (devuelve, y de
   que tamano queda) con lo parcial (la cota de las listas de votos). -/

theorem poner_si_falta_loop_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool)
    (hc : m.claves.val.length < Usize.max)
    (hv : m.valores.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_si_falta m k v
    ⦃ ⇓ r => ⌜ (r.2.claves.val.length ≤ m.claves.val.length + 1 ∧
                 r.2.valores.val.length ≤ m.valores.val.length + 1) ∧
                ∀ c, VotosAcotados c m → v.val.length ≤ c → VotosAcotados c r.2 ⌝ ⦄ :=
  total_con (poner_si_falta_total m k v hc hv) (poner_si_falta_acotados_spec m k v)

theorem marcar_votos_loop_spec (m : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos m p atts idx
    ⦃ ⇓ r => ⌜ (r.claves = m.claves ∧
                 r.valores.val.length = m.valores.val.length) ∧
                ∀ c, VotosAcotados c m → VotosAcotados c r ⌝ ⦄ :=
  total_con (marcar_votos_total m p atts idx) (marcar_votos_acotados_spec m p atts idx)

theorem sin_loop_spec' (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin m k
    ⦃ ⇓ r => ⌜ (r.claves.val.length ≤ m.claves.val.length ∧
                 r.valores.val.length ≤ m.claves.val.length) ∧
                ∀ c, VotosAcotados c m → VotosAcotados c r ⌝ ⦄ :=
  total_con (sin_total m k) (sin_acotados_spec m k)

theorem try_finalize_loop_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ ⇓ r => ⌜ (r.1.justified_slots.bits.val.length ≤
                   state.justified_slots.bits.val.length ∧
                 ∀ c, j.claves.val.length ≤ c → j.valores.val.length ≤ c →
                   r.2.claves.val.length ≤ c ∧ r.2.valores.val.length ≤ c) ∧
                ∀ c, VotosAcotados c j → VotosAcotados c r.2 ⌝ ⦄ :=
  total_con (try_finalize_tam_spec state source target j rts horden hcap)
    (try_finalize_acotados_spec state source target j rts)

section
attribute [local spec] is_none_spec dato_en_total bits_en_uno_total
  is_valid_vote_loop_spec primer_bit_total votos_vacios_total
  poner_si_falta_loop_spec marcar_votos_loop_spec cuenta_votos_total
  set_justified_dado div_ceil_total sin_loop_spec' try_finalize_loop_spec

set_option maxHeartbeats 0 in
/-- El loop de attestations termina y no entra en panico. -/
theorem process_attestations_loop_total
    (s0 : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (vc n : Std.Usize) (j0 : mapa.MapaVotos) (rts : MapaSlots) (C : Nat)
    (hvc : vc.val ≤ 4096)
    (hcap : s0.justified_slots.bits.val.length ≤ 262144)
    (hj : VotosAcotados vc.val j0)
    (hc1 : j0.claves.val.length ≤ C) (hc2 : j0.valores.val.length ≤ C)
    (hC : C + n.val < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      atts vc 0#u64 j0 rts core.option.Option.None
    ⦃ ⇓ r => ⌜ VotosAcotados vc.val r.2.2.1 ∧
                r.2.2.1.claves.val.length ≤ C + n.val ⌝ ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.2.1.val ≤ x.1.start.val ∧
       x.2.1.justified_slots.bits.val.length ≤ 262144 ∧
       VotosAcotados vc.val x.2.2.2.1 ∧
       x.2.2.2.1.claves.val.length ≤ C + x.1.start.val ∧
       x.2.2.2.1.valores.val.length ≤ C + x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp, hcap, hj, by simpa using hc1, by simpa using hc2⟩
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hap, hcap', hjj, hk1, hk2⟩ := hinv
    simp only at hend hle hap hcap' hjj hk1 hk2
    subst hend
    have hmax : (1073741824 : Nat) ≤ Usize.max := by scalar_tac
    have h3 : (3#usize).val = 3 := by simp
    have h2 : (2#usize).val = 2 := by simp
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    all_goals first
      | omega
      | grind [VotosAcotados]
      | (scalar_tac_preprocess; grind [VotosAcotados])
      | (exfalso; scalar_tac_preprocess; grind [VotosAcotados])
      | scalar_tac
      | (exfalso; scalar_tac)
end

/-- El mismo, sin la cota `C` suelta: la toma del mapa inicial. -/
theorem process_attestations_loop_spec
    (s0 : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (vc n : Std.Usize) (j0 : mapa.MapaVotos) (rts : MapaSlots)
    (hvc : vc.val ≤ 4096)
    (hcap : s0.justified_slots.bits.val.length ≤ 262144)
    (hj : VotosAcotados vc.val j0)
    (hC : max j0.claves.val.length j0.valores.val.length + n.val < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      atts vc 0#u64 j0 rts core.option.Option.None
    ⦃ ⇓ r => ⌜ VotosAcotados vc.val r.2.2.1 ∧
                r.2.2.1.claves.val.length ≤
                  max j0.claves.val.length j0.valores.val.length + n.val ⌝ ⦄ :=
  process_attestations_loop_total s0 atts vc n j0 rts _ hvc hcap hj
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) hC

theorem time_att_total :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_attestations_processing ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

theorem inc_att_total (c : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.inc_attestations_processed c ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

theorem construir_mapa_loop_spec' (st : tipos.State) (vc : Std.Usize)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ ⇓ r => ⌜ (r.claves.val.length ≤ st.justifications_roots.items.val.length ∧
                 r.valores.val.length ≤ st.justifications_roots.items.val.length) ∧
                VotosAcotados vc.val r ⌝ ⦄ :=
  total_con (construir_mapa_total st vc hprod) (construir_mapa_acotados_spec st vc)

section
attribute [local spec] time_att_total contar_datos_total ssz_len_total bl_len_total
  hay_raiz_cero_total construir_mapa_loop_spec' construir_rts_total
  process_attestations_loop_spec serialize_justifications_total_spec
  inc_att_total

theorem process_attestations_total_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 atts.items.val.length ≤ 262144)
    (hfin : state.latest_finalized.slot.val < U64.max)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hprod : ∀ a b : Nat, a ≤ 262144 → b ≤ 4096 → a * b ≤ 1073741824 := by
    intro a b ha hb
    have := Nat.mul_le_mul ha hb
    omega
  have hp : state.justifications_roots.items.val.length *
      state.validators.items.val.length ≤ 1073741824 :=
    hprod _ _ (by omega) hval
  have hmax : (1073741824 : Nat) ≤ Usize.max := by scalar_tac
  unfold stf.process_attestations
  hax_mvcgen
  all_goals first
    | omega
    | grind [VotosAcotados]
    | (exfalso; grind [VotosAcotados])
    | scalar_tac
    | (exfalso; scalar_tac)
end

/-- `process_attestations` no entra en panico. -/
theorem process_attestations_devuelve (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 atts.items.val.length ≤ 262144)
    (hfin : state.latest_finalized.slot.val < U64.max)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ∃ r, stf.process_attestations state atts = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (process_attestations_total_spec state atts hval hraices hfin hcap)
  exact ⟨r, hr⟩

/-- Lo mismo, con las dos hipotesis sobre la ventana y la finalidad sacadas
    de los invariantes que la transicion conserva. -/
theorem process_attestations_devuelve_inv (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 atts.items.val.length ≤ 262144)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ∃ r, stf.process_attestations state atts = ok r := by
  have hcap := ventana_en_capacidad state hv hh
  have hfin : state.latest_finalized.slot.val < U64.max := by
    unfold VentanaNoPasa at hv
    have := hh.2
    scalar_tac
  exact process_attestations_devuelve state atts hval hraices hfin hcap

end NP7

/- ===========================================================================
   Teorema 21 — `process_block` y `state_transition` no entran en panico

   Son las dos ultimas de las doce funciones de `stf.rs`. Con ellas, la
   transicion de estado entera no entra en panico, bajo hipotesis escritas.

   Las dos solo encadenan funciones que ya estaban (teoremas 15 y 20). Lo
   nuevo es el pegamento: que lo que pide cada paso siga valiendo despues
   del anterior.

   - `process_slots` y `process_block_header` no tocan los validadores ni
     las raices pendientes. Con eso las hipotesis de `process_attestations`
     sobre el registro valen sobre el estado que le llega.
   - las dos conservan los invariantes de la ventana y del historial
     (teoremas 12 y 13), que es de donde `process_block_header` saca que el
     historial esta alineado y `process_attestations` saca la capacidad.

   Hipotesis del resultado final, todas escritas en el enunciado:

   - `usize` de 64 bits.
   - los dos invariantes sobre el estado de entrada: `VentanaNoPasa` y
     `HistorialAcotado`. Los dos se conservan a lo largo de la transicion.
   - a lo sumo 4096 validadores.
   - las raices pendientes del estado mas las attestations del bloque no
     pasan de 262144. Es la condicion suficiente del teorema 20.
   - `HashDevuelve`: los tres `hash_tree_root` devuelven. El hash no esta
     definido del lado de Lean (es `opaque`), asi que se pide.
   - (Hasta el 19 nov 2026 se pedia ademas que el `HashMap` y la
     comparacion de `H256` devolvieran. Las dos cosas estan demostradas
     ahora.)

   Lo que NO dice: que estas hipotesis valgan en todo estado alcanzable.
   Los dos invariantes se conservan, pero su caso inicial (el genesis) no
   esta probado aca, y la cota de raices es una condicion sobre las
   entradas. El genesis es el teorema 23; la cota como invariante, el 26.

   Controles negativos, en la bitacora: sin el invariante del historial
   queda abierta la precondicion del header; si el header no dice que deja
   el registro como estaba, quedan abiertas las dos hipotesis de
   `process_attestations` sobre validadores y raices.
   =========================================================================== -/

namespace NP8
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 NP5 NP6 NP7 MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- `process_slots` no toca los validadores ni las raices pendientes. -/
theorem process_slots_no_toca_registro
    (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, state')) :
    state'.validators = state.validators ∧
    state'.justifications_roots = state.justifications_roots := by
  unfold stf.process_slots at h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  split at h
  · simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    exact ⟨rfl, rfl⟩

section
attribute [local spec] ssz_len_modelo_spec ST3H.current_proposer_spec
  ST3H.ok_or_spec ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec
  ST7.take_modelo_spec ST7.into_inner_modelo_spec push_exacto_spec
  header_loop_largo_spec ST7.try_from_modelo_spec ST7.expect_modelo_spec
  ST3H.extend_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec ST3H.body_hash_spec ST7.from_residual_err_spec

/-- `process_block_header` no toca los validadores ni las raices pendientes. -/
theorem header_registro_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.2.validators = state.validators ∧
          r.2.justifications_roots = state.justifications_roots ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | exact ⟨rfl, rfl⟩
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
end

/-- Los tres hashes devuelven. Del lado de Lean el hash no tiene definicion:
    esta declarado `opaque` en supuestos/FunsExternal.lean, asi que esto no
    se puede probar ni refutar. Se pide. Es lo unico que se pide del hash. -/
structure HashDevuelve : Prop where
  estado : ∀ s : tipos.State,
    ∃ r, tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s = ok r
  header : ∀ h : tipos.BlockHeader,
    ∃ r, tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root h = ok r
  cuerpo : ∀ b : tipos.BlockBody,
    ∃ r, tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b = ok r

/-- `process_slots` devuelve, conserva los dos invariantes y no toca el
    registro. -/
theorem slots_transicion_spec (state : tipos.State) (t : Std.U64)
    (hd : HashDevuelve) (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ ⇓ r => ⌜ VentanaNoPasa r.2 ∧ HistorialAcotado r.2 ∧
                r.2.validators = state.validators ∧
                r.2.justifications_roots = state.justifications_roots ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := process_slots_devuelve state t (hd.estado state)
  obtain ⟨res, st'⟩ := r
  have e := process_slots_no_toca_registro state st' t res hr
  exact triple_total_of ⟨(res, st'), hr,
    slots_ventana state st' t res hv hr, slots_historial state st' t res hh hr,
    e.1, e.2⟩

/-- `process_block_header` devuelve, conserva los dos invariantes y no toca
    el registro. -/
theorem header_transicion_spec (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve) (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ ⇓ r => ⌜ VentanaNoPasa r.2 ∧ HistorialAcotado r.2 ∧
                r.2.validators = state.validators ∧
                r.2.justifications_roots = state.justifications_roots ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := process_block_header_devuelve state block h64 hh.1
    (hd.header _) (hd.cuerpo _)
  obtain ⟨res, st'⟩ := r
  have e := of_triple_mayThrow (header_registro_spec state block) hr
  exact triple_total_of ⟨(res, st'), hr,
    (header_ventana state st' block res h64 hv hr).1,
    header_historial state st' block res h64 hh hr, e.1, e.2⟩

theorem atts_transicion_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 atts.items.val.length ≤ 262144)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  devuelve_spec _
    (process_attestations_devuelve_inv state atts hval hraices hv hh)

theorem time_block_total :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_block_processing ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

theorem time_transition_total :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_state_transition ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  triple_total_of ⟨(), rfl, trivial⟩

theorem hash_estado_total (s : tipos.State) (hd : HashDevuelve) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := devuelve_spec _ (hd.estado s)

section
attribute [local spec] time_block_total header_transicion_spec
  atts_transicion_spec branch_total from_residual_total

theorem process_block_total_spec (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 block.body.attestations.items.val.length ≤ 262144)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | assumption
    | grind
    | (simp_all; done)
end

section
attribute [local spec] time_transition_total slots_transicion_spec
  process_block_total_spec hash_estado_total ne_default_total branch_total
  from_residual_total

theorem state_transition_total_spec (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 block.body.attestations.items.val.length ≤ 262144)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | assumption
    | grind
    | (simp_all; done)
end

/-- `process_block` no entra en panico. -/
theorem process_block_devuelve (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 block.body.attestations.items.val.length ≤ 262144)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ∃ r, stf.process_block state block = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (process_block_total_spec state block h64 hd hval hraices hv hh)
  exact ⟨r, hr⟩

/-- La transicion de estado entera no entra en panico. -/
theorem state_transition_devuelve (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hraices : state.justifications_roots.items.val.length +
                 block.body.attestations.items.val.length ≤ 262144)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state) :
    ∃ r, stf.state_transition state block = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (state_transition_total_spec state block h64 hd hval hraices hv hh)
  exact ⟨r, hr⟩

end NP8
