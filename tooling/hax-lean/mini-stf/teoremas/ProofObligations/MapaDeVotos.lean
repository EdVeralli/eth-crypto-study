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
import MiniStf.Verification.ProofObligations.TerminacionPiezas

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 17 — el mapa de votos que arma `process_attestations` cumple la
   hipotesis de `serialize_justifications` sobre las listas de votos

   El teorema 16 pide que ninguna lista de votos sea mas larga que
   `validator_count`. Aca se prueba que eso se cumple solo en el lugar donde
   la funcion se llama de verdad:

   - `construir_mapa_de_votos` arma cada lista con `votos_del_segmento`, que
     devuelve exactamente `validator_count` votos, y la guarda con `poner`
     (desde el 20 nov 2026; antes era `poner_si_falta`), que la agrega o
     reemplaza con ella la que habia.
   - en el loop de attestations, lo unico que agrega una lista es
     `poner_si_falta`, con `votos_vacios(validator_count)`. `marcar_votos`
     cambia bits, no largos. `sin` y `try_finalize` (por `filtrado`) solo
     pasan al mapa nuevo listas que ya estaban, o las sacan.

   La cota se lleva como invariante del loop (`VotosAcotados`). Los lemas de
   cada operacion dicen "para toda cota `c`, si valia antes vale despues",
   que es la forma que `hax_mvcgen` acepta: un lema `@[spec]` no puede tener
   una variable libre que no este en el programa.

   Son resultados parciales ("si devuelve"), como los de los teoremas 6 a 8.
   Alcanza: se usan para descargar una hipotesis, no para afirmar que el loop
   termina.

   Lo que NO descarga: que el mapa tenga a lo sumo 262144 raices. El loop
   puede agregar una raiz por attestation, asi que la cota facil es
   "raices del estado + attestations", que no alcanza. La cota de verdad
   pide un invariante mas hondo: que las raices del mapa son todas distintas
   y estan en el historial. Aca queda escrita como hipotesis; ese invariante
   es el teorema 26.
   =========================================================================== -/

namespace MV
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Ninguna lista de votos del mapa es mas larga que `c`. -/
def VotosAcotados (c : Nat) (m : mapa.MapaVotos) : Prop :=
  ∀ v ∈ m.valores.val, v.val.length ≤ c

theorem iter_next_spec {T : Type} (it : core.slice.iter.Iter T) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ x, r.1 = some x → r.2.val.length + 1 ≤ it.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next at hr
    simp [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove] at hr
    by_cases h0 : Slice.len it = 0#usize
    · simp [h0] at hr
      subst hr
      intro x hx
      cases hx
    · by_cases h : 0 < it.val.length
      · simp [h0, h] at hr
        subst hr
        intro x _
        simp
        omega
      · simp [h0, h] at hr)

theorem seq_push_largo_spec {T : Type} (s : rust_primitives.sequence.Seq T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ rust_primitives.sequence.seq_push s x
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.length = s.val.length + 1 ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold rust_primitives.sequence.seq_push at hr
    dsimp only at hr
    split at hr
    · simp only [RustM.ok.injEq] at hr
      subst hr
      simp
    · cases hr)

theorem push_largo_spec {T : Type} (v : alloc.vec.Vec T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = v.val ++ [x] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold alloc.vec.Vec.push at hr
    obtain ⟨s, hs, hr⟩ := bind_da_ok hr
    simp only [RustM.ok.injEq] at hr
    subst hr
    unfold rust_primitives.sequence.seq_push at hs
    dsimp only at hs
    split at hs
    · simp only [RustM.ok.injEq] at hs
      subst hs
      rfl
    · cases hs)

/-- `get_mut` por indice, con contenido: lo que se lee, y que lo que se
    escribe de vuelta solo cambia esa posicion. -/
theorem slice_get_mut_contenido {T : Type} (s : Slice T) (i : Std.Usize) :
    ∃ r, core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
        = ok r ∧
      r.1 = s.val[i.val]? ∧
      (∀ o, (r.2 o).val.length = s.val.length) ∧
      ∀ o, ∀ y ∈ (r.2 o).val, y ∈ s.val ∨ o = some y := by
  obtain ⟨r0, hr0, hlen0⟩ := slice_get_mut_eq s i
  suffices h : ∃ r, core.slice.Slice.get_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i = ok r ∧
      r.1 = s.val[i.val]? ∧ ∀ o, ∀ y ∈ (r.2 o).val, y ∈ s.val ∨ o = some y by
    obtain ⟨r, hr, h1, h2⟩ := h
    rw [hr0] at hr
    simp only [RustM.ok.injEq] at hr
    subst hr
    exact ⟨r0, hr0, h1, hlen0, h2⟩
  simp [core.slice.Slice.get_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize]
    intro o y hy
    rcases List.mem_or_eq_of_mem_set hy with h1 | h1
    · exact Or.inl h1
    · cases o with
      | none =>
        left
        simp at h1
        rw [h1]
        exact List.getElem_mem _
      | some t =>
        right
        simp at h1
        rw [h1]
  · simp [h]
    intro o y hy
    exact Or.inl hy

theorem slice_get_mut_contenido_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ r.1 = s.val[i.val]? ∧
        (∀ o, (r.2 o).val.length = s.val.length) ∧
        ∀ o, ∀ y ∈ (r.2 o).val, y ∈ s.val ∨ o = some y ⌝ ⦄ :=
  triple_total_of (slice_get_mut_contenido s i)

theorem bool_clone_spec (b : Bool) :
    ⦃ ⌜ True ⌝ ⦄ core.Bool.Insts.CoreCloneClone.clone b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] iter_next_spec seq_push_largo_spec bool_clone_spec

theorem clone_loop_largo_spec (it : core.slice.iter.Iter Bool)
    (nv : rust_primitives.sequence.Seq Bool) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreCloneClone.clone_loop core.Bool.Insts.CoreCloneClone it nv
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.length ≤ nv.val.length + it.val.length ⌝) ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.slice.iter.Iter Bool) × (rust_primitives.sequence.Seq Bool) =>
       x.2.val.length + x.1.val.length ≤ nv.val.length + it.val.length)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact Nat.le_refl _
  · intro x hinv
    obtain ⟨it1, nv1⟩ := x
    simp only at hinv
    unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- se termino el iterador.
    · show nv1.val.length ≤ nv.val.length + it.val.length
      omega
    -- se copio un elemento: el destino crece uno y el iterador baja uno.
    · rename_i r b hb hnext c ext hext
      have h1 := hnext b hb
      have h2 : ext.length = nv1.val.length + 1 := by simp [ext]
      omega
end

theorem seq_empty_spec (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ rust_primitives.sequence.seq_empty T
    ⦃ ⇓ r => ⌜ r.val.length = 0 ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨Slice.new T, ?_, rfl⟩
    simp [rust_primitives.sequence.seq_empty])

theorem slice_iter_spec {T : Type} (s : Slice T) :
    ⦃ ⌜ True ⌝ ⦄ core.slice.Slice.iter s ⦃ ⇓ r => ⌜ r.val = s.val ⌝ ⦄ :=
  triple_total_of (by
    simp [core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice])

section
attribute [local spec] seq_empty_spec vec_deref_total slice_iter_spec
  clone_loop_largo_spec

/-- Copiar una lista de votos no la alarga. -/
theorem clone_largo_spec (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreCloneClone.clone core.Bool.Insts.CoreCloneClone v
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.length ≤ v.val.length ⌝) ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  hax_mvcgen
  rename_i e he s hs it hit r hr
  rw [hit, hs] at hr
  omega
end

section
attribute [local spec] vec_deref_total slice_get_total vec_new_total
  clone_largo_spec

/-- Los votos que devuelve `votos` no son mas largos que los del mapa. -/
theorem votos_acotados_spec (m : mapa.MapaVotos) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votos m i
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → r.val.length ≤ c ⌝) ⦄ := by
  unfold mapa.MapaVotos.votos
  hax_mvcgen
  -- no hay entrada `i`: una lista vacia.
  · omega
  -- la copia de una lista del mapa.
  · rename_i s hs o v ho hget r hr c hc
    have hmem : v ∈ m.valores.val := by
      rw [← hs]
      exact List.mem_of_getElem? hget.symm
    have := hc v hmem
    omega
end

section
attribute [local spec] vec_deref_mut_total slice_get_mut_contenido_spec

/-- `votar` no alarga ninguna lista de votos. -/
theorem votar_acotados_spec (m : mapa.MapaVotos) (p j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votar m p j
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → VotosAcotados c r ⌝) ⦄ := by
  unfold mapa.MapaVotos.votar
  hax_mvcgen
  -- 1. No hay entrada `p`: no cambia nada.
  · rename_i a ha b hbx hb c hc
    intro y hy
    simp only at hy
    rw [ha.2] at hy
    rcases hb.2.2 _ y hy with h | h
    · rw [ha.1] at h
      exact hc y h
    · cases h
  -- 2. Hay entrada pero no posicion `j`: la lista vuelve igual de larga.
  · rename_i a ha b v hbv hb e he f hfx hf c hc
    intro y hy
    simp only at hy
    rw [ha.2] at hy
    have hmem : v ∈ m.valores.val := by
      rw [← ha.1]
      exact List.mem_of_getElem? (hb.1.symm.trans hbv)
    rcases hb.2.2 _ y hy with h | h
    · rw [ha.1] at h
      exact hc y h
    · cases h
      rw [he.2, hf.2.1, he.1]
      exact hc v hmem
  -- 3. Se marca el voto: la lista vuelve igual de larga.
  · rename_i a ha b v hbv hb e he f w hfx hf c hc
    intro y hy
    simp only at hy
    rw [ha.2] at hy
    have hmem : v ∈ m.valores.val := by
      rw [← ha.1]
      exact List.mem_of_getElem? (hb.1.symm.trans hbv)
    rcases hb.2.2 _ y hy with h | h
    · rw [ha.1] at h
      exact hc y h
    · cases h
      rw [he.2, hf.2.1, he.1]
      exact hc v hmem
end

theorem push_numerico_spec {T : Type} (v : alloc.vec.Vec T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.length = v.val.length + 1 ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    have h := of_triple_mayThrow (push_largo_spec v x) hr
    rw [h]
    simp)

section
attribute [local spec] posicion_loop_total push_largo_spec vec_len_total

/-- `poner_si_falta` agrega a lo sumo una lista, la que le pasan. -/
theorem poner_si_falta_acotados_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_si_falta m k v
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → v.val.length ≤ c → VotosAcotados c r.2 ⌝) ⦄ := by
  unfold mapa.MapaVotos.poner_si_falta
  hax_mvcgen
  -- no estaba: se agrega la lista que pasaron.
  · rename_i o ho cl hcl vl hvl n hn p hp hp1 c hc hv
    intro y hy
    simp only at hy
    rw [hvl] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hc y h
    · simp at h
      rw [h]
      exact hv
  -- ya estaba: no se toca.
  · assumption
end

section
attribute [local spec] posicion_loop_total push_largo_spec vec_deref_mut_total
  slice_get_mut_contenido_spec

/-- `poner` agrega la lista que le pasan, o reemplaza una del mapa por ella. -/
theorem poner_acotados_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner m k v
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → v.val.length ≤ c → VotosAcotados c r ⌝) ⦄ := by
  unfold mapa.MapaVotos.poner
  hax_mvcgen
  -- 1. No estaba: se agrega la lista que pasaron.
  · rename_i o ho cl hcl vl hvl c hc hv
    intro y hy
    simp only at hy
    rw [hvl] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hc y h
    · simp at h
      rw [h]
      exact hv
  -- 2. Estaba la clave pero no hay lista en esa posicion: no cambia nada.
  · rename_i o p hp d hd g hgx hg c hc hv
    intro y hy
    simp only at hy
    rw [hd.2] at hy
    rcases hg.2.2 _ y hy with h | h
    · rw [hd.1] at h
      exact hc y h
    · cases h
  -- 3. Estaba: su lista se reemplaza por la que pasaron.
  · rename_i o p hp d hd g w hgx hg c hc hv
    intro y hy
    simp only at hy
    rw [hd.2] at hy
    rcases hg.2.2 _ y hy with h | h
    · rw [hd.1] at h
      exact hc y h
    · cases h
      exact hv
end

/-- Agregar al final una lista acotada conserva la cota. -/
theorem acotados_push (c : Nat) (m : mapa.MapaVotos)
    (cl' : alloc.vec.Vec tipos.H256) (vl' : alloc.vec.Vec (alloc.vec.Vec Bool))
    (w : alloc.vec.Vec Bool)
    (hm : VotosAcotados c m) (hw : w.val.length ≤ c)
    (h : vl'.val = m.valores.val ++ [w]) :
    VotosAcotados c { claves := cl', valores := vl' } := by
  intro y hy
  simp only at hy
  rw [h] at hy
  rcases List.mem_append.mp hy with h1 | h1
  · exact hm y h1
  · simp at h1
    rw [h1]
    exact hw

theorem acotados_vacio (c : Nat) (m : mapa.MapaVotos)
    (h : m.valores.val = []) : VotosAcotados c m := by
  intro y hy
  rw [h] at hy
  cases hy

theorem nuevo_spec :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.nuevo
    ⦃ PostCond.mayThrow (fun r => ⌜ r.valores.val = [] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold mapa.MapaVotos.nuevo at hr
    simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty] at hr
    subst hr
    rfl)

section
attribute [local spec] push_numerico_spec vec_new_total

/-- El loop de `votos_vacios` agrega un voto por cada vuelta. -/
theorem votos_vacios_loop_spec (a b : Std.Usize) (v0 : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_vacios_loop { start := a, «end» := b } v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.length = v0.val.length + (b.val - a.val) ⌝) ⦄ := by
  unfold stf.votos_vacios_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = b ∧
       x.2.val.length + (b.val - x.1.start.val) = v0.val.length + (b.val - a.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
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
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    · omega
    · show v.val.length = v0.val.length + (hasta.val - a.val)
      omega

theorem votos_vacios_largo_spec (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_vacios n
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.length = n.val ⌝) ⦄ := by
  unfold stf.votos_vacios
  hax_mvcgen [votos_vacios_loop_spec]
  rename_i r hr r2 hr2
  simp at hr2
  omega
end

section
attribute [local spec] push_numerico_spec vec_new_total bl_get_total
  opt_eq_true_total

/-- El loop de `votos_del_segmento` agrega un voto por cada vuelta. -/
theorem segmento_loop_spec (a b : Std.Usize) (st : tipos.State)
    (v0 : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_del_segmento_loop { start := a, «end» := b } st v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.length = v0.val.length + (b.val - a.val) ⌝) ⦄ := by
  unfold stf.votos_del_segmento_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = b ∧
       x.2.val.length + (b.val - x.1.start.val) = v0.val.length + (b.val - a.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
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
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    · omega
    · show v.val.length = v0.val.length + (hasta.val - a.val)
      omega

/-- El segmento de votos de una raiz mide `validator_count`. -/
theorem votos_del_segmento_largo_spec (st : tipos.State) (i vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_del_segmento st i vc
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.length = vc.val ⌝) ⦄ := by
  unfold stf.votos_del_segmento
  hax_mvcgen [segmento_loop_spec]
  rename_i r0 h0 i1 hi1 i2 hi2 i3 hi3 r hr
  simp at hi2
  rw [hi3, hi2, hi1, h0] at hr
  rw [hr, Nat.add_mul, Nat.one_mul]
  omega
end

/-- Sacarle a un mapa los votos de una entrada no rompe la cota: la lista que
    sale la cumplia, y la vacia que queda tambien. -/
theorem tomado_acotado (c : Nat) (m m' : mapa.MapaVotos) (i : Nat)
    (w : alloc.vec.Vec Bool) (hm : VotosAcotados c m)
    (hw : w.val = ((m.valores.val[i]?).map (·.val)).getD [])
    (hv : m'.valores.val.map (·.val) = (m.valores.val.map (·.val)).set i []) :
    w.val.length ≤ c ∧ VotosAcotados c m' := by
  constructor
  · rw [hw]
    cases h : m.valores.val[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      exact hm v (List.mem_of_getElem? h)
  · intro v hv'
    have h1 : v.val ∈ m'.valores.val.map (·.val) := List.mem_map_of_mem hv'
    rw [hv] at h1
    rcases List.mem_or_eq_of_mem_set h1 with h2 | h2
    · obtain ⟨u, hu, e⟩ := List.mem_map.mp h2
      rw [← e]
      exact hm u hu
    · rw [h2]
      simp

section
attribute [local spec] clave_total ne_default_total push_largo_spec
  tomar_votos_total

/-- El loop de `sin` solo agrega listas que ya estaban. -/
theorem sin_loop_spec (it : core.ops.range.Range Std.Usize)
    (s : mapa.MapaVotos) (k : tipos.H256) (m0 : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin_loop it s k m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c s → VotosAcotados c m0 → VotosAcotados c r ⌝) ⦄ := by
  unfold mapa.MapaVotos.sin_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       ∀ c, VotosAcotados c s → VotosAcotados c m0 →
         VotosAcotados c x.2.1 ∧ VotosAcotados c x.2.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro c h1 h2
    exact ⟨h1, h2⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold mapa.MapaVotos.sin_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.mayThrow]
    -- 1. Se agrega la entrada: sus votos salen del mapa viejo, que queda con
    --    una lista vacia en ese lugar.
    · rename_i hlt j hj c0 b hb cl2 hcl2 tv htv vl2 hvl2
      intro c h1 h2
      obtain ⟨hs1, hm⟩ := hinv c h1 h2
      obtain ⟨-, hw, hv⟩ := htv
      obtain ⟨hwc, hs2⟩ := tomado_acotado c s1 tv.2 desde.val tv.1 hs1 hw hv
      exact ⟨hs2, acotados_push c m cl2 vl2 tv.1 hm hwc hvl2⟩
    -- 2. Se termino el rango.
    · show ∀ c, VotosAcotados c s → VotosAcotados c m0 → VotosAcotados c m
      intro c h1 h2
      exact (hinv c h1 h2).2
end

section
attribute [local spec] nuevo_spec vec_len_total sin_loop_spec

/-- `sin` no alarga ninguna lista de votos. -/
theorem sin_acotados_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin m k
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → VotosAcotados c r ⌝) ⦄ := by
  unfold mapa.MapaVotos.sin
  hax_mvcgen
  rename_i n hn i hi r hr c hc
  exact hr c hc (acotados_vacio c n hn)
end

theorem bandera_spec (v : Slice Bool) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.bandera v i
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] bandera_spec clave_total push_largo_spec
  tomar_votos_total

/-- El loop de `filtrado` solo agrega listas que ya estaban. -/
theorem filtrado_loop_spec (it : core.ops.range.Range Std.Usize)
    (s : mapa.MapaVotos) (cons : Slice Bool) (m0 : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado_loop it s cons m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c s → VotosAcotados c m0 → VotosAcotados c r ⌝) ⦄ := by
  unfold mapa.MapaVotos.filtrado_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       ∀ c, VotosAcotados c s → VotosAcotados c m0 →
         VotosAcotados c x.2.1 ∧ VotosAcotados c x.2.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro c h1 h2
    exact ⟨h1, h2⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold mapa.MapaVotos.filtrado_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.mayThrow]
    -- 1. Se agrega la entrada: sus votos salen del mapa viejo, que queda con
    --    una lista vacia en ese lugar.
    · rename_i hlt j hj b hb c0 cl2 hcl2 tv htv vl2 hvl2
      intro c h1 h2
      obtain ⟨hs1, hm⟩ := hinv c h1 h2
      obtain ⟨-, hw, hv⟩ := htv
      obtain ⟨hwc, hs2⟩ := tomado_acotado c s1 tv.2 desde.val tv.1 hs1 hw hv
      exact ⟨hs2, acotados_push c m cl2 vl2 tv.1 hm hwc hvl2⟩
    -- 2. Se termino el rango.
    · show ∀ c, VotosAcotados c s → VotosAcotados c m0 → VotosAcotados c m
      intro c h1 h2
      exact (hinv c h1 h2).2
end

section
attribute [local spec] nuevo_spec vec_len_total filtrado_loop_spec

/-- `filtrado` no alarga ninguna lista de votos. -/
theorem filtrado_acotados_spec (m : mapa.MapaVotos) (cons : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m cons
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → VotosAcotados c r ⌝) ⦄ := by
  unfold mapa.MapaVotos.filtrado
  hax_mvcgen
  rename_i n hn i hi r hr c hc
  exact hr c hc (acotados_vacio c n hn)
end

theorem bit_en_trivial_spec
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bit_en a i j
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem bits_largo_trivial_spec
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bits_largo_en a i
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] bit_en_trivial_spec votar_acotados_spec

theorem marcar_votos_loop_spec (it : core.ops.range.Range Std.Usize)
    (m0 : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos_loop it m0 p atts idx
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m0 → VotosAcotados c r ⌝) ⦄ := by
  unfold stf.marcar_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       ∀ c, VotosAcotados c m0 → VotosAcotados c x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro c h
    exact h
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.marcar_votos_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.mayThrow]
    rename_i hlt s hs b hb r hr
    intro c hc
    exact hr c (hinv c hc)
end

section
attribute [local spec] bits_largo_trivial_spec marcar_votos_loop_spec

/-- `marcar_votos` no alarga ninguna lista de votos. -/
theorem marcar_votos_acotados_spec (m : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos m p atts idx
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → VotosAcotados c r ⌝) ⦄ := by
  unfold stf.marcar_votos
  hax_mvcgen
end

theorem shift_trivial_spec (b : ssz.SszBitlist 262144#usize) (d : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.shift_window b d
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem suma_u64_cualquiera_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add a b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_acotados_spec shift_trivial_spec
  suma_u64_cualquiera_spec ST3H.a_usize_spec

/-- `try_finalize` no alarga ninguna lista de votos: o deja el mapa como
    estaba, o lo filtra. -/
theorem try_finalize_acotados_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c j → VotosAcotados c r.2 ⌝) ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  -- el source no avanza, o hay un slot justificable en el medio: el mapa
  -- queda como estaba. Si se finaliza, es el `filtrado`.
  all_goals first
    | assumption
    | exact fun _ h => h
    | trivial
end

theorem raiz_just_trivial_spec (r : ssz.SszList tipos.H256 262144#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raiz_justificacion_en r i
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] raiz_just_trivial_spec votos_del_segmento_largo_spec
  poner_acotados_spec

theorem construir_mapa_buscando_loop_spec (it : core.ops.range.Range Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_buscando_loop it sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ VotosAcotados vc.val m0 → VotosAcotados vc.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_buscando_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       VotosAcotados vc.val m0 → VotosAcotados vc.val x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro h
    exact h
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.construir_mapa_buscando_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.mayThrow]
    rename_i hlt s hs r v hv p hp
    intro h0
    exact hp vc.val (hinv h0) (by omega)
end

section
attribute [local spec] nuevo_spec ssz_len_spec construir_mapa_buscando_loop_spec

/-- El mapa que arma `construir_mapa_buscando` tiene todas sus listas de
    votos del largo `validator_count`, o menos. -/
theorem construir_mapa_buscando_acotados_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_buscando st vc
    ⦃ PostCond.mayThrow (fun r => ⌜ VotosAcotados vc.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_buscando
  hax_mvcgen
  rename_i n hn i r hr
  exact hr (acotados_vacio _ n hn)
end

/-- `agregar` pone la clave y la lista al final, y nada mas. -/
theorem agregar_eq (m : mapa.MapaVotos) (k : tipos.H256) (v : alloc.vec.Vec Bool)
    (r : mapa.MapaVotos) (h : mapa.MapaVotos.agregar m k v = ok r) :
    r.claves.val = m.claves.val ++ [k] ∧ r.valores.val = m.valores.val ++ [v] := by
  unfold mapa.MapaVotos.agregar at h
  obtain ⟨v1, h1, h⟩ := bind_da_ok h
  obtain ⟨v2, h2, h⟩ := bind_da_ok h
  simp only [RustM.ok.injEq] at h
  subst h
  exact ⟨of_triple_mayThrow (MV.push_largo_spec _ _) h1,
         of_triple_mayThrow (MV.push_largo_spec _ _) h2⟩

/-- `agregar` suma al mapa la lista que le pasan, y ninguna otra. -/
theorem agregar_acotados_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.agregar m k v
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → v.val.length ≤ c → VotosAcotados c r ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr c hc hv y hy => by
    rw [(agregar_eq m k v r hr).2] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hc y h
    · simp at h
      rw [h]
      exact hv)

section
attribute [local spec] raiz_just_trivial_spec votos_del_segmento_largo_spec
  agregar_acotados_spec

theorem construir_mapa_directo_loop_spec (it : core.ops.range.Range Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_directo_loop it sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ VotosAcotados vc.val m0 → VotosAcotados vc.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_directo_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       VotosAcotados vc.val m0 → VotosAcotados vc.val x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro h
    exact h
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.construir_mapa_directo_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.mayThrow]
    rename_i hlt s hs r v hv p hp
    intro h0
    exact hp vc.val (hinv h0) (by omega)
end

section
attribute [local spec] nuevo_spec ssz_len_spec construir_mapa_directo_loop_spec

theorem construir_mapa_directo_acotados_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_directo st vc
    ⦃ PostCond.mayThrow (fun r => ⌜ VotosAcotados vc.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_directo
  hax_mvcgen
  rename_i n hn i r hr
  exact hr (acotados_vacio _ n hn)
end

/- --------------------------------------------------------------------
   Teorema 66, primera parte: `poner_al_final` y el camino que arma el mapa
   desde un orden. El teorema entero esta descripto mas abajo, en NP6.
   -------------------------------------------------------------------- -/

theorem clave_menor_que_eq (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256) :
    mapa.MapaVotos.clave_menor_que m p k =
      (match m.claves.val[p.val]? with
       | none => ok false
       | some c =>
         core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 c k) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq m.claves
  unfold mapa.MapaVotos.clave_menor_que
  rw [bind_de_ok hs, bind_de_ok (slice_get_eq s p), hv]
  cases m.claves.val[p.val]? with
  | none => rfl
  | some c =>
    obtain ⟨o, ho⟩ := h256_cmp_devuelve c k
    show core.Shared1A.Insts.CoreCmpPartialOrdShared0B.lt
      tipos.H256.Insts.CoreCmpPartialOrdH256 c k = _
    unfold core.Shared1A.Insts.CoreCmpPartialOrdShared0B.lt
      core.cmp.PartialOrd.lt.default
    show (do
      let o ← tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp c k
      _) = (do
      let o ← tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp c k
      _)
    unfold tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp
    rw [ho]
    cases o <;> rfl

/-- Lo que responde `clave_menor_que`: si en `p` hay una clave, lo que dice
    `<` de ella y `k`; si no hay, `false`. -/
theorem clave_menor_que_total (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.clave_menor_que m p k
    ⦃ ⇓ r => ⌜ (∀ c, m.claves.val[p.val]? = some c →
                  core.cmp.PartialOrd.lt.default
                    tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok r) ∧
                (m.claves.val[p.val]? = none → r = false) ⌝ ⦄ := by
  rw [clave_menor_que_eq]
  cases h : m.claves.val[p.val]? with
  | none =>
    refine triple_total_of ⟨false, rfl, ?_, fun _ => rfl⟩
    intro c hc
    cases hc
  | some c =>
    obtain ⟨b, hb, -⟩ := of_triple_total (lt_default_total c k)
    refine triple_total_of ⟨b, hb, ?_, ?_⟩
    · intro c' hc'
      cases hc'
      exact hb
    · intro hn
      cases hn

theorem clave_es_trivial_spec (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.clave_es m p k
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

/-- Si el mapa no esta vacio y `clave_menor_que` de su ultima posicion dijo
    que no, hay una ultima clave y no es menor que `k`. -/
theorem ultima_no_menor (m : mapa.MapaVotos) (k : tipos.H256) (n i : Std.Usize)
    (b : Bool) (hn0 : ¬ n = 0#usize) (hn : n.val = m.claves.val.length)
    (hi : i.val = n.val - (1#usize).val) (hb : ¬ b = true)
    (hbs : (∀ c, m.claves.val[i.val]? = some c →
              core.cmp.PartialOrd.lt.default
                tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok b) ∧
           (m.claves.val[i.val]? = none → b = false)) :
    ∃ c, m.claves.val[m.claves.val.length - 1]? = some c ∧
      core.cmp.PartialOrd.lt.default
        tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok false := by
  have hil : i.val = m.claves.val.length - 1 := by scalar_tac
  have hlt : m.claves.val.length - 1 < m.claves.val.length := by scalar_tac
  refine ⟨m.claves.val[m.claves.val.length - 1], List.getElem?_eq_getElem hlt, ?_⟩
  have h := hbs.1 _ (by rw [hil]; exact List.getElem?_eq_getElem hlt)
  have e : b = false := by cases b <;> simp_all
  rw [e] at h
  exact h

section
attribute [local spec] vec_len_total clave_menor_que_total clave_es_trivial_spec
  push_largo_spec vec_deref_mut_total slice_get_mut_contenido_spec

/-- Las dos formas en que `poner_al_final` puede dejar el mapa: con la clave
    agregada al final, si el mapa estaba vacio o su ultima clave era menor;
    o con las mismas claves y a lo sumo una lista de votos reemplazada por la
    nueva, si la ultima clave no era menor. -/
theorem poner_al_final_formas_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_al_final m k v
    ⦃ PostCond.mayThrow (fun r => ⌜
        (r.claves.val = m.claves.val ++ [k] ∧ r.valores.val = m.valores.val ++ [v] ∧
          (m.claves.val = [] ∨
            ∃ c, m.claves.val[m.claves.val.length - 1]? = some c ∧
              core.cmp.PartialOrd.lt.default
                tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok true)) ∨
        (r.claves = m.claves ∧ r.valores.val.length = m.valores.val.length ∧
          (∀ y ∈ r.valores.val, y ∈ m.valores.val ∨ y = v) ∧
          ∃ c, m.claves.val[m.claves.val.length - 1]? = some c ∧
            core.cmp.PartialOrd.lt.default
              tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok false) ⌝) ⦄ := by
  unfold mapa.MapaVotos.poner_al_final
  hax_mvcgen
  -- 1. El mapa estaba vacio: se agrega.
  · rename_i n hn0 hn cl hcl vl hvl
    left
    refine ⟨hcl, hvl, Or.inl ?_⟩
    have h0 : m.claves.val.length = 0 := by rw [← hn, hn0]; rfl
    exact List.eq_nil_of_length_eq_zero h0
  -- 2. La ultima clave es menor: se agrega.
  · rename_i n hn0 hn i hi hi1 b hb hbs cl hcl vl hvl
    left
    refine ⟨hcl, hvl, Or.inr ?_⟩
    have hil : i.val = m.claves.val.length - 1 := by scalar_tac
    have hlt : m.claves.val.length - 1 < m.claves.val.length := by scalar_tac
    refine ⟨m.claves.val[m.claves.val.length - 1], List.getElem?_eq_getElem hlt, ?_⟩
    have h := hbs.1 _ (by rw [hil]; exact List.getElem?_eq_getElem hlt)
    rw [hb] at h
    exact h
  -- 3. La ultima clave es `k` pero no hay lista en esa posicion: nada cambia.
  · rename_i n hn0 hn i hi hi1 b hb hbs b1 hb1 d hd g hgx hg
    right
    refine ⟨trivial, ?_, ?_, ultima_no_menor m k n i b hn0 hn hi hb hbs⟩
    · rw [hd.2, hg.2.1, hd.1]
    · intro y hy
      rw [hd.2] at hy
      rcases hg.2.2 _ y hy with h | h
      · left
        rw [← hd.1]
        exact h
      · cases h
  -- 4. La ultima clave es `k`: se le reemplazan los votos.
  · rename_i n hn0 hn i hi hi1 b hb hbs b1 hb1 d hd g w hgx hg
    right
    refine ⟨trivial, ?_, ?_, ultima_no_menor m k n i b hn0 hn hi hb hbs⟩
    · rw [hd.2, hg.2.1, hd.1]
    · intro y hy
      rw [hd.2] at hy
      rcases hg.2.2 _ y hy with h | h
      · left
        rw [← hd.1]
        exact h
      · right
        exact (Option.some.inj h).symm
  -- 5. La ultima clave es mayor: nada cambia.
  · rename_i n hn0 hn i hi hi1 b hb hbs b1 hb1
    right
    exact ⟨trivial, trivial, fun y hy => Or.inl hy,
      ultima_no_menor m k n i b hn0 hn hi hb hbs⟩
end

/-- `poner_al_final` suma al mapa la lista que le pasan, y ninguna otra. -/
theorem poner_al_final_acotados_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_al_final m k v
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ c, VotosAcotados c m → v.val.length ≤ c → VotosAcotados c r ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr c hc hv y hy => by
    rcases of_triple_mayThrow (poner_al_final_formas_spec m k v) hr with
      ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩
    · rw [h2] at hy
      rcases List.mem_append.mp hy with h | h
      · exact hc y h
      · simp at h
        rw [h]
        exact hv
    · rcases h3 y hy with h | h
      · exact hc y h
      · rw [h]
        exact hv)

theorem indice_en_trivial_spec (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.indice_en v i
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] indice_en_trivial_spec raiz_just_trivial_spec
  votos_del_segmento_largo_spec poner_al_final_acotados_spec

theorem construir_mapa_desde_orden_loop_spec (it : core.ops.range.Range Std.Usize)
    (st : tipos.State) (vc : Std.Usize) (orden : alloc.vec.Vec Std.Usize)
    (m0 : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_desde_orden_loop it st vc orden m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ VotosAcotados vc.val m0 → VotosAcotados vc.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_desde_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       VotosAcotados vc.val m0 → VotosAcotados vc.val x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro h
    exact h
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.construir_mapa_desde_orden_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.mayThrow]
    rename_i hlt s hs i r v hv p hp
    intro h0
    exact hp vc.val (hinv h0) (by omega)
end

section
attribute [local spec] nuevo_spec vec_len_total construir_mapa_desde_orden_loop_spec

theorem construir_mapa_desde_orden_acotados_spec (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_desde_orden st vc orden
    ⦃ PostCond.mayThrow (fun r => ⌜ VotosAcotados vc.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_desde_orden
  hax_mvcgen
  rename_i m0 hm0 n hn r hr
  exact hr (acotados_vacio _ m0 hm0)
end

/-- El mapa que arma `construir_mapa_de_votos` tiene todas sus listas de
    votos del largo `validator_count`, o menos. Por cualquiera de los tres
    caminos. -/
theorem construir_mapa_acotados_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ PostCond.mayThrow (fun r => ⌜ VotosAcotados vc.val r ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold stf.construir_mapa_de_votos at hr
    obtain ⟨b, hb, hr⟩ := bind_da_ok hr
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨o, ho, hr⟩ := bind_da_ok hr
      obtain ⟨b2, hb2, hr⟩ := bind_da_ok hr
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr
        exact of_triple_mayThrow (MV.construir_mapa_buscando_acotados_spec st vc) hr
      · simp only [↓reduceIte] at hr
        exact of_triple_mayThrow (construir_mapa_desde_orden_acotados_spec st vc o) hr
    · simp only [↓reduceIte] at hr
      exact of_triple_mayThrow (construir_mapa_directo_acotados_spec st vc) hr)

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  is_valid_vote_spec primer_bit_spec votos_vacios_largo_spec
  poner_si_falta_acotados_spec marcar_votos_acotados_spec cuenta_votos_spec
  sin_acotados_spec div_ceil_spec set_justified_spec try_finalize_acotados_spec

/-- El loop de attestations conserva la cota de las listas de votos. -/
theorem process_attestations_loop_acotados_spec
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
        ⌜ VotosAcotados validator_count.val j0 →
          VotosAcotados validator_count.val r.2.2.1 ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              VotosAcotados validator_count.val j0 →
              VotosAcotados validator_count.val x.2.2.2.1)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro h
    exact h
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
    -- Lo que queda son las vueltas que tocan el mapa: `poner_si_falta` con
    -- una lista de `validator_count` votos, `marcar_votos`, y a veces `sin`
    -- y `try_finalize`. Cada paso conserva la cota.
    all_goals (
      intro h0
      have hj := hinv h0
      grind)
end

/-- El mapa que arma `construir_mapa_de_votos` cumple la cota. -/
theorem construir_mapa_acotado (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m) :
    VotosAcotados vc.val m :=
  of_triple_mayThrow (construir_mapa_acotados_spec st vc) h

/-- El loop de attestations la conserva. -/
theorem loop_conserva_acotado (s0 : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (vc n : Std.Usize) (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (r : Acc)
    (h : stf.process_attestations_loop { start := 0#usize, «end» := n } s0
           atts vc 0#u64 j0 rts core.option.Option.None = ok r)
    (hj : VotosAcotados vc.val j0) :
    VotosAcotados vc.val r.2.2.1 :=
  of_triple_mayThrow
    (process_attestations_loop_acotados_spec s0 atts vc n j0 rts) h hj

/-- Las dos juntas, contra `serialize_justifications`: con el mapa que arma
    `process_attestations` y que deja su loop, la hipotesis sobre las listas
    de votos se cumple sola. Quedan las otras dos. -/
theorem serialize_tras_attestations_devuelve (st : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (vc n : Std.Usize) (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (r : Acc)
    (hmapa : stf.construir_mapa_de_votos st vc = ok j0)
    (hloop : stf.process_attestations_loop { start := 0#usize, «end» := n } st
               atts vc 0#u64 j0 rts core.option.Option.None = ok r)
    (hroots : r.2.2.1.claves.val.length ≤ 262144)
    (hvc : vc.val ≤ 4096) :
    ∃ s', stf.serialize_justifications r.1 r.2.2.1 vc = ok s' :=
  serialize_justifications_devuelve r.1 r.2.2.1 vc hroots hvc
    (loop_conserva_acotado st atts vc n j0 rts r hloop
      (construir_mapa_acotado st vc j0 hmapa))

end MV
