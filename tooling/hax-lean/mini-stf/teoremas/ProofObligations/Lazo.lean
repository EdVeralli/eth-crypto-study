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
import MiniStf.Verification.ProofObligations.Exactas

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 41 — que contiene el mapa de votos que se arma desde el estado

   De `construir_mapa_de_votos` habia que no repite claves y que las claves
   son raices pendientes del estado. Faltaba que hay adentro del mapa.

   Que se prueba:

   - `votos_del_segmento_exacta`: los votos que se leen para la raiz `i` son
     `segmento bits i vc`: los `vc` bits de la lista plana a partir de
     `i * vc`. Un lugar que no existe cuenta como `false`.
   - `construir_mapa_exacta`: si las raices pendientes del estado no se
     repiten y estan en orden, el mapa tiene por claves esas raices, en el
     orden del estado, y por votos, en el mismo orden, el segmento de cada
     una.
   - `construir_mapa_votos`: lo mismo entrada por entrada.
   - `construir_mapa_alcanzable`: en todo estado alcanzable desde el genesis
     las dos hipotesis sobran, porque ahi las raices pendientes no se
     repiten (`RZ.alcanzable_raices`) y estan en orden
     (`IDA.alcanzable_orden`). Esta despues del teorema 42, que es donde se
     prueba lo del orden.

   Como. Se prueba sobre el camino que agrega sin buscar, con un invariante
   que dice las dos listas del mapa despues de `i` raices. Con las raices en
   orden, `construir_mapa_de_votos` toma ese camino (teorema 63).

   Hasta el teorema 66 no hacia falta pedir el orden: los dos caminos que
   habia dejaban las claves en el orden del estado. El tercero las deja
   ordenadas por raiz. Lo que vale sin pedir el orden esta en el mismo
   teorema 66: `construir_mapa_entradas`, mas abajo en este namespace.

   Lo que NO esta: el caso con raices pendientes repetidas. Ahi gana la
   ultima aparicion (es lo que hace `poner`, igual que el `collect` del
   original), y eso no esta enunciado. Ningun estado alcanzable desde el
   genesis las tiene repetidas. Que armar el mapa y volver a serializarlo
   devuelve el estado del que se partio esta en el teorema 42.
   =========================================================================== -/

namespace SEG
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- El segmento de votos de la raiz `i` en la lista plana: `vc` bits a partir
    de `i * vc`. Un lugar que no existe cuenta como `false`. -/
def segmento (bits : List Bool) (i vc : ℕ) : List Bool :=
  (List.range vc).map (fun j => decide (bits[i * vc + j]? = some true))

section
attribute [local spec] JS.bl_get_spec JS.opt_eq_true_spec MV.push_largo_spec

theorem segmento_loop_exacta (a b : Std.Usize) (st : tipos.State)
    (v0 : alloc.vec.Vec Bool) (hab : a.val ≤ b.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_del_segmento_loop { start := a, «end» := b } st v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = v0.val ++ (List.range (b.val - a.val)).map (fun j =>
            decide (st.justifications_validators.bits.val[a.val + j]? = some true)) ⌝) ⦄ := by
  unfold stf.votos_del_segmento_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧
       x.2.val = v0.val ++ (List.range (x.1.start.val - a.val)).map (fun j =>
         decide (st.justifications_validators.bits.val[a.val + j]? = some true)))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, Nat.le_refl _, hab, by simp⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hle2, hv⟩ := hinv
    simp only at hend hle hle2 hv
    subst hend
    unfold stf.votos_del_segmento_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. un voto mas
    · rename_i hlt s hs o ho bb hbb v1 hv1
      refine ⟨by omega, by omega, ?_⟩
      have hd : s.val - a.val = (desde.val - a.val) + 1 := by omega
      have hbit : bb = decide (st.justifications_validators.bits.val[
          a.val + (desde.val - a.val)]? = some true) := by
        have e : a.val + (desde.val - a.val) = desde.val := by omega
        rw [e, ← ho]
        rcases Bool.eq_false_or_eq_true bb with hb | hb
        · rw [hb]
          exact (decide_eq_true (hbb.mp hb)).symm
        · rw [hb]
          have hno : ¬ o = some true := fun h => by
            have ht := hbb.mpr h
            rw [hb] at ht
            cases ht
          exact (decide_eq_false hno).symm
      rw [hv1, hv, hd, List.range_succ, List.map_append]
      simp [hbit]
    -- 2. se termino el rango
    · rename_i hge
      have he : hasta.val = desde.val := by omega
      rw [he]
      exact hv
end

section
attribute [local spec] vec_new_total segmento_loop_exacta

/-- `votos_del_segmento`, exacta: los `vc` bits del tramo de la raiz `i`. -/
theorem votos_del_segmento_exacta_spec (st : tipos.State) (i vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_del_segmento st i vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = segmento st.justifications_validators.bits.val i.val vc.val ⌝) ⦄ := by
  unfold stf.votos_del_segmento
  hax_mvcgen
  · rename_i v0 hv0 i1 hi1 i2 hi2 i3 hi3
    have h1 : i.val ≤ i2.val := by scalar_tac
    rw [hi1, hi3]
    exact Nat.mul_le_mul_right _ h1
  · rename_i v0 hv0 i1 hi1 i2 hi2 i3 hi3 r hr
    have e2 : i2.val = i.val + 1 := by scalar_tac
    have ed : i3.val - i1.val = vc.val := by
      rw [hi3, hi1, e2, Nat.add_mul, Nat.one_mul]
      omega
    rw [hr, ed, hi1, List.eq_nil_of_length_eq_zero hv0]
    simp [segmento]
end

/-- `votos_del_segmento`, exacta: devuelve el segmento `i` de la lista plana
    de votos del estado. -/
theorem votos_del_segmento_exacta (st : tipos.State) (i vc : Std.Usize)
    (r : alloc.vec.Vec Bool) (h : stf.votos_del_segmento st i vc = ok r) :
    r.val = segmento st.justifications_validators.bits.val i.val vc.val :=
  of_triple_mayThrow (votos_del_segmento_exacta_spec st i vc) h

theorem agregar_exacta_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.agregar m k v
    ⦃ PostCond.mayThrow (fun r => ⌜ r.claves.val = m.claves.val ++ [k] ∧
        r.valores.val = m.valores.val ++ [v] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => MV.agregar_eq m k v r hr)

section
attribute [local spec] RZ.raiz_just_contenido votos_del_segmento_exacta_spec
  agregar_exacta_spec

theorem construir_mapa_directo_loop_exacta (n : Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos)
    (hn : n.val = sl2.items.val.length)
    (hc0 : m0.claves.val = []) (hv0 : m0.valores.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_directo_loop { start := 0#usize, «end» := n }
      sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ PostCond.mayThrow (fun r => ⌜ r.claves.val = sl2.items.val ∧
        r.valores.val.map (·.val) =
          (List.range n.val).map (fun k => segmento sb1.bits.val k vc.val) ⌝) ⦄ := by
  unfold stf.construir_mapa_directo_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves.val = sl2.items.val.take x.1.start.val ∧
       x.2.valores.val.map (·.val) =
         (List.range x.1.start.val).map (fun k => segmento sb1.bits.val k vc.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [hc0], by simp [hv0]⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcl, hvl⟩ := hinv
    simp only at hend hle hcl hvl
    subst hend
    unfold stf.construir_mapa_directo_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. una vuelta: se agrega la raiz con su segmento
    · rename_i hlt s hs raiz hraiz votos hvotos m1 hm1
      obtain ⟨hk1, hw1⟩ := hm1
      have hi : desde.val < sl2.items.val.length := by omega
      have ha := List.getElem?_eq_getElem hi
      have er := hraiz _ ha
      refine ⟨by omega, ?_, ?_⟩
      · rw [hk1, hs, List.take_add_one, ha, hcl, er]
        rfl
      · rw [hw1, hs, List.range_succ, List.map_append, List.map_append, hvl]
        simp [hvotos]
    -- 2. se recorrieron todas las raices
    · rename_i hge
      show m.claves.val = sl2.items.val ∧
        m.valores.val.map (·.val) =
          (List.range hasta.val).map (fun k => segmento sb1.bits.val k vc.val)
      have he : hasta.val = desde.val := by omega
      refine ⟨?_, ?_⟩
      · rw [hcl]
        exact List.take_of_length_le (by omega)
      · rw [he]
        exact hvl
end

theorem nuevo_valores (m : mapa.MapaVotos) (h : mapa.MapaVotos.nuevo = ok m) :
    m.claves.val = [] ∧ m.valores.val = [] := by
  unfold mapa.MapaVotos.nuevo at h
  simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty] at h
  subst h
  exact ⟨rfl, rfl⟩

/-- `construir_mapa_directo`, exacta: las claves son las raices pendientes
    del estado, en el orden del estado, y los votos de la raiz `k` son el
    segmento `k` de `justifications_validators`. -/
theorem construir_mapa_directo_exacta_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_directo st vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves.val = st.justifications_roots.items.val ∧
          r.valores.val.map (·.val) =
            (List.range st.justifications_roots.items.val.length).map
              (fun k => segmento st.justifications_validators.bits.val k vc.val) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold stf.construir_mapa_directo at hr
    obtain ⟨m0, hm0, hr⟩ := bind_da_ok hr
    obtain ⟨n, hn, hr⟩ := bind_da_ok hr
    obtain ⟨e0, w0⟩ := nuevo_valores m0 hm0
    have en : n.val = st.justifications_roots.items.val.length :=
      NP4.de_total (ssz_len_total st.justifications_roots) hn
    have h := of_triple_mayThrow
      (construir_mapa_directo_loop_exacta n _ _ _ _ _ _ _ _ _ _ vc m0 en e0 w0) hr
    rw [en] at h
    exact h)

/- --------------------------------------------------------------------
   Teorema 66, cuarta parte: que contiene el mapa armado desde un orden, y
   que contiene el de `construir_mapa_de_votos` por cualquier camino.
   -------------------------------------------------------------------- -/

/-- La raiz de la posicion `i`, o la raiz cero si no hay: lo que devuelve
    `raiz_justificacion_en`. -/
def raizDe (roots : List tipos.H256) (i : ℕ) : tipos.H256 :=
  (roots[i]?).getD tipos.H256.ZERO

theorem raizDe_en (roots : List tipos.H256) (i : ℕ) (h : i < roots.length) :
    raizDe roots i = roots[i] := by
  simp [raizDe, h]

/-- Lo que contiene el mapa de votos, dicho entrada por entrada y sin
    hablar del orden de las claves: no repite claves, tiene una lista de
    votos por clave, sus claves son las raices pendientes del estado, y la
    lista de cada raiz es el segmento que le toca. -/
def Entradas (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.Nodup ∧ m.claves.val.length = m.valores.val.length ∧
  (∀ r, r ∈ m.claves.val ↔ r ∈ st.justifications_roots.items.val) ∧
  ∀ (p i : ℕ) (r : tipos.H256), m.claves.val[p]? = some r →
    st.justifications_roots.items.val[i]? = some r →
    (m.valores.val[p]?).map (·.val) =
      some (segmento st.justifications_validators.bits.val i vc)

/-- Con las claves en el orden del estado. -/
theorem entradas_de_posicional (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos)
    (hk : m.claves.val = st.justifications_roots.items.val)
    (hv : m.valores.val.map (·.val) =
      (List.range st.justifications_roots.items.val.length).map
        (fun k => segmento st.justifications_validators.bits.val k vc))
    (hnd : st.justifications_roots.items.val.Nodup) : Entradas st vc m := by
  have hl : m.valores.val.length = st.justifications_roots.items.val.length := by
    have h' := congrArg List.length hv
    simpa using h'
  refine ⟨by rw [hk]; exact hnd, by rw [hk, hl], fun r => by rw [hk], ?_⟩
  intro p i r hp hi
  rw [hk] at hp
  obtain ⟨hpl, hp1⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hil, hi1⟩ := List.getElem?_eq_some_iff.mp hi
  have e : p = i := (List.Nodup.getElem_inj_iff hnd).mp (hp1.trans hi1.symm)
  subst e
  have e2 := congrArg (fun l => l[p]?) hv
  simp only [List.getElem?_map] at e2
  rw [e2, List.getElem?_range hpl]
  rfl

/-- Una funcion inyectiva de `0..n` en `0..n` pasa por todos. -/
theorem sobre_de_inyectiva (n : ℕ) (ind : ℕ → ℕ)
    (hran : ∀ k, k < n → ind k < n)
    (hinj : ∀ k1 k2, k1 < k2 → k2 < n → ind k1 ≠ ind k2)
    (i : ℕ) (hi : i < n) : ∃ k, k < n ∧ ind k = i := by
  have hL : ((List.range n).map ind).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd hab (hinj a b h hb')
    · exact h
    · exact absurd hab.symm (hinj b a h ha')
  have hsub : (List.range n).map ind ⊆ List.range n := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hran k (List.mem_range.mp hk))
  have hperm := (hL.subperm hsub).perm_of_length_le (by simp)
  have hmem := hperm.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
  exact ⟨k, List.mem_range.mp hk, rfl⟩

/-- Con las claves en otro orden: el que da una permutacion `ind` de los
    indices. -/
theorem entradas_de_orden (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos)
    (ind : ℕ → ℕ)
    (hk : m.claves.val =
      (List.range st.justifications_roots.items.val.length).map
        (fun k => raizDe st.justifications_roots.items.val (ind k)))
    (hv : m.valores.val.map (·.val) =
      (List.range st.justifications_roots.items.val.length).map
        (fun k => segmento st.justifications_validators.bits.val (ind k) vc))
    (hran : ∀ k, k < st.justifications_roots.items.val.length →
      ind k < st.justifications_roots.items.val.length)
    (hinj : ∀ k1 k2, k1 < k2 → k2 < st.justifications_roots.items.val.length →
      ind k1 ≠ ind k2)
    (hnd : st.justifications_roots.items.val.Nodup) : Entradas st vc m := by
  have hl : m.valores.val.length = st.justifications_roots.items.val.length := by
    have h' := congrArg List.length hv
    simpa using h'
  have hlk : m.claves.val.length = st.justifications_roots.items.val.length := by
    rw [hk]
    simp
  have hclave : ∀ p r, m.claves.val[p]? = some r →
      p < st.justifications_roots.items.val.length ∧
      st.justifications_roots.items.val[ind p]? = some r := by
    intro p r hp
    have hpl : p < st.justifications_roots.items.val.length := by
      rw [← hlk]
      exact (List.getElem?_eq_some_iff.mp hp).1
    refine ⟨hpl, ?_⟩
    rw [hk, List.getElem?_map, List.getElem?_range hpl] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    rw [← hp, raizDe_en _ _ (hran p hpl)]
    exact List.getElem?_eq_getElem (hran p hpl)
  refine ⟨?_, by rw [hlk, hl], ?_, ?_⟩
  · rw [hk]
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    rw [raizDe_en _ _ (hran a ha'), raizDe_en _ _ (hran b hb')] at hab
    have e := (List.Nodup.getElem_inj_iff hnd).mp hab
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd e (hinj a b h hb')
    · exact h
    · exact absurd e.symm (hinj b a h ha')
  · intro r
    constructor
    · intro hr
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hr
      exact List.mem_of_getElem? (hclave p r hp).2
    · intro hr
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      obtain ⟨hil, hi1⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨k, hkn, hki⟩ := sobre_de_inyectiva _ ind hran hinj i hil
      rw [hk]
      refine List.mem_map.mpr ⟨k, List.mem_range.mpr hkn, ?_⟩
      rw [hki, raizDe_en _ _ hil]
      exact hi1
  · intro p i r hp hi
    obtain ⟨hpl, hp2⟩ := hclave p r hp
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hp2
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hi
    have e : ind p = i := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
    have e3 := congrArg (fun l => l[p]?) hv
    simp only [List.getElem?_map] at e3
    rw [e3, List.getElem?_range hpl, ← e]
    rfl

/-- Si el orden esta bien y las raices no se repiten, recorridas en ese
    orden cada raiz es menor que la que le sigue. -/
theorem orden_estricto (roots : List tipos.H256) (o : List Std.Usize)
    (hb : NP6.OrdenBien roots o) (hnd : roots.Nodup) :
    ∀ k, 1 ≤ k → k < roots.length →
      ORD.Menor (raizDe roots (indiceDe o (k - 1))) (raizDe roots (indiceDe o k)) := by
  obtain ⟨hlen, hran, hinj, hord⟩ := hb
  intro k hk1 hk
  have h1 := hran (k - 1) (by omega)
  have h2 := hran k hk
  rw [raizDe_en _ _ h1, raizDe_en _ _ h2]
  have hlt := hord k hk1 hk _ _ (List.getElem?_eq_getElem h1)
    (List.getElem?_eq_getElem h2)
  have hno : ORD.MenorIgual roots[indiceDe o (k - 1)] roots[indiceDe o k] := by
    intro hm
    have hf := (NP4.de_total (ORD.lt_default_orden _ _) hlt).mpr hm
    cases hf
  have hne : roots[indiceDe o (k - 1)] ≠ roots[indiceDe o k] := by
    intro e
    have e' := (List.Nodup.getElem_inj_iff hnd).mp e
    exact hinj (k - 1) k (by omega) hk e'
  exact RAP.menor_de_menorIgual hno hne

section
attribute [local spec] NP6.indice_en_total RZ.raiz_just_contenido
  votos_del_segmento_exacta_spec MV.poner_al_final_formas_spec

theorem construir_mapa_desde_orden_loop_exacta (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize) (m0 : mapa.MapaVotos)
    (hran : ∀ k, k < n.val →
      indiceDe orden.val k < st.justifications_roots.items.val.length)
    (hord : ∀ k, 1 ≤ k → k < n.val →
      ORD.Menor
        (raizDe st.justifications_roots.items.val (indiceDe orden.val (k - 1)))
        (raizDe st.justifications_roots.items.val (indiceDe orden.val k)))
    (hc0 : m0.claves.val = []) (hv0 : m0.valores.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_desde_orden_loop { start := 0#usize, «end» := n } st vc orden m0
    ⦃ PostCond.mayThrow (fun r => ⌜
        r.claves.val = (List.range n.val).map
          (fun k => raizDe st.justifications_roots.items.val (indiceDe orden.val k)) ∧
        r.valores.val.map (·.val) = (List.range n.val).map
          (fun k => segmento st.justifications_validators.bits.val
            (indiceDe orden.val k) vc.val) ⌝) ⦄ := by
  unfold stf.construir_mapa_desde_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves.val = (List.range x.1.start.val).map
         (fun k => raizDe st.justifications_roots.items.val (indiceDe orden.val k)) ∧
       x.2.valores.val.map (·.val) = (List.range x.1.start.val).map
         (fun k => segmento st.justifications_validators.bits.val
           (indiceDe orden.val k) vc.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [hc0], by simp [hv0]⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcl, hvl⟩ := hinv
    simp only at hend hle hcl hvl
    subst hend
    unfold stf.construir_mapa_desde_orden_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. una vuelta
    · rename_i hlt s hs i hi r hr v hv m1 hm1
      have hil := hran _ hlt
      have er : r = raizDe st.justifications_roots.items.val
          (indiceDe orden.val desde.val) := by
        rw [raizDe_en _ _ hil]
        exact hr _ (by rw [hi]; exact List.getElem?_eq_getElem hil)
      rcases hm1 with ⟨hc1, hw1, -⟩ | ⟨-, -, -, c, hc, hlt'⟩
      -- la raiz es mayor que la ultima clave: se agrega con su segmento
      · refine ⟨by scalar_tac, ?_, ?_⟩
        · rw [hc1, hs, List.range_succ, List.map_append, hcl, er]
          rfl
        · rw [hw1, hs, List.range_succ, List.map_append, List.map_append, hvl]
          simp [hv, hi]
      -- no puede no serlo: la ultima clave es la raiz anterior del orden
      · exfalso
        have hlen : m.claves.val.length = desde.val := by
          rw [hcl]
          simp
        rw [hlen] at hc
        by_cases hd0 : desde.val = 0
        · rw [hcl, hd0] at hc
          simp at hc
        · have hd1 : desde.val - 1 < desde.val := by omega
          rw [hcl, List.getElem?_map, List.getElem?_range hd1] at hc
          simp only [Option.map_some, Option.some.injEq] at hc
          have hm := hord desde.val (by omega) hlt
          rw [hc, ← er] at hm
          have hf := (NP4.de_total (ORD.lt_default_orden c r) hlt').mpr hm
          cases hf
    -- 2. se recorrio todo el orden
    · rename_i hge
      show m.claves.val = (List.range hasta.val).map
          (fun k => raizDe st.justifications_roots.items.val (indiceDe orden.val k)) ∧
        m.valores.val.map (·.val) = (List.range hasta.val).map
          (fun k => segmento st.justifications_validators.bits.val
            (indiceDe orden.val k) vc.val)
      have he : hasta.val = desde.val := by omega
      rw [he]
      exact ⟨hcl, hvl⟩
end

/-- **`construir_mapa_desde_orden`, exacta.** Si el orden esta bien y las
    raices pendientes no se repiten, el mapa tiene una entrada por raiz, con
    el segmento de votos que le toca. -/
theorem construir_mapa_desde_orden_exacta (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) (m : mapa.MapaVotos)
    (h : stf.construir_mapa_desde_orden st vc orden = ok m)
    (hb : NP6.OrdenBien st.justifications_roots.items.val orden.val)
    (hnd : st.justifications_roots.items.val.Nodup) :
    Entradas st vc.val m := by
  unfold stf.construir_mapa_desde_orden at h
  obtain ⟨m0, hm0, h⟩ := bind_da_ok h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  obtain ⟨e0, w0⟩ := nuevo_valores m0 hm0
  have en : n.val = orden.val.length := NP4.de_total (vec_len_total orden) hn
  have en' : n.val = st.justifications_roots.items.val.length := by rw [en, hb.1]
  have hx := of_triple_mayThrow
    (construir_mapa_desde_orden_loop_exacta st vc orden n m0
      (by rw [en']; exact hb.2.1)
      (by rw [en']; exact orden_estricto _ _ hb hnd) e0 w0) h
  rw [en'] at hx
  exact entradas_de_orden st vc.val m (indiceDe orden.val) hx.1 hx.2 hb.2.1
    hb.2.2.1 hnd

/-- **Lo que contiene el mapa de votos que la STF arma desde el estado**,
    cuando las raices pendientes no se repiten: una entrada por raiz, con el
    segmento de bits que le toca. Vale para `construir_mapa_de_votos` por
    cualquiera de sus tres caminos, y por eso no dice en que orden quedan
    las claves. -/
theorem construir_mapa_entradas (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup) :
    Entradas st vc.val m := by
  unfold stf.construir_mapa_de_votos at h
  obtain ⟨b, hb, h⟩ := bind_da_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_da_ok h
    obtain ⟨b2, hb2, h⟩ := bind_da_ok h
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ATA.construir_mapa_directo_es_buscando st vc hnd] at h
      obtain ⟨hk, hv⟩ := of_triple_mayThrow (construir_mapa_directo_exacta_spec st vc) h
      exact entradas_de_posicional st vc.val m hk hv hnd
    · simp only [↓reduceIte] at h
      exact construir_mapa_desde_orden_exacta st vc o m h
        (NP4.de_total (NP6.orden_valido_total st.justifications_roots o) hb2 rfl) hnd
  · simp only [↓reduceIte] at h
    obtain ⟨hk, hv⟩ := of_triple_mayThrow (construir_mapa_directo_exacta_spec st vc) h
    exact entradas_de_posicional st vc.val m hk hv hnd

/-- Con las raices pendientes ademas en orden, que es el caso de todo
    estado que escribio la STF: las claves del mapa quedan en el orden del
    estado, y los votos, en el mismo orden, son el segmento de cada una. -/
theorem construir_mapa_exacta (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup)
    (ho : st.justifications_roots.items.val.Pairwise ORD.MenorIgual) :
    m.claves.val = st.justifications_roots.items.val ∧
    m.valores.val.map (·.val) =
      (List.range st.justifications_roots.items.val.length).map
        (fun k => segmento st.justifications_validators.bits.val k vc.val) := by
  have hb := (RAP.raices_en_orden_exacta st.justifications_roots).mpr
    (RAP.consecutivas_en_orden _ ho hnd)
  unfold stf.construir_mapa_de_votos at h
  rw [bind_de_ok hb] at h
  simp only [↓reduceIte] at h
  exact of_triple_mayThrow (construir_mapa_directo_exacta_spec st vc) h

/-- Lo mismo, entrada por entrada: los votos de la posicion `k` del mapa son
    el segmento `k`. -/
theorem construir_mapa_votos (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup)
    (ho : st.justifications_roots.items.val.Pairwise ORD.MenorIgual)
    (k : ℕ) (hk : k < st.justifications_roots.items.val.length) :
    (m.valores.val[k]?).map (·.val) =
      some (segmento st.justifications_validators.bits.val k vc.val) := by
  obtain ⟨-, hv⟩ := construir_mapa_exacta st vc m h hnd ho
  have e := congrArg (fun l => l[k]?) hv
  simp only [List.getElem?_map] at e
  rw [e, List.getElem?_range hk]
  rfl

end SEG

/- ===========================================================================
   Teorema 42 — armar el mapa y volver a serializarlo deja el estado igual

   El teorema 33 dice que escribe `serialize_justifications` a partir del
   mapa, y el 41 que mapa sale del estado. Faltaba ponerlos uno despues del
   otro.

   Que se prueba:

   - `state_transition_conserva_orden` y `alcanzable_orden`: la transicion
     conserva el orden de las raices pendientes, acepte o rechace, y en todo
     estado alcanzable desde el genesis estan en orden.
   - `ida_y_vuelta`: si las raices pendientes estan en orden y sin repetir,
     y la lista plana de votos mide `raices * vc`, serializar el mapa recien
     armado devuelve EL MISMO estado.
   - `ida_y_vuelta_alcanzable`: en un estado alcanzable las dos hipotesis
     sobre las raices sobran; queda la del largo.
   - `sin_attestations_no_cambia`: en todo estado alcanzable, un bloque sin
     attestations sale de `process_attestations` con el estado igual, lo
     acepte o lo rechace. Aca no hay hipotesis sobre el largo: la garantiza
     la tercera guarda de la funcion.

   Como. El invariante sigue el molde del de las raices sin repetir
   (`RZ.alcanzable_raices`), y es mas facil: lo que escribe la serializacion
   esta en orden sea cual sea el mapa. Para las raices: las que quedan son
   permutacion de las que habia y las dos listas estan en orden, asi que son
   la misma. Para los bits: el lugar `j` es `i * vc + k`, el tramo `i` lleva
   los votos de la raiz `i`, y esos votos son el segmento `i` de la lista de
   la que se partio. El bloque vacio sale de `AttHizo`: en cuatro ramas el
   estado ya es el mismo, y en la quinta el lazo no da ninguna vuelta.

   Lo que NO esta: que la lista plana mida `raices * validadores` en todo
   estado alcanzable. No esta demostrado como invariante. Y con las raices
   desordenadas o repetidas la ida y vuelta no vale: la serializacion las
   ordena.
   =========================================================================== -/

namespace IDA
open mini_stf
open Std.Tactic
open ST3 ST7 JS NP NP2 NP3 NP4 NP5 NP6 NP7 NP8 RV GEN MV VC VI HC ORD RZ

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Las raices pendientes del estado estan en orden. -/
def RaicesOrdenadas (st : tipos.State) : Prop :=
  st.justifications_roots.items.val.Pairwise ORD.MenorIgual

/-- Lo que escribe `serialize_justifications` esta en orden, sea cual sea
    el mapa. -/
theorem serialize_orden_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesOrdenadas r ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => (ORD.serialize_escribe_ordenado st v j vc hv).1)

section
attribute [local spec] ST3.timer_spec ST3.inc_procesadas_spec ST3.contar_datos_spec
  ST3.hay_raiz_cero_spec RZ.construir_mapa_buenas_spec ST3.construir_rts_spec
  ST3.ssz_len_spec ST3.bitlist_len_spec serialize_orden_spec
  RZ.process_attestations_loop_buenas_spec

/-- `process_attestations` conserva el orden, acepte o rechace. -/
theorem process_attestations_orden_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesOrdenadas state → RaicesOrdenadas r.2 ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | exact fun h => h
    | simp [PostCond.div, PostCond.mayThrow]
  -- Queda el bloque que un voto invalido corto: no se llego a serializar, y
  -- el lazo no toca las raices pendientes.
  rename_i hloop hb
  unfold RaicesOrdenadas at *
  rw [hloop.2.1]
  exact hb
end

theorem header_orden (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (hb : RaicesOrdenadas state)
    (h : stf.process_block_header state block = ok (res, state')) :
    RaicesOrdenadas state' := by
  have hr : state'.justifications_roots = state.justifications_roots :=
    (of_triple_mayThrow (header_registro_spec state block) h).2
  unfold RaicesOrdenadas at *
  rw [hr]
  exact hb

theorem slots_orden (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error) (hb : RaicesOrdenadas state)
    (h : stf.process_slots state t = ok (res, state')) : RaicesOrdenadas state' := by
  have hr := (process_slots_no_toca_registro state state' t res h).2
  unfold RaicesOrdenadas at *
  rw [hr]
  exact hb

theorem header_orden_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesOrdenadas state → RaicesOrdenadas r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hb => by
    obtain ⟨res, st'⟩ := v
    exact header_orden state st' block res hb hv)

theorem slots_orden_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesOrdenadas state → RaicesOrdenadas r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hb => by
    obtain ⟨res, st'⟩ := v
    exact slots_orden state st' t res hb hv)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3T.time_block_spec header_orden_spec process_attestations_orden_spec

theorem process_block_orden_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesOrdenadas state → RaicesOrdenadas r.2 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | simp_all
end

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_orden_spec process_block_orden_spec

theorem state_transition_orden_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesOrdenadas state → RaicesOrdenadas r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | simp_all
end

/-- La transicion de un bloque conserva el orden de las raices pendientes,
    acepte el bloque o lo rechace. -/
theorem state_transition_conserva_orden
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (hb : RaicesOrdenadas state)
    (h : stf.state_transition state block = ok (res, state')) :
    RaicesOrdenadas state' :=
  of_triple_mayThrow (state_transition_orden_spec state block) h hb

/-- En todo estado alcanzable desde el genesis las raices pendientes estan
    en orden. -/
theorem alcanzable_orden (st : tipos.State) (ha : Alcanzable st) :
    RaicesOrdenadas st := by
  induction ha with
  | genesis t vs st h =>
    obtain ⟨-, -, -, -, -, -, -, hroots, -⟩ := of_triple_mayThrow (from_genesis_spec t vs) h
    unfold RaicesOrdenadas
    rw [hroots]
    simp
  | paso st st' block res _ h ih =>
    exact state_transition_conserva_orden st st' block res ih h

/- ====================================================================
   La ida y vuelta.
   ==================================================================== -/

theorem sszlist_ext {T : Type} {N : Std.Usize} (a b : ssz.SszList T N)
    (h : a.items.val = b.items.val) : a = b := by
  cases a
  cases b
  simp only [ssz.SszList.mk.injEq]
  exact Subtype.ext h

theorem bitlist_ext {N : Std.Usize} (a b : ssz.SszBitlist N)
    (h : a.bits.val = b.bits.val) : a = b := by
  cases a
  cases b
  simp only [ssz.SszBitlist.mk.injEq]
  exact Subtype.ext h

/-- Los votos de la posicion `q` de un mapa cuyas listas son los segmentos. -/
theorem votosDe_segmentos (m : mapa.MapaVotos) (bits : List Bool) (n vc : ℕ)
    (hv : m.valores.val.map (·.val) =
            (List.range n).map (fun k => SEG.segmento bits k vc)) (q : ℕ) :
    FIN.votosDe m q = if q < n then SEG.segmento bits q vc else [] := by
  have e := congrArg (fun l => l[q]?) hv
  simp only [List.getElem?_map] at e
  unfold FIN.votosDe
  rw [e]
  by_cases hq : q < n
  · rw [if_pos hq, List.getElem?_range hq]
    rfl
  · rw [if_neg hq, List.getElem?_eq_none (by simp; omega)]
    rfl

/-- Armar el mapa de votos desde el estado y volver a serializarlo deja el
    estado como estaba. Pide que las raices pendientes esten en orden y sin
    repetir, y que la lista plana mida `raices * vc`. -/
theorem ida_y_vuelta (st st' : tipos.State) (vc : Std.Usize) (m : mapa.MapaVotos)
    (hm : stf.construir_mapa_de_votos st vc = ok m)
    (hs : stf.serialize_justifications st m vc = ok st')
    (hnd : st.justifications_roots.items.val.Nodup)
    (hord : RaicesOrdenadas st)
    (hlen : st.justifications_validators.bits.val.length =
              st.justifications_roots.items.val.length * vc.val) :
    st' = st := by
  obtain ⟨hk, hv⟩ := SEG.construir_mapa_exacta st vc m hm hnd hord
  have hvd := votosDe_segmentos m _ _ _ hv
  have hvc : ∀ q, (FIN.votosDe m q).length ≤ vc.val := by
    intro q
    rw [hvd q]
    split <;> simp [SEG.segmento]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    SER.serialize_exacta st st' m vc hs (by rw [hk]; exact hnd) hvc
  have eR : st'.justifications_roots.items.val = st.justifications_roots.items.val :=
    List.Perm.eq_of_pairwise
      (fun a b _ _ hab hba => ORD.menorIgual_antisimetrica hab hba) h2 hord
      (by rw [← hk]; exact h3)
  have eB : st'.justifications_validators.bits.val =
      st.justifications_validators.bits.val := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < st.justifications_roots.items.val.length * vc.val
    · have hvcpos : 0 < vc.val := by
        rcases Nat.eq_zero_or_pos vc.val with h0 | h0
        · rw [h0] at hj
          omega
        · exact h0
      obtain ⟨i, k, hk', hi, ej⟩ : ∃ i k, k < vc.val ∧
          i < st.justifications_roots.items.val.length ∧ i * vc.val + k = j :=
        ⟨j / vc.val, j % vc.val, Nat.mod_lt _ hvcpos,
          (Nat.div_lt_iff_lt_mul hvcpos).mpr hj,
          by rw [Nat.mul_comm]; exact Nat.div_add_mod j vc.val⟩
      subst ej
      have hroot := List.getElem?_eq_getElem hi
      have ht := h5 i _ (by rw [eR]; exact hroot) i k (by rw [hk]; exact hroot) hk'
      rw [hvd i, if_pos hi] at ht
      have hjB : i * vc.val + k < st.justifications_validators.bits.val.length := by
        rw [hlen]
        exact hj
      have hseg : (SEG.segmento st.justifications_validators.bits.val i vc.val)[k]? =
          some (decide (st.justifications_validators.bits.val[i * vc.val + k]? =
            some true)) := by
        simp [SEG.segmento, hk']
      rw [ht, hseg, List.getElem?_eq_getElem hjB]
      simp
    · rw [List.getElem?_eq_none (by rw [h4, hk]; omega),
        List.getElem?_eq_none (by rw [hlen]; omega)]
  rw [h1, sszlist_ext _ _ eR, bitlist_ext _ _ eB]

/-- En todo estado alcanzable desde el genesis, las dos hipotesis sobre las
    raices sobran. -/
theorem ida_y_vuelta_alcanzable (st st' : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos) (ha : Alcanzable st)
    (hm : stf.construir_mapa_de_votos st vc = ok m)
    (hs : stf.serialize_justifications st m vc = ok st')
    (hlen : st.justifications_validators.bits.val.length =
              st.justifications_roots.items.val.length * vc.val) :
    st' = st :=
  ida_y_vuelta st st' vc m hm hs (RZ.alcanzable_raices st ha).1
    (alcanzable_orden st ha) hlen

/-- Con el rango vacio, el lazo de attestations devuelve lo que recibio. -/
theorem lazo_vacio
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (state : tipos.State) (ap : Std.U64) (j : mapa.MapaVotos)
    (fallo : core.option.Option stf.Error) (a b : Std.Usize) (hab : b.val ≤ a.val) :
    stf.process_attestations_loop { start := a, «end» := b } state atts vc ap j rts
      fallo = ok (state, ap, j, fallo) := by
  obtain ⟨o, it1, hnext, hcasos⟩ := CMP.rango_next_devuelve a b
  unfold stf.process_attestations_loop
  rw [loop.eq_1]
  rcases hcasos with ⟨rfl, hle⟩ | ⟨rfl, hlt, hend, hst⟩
  · have hb := CMP.vuelta_fin atts vc rts _ it1 state ap j fallo hnext
    simp only [hb]
  · omega

/-- Un bloque sin attestations no cambia el estado en `process_attestations`,
    lo acepte o lo rechace, en todo estado alcanzable desde el genesis. -/
theorem sin_attestations_no_cambia (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (ha : Alcanzable state) (hvacia : atts.items.val = [])
    (h : stf.process_attestations state atts = ok (res, st')) : st' = state := by
  obtain ⟨dist, hdist, hcasos⟩ := CMP.process_attestations_exacta state st' atts res h
  rcases hcasos with ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ |
    ⟨-, -, hlen, -, vc, j0, rts, i1, r, hvc, hj0, hrts, hi1, hloop, hfin⟩
  · exact e
  · exact e
  · exact e
  · exact e
  · rw [lazo_vacio atts vc rts state 0#u64 j0 none 0#usize i1
      (by rw [hi1, hvacia]; simp)] at hloop
    simp only [RustM.ok.injEq] at hloop
    subst hloop
    rcases hfin with ⟨e, he, -, -⟩ | ⟨-, -, hser⟩
    · cases he
    · exact ida_y_vuelta_alcanzable state st' vc j0 ha hj0 hser (by rw [hvc]; exact hlen)

end IDA

namespace SEG
open mini_stf
open Std.Tactic

/-- En todo estado alcanzable desde el genesis las dos hipotesis sobran: ahi
    las raices pendientes no se repiten (`RZ.alcanzable_raices`) y estan en
    orden (`IDA.alcanzable_orden`). -/
theorem construir_mapa_alcanzable (st : tipos.State) (ha : GEN.Alcanzable st)
    (vc : Std.Usize) (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m) :
    m.claves.val = st.justifications_roots.items.val ∧
    m.valores.val.map (·.val) =
      (List.range st.justifications_roots.items.val.length).map
        (fun k => segmento st.justifications_validators.bits.val k vc.val) :=
  construir_mapa_exacta st vc m h (RZ.alcanzable_raices st ha).1
    (IDA.alcanzable_orden st ha)

end SEG

/- ===========================================================================
   Teorema 43 — el lazo de attestations, attestation por attestation

   El teorema 39 describe `process_attestations` entera, pero el lazo entraba
   como lo que devuelve. Los teoremas 35 y 39 dicen que hace cada vuelta, pero
   cada uno en funcion de lo que devolvieron las llamadas de adentro. Faltaba
   un enunciado sobre el lazo entero que no nombre ninguna llamada.

   Que se prueba:

   - Tres piezas chicas que no tenian enunciado exacto: `votos_vacios_exacta`
     (`n` votos en `false`), `bits_en_uno_exacta` (la cantidad de bits
     prendidos de la attestation) y `primer_bit_exacta` (el primer bit
     prendido desde una posicion, o nada si no hay).
   - `bit_del_target`: con un voto que cuenta, `set_justified` prende
     exactamente el bit del target.
   - `poner_si_falta_primera`: cuando la raiz ya estaba, la posicion que
     devuelve `poner_si_falta` es la PRIMERA donde esta. El teorema 37 decia
     "una donde esta", que con una raiz repetida admite dos respuestas.
   - `Paso` es lo que hace UNA attestation sobre lo que lleva el lazo (el
     estado, el mapa de votos, el error anotado). Ocho casos, cada uno con
     sus condiciones escritas sobre listas y numeros, sin `RustM`: ya habia
     un error; el voto se descarta; el voto invalida el bloque; no trae
     participantes; trae un participante que no es validador; suma votos sin
     llegar a la supermayoria; justifica; justifica y finaliza.
   - `vuelta_es_paso`: toda vuelta del lazo con una attestation por delante
     es un `Paso`.
   - `lazo_corre`: lo que devuelve el lazo es lo que deja `Corre`, que es
     encadenar un `Paso` por attestation, en orden.
   - `process_attestations_acepta_es_correr`: si la funcion acepta el
     bloque, el estado que deja es el de armar el mapa desde el estado
     (teorema 41), correr las attestations una por una sin que ninguna anote
     un error, y serializar (teorema 33).

   Como. Para cada vuelta se separa por casos con lo que ya estaba: las
   llamadas del principio devuelven siempre (ausencia de panico), y lo que
   devuelven decide cual de las igualdades de los teoremas 35 y 39 aplica.
   En el caso del voto que cuenta, que las llamadas siguientes devolvieron
   sale de que la vuelta devolvio: se abren los `bind` uno por uno. Cada
   resultado se pasa a su enunciado exacto (teoremas 30, 31, 34 y 37). El
   lazo, por induccion fuerte sobre lo que queda del rango, como en el
   teorema 39.

   Lo que NO esta: `Paso` es una relacion, no una funcion; que determina
   un unico resultado esta en el teorema 44. `Queda`, que decide que raices
   sobreviven a una finalizacion, sigue dicho con el `HashMap`
   `root_to_slot`. El mapa sigue siendo la lista de pares del crate, no un
   diccionario abstracto. Y que `Paso` sea lo que pide leanSpec es, todavia,
   por lectura.
   =========================================================================== -/

namespace ESP
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   Tres piezas chicas que faltaban, exactas.
   ==================================================================== -/

section
attribute [local spec] MV.push_largo_spec

theorem votos_vacios_loop_exacta (a b : Std.Usize) (v0 : alloc.vec.Vec Bool)
    (hab : a.val ≤ b.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_vacios_loop { start := a, «end» := b } v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = v0.val ++ List.replicate (b.val - a.val) false ⌝) ⦄ := by
  unfold stf.votos_vacios_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧
       x.2.val = v0.val ++ List.replicate (x.1.start.val - a.val) false)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, Nat.le_refl _, hab, by simp⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hle2, hv⟩ := hinv
    simp only at hend hle hle2 hv
    subst hend
    unfold stf.votos_vacios_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    · rename_i hlt s hs v1 hv1
      refine ⟨by omega, by omega, ?_⟩
      have hd : s.val - a.val = (desde.val - a.val) + 1 := by omega
      rw [hv1, hv, hd, List.replicate_succ', List.append_assoc]
    · rename_i hge
      show v.val = v0.val ++ List.replicate (hasta.val - a.val) false
      have he : hasta.val = desde.val := by omega
      rw [he]
      exact hv
end

/-- `votos_vacios`, exacta: `n` votos en `false`. -/
theorem votos_vacios_exacta (n : Std.Usize) (v : alloc.vec.Vec Bool)
    (h : stf.votos_vacios n = ok v) : v.val = List.replicate n.val false := by
  unfold stf.votos_vacios at h
  obtain ⟨v0, hv0, h⟩ := bind_da_ok h
  have e0 : v0.val = [] :=
    List.eq_nil_of_length_eq_zero (NP4.de_total (vec_new_total _) hv0)
  have hr := of_triple_mayThrow (votos_vacios_loop_exacta 0#usize n v0 (by simp)) h
  rw [hr, e0]
  simp

/-- Indexar un vector, exacto. -/
theorem vec_index_exacta {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (h : i.val < v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i
    ⦃ ⇓ r => ⌜ v.val[i.val]? = some r ⌝ ⦄ :=
  triple_total_of (by
    simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice,
      core.Slice.Insts.CoreOpsIndexIndex.index]
    simp [h, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
      Slice.index_usize])

section
attribute [local spec] vec_len_total vec_index_exacta

theorem count_ones_loop_exacta (n : Std.Usize) (v : alloc.vec.Vec Bool)
    (hn : n.val ≤ v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    ssz.SszBitlist.count_ones_loop { start := 0#usize, «end» := n } v 0#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = (v.val.take n.val).count true ⌝) ⦄ := by
  unfold ssz.SszBitlist.count_ones_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = (v.val.take x.1.start.val).count true)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, c⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    unfold ssz.SszBitlist.count_ones_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | omega
      | simp [PostCond.mayThrow]
    -- 1. el bit esta prendido: uno mas
    · rename_i hlt s hs b hbt hget r hr
      refine ⟨by omega, ?_⟩
      subst hbt
      rw [hr, hs, List.take_add_one, hget]
      simp [hc]
    -- 2. esta apagado
    · rename_i hlt s hs b hbf hget
      refine ⟨by omega, ?_⟩
      have e : b = false := by simpa using hbf
      subst e
      rw [hs, List.take_add_one, hget]
      simp [hc]
    -- 3. se recorrieron todos
    · rename_i hge
      show c.val = (v.val.take hasta.val).count true
      have he : hasta.val = desde.val := by omega
      rw [he]
      exact hc
end

/-- `bits_en_uno_en`, exacta: la cantidad de bits prendidos de la
    attestation. -/
theorem bits_en_uno_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i b : Std.Usize)
    (h : stf.bits_en_uno_en atts i = ok b) :
    b.val = (bitsDe atts i.val).count true := by
  unfold stf.bits_en_uno_en at h
  obtain ⟨o, ho, h⟩ := bind_da_ok h
  have eo : o = atts.items.val[i.val]? := NP4.de_total (ssz_get_total atts i) ho
  unfold bitsDe
  rw [← eo]
  cases o with
  | none =>
    simp only [RustM.ok.injEq] at h
    subst h
    rfl
  | some a =>
    have h' : ssz.SszBitlist.count_ones a.aggregation_bits = ok b := h
    unfold ssz.SszBitlist.count_ones at h'
    obtain ⟨n, hn, h'⟩ := bind_da_ok h'
    have en : n.val = a.aggregation_bits.bits.val.length :=
      NP4.de_total (bl_len_total a.aggregation_bits) hn
    have hr := of_triple_mayThrow
      (count_ones_loop_exacta n a.aggregation_bits.bits (by omega)) h'
    rw [hr, en, List.take_length]
    rfl

/-- Lo que devuelve `primer_bit_fuera_de_rango`: el primer bit prendido desde
    `desde`, o nada si no hay ninguno. -/
def PrimerDesde (bits : List Bool) (desde : ℕ) (o : core.option.Option Std.Usize) : Prop :=
  (o = none → ∀ k, desde ≤ k → bits[k]? ≠ some true) ∧
  (∀ ix : Std.Usize, o = some ix →
     desde ≤ ix.val ∧ bits[ix.val]? = some true ∧
     ∀ k, desde ≤ k → k < ix.val → bits[k]? ≠ some true)

section
attribute [local spec] ST3.is_none_spec VOT.bit_en_exacta_spec

theorem primer_bit_loop_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (idx largo desde : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.primer_bit_fuera_de_rango_loop atts idx largo none desde
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ (r = none → ∀ k, desde.val ≤ k → k < largo.val →
              (bitsDe atts idx.val)[k]? ≠ some true) ∧
          (∀ ix : Std.Usize, r = some ix →
             desde.val ≤ ix.val ∧ (bitsDe atts idx.val)[ix.val]? = some true ∧
             ∀ k, desde.val ≤ k → k < ix.val →
               (bitsDe atts idx.val)[k]? ≠ some true) ⌝) ⦄ := by
  unfold stf.primer_bit_fuera_de_rango_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.option.Option Std.Usize) × Std.Usize =>
       desde.val ≤ x.2.val ∧
       (x.1 = none → ∀ k, desde.val ≤ k → k < x.2.val →
          (bitsDe atts idx.val)[k]? ≠ some true) ∧
       (∀ ix : Std.Usize, x.1 = some ix →
          desde.val ≤ ix.val ∧ (bitsDe atts idx.val)[ix.val]? = some true ∧
          ∀ k, desde.val ≤ k → k < ix.val → (bitsDe atts idx.val)[k]? ≠ some true))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro _ k hk1 hk2
      have hk3 : k < desde.val := hk2
      omega
    · intro ix h
      cases h
  · intro x hinv
    obtain ⟨enc, i⟩ := x
    obtain ⟨hdi, h1, h2⟩ := hinv
    simp only at hdi h1 h2
    unfold stf.primer_bit_fuera_de_rango_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. el bit `i` esta prendido: es el primero
    · rename_i b hbt hlt hb b1 hb1 hb1t r hr
      have hen := hb.mp hbt
      subst hb1
      exact ⟨by scalar_tac, hdi, of_decide_eq_true hb1t, h1 hen⟩
    -- 2. esta apagado: se sigue
    · rename_i b hbt hlt hb b1 hb1 hb1f r hr
      refine ⟨by scalar_tac, ?_, h2⟩
      intro hen k hk1 hk2
      by_cases hki : k < i.val
      · exact h1 hen k hk1 hki
      · have e : k = i.val := by scalar_tac
        subst e
        intro hx
        exact hb1f (by rw [hb1]; exact decide_eq_true hx)
    -- 3. se llego al final sin encontrar
    · rename_i b hbt hnlt hb
      have hen := hb.mp hbt
      exact ⟨fun _ k hk1 hk2 => h1 hen k hk1 (by scalar_tac), h2⟩
    -- 4. ya se habia encontrado
    · rename_i b hbf hb
      have hne : enc ≠ none := fun h => hbf (hb.mpr h)
      exact ⟨fun h => absurd h hne, h2⟩
end

/-- `primer_bit_fuera_de_rango`, exacta. -/
theorem primer_bit_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (idx desde : Std.Usize) (o : core.option.Option Std.Usize)
    (h : stf.primer_bit_fuera_de_rango atts idx desde = ok o) :
    PrimerDesde (bitsDe atts idx.val) desde.val o := by
  unfold stf.primer_bit_fuera_de_rango at h
  obtain ⟨largo, hl, h⟩ := bind_da_ok h
  have el : largo.val = (bitsDe atts idx.val).length :=
    NP4.de_total (bits_largo_exacta_spec atts idx) hl
  obtain ⟨h1, h2⟩ := of_triple_mayThrow (primer_bit_loop_exacta atts idx largo desde) h
  refine ⟨fun hn k hk => ?_, h2⟩
  by_cases hkl : k < largo.val
  · exact h1 hn k hk hkl
  · rw [List.getElem?_eq_none (by omega)]
    simp

/- ====================================================================
   La busqueda del mapa devuelve la PRIMERA posicion.
   ==================================================================== -/

section
attribute [local spec] vec_len_total ST3.is_none_spec RZ.clave_es_exacta_spec

theorem posicion_primera_loop (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.posicion_loop m k 0#usize core.option.Option.None
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ p : Std.Usize, r = some p →
            ∀ q, q < p.val → m.claves.val[q]? ≠ some k ⌝) ⦄ := by
  unfold mapa.MapaVotos.posicion_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Std.Usize × (core.option.Option Std.Usize) =>
       (x.2 = none → ∀ q, q < x.1.val → m.claves.val[q]? ≠ some k) ∧
       (∀ p : Std.Usize, x.2 = some p →
          ∀ q, q < p.val → m.claves.val[q]? ≠ some k))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨?_, ?_⟩
    · intro _ q hq
      have hq0 : q < 0 := hq
      omega
    · intro p hp
      cases hp
  · intro x hinv
    obtain ⟨i, enc⟩ := x
    obtain ⟨h1, h2⟩ := hinv
    simp only at h1 h2
    unfold mapa.MapaVotos.posicion_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp
    -- 1. la clave del lugar `i` es la buscada: es la primera
    · rename_i b hbt hb n hlt hn b1 hb1 hb1t r hr
      exact h1 (hb.mp hbt)
    -- 2. no lo es: se sigue
    · rename_i b hbt hb n hlt hn b1 hb1 hb1f r hr
      refine ⟨fun hen q hq => ?_, h2⟩
      by_cases hqi : q < i.val
      · exact h1 hen q hqi
      · have e : q = i.val := by scalar_tac
        subst e
        exact fun hx => hb1f (hb1.mpr hx)
end

/-- Cuando la raiz ya estaba, la posicion que devuelve `poner_si_falta` es
    la primera donde esta. -/
theorem poner_si_falta_primera (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) (p : Std.Usize) (m' : mapa.MapaVotos)
    (h : mapa.MapaVotos.poner_si_falta m k v = ok (p, m')) :
    k ∈ m.claves.val → ∀ q, q < p.val → m.claves.val[q]? ≠ some k := by
  intro hk
  unfold mapa.MapaVotos.poner_si_falta at h
  obtain ⟨o, ho, h⟩ := bind_da_ok h
  obtain ⟨-, hfalta⟩ := of_triple_mayThrow (CAN.posicion_exacta_spec m k) ho
  cases o with
  | none => exact absurd hk (hfalta rfl)
  | some p0 =>
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold mapa.MapaVotos.posicion at ho
    exact of_triple_mayThrow (posicion_primera_loop m k) ho p0 rfl

/- ====================================================================
   Una attestation, en terminos puros.
   ==================================================================== -/

/-- Lo que lleva el lazo, sin el contador de metricas: el estado, el mapa de
    votos y el error anotado, si hay. -/
abbrev Est := tipos.State × mapa.MapaVotos × core.option.Option stf.Error

/-- Buscar o crear la entrada de la raiz `k`: si estaba, el mapa no cambia y
    `p` es el PRIMER lugar donde esta; si no, va al final con `vc` votos en
    `false`. -/
def Entrada (m : mapa.MapaVotos) (k : tipos.H256) (vc p : ℕ) (m' : mapa.MapaVotos) : Prop :=
  (k ∈ m.claves.val → m' = m ∧ m.claves.val[p]? = some k ∧
     ∀ q, q < p → m.claves.val[q]? ≠ some k) ∧
  (k ∉ m.claves.val → m'.claves.val = m.claves.val ++ [k] ∧
     m'.valores.val.map (·.val) =
       m.valores.val.map (·.val) ++ [List.replicate vc false] ∧
     p = m.claves.val.length)

/-- Sumar los participantes a los votos de la posicion `p`. -/
def Sumados (m : mapa.MapaVotos) (p : ℕ) (bits : List Bool) (m' : mapa.MapaVotos) : Prop :=
  m'.claves = m.claves ∧
  m'.valores.val.length = m.valores.val.length ∧
  ∀ q, votosDe m' q = if q = p then agregar (votosDe m p) bits else votosDe m q

/-- Sacar la raiz `k` del mapa. -/
def Sacada (m : mapa.MapaVotos) (k : tipos.H256) (m' : mapa.MapaVotos) : Prop :=
  m'.claves.val =
    (MVX.distintos m.claves.val k m.claves.val.length).filterMap
      (fun i => m.claves.val[i]?) ∧
  m'.valores.val.map (·.val) =
    (MVX.distintos m.claves.val k m.claves.val.length).map (votosDe m) ∧
  k ∉ m'.claves.val

/-- Lo que deja la finalizacion del `source`. -/
def Finalizado (st : tipos.State) (source : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (st' : tipos.State) (j' : mapa.MapaVotos) : Prop :=
  st' = { st with latest_finalized := source,
                  justified_slots := st'.justified_slots } ∧
  st'.justified_slots.bits.val = st.justified_slots.bits.val.drop
    (source.slot.val - st.latest_finalized.slot.val) ∧
  j'.claves.val = (quedan j rts source.slot).filterMap (fun i => j.claves.val[i]?) ∧
  j'.valores.val.map (·.val) = (quedan j rts source.slot).map (votosDe j)

/-- El error con que un voto invalida el bloque. -/
def ErrorDeVoto (st : tipos.State) (d : tipos.AttestationData) (e : stf.Error) : Prop :=
  ∃ n : Std.Usize, n.val = st.justified_slots.bits.val.length ∧
    ((FueraDeLaVentana st d.source.slot.val ∧
        e = stf.Error.JustifiedSlotOutOfRange d.source.slot st.latest_finalized.slot n) ∨
     (Justificado st d.source.slot.val ∧ FueraDeLaVentana st d.target.slot.val ∧
        e = stf.Error.JustifiedSlotOutOfRange d.target.slot st.latest_finalized.slot n))

/-- El estado con el target justificado: el justificado que queda es
    `elegido`, y la ventana es `sb`. -/
def conJustificado (st : tipos.State) (d : tipos.AttestationData)
    (sb : ssz.SszBitlist 262144#usize) : tipos.State :=
  { st with latest_justified := elegido st d.target, justified_slots := sb }

/-- Lo que hace UNA attestation, con datos `d` y bits de participacion
    `bits`, sobre lo que lleva el lazo. Ocho casos, sin nada de `RustM`. -/
inductive Paso
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (vc : Std.Usize) (d : tipos.AttestationData) (bits : List Bool) : Est → Est → Prop
  /-- Ya habia un error: no hace nada. -/
  | ya_fallo (st : tipos.State) (j : mapa.MapaVotos) (e : stf.Error) :
      Paso rts vc d bits (st, j, some e) (st, j, some e)
  /-- El voto no cuenta y no invalida el bloque: no hace nada. -/
  | descartado (st : tipos.State) (j : mapa.MapaVotos) :
      ¬ VotoCuenta st d → ¬ VotoInvalidaElBloque st d →
      Paso rts vc d bits (st, j, none) (st, j, none)
  /-- El voto invalida el bloque: queda anotado el error. -/
  | invalida (st : tipos.State) (j : mapa.MapaVotos) (e : stf.Error) :
      ErrorDeVoto st d e →
      Paso rts vc d bits (st, j, none) (st, j, some e)
  /-- El voto cuenta y no trae participantes. -/
  | sin_participantes (st : tipos.State) (j : mapa.MapaVotos) :
      VotoCuenta st d → true ∉ bits →
      Paso rts vc d bits (st, j, none) (st, j, some stf.Error.EmptyAggregationBits)
  /-- El voto cuenta y trae un participante que no es validador: el error
      lleva el primero. -/
  | bit_fuera (st : tipos.State) (j : mapa.MapaVotos) (ix : Std.Usize) :
      VotoCuenta st d → true ∈ bits →
      vc.val ≤ ix.val → bits[ix.val]? = some true →
      (∀ k, vc.val ≤ k → k < ix.val → bits[k]? ≠ some true) →
      Paso rts vc d bits (st, j, none)
        (st, j, some (stf.Error.AggregationBitsOutOfBounds ix vc))
  /-- El voto cuenta y no alcanza la supermayoria: quedan los votos
      sumados. -/
  | suma (st : tipos.State) (j j1 j2 : mapa.MapaVotos) (p : ℕ) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      Entrada j d.target.root vc.val p j1 → Sumados j1 p bits j2 →
      3 * (votosDe j2 p).count true < 2 * vc.val →
      Paso rts vc d bits (st, j, none) (st, j2, none)
  /-- Alcanza la supermayoria y no finaliza: el target queda justificado y
      su raiz sale del mapa. -/
  | justifica (st : tipos.State) (j j1 j2 j3 : mapa.MapaVotos) (p : ℕ)
      (sb : ssz.SszBitlist 262144#usize) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      Entrada j d.target.root vc.val p j1 → Sumados j1 p bits j2 →
      2 * vc.val ≤ 3 * (votosDe j2 p).count true →
      sb.bits.val = st.justified_slots.bits.val.set
        (d.target.slot.val - st.latest_finalized.slot.val - 1) true →
      Sacada j2 d.target.root j3 →
      ¬ Finaliza (conJustificado st d sb) d.source d.target →
      Paso rts vc d bits (st, j, none) (conJustificado st d sb, j3, none)
  /-- Alcanza la supermayoria y finaliza el source. -/
  | finaliza (st st4 : tipos.State) (j j1 j2 j3 j4 : mapa.MapaVotos) (p : ℕ)
      (sb : ssz.SszBitlist 262144#usize) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      Entrada j d.target.root vc.val p j1 → Sumados j1 p bits j2 →
      2 * vc.val ≤ 3 * (votosDe j2 p).count true →
      sb.bits.val = st.justified_slots.bits.val.set
        (d.target.slot.val - st.latest_finalized.slot.val - 1) true →
      Sacada j2 d.target.root j3 →
      Finaliza (conJustificado st d sb) d.source d.target →
      Finalizado (conJustificado st d sb) d.source j3 rts st4 j4 →
      Paso rts vc d bits (st, j, none) (st4, j4, none)

/-- Con un voto que cuenta, `set_justified` prende el bit del target, que
    esta dentro de la ventana. -/
theorem bit_del_target (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (d : tipos.AttestationData) (sb : ssz.SszBitlist 262144#usize)
    (hc : VotoCuenta st d)
    (h : justified_slots_ops.set_justified st.justified_slots
           st.latest_finalized.slot d.target.slot =
             ok (core.result.Result.Ok (), sb)) :
    sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true := by
  have hlt : st.latest_finalized.slot.val < d.target.slot.val := hc.2.1.1
  obtain ⟨o, ho, hn, hval⟩ :=
    JS.relative_index_eq d.target.slot st.latest_finalized.slot
  rcases JS.set_justified_eq _ _ _ _ _ h with
    ⟨hnone, -⟩ | ⟨ix, ⟨k, hk, hak⟩, -, -, hset⟩ | ⟨⟨e, he⟩, -⟩
  · rw [ho] at hnone
    cases hnone
    have := hn.mp rfl
    omega
  · rw [ho] at hk
    cases hk
    have e := hval k rfl
    rw [hset, a_usize_some_val k ix hak, e]
  · cases he

/-- Una vuelta del lazo con una attestation por delante es un `Paso`. -/
theorem vuelta_es_paso (h64 : UScalarTy.Usize.numBits = 64)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (idx : Std.Usize)
    (state : tipos.State) (ap : Std.U64) (j : mapa.MapaVotos)
    (fallo : core.option.Option stf.Error)
    (cf : ControlFlow ((core.ops.range.Range Std.Usize) × ST3.Acc) ST3.Acc)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1))
    (hbody : stf.process_attestations_loop.body atts vc rts iter state ap j fallo
               = ok cf) :
    ∃ (st' : tipos.State) (ap' : Std.U64) (j' : mapa.MapaVotos)
      (f' : core.option.Option stf.Error) (d : tipos.AttestationData),
      cf = cont (iter1, st', ap', j', f') ∧
      stf.dato_en atts idx = ok d ∧
      Paso rts vc d (bitsDe atts idx.val) (state, j, fallo) (st', j', f') := by
  obtain ⟨d, hd, -⟩ := of_triple_total (dato_en_total atts idx)
  cases fallo with
  | some e =>
    rw [CMP.vuelta_ya_fallo atts vc rts iter iter1 state ap j idx e hnext] at hbody
    cases hbody
    exact ⟨state, ap, j, some e, d, rfl, hd, Paso.ya_fallo state j e⟩
  | none =>
    obtain ⟨b1, hb1, -⟩ := of_triple_total (bits_en_uno_total atts idx)
    have ecount := bits_en_uno_exacta atts idx b1 hb1
    obtain ⟨r, hr⟩ := NP2.is_valid_vote_total state d
    rcases r with (_ | _) | e
    · -- `Ok(false)`: el voto se descarta
      rw [CMP.vuelta_voto_descartado atts vc rts iter iter1 state ap j idx b1 d
        hnext hd hb1 hr] at hbody
      cases hbody
      obtain ⟨h1, h2⟩ := (is_valid_vote_descarta_iff h64 state d).mp hr
      exact ⟨state, ap, j, none, d, rfl, hd, Paso.descartado state j h1 h2⟩
    · -- `Ok(true)`: el voto cuenta
      have hc := (is_valid_vote_acepta_iff h64 state d).mp hr
      by_cases hz : b1 = 0#usize
      · subst hz
        rw [CMP.vuelta_bits_vacios atts vc rts iter iter1 state ap j idx d
          hnext hd hb1 hr] at hbody
        cases hbody
        have hno : true ∉ bitsDe atts idx.val :=
          List.count_eq_zero.mp (by rw [← ecount]; rfl)
        exact ⟨state, ap, j, _, d, rfl, hd, Paso.sin_participantes state j hc hno⟩
      · have hsi : true ∈ bitsDe atts idx.val := by
          by_contra hn
          have h0 := List.count_eq_zero.mpr hn
          rw [← ecount] at h0
          exact hz (UScalar.eq_of_val_eq (by simpa using h0))
        obtain ⟨o, ho, -⟩ := of_triple_total (primer_bit_total atts idx vc)
        obtain ⟨hp1, hp2⟩ := primer_bit_exacta atts idx vc o ho
        cases o with
        | some ix =>
          rw [CMP.vuelta_bit_fuera atts vc rts iter iter1 state ap j idx b1 ix d
            hnext hd hb1 hz hr ho] at hbody
          cases hbody
          obtain ⟨g1, g2, g3⟩ := hp2 ix rfl
          exact ⟨state, ap, j, _, d, rfl, hd, Paso.bit_fuera state j ix hc hsi g1 g2 g3⟩
        | none =>
          have hdentro := hp1 rfl
          have hbody0 := hbody
          unfold stf.process_attestations_loop.body at hbody
          simp [hnext, hd, hb1, hz, hr, ho, core.option.Option.is_none,
            core.option.Option.is_some] at hbody
          obtain ⟨ap1, hap, hbody⟩ := bind_da_ok hbody
          obtain ⟨v, hv, hbody⟩ := bind_da_ok hbody
          obtain ⟨⟨p, j1⟩, hpon, hbody⟩ := bind_da_ok hbody
          obtain ⟨j2, hmar, hbody⟩ := bind_da_ok hbody
          obtain ⟨c, hcta, hbody⟩ := bind_da_ok hbody
          obtain ⟨i, h3, hbody⟩ := bind_da_ok hbody
          obtain ⟨i1, h2, -⟩ := bind_da_ok hbody
          have hq : VotoQueCuenta atts vc iter iter1 state ap ap1 j j1 j2 d p c i i1 :=
            ⟨idx, b1, v, hnext, hd, hb1, hz, hr, ho, hap, hv, hpon, hmar, hcta, h3, h2⟩
          have e3 : i.val = 3 * c.val := by
            have := mul_valor _ _ _ h3
            simpa using this
          have e2 : i1.val = 2 * vc.val := by
            have := mul_valor _ _ _ h2
            simpa using this
          have ec := cuenta_votos_exacta j2 p c hcta
          have hent : Entrada j d.target.root vc.val p.val j1 := by
            obtain ⟨g1, g2⟩ := MVX.poner_si_falta_exacta j d.target.root v p j1 hpon
            have gp := poner_si_falta_primera j d.target.root v p j1 hpon
            refine ⟨fun hin => ⟨(g1 hin).1, (g1 hin).2, gp hin⟩, fun hno => ?_⟩
            obtain ⟨k1, k2, k3⟩ := g2 hno
            refine ⟨k1, ?_, k3⟩
            have ev := votos_vacios_exacta vc v hv
            rw [k2, List.map_append]
            simp [ev]
          have hsum : Sumados j1 p.val (bitsDe atts idx.val) j2 :=
            marcar_votos_exacta j1 j2 p atts idx hmar
          rw [vuelta_que_cuenta atts vc rts iter iter1 state ap ap1 j j1 j2 d p c i i1 hq]
            at hbody0
          by_cases hu : i1.val ≤ i.val
          · rw [if_pos hu] at hbody0
            obtain ⟨⟨r1, sb⟩, hset, hbody0⟩ := bind_da_ok hbody0
            -- el voto paso `is_valid_vote`: `set_justified` no da error.
            obtain ⟨sb', hset'⟩ := NP.set_justified_tras_voto_valido state d hr
            rw [hset] at hset'
            simp only [RustM.ok.injEq, Prod.mk.injEq] at hset'
            obtain ⟨er, esb⟩ := hset'
            subst er
            subst esb
            have hbody0 : (do
                let _ ← core.num.Usize.div_ceil i1 3#usize
                let j3 ← mapa.MapaVotos.sin j2 d.target.root
                let (state1, j4) ←
                  stf.try_finalize
                    { state with latest_justified := elegido state d.target,
                                 justified_slots := sb }
                    d.source d.target j3 rts
                ok (cont (iter1, state1, ap1, j4, none))) = ok cf := hbody0
            obtain ⟨_, _, hbody0⟩ := bind_da_ok hbody0
            obtain ⟨j3, hsin, hbody0⟩ := bind_da_ok hbody0
            obtain ⟨⟨st4, j4⟩, hfin, hbody0⟩ := bind_da_ok hbody0
            cases hbody0
            have hmas : 2 * vc.val ≤ 3 * (votosDe j2 p.val).count true := by
              rw [← ec]
              omega
            have hbit := bit_del_target h64 state d sb hc hset
            have hsac : Sacada j2 d.target.root j3 := MVX.sin_exacta j2 j3 _ hsin
            have hfin' : stf.try_finalize (conJustificado state d sb) d.source d.target
                j3 rts = ok (st4, j4) := hfin
            by_cases hF : Finaliza (conJustificado state d sb) d.source d.target
            · have hdeja := try_finalize_finaliza h64 _ _ _ _ _ hc.2.2.2.1 _ hfin' hF
              exact ⟨st4, ap1, j4, none, d, rfl, hd,
                Paso.finaliza state st4 j j1 j2 j3 j4 p.val sb hc hsi hdentro hent hsum
                  hmas hbit hsac hF hdeja⟩
            · have hno := try_finalize_no_finaliza h64 _ _ _ _ _ hc.2.2.2.1 _ hfin' hF
              cases hno
              exact ⟨_, ap1, j3, none, d, rfl, hd,
                Paso.justifica state j j1 j2 j3 p.val sb hc hsi hdentro hent hsum
                  hmas hbit hsac hF⟩
          · rw [if_neg hu] at hbody0
            cases hbody0
            have hmenos : 3 * (votosDe j2 p.val).count true < 2 * vc.val := by
              rw [← ec]
              omega
            exact ⟨state, ap1, j2, none, d, rfl, hd,
              Paso.suma state j j1 j2 p.val hc hsi hdentro hent hsum hmenos⟩
    · -- `Err(e)`: el voto invalida el bloque
      rw [CMP.vuelta_voto_invalida atts vc rts iter iter1 state ap j idx b1 d e
        hnext hd hb1 hr] at hbody
      cases hbody
      exact ⟨state, ap, j, some e, d, rfl, hd,
        Paso.invalida state j e ((is_valid_vote_error_iff h64 state d e).mp hr)⟩

/- ====================================================================
   El lazo entero: las attestations, una por una.
   ==================================================================== -/

/-- Correr las primeras `i` attestations del bloque, una por una, desde
    `s0`. -/
inductive Corre
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (s0 : Est) : ℕ → Est → Prop
  | cero : Corre atts vc rts s0 0 s0
  | mas (i : ℕ) (d : tipos.AttestationData) (s s' : Est) :
      Corre atts vc rts s0 i s →
      (DAT.datosDe atts)[i]? = some d →
      Paso rts vc d (bitsDe atts i) s s' →
      Corre atts vc rts s0 (i + 1) s'

theorem lazo_corre_desde (h64 : UScalarTy.Usize.numBits = 64)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (s0 : Est) :
    ∀ (n : ℕ) (a b : Std.Usize) (state : tipos.State) (ap : Std.U64)
      (j : mapa.MapaVotos) (fallo : core.option.Option stf.Error) (r : ST3.Acc),
      b.val - a.val = n → a.val ≤ b.val → b.val ≤ atts.items.val.length →
      Corre atts vc rts s0 a.val (state, j, fallo) →
      stf.process_attestations_loop { start := a, «end» := b } state atts vc ap j rts
        fallo = ok r →
      Corre atts vc rts s0 b.val (r.1, r.2.2.1, r.2.2.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b state ap j fallo r hn hab hb hc h
    obtain ⟨o, it1, hnext, hcasos⟩ := CMP.rango_next_devuelve a b
    unfold stf.process_attestations_loop at h
    rw [loop.eq_1] at h
    rcases hcasos with ⟨rfl, hle⟩ | ⟨rfl, hlt, hend, hst⟩
    · have hbd := CMP.vuelta_fin atts vc rts _ it1 state ap j fallo hnext
      simp only [hbd] at h
      cases h
      have e : b.val = a.val := by omega
      rw [e]
      exact hc
    · cases hbody : stf.process_attestations_loop.body atts vc rts
          { start := a, «end» := b } state ap j fallo with
      | fail e => simp [hbody] at h
      | div => simp [hbody] at h
      | ok cf =>
      obtain ⟨st', ap', j', f', d, hcf, hd, hpaso⟩ :=
        vuelta_es_paso h64 atts vc rts _ it1 a state ap j fallo cf hnext hbody
      subst hcf
      simp only [hbody] at h
      obtain ⟨a', b'⟩ := it1
      simp only at hend hst
      subst hend
      have hi : a.val < atts.items.val.length := by omega
      have ha := List.getElem?_eq_getElem hi
      have ed := NP4.de_total (DAT.dato_en_contenido atts a) hd _ ha
      have hdato : (DAT.datosDe atts)[a.val]? = some d := by
        unfold DAT.datosDe
        rw [List.getElem?_map, ha, ed]
        rfl
      have hc' := Corre.mas a.val d _ _ hc hdato hpaso
      rw [← hst] at hc'
      exact ih (b'.val - a'.val) (by omega) a' b' st' ap' j' f' r rfl (by omega) hb hc'
        (by unfold stf.process_attestations_loop; exact h)

/-- El lazo de attestations entero: lo que devuelve es lo que deja correr
    las attestations del bloque una por una. -/
theorem lazo_corre (h64 : UScalarTy.Usize.numBits = 64)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc n : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (state : tipos.State) (j0 : mapa.MapaVotos) (r : ST3.Acc)
    (hn : n.val = atts.items.val.length)
    (h : stf.process_attestations_loop { start := 0#usize, «end» := n } state atts vc
           0#u64 j0 rts none = ok r) :
    Corre atts vc rts (state, j0, none) atts.items.val.length
      (r.1, r.2.2.1, r.2.2.2) := by
  have hr := lazo_corre_desde h64 atts vc rts (state, j0, none) n.val 0#usize n state
    0#u64 j0 none r (by simp) (by simp) (by omega) Corre.cero h
  rw [hn] at hr
  exact hr

/-- Un bloque que `process_attestations` acepta: el estado que deja es el
    de armar el mapa de votos desde el estado, correr las attestations una
    por una sin que ninguna anote un error, y serializar. -/
theorem process_attestations_acepta_es_correr (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    ∃ (vc : Std.Usize) (j0 : mapa.MapaVotos)
      (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
      (stL : tipos.State) (jL : mapa.MapaVotos),
      vc.val = state.validators.items.val.length ∧
      stf.construir_mapa_de_votos state vc = ok j0 ∧
      stf.construir_root_to_slot state = ok rts ∧
      Corre atts vc rts (state, j0, none) atts.items.val.length (stL, jL, none) ∧
      stf.serialize_justifications stL jL vc = ok st' := by
  obtain ⟨dist, hdist, hcasos⟩ := CMP.process_attestations_exacta state st' atts _ h
  rcases hcasos with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ | ⟨-, -, -, ⟨_, _, _, _, e⟩, -⟩ |
    ⟨-, -, -, -, e, -⟩ |
    ⟨-, -, -, -, vc, j0, rts, i1, r, hvc, hj0, hrts, hi1, hloop, hfin⟩
  · cases e
  · cases e
  · cases e
  · cases e
  · have hcorre := lazo_corre h64 atts vc i1 rts state j0 r hi1 hloop
    rcases hfin with ⟨e, -, he, -⟩ | ⟨hnone, -, hser⟩
    · cases he
    · rw [hnone] at hcorre
      exact ⟨vc, j0, rts, r.1, r.2.2.1, hvc, hj0, hrts, hcorre, hser⟩

end ESP

/- ===========================================================================
   Teorema 44 — lo que deja una attestation esta determinado

   El teorema 43 describe el lazo con una relacion, `Paso`. Una relacion
   puede admitir varios resultados para la misma entrada, y entonces "el
   estado especificado" no seria un estado. Aca se prueba que admite uno
   solo.

   Que se prueba:

   - `paso_unico`: dos `Paso` desde lo mismo, con la misma attestation,
     llegan a lo mismo.
   - `corre_unico`: lo mismo para el lazo entero.
   - `Deja state atts st'` junta los tres tramos de un bloque aceptado
     (armar el mapa, correr las attestations, serializar) en una sola
     descripcion. `deja_unico`: a lo sumo un estado la cumple.
   - `acepta_deja`: si `process_attestations` acepta el bloque, el estado
     que deja cumple `Deja`, y es el unico que la cumple.

   Como. Cada pieza de un `Paso` determina lo que deja (`entrada_unica`,
   `sumados_unico`, `sacada_unica`, `finalizado_unico`, `error_unico`), y
   dos casos distintos no pueden darse a la vez: las condiciones de uno
   niegan las del otro. Para `Entrada` hizo falta reforzar el teorema 43:
   la posicion que devuelve `poner_si_falta` tenia que ser la primera donde
   esta la raiz, y no una cualquiera.

   Lo que NO esta: `Deja` sigue nombrando tres llamadas. De
   `construir_mapa_de_votos` y de `serialize_justifications` hay descripcion
   exacta (teoremas 41 y 33); de `construir_root_to_slot` no. No dice que el
   bloque se acepte: dice que estado deja si se acepta. Y el mapa sigue
   siendo la lista de pares del crate.
   =========================================================================== -/

namespace UNI
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT ESP

set_option maxHeartbeats 8000000

/- ====================================================================
   Cada pieza de un `Paso` determina lo que deja.
   ==================================================================== -/

/-- Dos mapas con las mismas raices y las mismas listas de votos son el
    mismo mapa. -/
theorem mapa_ext (m m' : mapa.MapaVotos) (hc : m.claves.val = m'.claves.val)
    (hv : m.valores.val.map (·.val) = m'.valores.val.map (·.val)) : m = m' := by
  cases m with
  | mk c v =>
    cases m' with
    | mk c' v' =>
      simp only at hc hv
      have e1 : c = c' := Subtype.ext hc
      have e2 : v = v' :=
        Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective hv)
      rw [e1, e2]

theorem entrada_unica {m m1 m1' : mapa.MapaVotos} {k : tipos.H256} {vc p p' : ℕ}
    (h : Entrada m k vc p m1) (h' : Entrada m k vc p' m1') : p = p' ∧ m1 = m1' := by
  by_cases hk : k ∈ m.claves.val
  · obtain ⟨e, hp, hmin⟩ := h.1 hk
    obtain ⟨e', hp', hmin'⟩ := h'.1 hk
    refine ⟨?_, by rw [e, e']⟩
    rcases Nat.lt_trichotomy p p' with hlt | heq | hgt
    · exact absurd hp (hmin' p hlt)
    · exact heq
    · exact absurd hp' (hmin p' hgt)
  · obtain ⟨c, v, e⟩ := h.2 hk
    obtain ⟨c', v', e'⟩ := h'.2 hk
    exact ⟨by rw [e, e'], mapa_ext _ _ (by rw [c, c']) (by rw [v, v'])⟩

/-- Dos mapas con la misma cantidad de entradas y los mismos votos en cada
    posicion tienen las mismas listas de votos. -/
theorem votos_de_valores (m m' : mapa.MapaVotos)
    (hl : m.valores.val.length = m'.valores.val.length)
    (hv : ∀ q, votosDe m q = votosDe m' q) :
    m.valores.val.map (·.val) = m'.valores.val.map (·.val) := by
  apply List.ext_getElem
  · simp [hl]
  · intro q h1 h2
    simp only [List.length_map] at h1 h2
    have hq := hv q
    unfold votosDe at hq
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hq
    simpa using hq

theorem sumados_unico {m m2 m2' : mapa.MapaVotos} {p : ℕ} {bits : List Bool}
    (h : Sumados m p bits m2) (h' : Sumados m p bits m2') : m2 = m2' :=
  mapa_ext _ _ (by rw [h.1, h'.1])
    (votos_de_valores _ _ (by rw [h.2.1, h'.2.1]) (fun q => by rw [h.2.2 q, h'.2.2 q]))

theorem sacada_unica {m m3 m3' : mapa.MapaVotos} {k : tipos.H256}
    (h : Sacada m k m3) (h' : Sacada m k m3') : m3 = m3' :=
  mapa_ext _ _ (by rw [h.1, h'.1]) (by rw [h.2.1, h'.2.1])

theorem finalizado_unico {st st4 st4' : tipos.State} {source : tipos.Checkpoint}
    {j j4 j4' : mapa.MapaVotos}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    (h : Finalizado st source j rts st4 j4) (h' : Finalizado st source j rts st4' j4') :
    st4 = st4' ∧ j4 = j4' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  have eb : st4.justified_slots = st4'.justified_slots :=
    IDA.bitlist_ext _ _ (by rw [a2, b2])
  exact ⟨by rw [a1, b1, eb], mapa_ext _ _ (by rw [a3, b3]) (by rw [a4, b4])⟩

theorem fuera_no_justificado {st : tipos.State} {slot : ℕ}
    (h : FueraDeLaVentana st slot) : ¬ Justificado st slot := by
  intro hj
  obtain ⟨f1, f2⟩ := h
  rcases hj with h1 | h1
  · omega
  · rw [List.getElem?_eq_none f2] at h1
    cases h1

theorem fuera_no_sin_justificar {st : tipos.State} {slot : ℕ}
    (h : FueraDeLaVentana st slot) : ¬ SinJustificar st slot := by
  intro hs
  obtain ⟨-, f2⟩ := h
  obtain ⟨-, h1⟩ := hs
  rw [List.getElem?_eq_none f2] at h1
  cases h1

theorem error_unico {st : tipos.State} {d : tipos.AttestationData} {e e' : stf.Error}
    (h : ErrorDeVoto st d e) (h' : ErrorDeVoto st d e') : e = e' := by
  obtain ⟨n, hn, hc⟩ := h
  obtain ⟨n', hn', hc'⟩ := h'
  have en : n = n' := UScalar.eq_of_val_eq (by rw [hn, hn'])
  subst en
  rcases hc with ⟨f1, rfl⟩ | ⟨j1, f1, rfl⟩ <;> rcases hc' with ⟨f2, rfl⟩ | ⟨j2, f2, rfl⟩
  · rfl
  · exact absurd j2 (fuera_no_justificado f1)
  · exact absurd j1 (fuera_no_justificado f2)
  · rfl

theorem error_invalida {st : tipos.State} {d : tipos.AttestationData} {e : stf.Error}
    (h : ErrorDeVoto st d e) : VotoInvalidaElBloque st d := by
  obtain ⟨n, -, hc⟩ := h
  rcases hc with ⟨f, -⟩ | ⟨j, f, -⟩
  · exact Or.inl f
  · exact Or.inr ⟨j, f⟩

theorem error_no_cuenta {st : tipos.State} {d : tipos.AttestationData} {e : stf.Error}
    (h : ErrorDeVoto st d e) : ¬ VotoCuenta st d := by
  intro hc
  obtain ⟨n, -, hx⟩ := h
  rcases hx with ⟨f, -⟩ | ⟨-, f, -⟩
  · exact fuera_no_justificado f hc.1
  · exact fuera_no_sin_justificar f hc.2.1

theorem cuenta_comun {j j1 j1' j2 j2' : mapa.MapaVotos} {k : tipos.H256}
    {vc p p' : ℕ} {bits : List Bool}
    (he : Entrada j k vc p j1) (hs : Sumados j1 p bits j2)
    (he' : Entrada j k vc p' j1') (hs' : Sumados j1' p' bits j2') :
    p = p' ∧ j2 = j2' := by
  obtain ⟨rfl, rfl⟩ := entrada_unica he he'
  exact ⟨rfl, sumados_unico hs hs'⟩

/- ====================================================================
   Un `Paso` determina lo que deja, y `Corre` tambien.
   ==================================================================== -/

/-- Lo que deja una attestation esta determinado: dos `Paso` desde lo mismo
    llegan a lo mismo. -/
theorem paso_unico
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool} {s s1 s2 : Est}
    (h1 : Paso rts vc d bits s s1) (h2 : Paso rts vc d bits s s2) : s1 = s2 := by
  cases h1 with
  | ya_fallo st j e =>
    cases h2
    rfl
  | descartado st j hnc hni =>
    cases h2 with
    | descartado => rfl
    | _ => first
      | exact absurd ‹VotoCuenta _ _› hnc
      | exact absurd (error_invalida ‹ErrorDeVoto _ _ _›) hni
  | invalida st j e he =>
    cases h2 with
    | invalida _ _ e' he' => rw [error_unico he he']
    | _ => first
      | exact absurd (error_invalida he) ‹¬ VotoInvalidaElBloque _ _›
      | exact absurd ‹VotoCuenta _ _› (error_no_cuenta he)
  | sin_participantes st j hc hno =>
    cases h2 with
    | sin_participantes => rfl
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd ‹true ∈ bits› hno
  | bit_fuera st j ix hc hsi g1 g2 g3 =>
    cases h2 with
    | bit_fuera _ _ ix' _ _ k1 k2 k3 =>
      have e : ix = ix' := UScalar.eq_of_val_eq (by
        rcases Nat.lt_trichotomy ix.val ix'.val with hlt | heq | hgt
        · exact absurd g2 (k3 ix.val g1 hlt)
        · exact heq
        · exact absurd k2 (g3 ix'.val k1 hgt))
      rw [e]
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd g2 (‹∀ k, vc.val ≤ k → bits[k]? ≠ some true› ix.val g1)
  | suma st j j1 j2 p hc hsi hd he hs hm =>
    cases h2 with
    | suma _ _ j1' j2' p' _ _ _ he' hs' hm' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      rfl
    | justifica _ _ j1' j2' j3' p' sb' _ _ _ he' hs' hm' _ _ _ =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      omega
    | finaliza _ st4' _ j1' j2' j3' j4' p' sb' _ _ _ he' hs' hm' _ _ _ _ =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      omega
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd ‹bits[_]? = some true› (hd _ ‹vc.val ≤ _›)
  | justifica st j j1 j2 j3 p sb hc hsi hd he hs hm hb hsac hnf =>
    cases h2 with
    | suma _ _ j1' j2' p' _ _ _ he' hs' hm' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      omega
    | justifica _ _ j1' j2' j3' p' sb' _ _ _ he' hs' hm' hb' hsac' hnf' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      rw [sacada_unica hsac hsac']
    | finaliza _ st4' _ j1' j2' j3' j4' p' sb' _ _ _ he' hs' hm' hb' hsac' hf' hfin' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      exact absurd hf' hnf
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd ‹bits[_]? = some true› (hd _ ‹vc.val ≤ _›)
  | finaliza st st4 j j1 j2 j3 j4 p sb hc hsi hd he hs hm hb hsac hf hfin =>
    cases h2 with
    | suma _ _ j1' j2' p' _ _ _ he' hs' hm' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      omega
    | justifica _ _ j1' j2' j3' p' sb' _ _ _ he' hs' hm' hb' hsac' hnf' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      exact absurd hf hnf'
    | finaliza _ st4' _ j1' j2' j3' j4' p' sb' _ _ _ he' hs' hm' hb' hsac' hf' hfin' =>
      obtain ⟨rfl, rfl⟩ := cuenta_comun he hs he' hs'
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      have ej := sacada_unica hsac hsac'
      subst ej
      obtain ⟨rfl, rfl⟩ := finalizado_unico hfin hfin'
      rfl
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd ‹bits[_]? = some true› (hd _ ‹vc.val ≤ _›)

/-- Y lo que deja correr las attestations una por una tambien. -/
theorem corre_unico
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 : Est} {n : ℕ} {s1 s2 : Est}
    (h1 : Corre atts vc rts s0 n s1) (h2 : Corre atts vc rts s0 n s2) : s1 = s2 := by
  induction h1 generalizing s2 with
  | cero =>
    cases h2
    rfl
  | mas i d s s' hc hd hp ih =>
    cases h2 with
    | mas _ d' t _ hc' hd' hp' =>
      have es := ih hc'
      subst es
      rw [hd] at hd'
      cases hd'
      exact paso_unico hp hp'

/- ====================================================================
   El estado que deja un bloque aceptado, como especificacion.
   ==================================================================== -/

/-- `Deja state atts st'`: `st'` es el estado de armar el mapa de votos
    desde `state`, correr las attestations una por una sin que ninguna
    anote un error, y serializar. -/
def Deja (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (st' : tipos.State) : Prop :=
  ∃ (vc : Std.Usize) (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (stL : tipos.State) (jL : mapa.MapaVotos),
    vc.val = state.validators.items.val.length ∧
    stf.construir_mapa_de_votos state vc = ok j0 ∧
    stf.construir_root_to_slot state = ok rts ∧
    Corre atts vc rts (state, j0, none) atts.items.val.length (stL, jL, none) ∧
    stf.serialize_justifications stL jL vc = ok st'

/-- La descripcion determina el estado: a lo sumo uno la cumple. -/
theorem deja_unico (state st1 st2 : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h1 : Deja state atts st1) (h2 : Deja state atts st2) : st1 = st2 := by
  obtain ⟨vc, j0, rts, stL, jL, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨vc', j0', rts', stL', jL', b1, b2, b3, b4, b5⟩ := h2
  have evc : vc = vc' := UScalar.eq_of_val_eq (by rw [a1, b1])
  subst evc
  rw [a2] at b2
  cases b2
  rw [a3] at b3
  cases b3
  have e := corre_unico a4 b4
  cases e
  rw [a5] at b5
  cases b5
  rfl

/-- Si `process_attestations` acepta el bloque, el estado que deja es EL
    que dice la descripcion. -/
theorem acepta_deja (h64 : UScalarTy.Usize.numBits = 64) (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    Deja state atts st' ∧ ∀ st'', Deja state atts st'' → st'' = st' := by
  have hd : Deja state atts st' :=
    process_attestations_acepta_es_correr h64 state st' atts h
  exact ⟨hd, fun st'' h2 => deja_unico state st'' st' atts h2 hd⟩

end UNI

/- ===========================================================================
   Teorema 45 — el mapa de votos, como diccionario

   Los teoremas 41, 43 y 33 dicen de donde sale el mapa de votos, que le hace
   cada attestation y que se escribe a partir de el. Los tres hablan de las
   dos listas paralelas del crate: raices y listas de votos, por posicion. La
   especificacion habla de un diccionario. Aca se dice lo mismo sobre el
   diccionario.

   Que se prueba:

   - `dic m k` son los votos de la raiz `k` en el mapa `m`, o nada si no
     esta. `Bien m`: el mapa no repite raices y tiene una lista de votos por
     raiz.
   - Cada operacion, sobre el diccionario. `dic_voto`: el target queda con
     los votos que tenia (o `vc` en `false`) y los participantes sumados; las
     demas raices, como estaban. `dic_sacada`: la raiz sale y las demas
     quedan. `dic_finalizado`: quedan las raices que cumplen `Queda`.
   - `PasoD` es `Paso` con el mapa como diccionario: los mismos ocho casos,
     y el mapa aparece solo como "los votos de tal raiz". `paso_a_dic`: todo
     `Paso` es un `PasoD` sobre el diccionario de su mapa. `corre_a_dic`: lo
     mismo el lazo.
   - `dic_inicial`: el diccionario del que parte el lazo tiene cada raiz
     pendiente con su tramo de la lista plana, y nada mas.
   - `serializa_dic`: lo que se escribe (`EscribeD`) son las raices que
     tienen entrada, en orden y sin repetir, y por cada una un tramo con sus
     votos.
   - `acepta_deja_dic`: un bloque aceptado, de punta a punta sobre el
     diccionario. Y `acepta_deja_dic_alcanzable`, sin hipotesis sobre las
     raices en todo estado alcanzable.

   Como. Con las raices sin repetir, los votos de una raiz son los de LA
   posicion donde esta (`dic_de_posicion`). Sacar una raiz y finalizar son
   el mismo caso: quedarse con una lista de posiciones (`Filtrado`). La cota
   de votos por lista (`Acotado`), que la serializacion necesita, se lleva
   aparte a lo largo de `Paso`.

   Lo que NO esta: `Queda` sigue dicho aca con el `HashMap` `root_to_slot`;
   sin el, esta en el teorema 46.
   `PasoD` no esta demostrado funcional por separado: lo es `Paso` (teorema
   44) y `PasoD` se obtiene de el. Y que `PasoD` sea lo que pide leanSpec
   sigue siendo por lectura; ahora se leen dos cosas que hablan de lo mismo.
   =========================================================================== -/

namespace DIC
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT ESP

set_option maxHeartbeats 8000000

/- ====================================================================
   El mapa de votos como diccionario.
   ==================================================================== -/

/-- El mapa esta bien formado: no repite raices y tiene una lista de votos
    por raiz. -/
def Bien (m : mapa.MapaVotos) : Prop :=
  m.claves.val.Nodup ∧ m.claves.val.length = m.valores.val.length

open Classical in
/-- El mapa de votos como diccionario: los votos de la raiz `k`, si esta. -/
noncomputable def dic (m : mapa.MapaVotos) (k : tipos.H256) : Option (List Bool) :=
  if h : ∃ p, m.claves.val[p]? = some k then some (votosDe m (Nat.find h)) else none

open Classical in
theorem dic_none (m : mapa.MapaVotos) (k : tipos.H256) (h : k ∉ m.claves.val) :
    dic m k = none := by
  unfold dic
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact h (List.mem_of_getElem? hp)

open Classical in
/-- Sin raices repetidas, los votos de una raiz son los de la posicion donde
    esta. -/
theorem dic_de_posicion (m : mapa.MapaVotos) (k : tipos.H256) (p : ℕ)
    (hn : m.claves.val.Nodup) (hp : m.claves.val[p]? = some k) :
    dic m k = some (votosDe m p) := by
  unfold dic
  have hex : ∃ p, m.claves.val[p]? = some k := ⟨p, hp⟩
  rw [dif_pos hex]
  have e : Nat.find hex = p :=
    SER.unico_de_nodup _ hn k _ _ hp (Nat.find_spec hex)
  rw [e]

/- ====================================================================
   Quedarse con algunas posiciones del mapa.
   ==================================================================== -/

theorem filterMap_es_map (cl : List tipos.H256) (idxs : List ℕ)
    (h : ∀ i ∈ idxs, i < cl.length) :
    idxs.filterMap (fun i => cl[i]?) =
      idxs.map (fun i => (cl[i]?).getD tipos.H256.ZERO) := by
  induction idxs with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i (by simp)
    simp [List.getElem?_eq_getElem hi,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `m'` son las entradas de `m` de las posiciones `idxs`, en ese orden. -/
def Filtrado (m : mapa.MapaVotos) (idxs : List ℕ) (m' : mapa.MapaVotos) : Prop :=
  m'.claves.val = idxs.filterMap (fun i => m.claves.val[i]?) ∧
  m'.valores.val.map (·.val) = idxs.map (votosDe m)

theorem filtrado_bien {m m' : mapa.MapaVotos} {idxs : List ℕ}
    (hf : Filtrado m idxs m') (hb : Bien m) (hnd : idxs.Nodup)
    (hr : ∀ i ∈ idxs, i < m.claves.val.length) : Bien m' := by
  obtain ⟨hc, hv⟩ := hf
  refine ⟨?_, ?_⟩
  · rw [hc]
    refine List.Nodup.filterMap ?_ hnd
    intro a a' b hb1 hb2
    exact (SER.unico_de_nodup _ hb.1 b a a' (by simpa using hb1) (by simpa using hb2)).symm
  · have h1 : m'.claves.val.length = idxs.length := by
      rw [hc, filterMap_es_map _ _ hr, List.length_map]
    have h2 := congrArg List.length hv
    simp only [List.length_map] at h2
    omega

theorem filtrado_posicion {m m' : mapa.MapaVotos} {idxs : List ℕ}
    (hf : Filtrado m idxs m') (hr : ∀ i ∈ idxs, i < m.claves.val.length)
    (t i : ℕ) (ht : idxs[t]? = some i) :
    m'.claves.val[t]? = m.claves.val[i]? ∧ votosDe m' t = votosDe m i := by
  obtain ⟨hc, hv⟩ := hf
  have hi := hr i (List.mem_of_getElem? ht)
  refine ⟨?_, ?_⟩
  · rw [hc, filterMap_es_map _ _ hr, List.getElem?_map, ht]
    simp [List.getElem?_eq_getElem hi]
  · have e : (m'.valores.val[t]?).map (·.val) = some (votosDe m i) := by
      have e0 := congrArg (fun l => l[t]?) hv
      simpa [ht] using e0
    show ((m'.valores.val[t]?).map (·.val)).getD [] = votosDe m i
    rw [e]
    rfl

open Classical in
/-- El diccionario de un mapa filtrado: lo que tenian las raices de las
    posiciones que quedan, y nada para las demas. -/
theorem dic_filtrado {m m' : mapa.MapaVotos} {idxs : List ℕ}
    (hf : Filtrado m idxs m') (hb : Bien m) (hnd : idxs.Nodup)
    (hr : ∀ i ∈ idxs, i < m.claves.val.length) (r : tipos.H256) :
    dic m' r = if ∃ i ∈ idxs, m.claves.val[i]? = some r then dic m r else none := by
  have hb' := filtrado_bien hf hb hnd hr
  by_cases hex : ∃ i ∈ idxs, m.claves.val[i]? = some r
  · rw [if_pos hex]
    obtain ⟨i, hi, hcl⟩ := hex
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨e1, e2⟩ := filtrado_posicion hf hr t i ht
    rw [dic_de_posicion m' r t hb'.1 (by rw [e1]; exact hcl),
      dic_de_posicion m r i hb.1 hcl, e2]
  · rw [if_neg hex]
    apply dic_none
    intro hmem
    rw [hf.1] at hmem
    obtain ⟨i, hi, hcl⟩ := List.mem_filterMap.mp hmem
    exact hex ⟨i, hi, hcl⟩

open Classical in
theorem mem_distintos (cl : List tipos.H256) (k : tipos.H256) (n i : ℕ) :
    i ∈ MVX.distintos cl k n ↔ i < n ∧ cl[i]? ≠ some k := by
  unfold MVX.distintos
  simp [List.mem_filter]

open Classical in
/-- Sacar una raiz, sobre el diccionario: esa raiz deja de estar y las demas
    quedan con lo que tenian. -/
theorem dic_sacada {m m' : mapa.MapaVotos} {k : tipos.H256}
    (h : Sacada m k m') (hb : Bien m) :
    Bien m' ∧ ∀ r, dic m' r = if r = k then none else dic m r := by
  have hf : Filtrado m (MVX.distintos m.claves.val k m.claves.val.length) m' :=
    ⟨h.1, h.2.1⟩
  have hnd : (MVX.distintos m.claves.val k m.claves.val.length).Nodup := by
    unfold MVX.distintos
    exact List.Nodup.filter _ List.nodup_range
  have hr : ∀ i ∈ MVX.distintos m.claves.val k m.claves.val.length,
      i < m.claves.val.length := fun i hi => ((mem_distintos _ _ _ _).mp hi).1
  refine ⟨filtrado_bien hf hb hnd hr, fun r => ?_⟩
  rw [dic_filtrado hf hb hnd hr r]
  by_cases hrk : r = k
  · rw [if_pos hrk, if_neg]
    rintro ⟨i, hi, hcl⟩
    exact ((mem_distintos _ _ _ _).mp hi).2 (by rw [hcl, hrk])
  · rw [if_neg hrk]
    by_cases hmem : r ∈ m.claves.val
    · obtain ⟨i, hcl⟩ := List.mem_iff_getElem?.mp hmem
      rw [if_pos ⟨i, (mem_distintos _ _ _ _).mpr
        ⟨(List.getElem?_eq_some_iff.mp hcl).1, by rw [hcl]; simpa using hrk⟩, hcl⟩]
    · rw [dic_none m r hmem]
      split <;> rfl

theorem mem_quedan (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (fs : Std.U64) (i : ℕ) :
    i ∈ quedan j rts fs ↔
      ∃ r, j.claves.val[i]? = some r ∧ quedaB rts fs r = true := by
  unfold quedan marcados
  simp only [List.mem_filter, List.mem_range, List.getElem?_map, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨j.claves.val[i], List.getElem?_eq_getElem hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt] at h
    simpa using h
  · rintro ⟨r, hr, hq⟩
    exact ⟨(List.getElem?_eq_some_iff.mp hr).1, by rw [hr]; simp [hq]⟩

open Classical in
/-- Finalizar, sobre el diccionario: quedan las raices que cumplen `Queda`,
    con lo que tenian. -/
theorem dic_finalizado {st st' : tipos.State} {source : tipos.Checkpoint}
    {j j' : mapa.MapaVotos}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    (h : Finalizado st source j rts st' j') (hb : Bien j) :
    Bien j' ∧
    ∀ r, dic j' r = if quedaB rts source.slot r = true then dic j r else none := by
  have hf : Filtrado j (quedan j rts source.slot) j' := ⟨h.2.2.1, h.2.2.2⟩
  have hnd : (quedan j rts source.slot).Nodup := by
    unfold quedan marcados
    exact List.Nodup.filter _ List.nodup_range
  have hr : ∀ i ∈ quedan j rts source.slot, i < j.claves.val.length := by
    intro i hi
    obtain ⟨r, hcl, -⟩ := (mem_quedan _ _ _ _).mp hi
    exact (List.getElem?_eq_some_iff.mp hcl).1
  refine ⟨filtrado_bien hf hb hnd hr, fun r => ?_⟩
  rw [dic_filtrado hf hb hnd hr r]
  by_cases hq : quedaB rts source.slot r = true
  · rw [if_pos hq]
    by_cases hmem : r ∈ j.claves.val
    · obtain ⟨i, hcl⟩ := List.mem_iff_getElem?.mp hmem
      rw [if_pos ⟨i, (mem_quedan _ _ _ _).mpr ⟨r, hcl, hq⟩, hcl⟩]
    · rw [dic_none j r hmem]
      split <;> rfl
  · rw [if_neg hq, if_neg]
    rintro ⟨i, hi, hcl⟩
    obtain ⟨r', hcl', hq'⟩ := (mem_quedan _ _ _ _).mp hi
    rw [hcl] at hcl'
    cases hcl'
    exact hq hq'

/- ====================================================================
   Buscar o crear la entrada y sumarle votos, sobre el diccionario.
   ==================================================================== -/

/-- Despues de `Entrada`, la raiz `k` esta en la posicion `p`, con los votos
    que tenia o con `vc` votos en `false` si no estaba; y las demas raices
    tienen lo que tenian. -/
theorem dic_entrada {j j1 : mapa.MapaVotos} {k : tipos.H256} {vc p : ℕ}
    (he : Entrada j k vc p j1) (hb : Bien j) :
    Bien j1 ∧ j1.claves.val[p]? = some k ∧
    votosDe j1 p = (dic j k).getD (List.replicate vc false) ∧
    ∀ r, r ≠ k → dic j1 r = dic j r := by
  by_cases hk : k ∈ j.claves.val
  · obtain ⟨e, hp, -⟩ := he.1 hk
    subst e
    refine ⟨hb, hp, ?_, fun _ _ => rfl⟩
    rw [dic_de_posicion j1 k p hb.1 hp]
    rfl
  · obtain ⟨hc, hv, hp⟩ := he.2 hk
    have hlen : j1.valores.val.length = j.valores.val.length + 1 := by
      have := congrArg List.length hv
      simpa using this
    have hb1 : Bien j1 := by
      refine ⟨?_, ?_⟩
      · rw [hc]
        refine List.nodup_append.mpr ⟨hb.1, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        have e : y = k := by simpa using hy
        rw [e]
        intro hxy
        exact hk (hxy ▸ hx)
      · rw [hc, hlen, List.length_append, hb.2]
        rfl
    have hpk : j1.claves.val[p]? = some k := by
      rw [hc, hp]
      simp
    have hvp : votosDe j1 p = List.replicate vc false := by
      have e : (j1.valores.val[p]?).map (·.val) = some (List.replicate vc false) := by
        have e0 := congrArg (fun l => l[p]?) hv
        simp only [List.getElem?_map] at e0
        rw [e0, hp, hb.2]
        simp
      show ((j1.valores.val[p]?).map (·.val)).getD [] = List.replicate vc false
      rw [e]
      rfl
    refine ⟨hb1, hpk, ?_, ?_⟩
    · rw [hvp, dic_none j k hk]
      rfl
    · intro r hrk
      by_cases hmem : r ∈ j.claves.val
      · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hmem
        have hql := (List.getElem?_eq_some_iff.mp hq).1
        have hq1 : j1.claves.val[q]? = some r := by
          rw [hc, List.getElem?_append_left hql]
          exact hq
        have hvq : votosDe j1 q = votosDe j q := by
          have e0 := congrArg (fun l => l[q]?) hv
          simp only [List.getElem?_map] at e0
          have hlv := hb.2
          rw [List.getElem?_append_left (by rw [List.length_map]; omega)] at e0
          simp only [List.getElem?_map] at e0
          show ((j1.valores.val[q]?).map (·.val)).getD [] =
            ((j.valores.val[q]?).map (·.val)).getD []
          rw [e0]
        rw [dic_de_posicion j1 r q hb1.1 hq1, dic_de_posicion j r q hb.1 hq, hvq]
      · rw [dic_none j r hmem, dic_none j1 r]
        rw [hc]
        intro hx
        rcases List.mem_append.mp hx with h1 | h1
        · exact hmem h1
        · exact hrk (by simpa using h1)

open Classical in
/-- Despues de `Sumados` en la posicion de `k`, esa raiz tiene los votos
    sumados y las demas lo que tenian. -/
theorem dic_sumados {j1 j2 : mapa.MapaVotos} {k : tipos.H256} {p : ℕ}
    {bits : List Bool}
    (hs : Sumados j1 p bits j2) (hb : Bien j1) (hp : j1.claves.val[p]? = some k) :
    Bien j2 ∧
    ∀ r, dic j2 r = if r = k then some (agregar (votosDe j1 p) bits) else dic j1 r := by
  obtain ⟨hc, hl, hv⟩ := hs
  have hb2 : Bien j2 := ⟨by rw [hc]; exact hb.1, by rw [hc, hl]; exact hb.2⟩
  refine ⟨hb2, fun r => ?_⟩
  by_cases hmem : r ∈ j1.claves.val
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hmem
    rw [dic_de_posicion j2 r q hb2.1 (by rw [hc]; exact hq), hv q]
    by_cases hrk : r = k
    · subst hrk
      have e : q = p := SER.unico_de_nodup _ hb.1 r p q hp hq
      rw [if_pos e, if_pos rfl]
    · have hqp : q ≠ p := by
        intro e
        rw [e, hp] at hq
        exact hrk (Option.some.inj hq).symm
      rw [if_neg hqp, if_neg hrk, dic_de_posicion j1 r q hb.1 hq]
  · have hrk : r ≠ k := fun e => hmem (e ▸ List.mem_of_getElem? hp)
    rw [if_neg hrk, dic_none j1 r hmem, dic_none j2 r (by rw [hc]; exact hmem)]

open Classical in
/-- Las dos juntas: lo que hace un voto que cuenta con el diccionario. -/
theorem dic_voto {j j1 j2 : mapa.MapaVotos} {k : tipos.H256} {vc p : ℕ}
    {bits : List Bool}
    (he : Entrada j k vc p j1) (hs : Sumados j1 p bits j2) (hb : Bien j) :
    Bien j2 ∧
    votosDe j2 p = agregar ((dic j k).getD (List.replicate vc false)) bits ∧
    ∀ r, dic j2 r =
      if r = k then some (agregar ((dic j k).getD (List.replicate vc false)) bits)
      else dic j r := by
  obtain ⟨hb1, hpk, hvp, hresto⟩ := dic_entrada he hb
  obtain ⟨hb2, hd⟩ := dic_sumados hs hb1 hpk
  refine ⟨hb2, ?_, fun r => ?_⟩
  · rw [hs.2.2 p, if_pos rfl, hvp]
  · rw [hd r, hvp]
    by_cases hrk : r = k
    · rw [if_pos hrk, if_pos hrk]
    · rw [if_neg hrk, if_neg hrk, hresto r hrk]

/- ====================================================================
   Una attestation y el lazo, sobre el diccionario.
   ==================================================================== -/

/-- Un diccionario de votos: a cada raiz, su lista de votos si la tiene. -/
abbrev Dic := tipos.H256 → Option (List Bool)

/-- Lo que lleva el lazo, con el mapa de votos como diccionario. -/
abbrev EstD := tipos.State × Dic × core.option.Option stf.Error

/-- Los votos del target despues de sumarle los participantes: los que tenia,
    o `vc` votos en `false` si no tenia entrada, con los bits sumados. -/
def votosNuevos (D : Dic) (vc : Std.Usize) (d : tipos.AttestationData)
    (bits : List Bool) : List Bool :=
  agregar ((D d.target.root).getD (List.replicate vc.val false)) bits

open Classical in
/-- Lo que hace UNA attestation, con el mapa de votos como diccionario. Los
    mismos ocho casos de `ESP.Paso`; el mapa aparece solo como "los votos
    de tal raiz". -/
inductive PasoD
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (vc : Std.Usize) (d : tipos.AttestationData) (bits : List Bool) : EstD → EstD → Prop
  | ya_fallo (st : tipos.State) (D : Dic) (e : stf.Error) :
      PasoD rts vc d bits (st, D, some e) (st, D, some e)
  | descartado (st : tipos.State) (D : Dic) :
      ¬ VotoCuenta st d → ¬ VotoInvalidaElBloque st d →
      PasoD rts vc d bits (st, D, none) (st, D, none)
  | invalida (st : tipos.State) (D : Dic) (e : stf.Error) :
      ErrorDeVoto st d e →
      PasoD rts vc d bits (st, D, none) (st, D, some e)
  | sin_participantes (st : tipos.State) (D : Dic) :
      VotoCuenta st d → true ∉ bits →
      PasoD rts vc d bits (st, D, none) (st, D, some stf.Error.EmptyAggregationBits)
  | bit_fuera (st : tipos.State) (D : Dic) (ix : Std.Usize) :
      VotoCuenta st d → true ∈ bits →
      vc.val ≤ ix.val → bits[ix.val]? = some true →
      (∀ k, vc.val ≤ k → k < ix.val → bits[k]? ≠ some true) →
      PasoD rts vc d bits (st, D, none)
        (st, D, some (stf.Error.AggregationBitsOutOfBounds ix vc))
  /-- Suma sin llegar a los dos tercios: el target queda con los votos
      nuevos, y las demas raices como estaban. -/
  | suma (st : tipos.State) (D D' : Dic) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      (∀ r, D' r = if r = d.target.root then some (votosNuevos D vc d bits) else D r) →
      3 * (votosNuevos D vc d bits).count true < 2 * vc.val →
      PasoD rts vc d bits (st, D, none) (st, D', none)
  /-- Llega a los dos tercios y no finaliza: el target queda justificado y
      su raiz sale del diccionario. -/
  | justifica (st : tipos.State) (D D' : Dic) (sb : ssz.SszBitlist 262144#usize) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      2 * vc.val ≤ 3 * (votosNuevos D vc d bits).count true →
      sb.bits.val = st.justified_slots.bits.val.set
        (d.target.slot.val - st.latest_finalized.slot.val - 1) true →
      (∀ r, D' r = if r = d.target.root then none else D r) →
      ¬ Finaliza (conJustificado st d sb) d.source d.target →
      PasoD rts vc d bits (st, D, none) (conJustificado st d sb, D', none)
  /-- Llega a los dos tercios y finaliza el source: ademas salen del
      diccionario las raices que no cumplen `Queda`. -/
  | finaliza (st st4 : tipos.State) (D D' : Dic) (sb : ssz.SszBitlist 262144#usize) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      2 * vc.val ≤ 3 * (votosNuevos D vc d bits).count true →
      sb.bits.val = st.justified_slots.bits.val.set
        (d.target.slot.val - st.latest_finalized.slot.val - 1) true →
      Finaliza (conJustificado st d sb) d.source d.target →
      st4 = { conJustificado st d sb with latest_finalized := d.source,
                                           justified_slots := st4.justified_slots } →
      st4.justified_slots.bits.val = sb.bits.val.drop
        (d.source.slot.val - st.latest_finalized.slot.val) →
      (∀ r, D' r = if r = d.target.root then none
                   else if quedaB rts d.source.slot r = true then D r else none) →
      PasoD rts vc d bits (st, D, none) (st4, D', none)

open Classical in
/-- Un `Paso` sobre el mapa es un `PasoD` sobre su diccionario, y deja un
    mapa bien formado. -/
theorem paso_a_dic
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) (hb : Bien j) :
    Bien j' ∧ PasoD rts vc d bits (st, dic j, f) (st', dic j', f') := by
  cases h with
  | ya_fallo _ _ e => exact ⟨hb, PasoD.ya_fallo _ _ e⟩
  | descartado _ _ h1 h2 => exact ⟨hb, PasoD.descartado _ _ h1 h2⟩
  | invalida _ _ e he => exact ⟨hb, PasoD.invalida _ _ e he⟩
  | sin_participantes _ _ hc hno => exact ⟨hb, PasoD.sin_participantes _ _ hc hno⟩
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => exact ⟨hb, PasoD.bit_fuera _ _ ix hc hsi g1 g2 g3⟩
  | suma _ _ j1 _ p hc hsi hd he hs hm =>
    obtain ⟨hb2, hvp, hD⟩ := dic_voto he hs hb
    refine ⟨hb2, PasoD.suma _ _ _ hc hsi hd hD ?_⟩
    unfold votosNuevos
    rw [← hvp]
    exact hm
  | justifica _ _ j1 j2 _ p sb hc hsi hd he hs hm hbit hsac hnf =>
    obtain ⟨hb2, hvp, hD⟩ := dic_voto he hs hb
    obtain ⟨hb3, hD3⟩ := dic_sacada hsac hb2
    refine ⟨hb3, PasoD.justifica _ _ _ sb hc hsi hd ?_ hbit ?_ hnf⟩
    · unfold votosNuevos
      rw [← hvp]
      exact hm
    · intro r
      rw [hD3 r, hD r]
      by_cases hrk : r = d.target.root
      · rw [if_pos hrk, if_pos hrk]
      · rw [if_neg hrk, if_neg hrk, if_neg hrk]
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd he hs hm hbit hsac hf hfin =>
    obtain ⟨hb2, hvp, hD⟩ := dic_voto he hs hb
    obtain ⟨hb3, hD3⟩ := dic_sacada hsac hb2
    obtain ⟨hb4, hD4⟩ := dic_finalizado hfin hb3
    refine ⟨hb4, PasoD.finaliza _ _ _ _ sb hc hsi hd ?_ hbit hf hfin.1 hfin.2.1 ?_⟩
    · unfold votosNuevos
      rw [← hvp]
      exact hm
    · intro r
      rw [hD4 r, hD3 r, hD r]
      by_cases hrk : r = d.target.root
      · rw [if_pos hrk, if_pos hrk]
        split <;> rfl
      · rw [if_neg hrk, if_neg hrk, if_neg hrk]

/-- Correr las primeras `i` attestations, sobre el diccionario. -/
inductive CorreD
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (s0 : EstD) : ℕ → EstD → Prop
  | cero : CorreD atts vc rts s0 0 s0
  | mas (i : ℕ) (d : tipos.AttestationData) (s s' : EstD) :
      CorreD atts vc rts s0 i s →
      (DAT.datosDe atts)[i]? = some d →
      PasoD rts vc d (bitsDe atts i) s s' →
      CorreD atts vc rts s0 (i + 1) s'

/-- El lazo entero pasa al diccionario. -/
theorem corre_a_dic
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s) (hb : Bien s0.2.1) :
    Bien s.2.1 ∧
    CorreD atts vc rts (s0.1, dic s0.2.1, s0.2.2) n (s.1, dic s.2.1, s.2.2) := by
  induction h with
  | cero => exact ⟨hb, CorreD.cero⟩
  | mas i d s s' hc hd hp ih =>
    obtain ⟨hbs, hcd⟩ := ih
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    obtain ⟨hb', hpd⟩ := paso_a_dic hp hbs
    exact ⟨hb', CorreD.mas i d _ _ hcd hd hpd⟩

/-- El diccionario del que parte el lazo: cada raiz pendiente del estado con
    su tramo de la lista plana de votos, y nada mas. -/
theorem dic_inicial (st : tipos.State) (vc : Std.Usize) (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup) :
    Bien m ∧
    (∀ i r, st.justifications_roots.items.val[i]? = some r →
       dic m r = some (SEG.segmento st.justifications_validators.bits.val i vc.val)) ∧
    (∀ r, r ∉ st.justifications_roots.items.val → dic m r = none) := by
  obtain ⟨hnodup, hlen, hmem, hent⟩ := SEG.construir_mapa_entradas st vc m h hnd
  have hb : Bien m := ⟨hnodup, hlen⟩
  refine ⟨hb, fun i r hi => ?_,
    fun r hr => dic_none m r (fun hc => hr ((hmem r).mp hc))⟩
  have hin : r ∈ m.claves.val := (hmem r).mpr (List.mem_of_getElem? hi)
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hin
  rw [dic_de_posicion m r p hb.1 hp]
  show some (((m.valores.val[p]?).map (·.val)).getD []) = _
  rw [hent p i r hp hi]
  rfl

/- ====================================================================
   Ninguna lista de votos pasa de `vc`: hace falta para serializar.
   ==================================================================== -/

/-- Ninguna lista de votos del mapa tiene mas de `vc` votos. -/
def Acotado (vc : ℕ) (m : mapa.MapaVotos) : Prop :=
  ∀ q, (votosDe m q).length ≤ vc

theorem votosDe_fuera (m : mapa.MapaVotos) (q : ℕ)
    (h : (m.valores.val.map (·.val))[q]? = none) : votosDe m q = [] := by
  rw [List.getElem?_map] at h
  show ((m.valores.val[q]?).map (·.val)).getD [] = []
  rw [h]
  rfl

theorem votosDe_en (m : mapa.MapaVotos) (q : ℕ) (v : List Bool)
    (h : (m.valores.val.map (·.val))[q]? = some v) : votosDe m q = v := by
  rw [List.getElem?_map] at h
  show ((m.valores.val[q]?).map (·.val)).getD [] = v
  rw [h]
  rfl

theorem acotado_filtrado {m m' : mapa.MapaVotos} {idxs : List ℕ} {vc : ℕ}
    (hf : Filtrado m idxs m') (hr : ∀ i ∈ idxs, i < m.claves.val.length)
    (ha : Acotado vc m) : Acotado vc m' := by
  intro q
  cases hq : idxs[q]? with
  | some i =>
    rw [(filtrado_posicion hf hr q i hq).2]
    exact ha i
  | none =>
    rw [votosDe_fuera m' q (by rw [hf.2, List.getElem?_map, hq]; rfl)]
    simp

theorem acotado_entrada {j j1 : mapa.MapaVotos} {k : tipos.H256} {vc p : ℕ}
    (he : Entrada j k vc p j1) (ha : Acotado vc j) : Acotado vc j1 := by
  by_cases hk : k ∈ j.claves.val
  · obtain ⟨e, -, -⟩ := he.1 hk
    rw [e]
    exact ha
  · obtain ⟨-, hv, -⟩ := he.2 hk
    intro q
    rcases Nat.lt_trichotomy q (j.valores.val.map (·.val)).length with hlt | heq | hgt
    · have e : votosDe j1 q = votosDe j q := by
        have h1 : (j1.valores.val.map (·.val))[q]? = (j.valores.val.map (·.val))[q]? := by
          rw [hv, List.getElem?_append_left hlt]
        cases hx : (j.valores.val.map (·.val))[q]? with
        | none => rw [votosDe_fuera j q hx, votosDe_fuera j1 q (by rw [h1, hx])]
        | some v => rw [votosDe_en j q v hx, votosDe_en j1 q v (by rw [h1, hx])]
      rw [e]
      exact ha q
    · rw [votosDe_en j1 q (List.replicate vc false) (by rw [hv, heq]; simp)]
      simp
    · rw [votosDe_fuera j1 q (by
        rw [hv]
        apply List.getElem?_eq_none
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)]
      simp

theorem acotado_sumados {j1 j2 : mapa.MapaVotos} {p vc : ℕ} {bits : List Bool}
    (hs : Sumados j1 p bits j2) (ha : Acotado vc j1) : Acotado vc j2 := by
  intro q
  rw [hs.2.2 q]
  by_cases hqp : q = p
  · rw [if_pos hqp, agregar_length]
    exact ha p
  · rw [if_neg hqp]
    exact ha q

/-- Un `Paso` conserva la cota. -/
theorem paso_acotado
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) (ha : Acotado vc.val j) :
    Acotado vc.val j' := by
  cases h with
  | ya_fallo _ _ e => exact ha
  | descartado _ _ h1 h2 => exact ha
  | invalida _ _ e he => exact ha
  | sin_participantes _ _ hc hno => exact ha
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => exact ha
  | suma _ _ j1 _ p hc hsi hd he hs hm =>
    exact acotado_sumados hs (acotado_entrada he ha)
  | justifica _ _ j1 j2 _ p sb hc hsi hd he hs hm hbit hsac hnf =>
    have h2 := acotado_sumados hs (acotado_entrada he ha)
    exact acotado_filtrado (m := j2) ⟨hsac.1, hsac.2.1⟩
      (fun i hi => ((mem_distintos _ _ _ _).mp hi).1) h2
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd he hs hm hbit hsac hf hfin =>
    have h2 := acotado_sumados hs (acotado_entrada he ha)
    have h3 : Acotado vc.val j3 := acotado_filtrado (m := j2) ⟨hsac.1, hsac.2.1⟩
      (fun i hi => ((mem_distintos _ _ _ _).mp hi).1) h2
    exact acotado_filtrado (m := j3) ⟨hfin.2.2.1, hfin.2.2.2⟩
      (fun i hi => by
        obtain ⟨r, hcl, -⟩ := (mem_quedan _ _ _ _).mp hi
        exact (List.getElem?_eq_some_iff.mp hcl).1) h3

theorem corre_acotado
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s) (ha : Acotado vc.val s0.2.1) :
    Acotado vc.val s.2.1 := by
  induction h with
  | cero => exact ha
  | mas i d s s' hc hd hp ih =>
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    exact paso_acotado hp ih

/- ====================================================================
   La serializacion, y el bloque aceptado, sobre el diccionario.
   ==================================================================== -/

theorem dic_esta_iff (m : mapa.MapaVotos) (hb : Bien m) (r : tipos.H256) :
    r ∈ m.claves.val ↔ dic m r ≠ none := by
  constructor
  · intro hmem
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hmem
    rw [dic_de_posicion m r p hb.1 hp]
    simp
  · intro hne
    by_contra hno
    exact hne (dic_none m r hno)

/-- Lo que la serializacion escribe en el estado, dicho con el diccionario:
    las raices que tienen entrada, en orden y sin repetir, y por cada una un
    tramo de `vc` bits con sus votos. -/
def EscribeD (stL : tipos.State) (D : Dic) (vc : ℕ) (st' : tipos.State) : Prop :=
  st' = { stL with justifications_roots := st'.justifications_roots,
                   justifications_validators := st'.justifications_validators } ∧
  st'.justifications_roots.items.val.Pairwise ORD.MenorIgual ∧
  st'.justifications_roots.items.val.Nodup ∧
  (∀ r, r ∈ st'.justifications_roots.items.val ↔ D r ≠ none) ∧
  st'.justifications_validators.bits.val.length =
    st'.justifications_roots.items.val.length * vc ∧
  ∀ i r v, st'.justifications_roots.items.val[i]? = some r → D r = some v →
    ∀ k, k < vc →
      st'.justifications_validators.bits.val[i * vc + k]? =
        some (decide (v[k]? = some true))

theorem serializa_dic (stL st' : tipos.State) (jL : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications stL jL vc = ok st')
    (hb : Bien jL) (ha : Acotado vc.val jL) :
    EscribeD stL (dic jL) vc.val st' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := SER.serialize_exacta stL st' jL vc h hb.1 ha
  refine ⟨h1, h2, h3.nodup_iff.mpr hb.1, fun r => ?_, ?_, ?_⟩
  · rw [h3.mem_iff]
    exact dic_esta_iff jL hb r
  · rw [h4, h3.length_eq]
  · intro i r v hi hD k hk
    have hmem : r ∈ jL.claves.val := (dic_esta_iff jL hb r).mpr (by rw [hD]; simp)
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hmem
    rw [dic_de_posicion jL r p hb.1 hp] at hD
    cases hD
    exact h5 i r hi p k hp hk

/-- Un bloque que `process_attestations` acepta, con el mapa de votos como
    diccionario de punta a punta. El diccionario del que se parte tiene cada
    raiz pendiente con su tramo; se corren las attestations; y lo que se
    escribe sale del diccionario que queda. Pide que las raices pendientes
    no se repitan. -/
theorem acepta_deja_dic (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    ∃ (vc : Std.Usize)
      (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
      (D0 DL : Dic) (stL : tipos.State),
      vc.val = state.validators.items.val.length ∧
      stf.construir_root_to_slot state = ok rts ∧
      (∀ i r, state.justifications_roots.items.val[i]? = some r →
         D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
      (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
      CorreD atts vc rts (state, D0, none) atts.items.val.length (stL, DL, none) ∧
      EscribeD stL DL vc.val st' := by
  obtain ⟨vc, j0, rts, stL, jL, hvc, hj0, hrts, hcorre, hser⟩ :=
    process_attestations_acepta_es_correr h64 state st' atts h
  obtain ⟨hb0, hd1, hd2⟩ := dic_inicial state vc j0 hj0 hnd
  have ha0 : Acotado vc.val j0 := by
    intro q
    have hva := of_triple_mayThrow (MV.construir_mapa_acotados_spec state vc) hj0
    cases hq : (j0.valores.val.map (·.val))[q]? with
    | none =>
      rw [votosDe_fuera j0 q hq]
      simp
    | some v =>
      rw [votosDe_en j0 q v hq]
      rw [List.getElem?_map] at hq
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hq
      exact hva x (List.mem_of_getElem? hx)
  obtain ⟨hbL, hcd⟩ := corre_a_dic hcorre hb0
  have haL := corre_acotado hcorre ha0
  exact ⟨vc, rts, dic j0, dic jL, stL, hvc, hrts, hd1, hd2, hcd,
    serializa_dic stL st' jL vc hser hbL haL⟩

/-- Lo mismo en todo estado alcanzable desde el genesis, donde las raices
    pendientes no se repiten. -/
theorem acepta_deja_dic_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable state)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    ∃ (vc : Std.Usize)
      (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
      (D0 DL : Dic) (stL : tipos.State),
      vc.val = state.validators.items.val.length ∧
      stf.construir_root_to_slot state = ok rts ∧
      (∀ i r, state.justifications_roots.items.val[i]? = some r →
         D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
      (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
      CorreD atts vc rts (state, D0, none) atts.items.val.length (stL, DL, none) ∧
      EscribeD stL DL vc.val st' :=
  acepta_deja_dic h64 state st' atts h (RZ.alcanzable_raices state halc).1

end DIC

/- ===========================================================================
   Teorema 46 — que raices sobreviven a una finalizacion, sin el `HashMap`

   En los teoremas 31, 43 y 45, que raices quedan en el mapa de votos
   despues de finalizar estaba dicho con `Queda`: una consulta al `HashMap`
   `root_to_slot`. Era lo unico de la descripcion del lazo que nombraba una
   llamada. Aca se dice sobre el historial del estado.

   Que se prueba:

   - `hm_buscar_exacta` y `hm_poner_exacta`: `get` e `insert` del `HashMap`,
     exactos, sobre la lista de pares con que esta modelado. `busca l q` es
     el valor del primer par con clave `q`.
   - `construir_rts_exacta`: el mapa que arma `construir_root_to_slot` tiene,
     para cada raiz, el ULTIMO slot posterior al finalizado donde aparece en
     el historial, y nada si no aparece.
   - `queda_pura`: `Queda rts fs root` equivale a `QuedaPura`: la raiz
     aparece en el historial en un slot posterior al finalizado del estado y
     posterior a `fs`.
   - `acepta_deja_puro`: el bloque aceptado del teorema 45, sin nombrar
     ninguna llamada. Y `acepta_deja_puro_alcanzable`.

   Como. El lazo recorre los slots en orden creciente. El invariante,
   `Visto`, dice para cada raiz lo que el mapa tiene despues de los slots
   recorridos. Como los slots crecen, el que ya estaba es siempre menor que
   el nuevo: la rama "me quedo con el viejo" del codigo no se toma nunca, y
   se cierra por contradiccion.

   Lo que NO esta: el `HashMap` sigue apareciendo como testigo en el
   enunciado (`rts`); lo que se sabe de el es la unica propiedad que se usa.
   Y todo esto es sobre el modelo del `HashMap` como lista de pares, que es
   un supuesto escrito a mano: que el `HashMap` de Rust se comporta asi no
   esta demostrado. Pide `usize` de 64 bits.
   =========================================================================== -/

namespace RTS
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT ESP DIC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   El `HashMap`, exacto: buscar e insertar sobre la lista de pares.
   ==================================================================== -/

open Classical in
/-- Lo que hay para la clave `q` en una lista de pares: el valor del primer
    par con esa clave. -/
noncomputable def busca {V : Type} (l : List (tipos.H256 × V)) (q : tipos.H256) : Option V :=
  (l.find? (fun p => decide (p.1 = q))).map (·.2)

open Classical in
theorem busca_cons {V : Type} (k : tipos.H256) (v : V) (l : List (tipos.H256 × V))
    (q : tipos.H256) : busca ((k, v) :: l) q = if k = q then some v else busca l q := by
  unfold busca
  by_cases h : k = q <;> simp [h]

open Classical in
/-- `get` del `HashMap`, exacto. -/
theorem hm_buscar_exacta {V : Type} (l : List (tipos.H256 × V)) (q : tipos.H256) :
    std.collections.hash.map.HashMap.buscar
      (core.borrow.Borrow.Blanket tipos.H256) tipos.H256.Insts.CoreCmpEq l q
      = ok (busca l q) := by
  induction l with
  | nil => rfl
  | cons p resto ih =>
    obtain ⟨k, v⟩ := p
    obtain ⟨b, hb⟩ := h256_eq_devuelve k q
    have hiff := RZ.h256_eq_iff k q b hb
    simp only [std.collections.hash.map.HashMap.buscar, core.borrow.Borrow.Blanket]
    simp [hb]
    cases b
    · have hne : ¬ k = q := fun e => by
        have ht := hiff.mpr e
        cases ht
      simp [busca_cons, hne]
      simpa [core.borrow.Borrow.Blanket] using ih
    · have he : k = q := hiff.mp rfl
      simp [busca_cons, he]

open Classical in
/-- `insert` sobre la lista de pares, exacto: la clave queda con el valor
    nuevo y las demas con lo que tenian. -/
theorem hm_poner_exacta {V : Type} (l : List (tipos.H256 × V)) (k : tipos.H256) (v : V) :
    ∃ viejo l', std.collections.hash.map.HashMap.poner tipos.H256.Insts.CoreCmpEq l k v
        = ok (viejo, l') ∧
      busca l' k = some v ∧ ∀ r, r ≠ k → busca l' r = busca l r := by
  induction l with
  | nil =>
    refine ⟨none, [(k, v)], rfl, ?_, ?_⟩
    · rw [busca_cons, if_pos rfl]
    · intro r hr
      rw [busca_cons, if_neg (Ne.symm hr)]
  | cons p resto ih =>
    obtain ⟨k', v'⟩ := p
    obtain ⟨viejo, l', hr, h1, h2⟩ := ih
    obtain ⟨b, hb⟩ := h256_eq_devuelve k' k
    have hiff := RZ.h256_eq_iff k' k b hb
    simp only [std.collections.hash.map.HashMap.poner]
    simp [hb]
    cases b
    · have hne : ¬ k' = k := fun e => by
        have ht := hiff.mpr e
        cases ht
      simp [hr]
      refine ⟨?_, ?_⟩
      · rw [busca_cons, if_neg hne]
        exact h1
      · intro r hrk
        rw [busca_cons, busca_cons, h2 r hrk]
    · have he : k' = k := hiff.mp rfl
      simp
      refine ⟨?_, ?_⟩
      · rw [busca_cons, if_pos he]
      · intro r hrk
        have hne : ¬ k' = r := fun e => hrk (e ▸ he.symm ▸ rfl)
        rw [busca_cons, busca_cons, if_neg hne, if_neg hne]

/-- La consulta al mapa de raices a slots, exacta. -/
theorem slot_de_raiz_exacta (rts : MapaSlots) (root : tipos.H256) :
    stf.slot_de_raiz rts root = ok (busca rts.entradas root) := by
  have hb := hm_buscar_exacta rts.entradas root
  cases h : busca rts.entradas root <;>
    simp [stf.slot_de_raiz, std.collections.hash.map.HashMap.get, hb, h]

theorem slot_de_raiz_exacta_spec (m : MapaSlots) (root : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_de_raiz m root
    ⦃ ⇓ r => ⌜ r = busca m.entradas root ⌝ ⦄ :=
  triple_total_of ⟨_, slot_de_raiz_exacta m root, rfl⟩

theorem hm_insert_exacta_spec (m : MapaSlots) (k : tipos.H256) (v : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    std.collections.hash.map.HashMap.insert tipos.H256.Insts.CoreCmpEq
      tipos.H256.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v
    ⦃ ⇓ r => ⌜ busca r.2.entradas k = some v ∧
               ∀ q, q ≠ k → busca r.2.entradas q = busca m.entradas q ⌝ ⦄ :=
  triple_total_of (by
    obtain ⟨viejo, l', hr, h1, h2⟩ := hm_poner_exacta m.entradas k v
    exact ⟨(viejo, { entradas := l' }),
      by simp [std.collections.hash.map.HashMap.insert, hr], h1, h2⟩)

section
attribute [local spec] ssz_get_total

theorem hash_historico_exacta_spec (st : tipos.State) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.hash_historico_en st i
    ⦃ ⇓ r => ⌜ r = st.historical_block_hashes.items.val[i.val]? ⌝ ⦄ := by
  unfold stf.hash_historico_en
  hax_mvcgen
end

/- ====================================================================
   El lazo: a cada raiz, el ultimo slot donde aparece.
   ==================================================================== -/

/-- Lo que el mapa tiene para la raiz `r` despues de recorrer los slots de
    `a` a `i`: nada si no aparecio, o el ultimo slot donde aparecio. -/
def Visto (hist : List tipos.H256) (a i : ℕ) (r : tipos.H256) (o : Option Std.U64) : Prop :=
  match o with
  | none => ∀ s, a ≤ s → s < i → hist[s]? ≠ some r
  | some v => a ≤ v.val ∧ v.val < i ∧ hist[v.val]? = some r ∧
      ∀ s, a ≤ s → s < i → hist[s]? = some r → s ≤ v.val

theorem visto_sin {hist : List tipos.H256} {a i : ℕ} {r : tipos.H256}
    {o : Option Std.U64} (h : Visto hist a i r o) (hno : hist[i]? ≠ some r) :
    Visto hist a (i + 1) r o := by
  cases o with
  | none =>
    intro s h1 h2
    by_cases hs : s < i
    · exact h s h1 hs
    · have e : s = i := by omega
      rw [e]
      exact hno
  | some v =>
    obtain ⟨g1, g2, g3, g4⟩ := h
    refine ⟨g1, by omega, g3, fun s h1 h2 hs => ?_⟩
    by_cases hsi : s < i
    · exact g4 s h1 hsi hs
    · have e : s = i := by omega
      rw [e] at hs
      exact absurd hs hno

theorem visto_con {hist : List tipos.H256} {a i : ℕ} {r : tipos.H256} {v : Std.U64}
    (hai : a ≤ i) (hr : hist[i]? = some r) (hv : v.val = i) :
    Visto hist a (i + 1) r (some v) := by
  refine ⟨by omega, by omega, by rw [hv]; exact hr, fun s _ h2 _ => by omega⟩

section
attribute [local spec] hash_historico_exacta_spec slot_de_raiz_exacta_spec
  hm_insert_exacta_spec IteratorRange_next_spec_u64

theorem construir_rts_loop_exacta (h64 : UScalarTy.Usize.numBits = 64) (a b : Std.U64)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c : tipos.Checkpoint) (h : tipos.H256) (i1 : Std.U64)
    (sl : ssz.SszList tipos.H256 262144#usize) (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (m0 : MapaSlots)
    (h0 : ∀ r, busca m0.entradas r = none) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_root_to_slot_loop { start := a, «end» := b }
      sc i bh c h i1 sl sb sl1 sl2 sb1 m0
    ⦃ PostCond.mayThrow (fun res =>
        ⌜ ∃ n, b.val ≤ n ∧
            ∀ r, Visto sl.items.val a.val n r (busca res.entradas r) ⌝) ⦄ := by
  unfold stf.construir_root_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.U64) × MapaSlots =>
       x.1.«end» = b ∧ a.val ≤ x.1.start.val ∧
       ∀ r, Visto sl.items.val a.val x.1.start.val r (busca x.2.entradas r))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, Nat.le_refl _, fun r => ?_⟩
    rw [h0 r]
    intro s h1 h2
    have h3 : s < a.val := h2
    omega
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hv⟩ := hinv
    simp only at hend hle hv
    subst hend
    unfold stf.construir_root_to_slot_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. el slot no tiene raiz en el historial: no se toca el mapa
    · rename_i hlt s hs o hon hget
      rw [VI.cast_usize_64 h64] at hget
      refine ⟨by omega, fun r => ?_⟩
      rw [hs]
      exact visto_sin (hv r) (by rw [← hget]; simp)
    -- 2. la raiz no estaba: entra con este slot
    · rename_i hlt s hs o root hos hget o2 ho2 ho2n r hr
      rw [VI.cast_usize_64 h64] at hget
      refine ⟨by omega, fun q => ?_⟩
      rw [hs]
      by_cases hq : q = root
      · rw [hq, hr.1]
        exact visto_con hle hget.symm rfl
      · rw [hr.2 q hq]
        exact visto_sin (hv q) (by
          rw [← hget]
          intro e
          exact hq (Option.some.inj e).symm)
    -- 3. la raiz estaba con un slot mayor: no puede ser, los slots crecen
    · rename_i hlt s hs o root hos hget o2 ho2 delta ho2s hgt r hr
      exfalso
      have hvr := hv root
      rw [← ho2, ho2s] at hvr
      have hd := hvr.2.1
      scalar_tac
    -- 4. la raiz estaba con un slot menor: se reemplaza por este
    · rename_i hlt s hs o root hos hget o2 ho2 delta ho2s hngt r hr
      rw [VI.cast_usize_64 h64] at hget
      refine ⟨by omega, fun q => ?_⟩
      rw [hs]
      by_cases hq : q = root
      · rw [hq, hr.1]
        exact visto_con hle hget.symm rfl
      · rw [hr.2 q hq]
        exact visto_sin (hv q) (by
          rw [← hget]
          intro e
          exact hq (Option.some.inj e).symm)
    -- 5. se recorrieron todos los slots
    · rename_i hge
      show ∃ n, hasta.val ≤ n ∧
        ∀ r, Visto sl.items.val a.val n r (busca m.entradas r)
      exact ⟨desde.val, hge, hv⟩
end

theorem add_valor_u64 (x y z : Std.U64) (h : x + y = ok z) : z.val = x.val + y.val := by
  have t : ⦃ ⌜ True ⌝ ⦄ (x + y : RustM Std.U64)
      ⦃ PostCond.mayThrow (fun r => ⌜ r.val = x.val + y.val ⌝) ⦄ := by
    hax_mvcgen
  exact of_triple_mayThrow t h

/-- `construir_root_to_slot`, exacta: el mapa tiene, para cada raiz, el
    ULTIMO slot posterior al finalizado donde aparece en el historial; y
    nada si no aparece. -/
theorem construir_rts_exacta (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (rts : MapaSlots) (h : stf.construir_root_to_slot st = ok rts) :
    ∃ n, st.historical_block_hashes.items.val.length ≤ n ∧
      ∀ r, Visto st.historical_block_hashes.items.val
             (st.latest_finalized.slot.val + 1) n r (busca rts.entradas r) := by
  unfold stf.construir_root_to_slot at h
  obtain ⟨m0, hm0, h⟩ := bind_da_ok h
  obtain ⟨a, ha, h⟩ := bind_da_ok h
  obtain ⟨desde, hdesde, h⟩ := bind_da_ok h
  obtain ⟨i1, hi1, h⟩ := bind_da_ok h
  obtain ⟨b, hb, h⟩ := bind_da_ok h
  have em : m0.entradas = [] := by
    simp [std.collections.hash.map.HashMapKVRandomStateGlobal.new] at hm0
    rw [← hm0]
  have ei : i1.val = st.historical_block_hashes.items.val.length :=
    NP4.de_total (ssz_len_total st.historical_block_hashes) hi1
  have eb : b = UScalar.cast .U64 i1 := by
    have hb' : (ok (UScalar.cast .U64 i1) : RustM Std.U64) = ok b := hb
    simp only [RustM.ok.injEq] at hb'
    exact hb'.symm
  have ebv : b.val = st.historical_block_hashes.items.val.length := by
    rw [eb, HDR.cast_u64_de_usize h64, ei]
  have e1 : (1#u64 : Std.U64).val = 1 := rfl
  obtain ⟨n, hn, hvis⟩ := of_triple_mayThrow
    (construir_rts_loop_exacta h64 desde b _ _ _ _ _ _ _ _ _ _ _ m0
      (fun r => by rw [em]; rfl)) h
  cases a with
  | some d =>
    -- `finalizado + 1` no desborda: el recorrido arranca ahi.
    have ed : d = desde := by
      have hd' : (ok d : RustM Std.U64) = ok desde := hdesde
      simpa using hd'
    subst ed
    rcases suma_chequeada_u64_da _ _ _ ha with ⟨e, -⟩ | ⟨s, e, hs⟩
    · cases e
    · injection e with e
      subst e
      refine ⟨n, by omega, ?_⟩
      have ea : d.val = st.latest_finalized.slot.val + 1 := by omega
      rw [← ea]
      exact hvis
  | none =>
    -- `finalizado + 1` desborda (dic 2026: la suma es chequeada y el
    -- recorrido arranca en `u64::MAX`). El historial no llega tan lejos, asi
    -- que no hay ningun slot posterior al finalizado y el mapa queda vacio.
    have ed : core.num.U64.MAX = desde := by
      have hd' : (ok core.num.U64.MAX : RustM Std.U64) = ok desde := hdesde
      simpa using hd'
    have hmx : desde.val = UScalar.max UScalarTy.U64 := by
      rw [← ed]
      simp [core.num.U64.MAX]
      unfold U64.rMax
      scalar_tac
    have hbb : b.val ≤ UScalar.max UScalarTy.U64 := by scalar_tac
    rcases suma_chequeada_u64_da _ _ _ ha with ⟨-, hgt⟩ | ⟨s, e, -⟩
    · refine ⟨st.historical_block_hashes.items.val.length, Nat.le_refl _, fun r => ?_⟩
      have hv := hvis r
      generalize busca rts.entradas r = o at hv ⊢
      cases o with
      | none =>
        simp only [Visto]
        intro s h1 h2
        omega
      | some v =>
        simp only [Visto] at hv
        obtain ⟨h1, -, h3, -⟩ := hv
        have h4 := (List.getElem?_eq_some_iff.mp h3).1
        omega
    · cases e

/- ====================================================================
   Que raices sobreviven a una finalizacion, sin el `HashMap`.
   ==================================================================== -/

/-- La raiz aparece en el historial en un slot posterior al finalizado del
    estado y posterior a `fs`. -/
def QuedaPura (st : tipos.State) (fs : ℕ) (root : tipos.H256) : Prop :=
  ∃ s, st.latest_finalized.slot.val < s ∧ fs < s ∧
    st.historical_block_hashes.items.val[s]? = some root

/-- `Queda`, que estaba dicho con una consulta al `HashMap`, dicho sobre el
    historial del estado del que el `HashMap` se armo. -/
theorem queda_pura (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (rts : MapaSlots) (h : stf.construir_root_to_slot st = ok rts)
    (fs : Std.U64) (root : tipos.H256) :
    Queda rts fs root ↔ QuedaPura st fs.val root := by
  obtain ⟨n, hn, hvis⟩ := construir_rts_exacta h64 st rts h
  have hv := hvis root
  unfold Queda QuedaPura
  rw [slot_de_raiz_exacta]
  constructor
  · rintro ⟨slot, hs, hfs⟩
    simp only [RustM.ok.injEq] at hs
    rw [hs] at hv
    obtain ⟨g1, -, g3, -⟩ := hv
    exact ⟨slot.val, by omega, hfs, g3⟩
  · rintro ⟨s, h1, h2, h3⟩
    have hsl := (List.getElem?_eq_some_iff.mp h3).1
    cases hb : busca rts.entradas root with
    | none =>
      rw [hb] at hv
      exact absurd h3 (hv s (by omega) (by omega))
    | some v =>
      rw [hb] at hv
      obtain ⟨-, -, -, g4⟩ := hv
      have hsv := g4 s (by omega) (by omega) h3
      exact ⟨v, rfl, by omega⟩

theorem quedaB_pura (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (rts : MapaSlots) (h : stf.construir_root_to_slot st = ok rts)
    (fs : Std.U64) (root : tipos.H256) :
    quedaB rts fs root = true ↔ QuedaPura st fs.val root :=
  (quedaB_iff rts fs root).trans (queda_pura h64 st rts h fs root)

/-- Un bloque que `process_attestations` acepta, sin nombrar ninguna
    llamada. Del `HashMap` queda solo un testigo, `rts`, del que se usa una
    unica propiedad: que raices deja una finalizacion. -/
theorem acepta_deja_puro (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    ∃ (vc : Std.Usize)
      (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
      (D0 DL : Dic) (stL : tipos.State),
      vc.val = state.validators.items.val.length ∧
      (∀ fs root, quedaB rts fs root = true ↔ QuedaPura state fs.val root) ∧
      (∀ i r, state.justifications_roots.items.val[i]? = some r →
         D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
      (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
      CorreD atts vc rts (state, D0, none) atts.items.val.length (stL, DL, none) ∧
      EscribeD stL DL vc.val st' := by
  obtain ⟨vc, rts, D0, DL, stL, h1, h2, h3, h4, h5, h6⟩ :=
    acepta_deja_dic h64 state st' atts h hnd
  exact ⟨vc, rts, D0, DL, stL, h1, fun fs root => quedaB_pura h64 state rts h2 fs root,
    h3, h4, h5, h6⟩

/-- Lo mismo en todo estado alcanzable desde el genesis. -/
theorem acepta_deja_puro_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable state)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    ∃ (vc : Std.Usize)
      (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
      (D0 DL : Dic) (stL : tipos.State),
      vc.val = state.validators.items.val.length ∧
      (∀ fs root, quedaB rts fs root = true ↔ QuedaPura state fs.val root) ∧
      (∀ i r, state.justifications_roots.items.val[i]? = some r →
         D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
      (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
      CorreD atts vc rts (state, D0, none) atts.items.val.length (stL, DL, none) ∧
      EscribeD stL DL vc.val st' :=
  acepta_deja_puro h64 state st' atts h (RZ.alcanzable_raices state halc).1

end RTS

/- ===========================================================================
   Teorema 51 — el slot del justificado vigente esta marcado como justificado

   Al comparar con el modelo de la especificacion (ContraLeanSpec.lean)
   aparecio una diferencia: al justificar, el modelo se queda con el target
   solo si su slot es mayor que el del justificado vigente, y el codigo si
   es mayor o igual. Con los dos slots iguales dejan checkpoints distintos.
   Aca se prueba que eso no pasa en ningun estado alcanzable.

   Que se prueba:

   - `JustBien st`: el slot de `latest_justified` no pasa del finalizado, o
     su bit en la ventana de slots justificados esta prendido.
   - `paso_conserva` y `corre_conserva`: una attestation, sea cual sea el
     caso de `Paso`, conserva el invariante; y el lazo entero tambien.
   - `state_transition_conserva_just`: la transicion de un bloque lo
     conserva, acepte o rechace.
   - `alcanzable_just`: vale en todo estado alcanzable desde el genesis.
   - `sin_empate_alcanzable`: en un estado alcanzable, un voto que cuenta no
     tiene el target en el slot del justificado vigente.

   Como. Un voto que cuenta tiene el target `SinJustificar`: su bit esta
   apagado. Si el slot del justificado vigente esta marcado, no puede ser
   ese. Que esta marcado se conserva: justificar prende el bit del target, o
   deja el justificado viejo con su bit; finalizar corre la ventana y el
   lugar del justificado se corre con ella; el header extiende la ventana
   sin perder bits y al anclar cambia raices, no slots; y `process_slots` y
   la serializacion no tocan nada de esto. El lazo se razona sobre `Paso`
   (teorema 43), que es puro.

   Lo que NO esta: dentro del lazo los estados intermedios no son
   "alcanzables" en el sentido de `Alcanzable`; para ellos el invariante
   sale de `corre_conserva`, no de `alcanzable_just`. Pide `usize` de 64
   bits, por los teoremas del lazo y del header que usa.
   =========================================================================== -/

namespace JB
open mini_stf
open Std.Tactic
open ST3 ST7 JS NP NP2 NP3 NP4 NP5 NP6 NP7 NP8 RV GEN MV VC VI HC ORD RZ EX FIN SER VOT ESP

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- El slot del justificado vigente esta marcado como justificado: o no pasa
    del finalizado, o su bit en la ventana esta prendido. -/
def JustBien (st : tipos.State) : Prop :=
  Justificado st st.latest_justified.slot.val

/-- Depende solo de tres cosas: los dos slots y la ventana. -/
theorem justBien_de_campos {st st' : tipos.State} (h : JustBien st)
    (e1 : st'.latest_justified.slot = st.latest_justified.slot)
    (e2 : st'.latest_finalized.slot = st.latest_finalized.slot)
    (e3 : st'.justified_slots = st.justified_slots) : JustBien st' := by
  unfold JustBien Justificado at *
  rw [e1, e2, e3]
  exact h

/- ====================================================================
   Una attestation conserva el invariante.
   ==================================================================== -/

/-- Justificar el target conserva el invariante: si el justificado pasa a
    ser el target, su bit se acaba de prender; si queda el viejo, su bit
    sigue prendido. -/
theorem justifica_conserva (st : tipos.State) (d : tipos.AttestationData)
    (sb : ssz.SszBitlist 262144#usize) (hc : VotoCuenta st d)
    (hbit : sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true)
    (hb : JustBien st) : JustBien (conJustificado st d sb) := by
  obtain ⟨hft, hbf⟩ := hc.2.1
  have hil := (List.getElem?_eq_some_iff.mp hbf).1
  unfold JustBien Justificado
  show (elegido st d.target).slot.val ≤ st.latest_finalized.slot.val ∨
    sb.bits.val[(elegido st d.target).slot.val - st.latest_finalized.slot.val - 1]? =
      some true
  rw [hbit]
  unfold elegido
  by_cases hge : d.target.slot > st.latest_justified.slot
  · rw [if_pos hge]
    right
    simp [hil]
  · rw [if_neg hge]
    rcases hb with h | h
    · exact Or.inl h
    · right
      by_cases hik : d.target.slot.val - st.latest_finalized.slot.val - 1 =
          st.latest_justified.slot.val - st.latest_finalized.slot.val - 1
      · rw [← hik]
        simp [hil]
      · rw [List.getElem?_set_ne hik]
        exact h

/-- Finalizar el source conserva el invariante: la ventana se corre, y el
    lugar del justificado se corre con ella. -/
theorem finaliza_conserva (st st4 : tipos.State) (d : tipos.AttestationData)
    (sb : ssz.SszBitlist 262144#usize) (j3 j4 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (hf : Finaliza (conJustificado st d sb) d.source d.target)
    (hfin : Finalizado (conJustificado st d sb) d.source j3 rts st4 j4)
    (hb : JustBien (conJustificado st d sb)) : JustBien st4 := by
  obtain ⟨hst4, hbits, -, -⟩ := hfin
  have hfs : st.latest_finalized.slot.val < d.source.slot.val := hf.1
  have e1 : st4.latest_justified = elegido st d.target := by
    rw [hst4]
    rfl
  have e2 : st4.latest_finalized = d.source := by
    rw [hst4]
  have hb' : (elegido st d.target).slot.val ≤ st.latest_finalized.slot.val ∨
      sb.bits.val[(elegido st d.target).slot.val - st.latest_finalized.slot.val - 1]? =
        some true := hb
  have hbits' : st4.justified_slots.bits.val =
      sb.bits.val.drop (d.source.slot.val - st.latest_finalized.slot.val) := hbits
  unfold JustBien Justificado
  rw [e1, e2, hbits']
  by_cases hcs : (elegido st d.target).slot.val ≤ d.source.slot.val
  · exact Or.inl hcs
  · right
    rcases hb' with h | h
    · omega
    · rw [List.getElem?_drop]
      have e : d.source.slot.val - st.latest_finalized.slot.val +
          ((elegido st d.target).slot.val - d.source.slot.val - 1) =
          (elegido st d.target).slot.val - st.latest_finalized.slot.val - 1 := by omega
      rw [e]
      exact h

/-- Una attestation, sea cual sea el caso, conserva el invariante. -/
theorem paso_conserva
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {st st' : tipos.State} {j j' : mapa.MapaVotos}
    {f f' : core.option.Option stf.Error}
    (h : Paso rts vc d bits (st, j, f) (st', j', f')) (hb : JustBien st) :
    JustBien st' := by
  cases h with
  | ya_fallo _ _ e => exact hb
  | descartado _ _ h1 h2 => exact hb
  | invalida _ _ e he => exact hb
  | sin_participantes _ _ hc hno => exact hb
  | bit_fuera _ _ ix hc hsi g1 g2 g3 => exact hb
  | suma _ _ j1 _ p hc hsi hd he hs hm => exact hb
  | justifica _ _ j1 j2 _ p sb hc hsi hd he hs hm hbit hsac hnf =>
    exact justifica_conserva st d sb hc hbit hb
  | finaliza _ _ _ j1 j2 j3 _ p sb hc hsi hd he hs hm hbit hsac hf hfin =>
    exact finaliza_conserva st _ d sb j3 _ rts hf hfin (justifica_conserva st d sb hc hbit hb)

theorem corre_conserva
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {s0 s : Est} {n : ℕ}
    (h : Corre atts vc rts s0 n s) (hb : JustBien s0.1) : JustBien s.1 := by
  induction h with
  | cero => exact hb
  | mas i d s s' hc hd hp ih =>
    obtain ⟨st, j, f⟩ := s
    obtain ⟨st', j', f'⟩ := s'
    exact paso_conserva hp ih

/- ====================================================================
   La transicion entera conserva el invariante.
   ==================================================================== -/

/-- `process_attestations` conserva el invariante, acepte o rechace. -/
theorem atts_conserva (h64 : UScalarTy.Usize.numBits = 64) (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, st'))
    (hb : JustBien state) : JustBien st' := by
  obtain ⟨dist, hdist, hcasos⟩ := CMP.process_attestations_exacta state st' atts res h
  rcases hcasos with ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ |
    ⟨-, -, hlen, -, vc, j0, rts, i1, r, hvc, hj0, hrts, hi1, hloop, hfin⟩
  · rw [e]
    exact hb
  · rw [e]
    exact hb
  · rw [e]
    exact hb
  · rw [e]
    exact hb
  · have hcorre := ESP.lazo_corre h64 atts vc i1 rts state j0 r hi1 hloop
    have hbr : JustBien r.1 := corre_conserva hcorre hb
    rcases hfin with ⟨e, -, -, he⟩ | ⟨-, -, hser⟩
    · rw [he]
      exact hbr
    · exact justBien_de_campos hbr
        (by rw [serialize_no_toca_justified _ _ _ _ hser])
        (by rw [serialize_no_toca_finalized _ _ _ _ hser])
        (VI.serialize_no_toca_ventana _ _ _ _ hser)

theorem anclado_slots (st : tipos.State) (pr : tipos.H256) :
    ((¬ st.latest_block_header.slot = 0#u64 ∧ HDR.anclado st pr = st) ∨
     (st.latest_block_header.slot = 0#u64 ∧
      (HDR.anclado st pr).latest_justified.slot = 0#u64 ∧
      (HDR.anclado st pr).latest_finalized.slot = 0#u64)) ∧
    (HDR.anclado st pr).justified_slots = st.justified_slots := by
  unfold HDR.anclado
  split
  · rename_i h0
    exact ⟨Or.inr ⟨h0, rfl, rfl⟩, rfl⟩
  · rename_i h0
    exact ⟨Or.inl ⟨h0, rfl⟩, rfl⟩

/-- `process_block_header` conserva el invariante, acepte o rechace. Si
    rechaza no toca el estado. Si acepta: o no toca los checkpoints, y
    extender la ventana no pierde bits; o es el primer bloque y los ancla a
    los dos en el slot 0 (dic 2026), donde el justificado no supera al
    finalizado. -/
theorem header_conserva (h64 : UScalarTy.Usize.numBits = 64) (state st' : tipos.State)
    (block : tipos.Block) (res : core.result.Result Unit stf.Error)
    (h : stf.process_block_header state block = ok (res, st'))
    (hb : JustBien state) : JustBien st' := by
  cases res with
  | Err e =>
    rw [HDR.process_block_header_rechaza h64 state st' block e h]
    exact hb
  | Ok u =>
    cases u
    obtain ⟨pr, br, -, -, -, hd1, -, u, -, hext⟩ :=
      HDR.process_block_header_deja h64 state st' block h
    obtain ⟨a12, a3⟩ := anclado_slots state pr
    rcases a12 with ⟨hn0, ea⟩ | ⟨h0, a1, a2⟩
    · have eF : VC.FinTrasHeader state = state.latest_finalized.slot := by
        unfold VC.FinTrasHeader
        rw [if_neg hn0]
      rw [eF] at hext
      have e1 : st'.latest_justified.slot = state.latest_justified.slot := by
        rw [hd1, ea]
      have e2 : st'.latest_finalized.slot = state.latest_finalized.slot := by
        rw [hd1, ea]
      unfold JustBien Justificado at *
      rw [e1, e2]
      rcases hb with hle | hbit
      · exact Or.inl hle
      · exact Or.inr (JS.extend_to_slot_no_pierde_bits _ _ _ _ _ hext _ _ hbit)
    · have e1 : st'.latest_justified.slot = 0#u64 := by
        rw [hd1]
        exact a1
      unfold JustBien Justificado
      left
      rw [e1]
      exact Nat.zero_le _

theorem slots_conserva (state st' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, st')) (hb : JustBien state) :
    JustBien st' :=
  justBien_de_campos hb
    (by rw [(process_slots_no_toca_checkpoints state st' t res h).1])
    (by rw [(process_slots_no_toca_checkpoints state st' t res h).2])
    (VI.process_slots_no_toca_ventana state st' t res h)

theorem header_just_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ UScalarTy.Usize.numBits = 64 → JustBien state → JustBien r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv h64 hb => by
    obtain ⟨res, st'⟩ := v
    exact header_conserva h64 state st' block res hv hb)

theorem atts_just_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ UScalarTy.Usize.numBits = 64 → JustBien state → JustBien r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv h64 hb => by
    obtain ⟨res, st'⟩ := v
    exact atts_conserva h64 state st' atts res hv hb)

theorem slots_just_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ UScalarTy.Usize.numBits = 64 → JustBien state → JustBien r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv _ hb => by
    obtain ⟨res, st'⟩ := v
    exact slots_conserva state st' t res hv hb)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3T.time_block_spec header_just_spec atts_just_spec

theorem process_block_just_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ UScalarTy.Usize.numBits = 64 → JustBien state → JustBien r.2 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | simp_all
end

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_just_spec process_block_just_spec

theorem state_transition_just_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ UScalarTy.Usize.numBits = 64 → JustBien state → JustBien r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | simp_all
end

/-- La transicion de un bloque conserva el invariante, acepte el bloque o
    lo rechace. -/
theorem state_transition_conserva_just (h64 : UScalarTy.Usize.numBits = 64)
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (hb : JustBien state)
    (h : stf.state_transition state block = ok (res, state')) :
    JustBien state' :=
  of_triple_mayThrow (state_transition_just_spec state block) h h64 hb

/-- En todo estado alcanzable desde el genesis, el slot del justificado
    vigente esta marcado como justificado. -/
theorem alcanzable_just (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (ha : Alcanzable st) : JustBien st := by
  induction ha with
  | genesis t vs st h =>
    obtain ⟨-, -, -, -, -, hfj, -⟩ := of_triple_mayThrow (from_genesis_spec t vs) h
    unfold JustBien Justificado
    left
    rw [hfj]
  | paso st st' block res _ h ih =>
    exact state_transition_conserva_just h64 st st' block res ih h

/-- Por eso, en un estado alcanzable, un voto que cuenta no tiene el target
    en el slot del justificado vigente: no hay empate. -/
theorem sin_empate_alcanzable (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (d : tipos.AttestationData) (ha : Alcanzable st) (hc : VotoCuenta st d) :
    st.latest_justified.slot.val ≠ d.target.slot.val := by
  have hj := alcanzable_just h64 st ha
  intro e
  obtain ⟨g1, g2⟩ := hc.2.1
  unfold JustBien at hj
  rw [e] at hj
  rcases hj with h | h
  · omega
  · rw [g2] at h
    cases h

end JB
