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
import MiniStf.Verification.ProofObligations.OrdenamientoPorMezcla

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 70 — que contiene el mapa de votos con raices pendientes repetidas

   El teorema 66 (`SEG.construir_mapa_entradas`) dice que contiene el mapa
   que la STF arma desde el estado, pero pide que las raices pendientes no
   se repitan. Con raices repetidas no habia enunciado: lo cubrian los tests
   y la comparacion ejecutada. La revision de ethlambda lo marco.

   Este teorema saca esa hipotesis. Vale para cualquier estado:

   - el mapa no repite claves y tiene una lista de votos por clave;
   - sus claves son exactamente las raices pendientes del estado;
   - los votos de cada raiz son el segmento de su ULTIMA aparicion en el
     estado, que es lo que deja el `.collect()` a un `HashMap` del original.

   Como se demuestra. Con las raices repetidas `raices_en_orden` dice que no,
   y por el teorema 67 corre el camino que recorre las raices en el orden que
   dio el ordenamiento por mezcla. Ese orden es por raiz y, a igual raiz, por
   indice: las apariciones de una misma raiz quedan juntas y la de indice mas
   alto llega ultima. `poner_al_final` reemplaza los votos cuando la raiz que
   llega es la ultima clave, asi que queda la de indice mas alto.

   Hace falta decir exactamente que hace `poner_al_final` (hasta aca alcanzaba
   con saber que formas puede tomar el mapa) y un invariante del lazo que
   habla de la ultima vuelta en la que aparecio cada raiz.
   =========================================================================== -/

namespace REP
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT RZ ATA SEG HC MZ

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- --------------------------------------------------------------------
   1. `poner_al_final`, exacta.
   -------------------------------------------------------------------- -/

/-- Si `<` dijo que si, es menor. -/
theorem menor_de_lt {c k : tipos.H256}
    (h : core.cmp.PartialOrd.lt.default
      tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok true) : ORD.Menor c k :=
  (NP4.de_total (ORD.lt_default_orden c k) h).mp rfl

/-- Si `<` dijo que no, no es menor. -/
theorem no_menor_de_lt {c k : tipos.H256}
    (h : core.cmp.PartialOrd.lt.default
      tipos.H256.Insts.CoreCmpPartialOrdH256 c k = ok false) : ¬ ORD.Menor c k := by
  intro hm
  have hf := (NP4.de_total (ORD.lt_default_orden c k) h).mpr hm
  cases hf

theorem menor_asim {a b : tipos.H256} (h1 : ORD.Menor a b) (h2 : ORD.Menor b a) :
    False :=
  RZ.menor_irrefl a (RZ.menor_trans h1 h2)

section
attribute [local spec] vec_len_total clave_menor_que_total clave_es_exacta_spec
  push_largo_spec vec_deref_mut_total slice_get_mut_exacta_spec

/-- **`poner_al_final`, exacta.** Con el mapa vacio agrega la clave. Si no,
    mira la ultima clave `c`: si es menor que `k`, agrega `k` al final; si es
    `k`, le reemplaza los votos; si es mayor, no toca nada. -/
theorem poner_al_final_exacta_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_al_final m k v
    ⦃ PostCond.mayThrow (fun r => ⌜
        (m.claves.val = [] →
          r.claves.val = [k] ∧ r.valores.val = m.valores.val ++ [v]) ∧
        (∀ c, m.claves.val[m.claves.val.length - 1]? = some c →
          (ORD.Menor c k →
            r.claves.val = m.claves.val ++ [k] ∧
            r.valores.val = m.valores.val ++ [v]) ∧
          (c = k →
            r.claves.val = m.claves.val ∧
            r.valores.val = m.valores.val.set (m.claves.val.length - 1) v) ∧
          (ORD.Menor k c →
            r.claves.val = m.claves.val ∧ r.valores.val = m.valores.val)) ⌝) ⦄ := by
  unfold mapa.MapaVotos.poner_al_final
  hax_mvcgen
  -- 1. El mapa estaba vacio: se agrega.
  · rename_i n hn0 hn cl hcl vl hvl
    have h0 : m.claves.val.length = 0 := by rw [← hn, hn0]; rfl
    have hnil : m.claves.val = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨fun _ => ⟨?_, hvl⟩, ?_⟩
    · show cl.val = [k]
      rw [hcl, hnil]
      rfl
    · intro c hc
      rw [hnil] at hc
      simp at hc
  -- 2. La ultima clave es menor: se agrega.
  · rename_i n hn0 hn i hi hi1 b hb hbs cl hcl vl hvl
    have hil : i.val = m.claves.val.length - 1 := by scalar_tac
    refine ⟨?_, ?_⟩
    · intro hnil
      exfalso
      have h0 : m.claves.val.length = 0 := by rw [hnil]; rfl
      scalar_tac
    · intro c hc
      have h := hbs.1 c (by rw [hil]; exact hc)
      rw [hb] at h
      have hm := menor_de_lt h
      refine ⟨fun _ => ⟨hcl, hvl⟩, ?_, ?_⟩
      · intro e
        exact absurd (e ▸ hm) (RZ.menor_irrefl k)
      · intro hkc
        exact absurd hkc (fun x => menor_asim hm x)
  -- 3. La ultima clave es `k` pero no hay lista en esa posicion.
  · rename_i n hn0 hn i hi hi1 b hb hbs b1 hb1 hb1s d hd g hgx hg
    have hil : i.val = m.claves.val.length - 1 := by scalar_tac
    refine ⟨?_, ?_⟩
    · intro hnil
      exfalso
      have h0 : m.claves.val.length = 0 := by rw [hnil]; rfl
      scalar_tac
    · intro c hc
      have hc' : m.claves.val[i.val]? = some c := by rw [hil]; exact hc
      have hf := hbs.1 c hc'
      rw [Bool.eq_false_iff.mpr hb] at hf
      have hnm := no_menor_de_lt hf
      have hck : c = k := Option.some.inj (hc'.symm.trans (hb1s.mp hb1))
      have hv : (d.2 (g.2 none)).val = m.valores.val := by
        rw [hd.2, show (g.2 none).val = d.1.val from hg.2 none, hd.1]
      have hnone : m.valores.val[i.val]? = none := by
        rw [← hd.1, ← hg.1]
        exact hgx
      refine ⟨fun hm => absurd hm hnm, fun _ => ⟨trivial, ?_⟩,
        fun hkc => absurd hkc (by rw [hck]; exact RZ.menor_irrefl k)⟩
      show (d.2 (g.2 none)).val = m.valores.val.set (m.claves.val.length - 1) v
      rw [hv, ← hil, List.set_eq_of_length_le (List.getElem?_eq_none_iff.mp hnone)]
  -- 4. La ultima clave es `k`: se le reemplazan los votos.
  · rename_i n hn0 hn i hi hi1 b hb hbs b1 hb1 hb1s d hd g w hgx hg
    have hil : i.val = m.claves.val.length - 1 := by scalar_tac
    refine ⟨?_, ?_⟩
    · intro hnil
      exfalso
      have h0 : m.claves.val.length = 0 := by rw [hnil]; rfl
      scalar_tac
    · intro c hc
      have hc' : m.claves.val[i.val]? = some c := by rw [hil]; exact hc
      have hf := hbs.1 c hc'
      rw [Bool.eq_false_iff.mpr hb] at hf
      have hnm := no_menor_de_lt hf
      have hck : c = k := Option.some.inj (hc'.symm.trans (hb1s.mp hb1))
      have hv : (d.2 (g.2 (some v))).val = m.valores.val.set i.val v := by
        rw [hd.2, show (g.2 (some v)).val = d.1.val.set i.val v from hg.2 _, hd.1]
      refine ⟨fun hm => absurd hm hnm, fun _ => ⟨trivial, ?_⟩,
        fun hkc => absurd hkc (by rw [hck]; exact RZ.menor_irrefl k)⟩
      show (d.2 (g.2 (some v))).val = m.valores.val.set (m.claves.val.length - 1) v
      rw [hv, hil]
  -- 5. La ultima clave es mayor: nada cambia.
  · rename_i n hn0 hn i hi hi1 b hb hbs b1 hb1 hb1s
    have hil : i.val = m.claves.val.length - 1 := by scalar_tac
    refine ⟨?_, ?_⟩
    · intro hnil
      exfalso
      have h0 : m.claves.val.length = 0 := by rw [hnil]; rfl
      scalar_tac
    · intro c hc
      have hc' : m.claves.val[i.val]? = some c := by rw [hil]; exact hc
      have hf := hbs.1 c hc'
      rw [Bool.eq_false_iff.mpr hb] at hf
      have hnm := no_menor_de_lt hf
      have hne : c ≠ k := fun e => hb1 (hb1s.mpr (e ▸ hc'))
      exact ⟨fun hm => absurd hm hnm, fun e => absurd e hne, fun _ => trivial⟩
end

/- --------------------------------------------------------------------
   2. El invariante del lazo, y sus tres pasos, sin Rust.

   `ind k` es el indice de la raiz que se pone en la vuelta `k`, y
   `raizDe roots (ind k)` esa raiz.
   -------------------------------------------------------------------- -/

/-- Lo que vale del mapa despues de `j` vueltas: tiene una lista de votos
    por clave; sus claves van en orden estrictamente creciente; la ultima es
    la raiz de la vuelta anterior; estan todas las raices que ya pasaron; y
    los votos de cada clave son el segmento de la ULTIMA vuelta en la que
    esa raiz aparecio. -/
def Inv (roots : List tipos.H256) (bits : List Bool) (vc : ℕ) (ind : ℕ → ℕ)
    (j : ℕ) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.length = m.valores.val.length ∧
  m.claves.val.Pairwise ORD.Menor ∧
  (j = 0 → m.claves.val = []) ∧
  (0 < j → m.claves.val[m.claves.val.length - 1]? =
    some (raizDe roots (ind (j - 1)))) ∧
  (∀ k, k < j → raizDe roots (ind k) ∈ m.claves.val) ∧
  ∀ (p : ℕ) (r : tipos.H256), m.claves.val[p]? = some r →
    ∃ k, k < j ∧ raizDe roots (ind k) = r ∧
      (∀ k', k < k' → k' < j → raizDe roots (ind k') ≠ r) ∧
      (m.valores.val[p]?).map (fun w : alloc.vec.Vec Bool => w.val) =
        some (segmento bits (ind k) vc)

theorem inv_cero (roots : List tipos.H256) (bits : List Bool) (vc : ℕ)
    (ind : ℕ → ℕ) (m : mapa.MapaVotos)
    (hc : m.claves.val = []) (hv : m.valores.val = []) :
    Inv roots bits vc ind 0 m := by
  refine ⟨by rw [hc, hv]; simp, by rw [hc]; exact List.Pairwise.nil, fun _ => hc,
    fun h => absurd h (Nat.lt_irrefl 0), fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  intro p r hpr
  exact absurd hpr (by rw [hc]; simp)

/-- En una lista en orden creciente, todo lo que hay es menor que algo mayor
    que el ultimo. -/
theorem todas_menores (l : List tipos.H256) (hp : l.Pairwise ORD.Menor)
    (c k : tipos.H256) (hc : l[l.length - 1]? = some c) (hm : ORD.Menor c k) :
    ∀ x ∈ l, ORD.Menor x k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hc
  by_cases hil : i = l.length - 1
  · subst hil
    rw [e]
    exact hm
  · have h1 := List.pairwise_iff_getElem.mp hp i (l.length - 1) hi hl (by omega)
    rw [e] at h1
    exact RZ.menor_trans h1 hm

/-- La vuelta `j` agrega la raiz al final. -/
theorem inv_agrega (roots : List tipos.H256) (bits : List Bool) (vc : ℕ)
    (ind : ℕ → ℕ) (j : ℕ) (m m' : mapa.MapaVotos) (v : alloc.vec.Vec Bool)
    (hinv : Inv roots bits vc ind j m)
    (hcl : m'.claves.val = m.claves.val ++ [raizDe roots (ind j)])
    (hvl : m'.valores.val = m.valores.val ++ [v])
    (hv : v.val = segmento bits (ind j) vc)
    (hlt : ∀ c ∈ m.claves.val, ORD.Menor c (raizDe roots (ind j))) :
    Inv roots bits vc ind (j + 1) m' := by
  obtain ⟨hl, hp, -, -, hmem, hval⟩ := hinv
  refine ⟨?_, ?_, fun h => absurd h (Nat.succ_ne_zero j), ?_, ?_, ?_⟩
  · rw [hcl, hvl, List.length_append, List.length_append, hl]
    rfl
  · rw [hcl]
    refine List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact hlt a ha
  · intro _
    show m'.claves.val[m'.claves.val.length - 1]? = some (raizDe roots (ind j))
    rw [hcl, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · intro k hk
    rw [hcl]
    by_cases hkj : k = j
    · subst hkj
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ (hmem k (by omega))
  · intro p r hpr
    rw [hcl] at hpr
    by_cases hpl : p < m.claves.val.length
    · rw [List.getElem?_append_left hpl] at hpr
      obtain ⟨k, hk, hr, hno, hv'⟩ := hval p r hpr
      refine ⟨k, by omega, hr, ?_, ?_⟩
      · intro k' h1 h2
        by_cases hkj : k' = j
        · subst hkj
          intro e
          have hm := hlt r (List.mem_of_getElem? hpr)
          rw [e] at hm
          exact RZ.menor_irrefl _ hm
        · exact hno k' h1 (by omega)
      · rw [hvl, List.getElem?_append_left (by omega)]
        exact hv'
    · rw [List.getElem?_append_right (by omega)] at hpr
      obtain ⟨h1, e⟩ := List.getElem?_eq_some_iff.mp hpr
      have hp0 : p = m.claves.val.length := by
        simp only [List.length_singleton] at h1
        omega
      subst hp0
      have er : raizDe roots (ind j) = r := by
        simpa using e
      refine ⟨j, by omega, er, fun k' h1 h2 => by omega, ?_⟩
      rw [hvl, hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp [hv]

/-- La vuelta `j` trae la misma raiz que la anterior: le reemplaza los
    votos. -/
theorem inv_reemplaza (roots : List tipos.H256) (bits : List Bool) (vc : ℕ)
    (ind : ℕ → ℕ) (j : ℕ) (m m' : mapa.MapaVotos) (v : alloc.vec.Vec Bool)
    (hinv : Inv roots bits vc ind j m) (hj : 0 < j)
    (heq : raizDe roots (ind (j - 1)) = raizDe roots (ind j))
    (hcl : m'.claves.val = m.claves.val)
    (hvl : m'.valores.val = m.valores.val.set (m.claves.val.length - 1) v)
    (hv : v.val = segmento bits (ind j) vc) :
    Inv roots bits vc ind (j + 1) m' := by
  obtain ⟨hl, hp, -, hlast, hmem, hval⟩ := hinv
  have hul := hlast hj
  obtain ⟨hpos, eul⟩ := List.getElem?_eq_some_iff.mp hul
  refine ⟨?_, ?_, fun h => absurd h (Nat.succ_ne_zero j), ?_, ?_, ?_⟩
  · rw [hcl, hvl, List.length_set]
    exact hl
  · rw [hcl]
    exact hp
  · intro _
    show m'.claves.val[m'.claves.val.length - 1]? = some (raizDe roots (ind j))
    rw [hcl, ← heq]
    exact hul
  · intro k hk
    rw [hcl]
    by_cases hkj : k = j
    · subst hkj
      rw [← heq]
      exact hmem (k - 1) (by omega)
    · exact hmem k (by omega)
  · intro p r hpr
    rw [hcl] at hpr
    by_cases hp1 : p = m.claves.val.length - 1
    · subst hp1
      have er : raizDe roots (ind j) = r := by
        rw [← heq]
        exact Option.some.inj (hul.symm.trans hpr)
      refine ⟨j, by omega, er, fun k' h1 h2 => by omega, ?_⟩
      rw [hvl, List.getElem?_set_self (by omega)]
      simp [hv]
    · obtain ⟨k, hk, hr, hno, hv'⟩ := hval p r hpr
      obtain ⟨hpl, ep⟩ := List.getElem?_eq_some_iff.mp hpr
      refine ⟨k, by omega, hr, ?_, ?_⟩
      · intro k' h1 h2
        by_cases hkj : k' = j
        · subst hkj
          intro e
          have hm := List.pairwise_iff_getElem.mp hp p (m.claves.val.length - 1)
            hpl hpos (by omega)
          rw [ep, eul, heq, e] at hm
          exact RZ.menor_irrefl _ hm
        · exact hno k' h1 (by omega)
      · rw [hvl, List.getElem?_set_ne (by omega)]
        exact hv'

/- --------------------------------------------------------------------
   3. El lazo de `construir_mapa_desde_orden`.
   -------------------------------------------------------------------- -/

section
attribute [local spec] NP6.indice_en_total RZ.raiz_just_contenido
  votos_del_segmento_exacta_spec poner_al_final_exacta_spec

/-- Recorriendo las raices en un orden en el que ninguna es menor que la
    anterior, el lazo mantiene el invariante. -/
theorem construir_mapa_desde_orden_loop_ultima (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize) (m0 : mapa.MapaVotos)
    (hran : ∀ k, k < n.val →
      indiceDe orden.val k < st.justifications_roots.items.val.length)
    (hord : ∀ k, 1 ≤ k → k < n.val →
      ORD.MenorIgual
        (raizDe st.justifications_roots.items.val (indiceDe orden.val (k - 1)))
        (raizDe st.justifications_roots.items.val (indiceDe orden.val k)))
    (hc0 : m0.claves.val = []) (hv0 : m0.valores.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_desde_orden_loop { start := 0#usize, «end» := n } st vc orden m0
    ⦃ PostCond.mayThrow (fun r => ⌜
        Inv st.justifications_roots.items.val st.justifications_validators.bits.val
          vc.val (indiceDe orden.val) n.val r ⌝) ⦄ := by
  unfold stf.construir_mapa_desde_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       Inv st.justifications_roots.items.val st.justifications_validators.bits.val
         vc.val (indiceDe orden.val) x.1.start.val x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, inv_cero _ _ _ _ _ hc0 hv0⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hI⟩ := hinv
    simp only at hend hle hI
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
      have hvs : v.val = segmento st.justifications_validators.bits.val
          (indiceDe orden.val desde.val) vc.val := by
        rw [hv, hi]
      refine ⟨by scalar_tac, ?_⟩
      rw [hs]
      by_cases hd0 : desde.val = 0
      -- el mapa esta vacio: se agrega
      · have hnil := hI.2.2.1 hd0
        obtain ⟨hc1, hw1⟩ := hm1.1 hnil
        refine inv_agrega _ _ _ _ _ m m1 v hI ?_ hw1 hvs ?_
        · rw [hc1, hnil, er]
          rfl
        · intro c hc
          rw [hnil] at hc
          cases hc
      · have hul := hI.2.2.2.1 (by omega)
        obtain ⟨hA, hB, -⟩ := hm1.2 _ hul
        have hmi := hord desde.val (by omega) hlt
        by_cases heq : raizDe st.justifications_roots.items.val
            (indiceDe orden.val (desde.val - 1)) =
            raizDe st.justifications_roots.items.val (indiceDe orden.val desde.val)
        -- la misma raiz que en la vuelta anterior: se reemplazan los votos
        · obtain ⟨hc1, hw1⟩ := hB (by rw [heq, er])
          exact inv_reemplaza _ _ _ _ _ m m1 v hI (by omega) heq hc1 hw1 hvs
        -- una raiz mayor: se agrega
        · have hm := RAP.menor_de_menorIgual hmi heq
          obtain ⟨hc1, hw1⟩ := hA (by rw [er]; exact hm)
          refine inv_agrega _ _ _ _ _ m m1 v hI ?_ hw1 hvs ?_
          · rw [hc1, er]
          · exact todas_menores _ hI.2.1 _ _ hul hm
    -- 2. se recorrio todo el orden
    · rename_i hge
      show Inv st.justifications_roots.items.val
        st.justifications_validators.bits.val vc.val (indiceDe orden.val) hasta.val m
      have he : hasta.val = desde.val := by omega
      rw [he]
      exact hI
end

/- --------------------------------------------------------------------
   4. Los enunciados.
   -------------------------------------------------------------------- -/

/-- Lo que contiene el mapa de votos, sin pedir que las raices pendientes
    sean distintas: no repite claves, tiene una lista de votos por clave,
    sus claves son las raices pendientes del estado, y la lista de cada
    raiz es el segmento de su ULTIMA aparicion (la posicion `i` tal que
    ninguna posicion posterior tiene esa raiz). -/
def EntradasUltima (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.Nodup ∧ m.claves.val.length = m.valores.val.length ∧
  (∀ r, r ∈ m.claves.val ↔ r ∈ st.justifications_roots.items.val) ∧
  ∀ (p i : ℕ) (r : tipos.H256), m.claves.val[p]? = some r →
    st.justifications_roots.items.val[i]? = some r →
    (∀ j, i < j → st.justifications_roots.items.val[j]? ≠ some r) →
    (m.valores.val[p]?).map (·.val) =
      some (segmento st.justifications_validators.bits.val i vc)

/-- Sin raices repetidas es lo mismo que `SEG.Entradas`: la ultima aparicion
    es la unica. -/
theorem ultima_de_entradas (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos)
    (h : Entradas st vc m) : EntradasUltima st vc m :=
  ⟨h.1, h.2.1, h.2.2.1, fun p i r h1 h2 _ => h.2.2.2 p i r h1 h2⟩

theorem entradas_de_ultima (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos)
    (hnd : st.justifications_roots.items.val.Nodup)
    (h : EntradasUltima st vc m) : Entradas st vc m := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p i r h1 h2 => h.2.2.2 p i r h1 h2 ?_⟩
  intro j hij hj
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp h2
  obtain ⟨hjl, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have e := (List.Nodup.getElem_inj_iff hnd).mp (ei.trans ej.symm)
  omega

/-- **`construir_mapa_desde_orden`, con raices repetidas.** Si el orden
    tiene todos los indices una vez y va por raiz y, a igual raiz, por
    indice, el mapa tiene una entrada por raiz distinta, con el segmento de
    su ultima aparicion. -/
theorem construir_mapa_desde_orden_ultima (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) (m : mapa.MapaVotos)
    (h : stf.construir_mapa_desde_orden st vc orden = ok m)
    (hs : orden.val.Pairwise (Antes st.justifications_roots.items.val))
    (hp : (orden.val.map (·.val)).Perm
      (List.range st.justifications_roots.items.val.length)) :
    EntradasUltima st vc.val m := by
  unfold stf.construir_mapa_desde_orden at h
  obtain ⟨m0, hm0, h⟩ := bind_da_ok h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  obtain ⟨e0, w0⟩ := nuevo_valores m0 hm0
  have en : n.val = orden.val.length := NP4.de_total (vec_len_total orden) hn
  have hlen : orden.val.length = st.justifications_roots.items.val.length := by
    have h1 := List.Perm.length_eq hp
    rw [List.length_map, List.length_range] at h1
    exact h1
  have en' : n.val = st.justifications_roots.items.val.length := by rw [en, hlen]
  -- el indice de cada vuelta es el elemento del orden
  have hind : ∀ k (hk : k < orden.val.length),
      indiceDe orden.val k = (orden.val[k]).val := by
    intro k hk
    simp [indiceDe, hk]
  have hran : ∀ k, k < st.justifications_roots.items.val.length →
      indiceDe orden.val k < st.justifications_roots.items.val.length := by
    intro k hk
    have hk' : k < orden.val.length := by omega
    have hmem : (orden.val[k]).val ∈ orden.val.map (·.val) :=
      List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩
    rw [hind k hk']
    exact List.mem_range.mp (hp.mem_iff.mp hmem)
  have hsur : ∀ i, i < st.justifications_roots.items.val.length →
      ∃ k, k < st.justifications_roots.items.val.length ∧ indiceDe orden.val k = i := by
    intro i hi
    have hmem := hp.mem_iff.mpr (List.mem_range.mpr hi)
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp hmem
    obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hx
    refine ⟨k, by omega, ?_⟩
    rw [hind k hk, ek]
    exact ex
  have hant : ∀ k1 k2, k1 < k2 → k2 < st.justifications_roots.items.val.length →
      ORD.Menor (raizDe st.justifications_roots.items.val (indiceDe orden.val k1))
        (raizDe st.justifications_roots.items.val (indiceDe orden.val k2)) ∨
      (raizDe st.justifications_roots.items.val (indiceDe orden.val k1) =
        raizDe st.justifications_roots.items.val (indiceDe orden.val k2) ∧
        indiceDe orden.val k1 < indiceDe orden.val k2) := by
    intro k1 k2 h12 hk2
    have hk2' : k2 < orden.val.length := by omega
    have hk1' : k1 < orden.val.length := by omega
    have ha := List.pairwise_iff_getElem.mp hs k1 k2 hk1' hk2' h12
    rw [hind k1 hk1', hind k2 hk2']
    exact ha
  have hord : ∀ k, 1 ≤ k → k < n.val →
      ORD.MenorIgual
        (raizDe st.justifications_roots.items.val (indiceDe orden.val (k - 1)))
        (raizDe st.justifications_roots.items.val (indiceDe orden.val k)) := by
    intro k hk1 hk
    rcases hant (k - 1) k (by omega) (by omega) with hm | ⟨e, -⟩
    · exact fun x => menor_asim hm x
    · rw [e]
      exact RZ.menor_irrefl _
  have hx := of_triple_mayThrow
    (construir_mapa_desde_orden_loop_ultima st vc orden n m0
      (by rw [en']; exact hran) hord e0 w0) h
  rw [en'] at hx
  obtain ⟨hl, hpw, -, -, hmem, hval⟩ := hx
  refine ⟨?_, hl, ?_, ?_⟩
  -- las claves no se repiten: van en orden estrictamente creciente
  · unfold List.Nodup
    refine List.Pairwise.imp ?_ hpw
    intro a b hm e
    rw [e] at hm
    exact RZ.menor_irrefl _ hm
  -- las claves son las raices del estado
  · intro r
    constructor
    · intro hr
      obtain ⟨p, hp'⟩ := List.mem_iff_getElem?.mp hr
      obtain ⟨k, hk, er, -, -⟩ := hval p r hp'
      rw [← er, raizDe_en _ _ (hran k hk)]
      exact List.getElem_mem _
    · intro hr
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hr
      obtain ⟨k, hk, ek⟩ := hsur i hi
      have hm := hmem k hk
      rw [raizDe_en _ _ (hran k hk)] at hm
      simp only [ek] at hm
      rw [ei] at hm
      exact hm
  -- los votos de cada raiz son los de su ultima aparicion
  · intro p i r hpr hir hmax
    obtain ⟨k, hk, er, hno, hv⟩ := hval p r hpr
    obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp hir
    obtain ⟨k0, hk0, ek0⟩ := hsur i hi
    have er0 : raizDe st.justifications_roots.items.val (indiceDe orden.val k0) = r := by
      rw [ek0, raizDe_en _ _ hi]
      exact ei
    have hkk : indiceDe orden.val k = i := by
      rcases Nat.lt_trichotomy k0 k with hlt | heq | hgt
      · exfalso
        rcases hant k0 k hlt hk with hm | ⟨-, hii⟩
        · rw [er0, er] at hm
          exact RZ.menor_irrefl _ hm
        · rw [ek0] at hii
          have hrk : st.justifications_roots.items.val[indiceDe orden.val k]? = some r := by
            rw [List.getElem?_eq_getElem (hran k hk), ← raizDe_en _ _ (hran k hk), er]
          exact hmax _ hii hrk
      · rw [← heq]
        exact ek0
      · exact absurd er0 (hno k0 hgt hk0)
    rw [← hkk]
    exact hv

/-- **Lo que contiene el mapa de votos que la STF arma desde el estado, en
    cualquier estado.** No repite claves; sus claves son las raices
    pendientes; y los votos de cada raiz son el segmento de su ultima
    aparicion en el estado. Con raices repetidas gana la ultima, como en el
    `.collect()` a un `HashMap` del original. No tiene hipotesis sobre el
    estado. -/
theorem construir_mapa_ultima (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m) :
    EntradasUltima st vc.val m := by
  obtain ⟨b, hb, -⟩ :=
    of_triple_total (NP6.raices_en_orden_total st.justifications_roots)
  cases b
  · rw [MZ.construir_mapa_sin_buscar, bind_de_ok hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_da_ok h
    obtain ⟨hs, hp⟩ := MZ.ordenar_indices_ordena _ o ho
    exact construir_mapa_desde_orden_ultima st vc o m h hs hp
  · have hnd := of_triple_mayThrow
      (RZ.raices_en_orden_nodup_spec st.justifications_roots) hb rfl
    exact ultima_de_entradas st vc.val m (SEG.construir_mapa_entradas st vc m h hnd)

end REP
