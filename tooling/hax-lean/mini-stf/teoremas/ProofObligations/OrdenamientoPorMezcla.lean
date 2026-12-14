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
import MiniStf.Verification.ProofObligations.Lazo

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 67 — el ordenamiento por mezcla ordena

   Es lo que el teorema 66 dejaba sin demostrar. `construir_mapa_de_votos`,
   con las raices desordenadas, ordena los indices con un ordenamiento por
   mezcla (`ordenar_indices`), chequea el resultado (`orden_valido`) y, si el
   chequeo fallara, armaria el mapa buscando, que es cuadratico. El teorema
   66 demostraba que si el chequeo dice que si, el orden sirve. Aca se
   demuestra que dice que si siempre, y por lo tanto que el camino que busca
   no corre en ningun estado, alcanzable o no.

   Que se prueba:

   - `mezcla_ordenada`: la mezcla de dos tramos ordenados esta ordenada. Es
     un lema de listas, sin nada del Rust.
   - `mezclar_exacta`: la funcion `mezclar` traducida agrega a la salida
     exactamente esa mezcla (`List.merge`, de la biblioteca de Lean) de los
     dos tramos del arreglo.
   - `pasada_exacta`: una pasada mezcla los bloques de a pares.
   - `ordenar_indices_ordena`: lo que devuelve `ordenar_indices` tiene todos
     los indices, una vez cada uno, y en orden: por raiz, y a igual raiz por
     indice.
   - `orden_valido_si`: a un orden asi, `orden_valido` le dice que si. Es la
     vuelta de `NP6.orden_valido_total`.
   - `orden_valido_de_ordenar`: las dos cosas juntas.
   - `construir_mapa_sin_buscar`: `construir_mapa_de_votos` es el mismo
     programa que su version de dos caminos, sin el que busca.

   Como esta hecho. El arreglo se mira como una lista de bloques. Al empezar
   cada bloque tiene un indice; cada pasada mezcla los bloques de a pares y
   duplica el ancho; cuando el ancho cubre todo queda un solo bloque. Lo que
   se conserva de una pasada a la otra (`Buenos`) es que cada bloque esta
   ordenado y que los indices de un bloque son menores que los de los
   bloques que le siguen. Lo segundo es lo que hace que alcance con comparar
   raices: a igual raiz la mezcla se queda con el de la izquierda, que es el
   de indice menor, y eso es lo que `orden_valido` exige.

   Que es y que no es. Dice que camino corre, no cuanto tarda: el costo
   sigue sin modelo en Lean. El codigo no cambio: el chequeo y el camino que
   busca siguen escritos, y lo demostrado es que ese camino no se toma.
   Sacarlos del Rust no cambiaria lo que corre.

   Lo que NO esta: que contiene el mapa cuando hay raices repetidas sigue
   sin enunciado exacto (gana la ultima aparicion; hay un test que lo
   compara con el camino que busca). Este teorema no pide que no se repitan:
   el orden sale bien igual.
   =========================================================================== -/

namespace MZ
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT RZ ATA SEG HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- --------------------------------------------------------------------
   1. El orden de los indices y la mezcla de dos tramos ordenados.
   -------------------------------------------------------------------- -/

instance (a b : tipos.H256) : Decidable (ORD.Menor a b) :=
  inferInstanceAs (Decidable (ORD.bytes a < ORD.bytes b))

/-- La regla con la que `toma_izquierda` elige entre dos indices: se queda
    con el de la izquierda si la raiz del de la derecha no es menor. -/
def tomaIzq (roots : List tipos.H256) (x y : Std.Usize) : Bool :=
  !decide (ORD.Menor (raizDe roots y.val) (raizDe roots x.val))

/-- El orden en el que tienen que quedar los indices: por raiz, y a igual
    raiz por indice. Es lo que `orden_valido` comprueba de cada par de
    vecinos. -/
def Antes (roots : List tipos.H256) (x y : Std.Usize) : Prop :=
  ORD.Menor (raizDe roots x.val) (raizDe roots y.val) ∨
  (raizDe roots x.val = raizDe roots y.val ∧ x.val < y.val)

theorem antes_trans {roots : List tipos.H256} {x y z : Std.Usize}
    (h1 : Antes roots x y) (h2 : Antes roots y z) : Antes roots x z := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (RZ.menor_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · refine Or.inl ?_
    rw [e1]
    exact h2
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans l1 l2⟩

/-- Si la regla tomo el de la izquierda y su indice es el menor, va antes. -/
theorem antes_de_toma {roots : List tipos.H256} {x y : Std.Usize}
    (h : tomaIzq roots x y = true) (hxy : x.val < y.val) : Antes roots x y := by
  unfold tomaIzq at h
  have hno : ¬ ORD.Menor (raizDe roots y.val) (raizDe roots x.val) := by simpa using h
  by_cases hm : ORD.Menor (raizDe roots x.val) (raizDe roots y.val)
  · exact Or.inl hm
  · exact Or.inr ⟨ORD.menorIgual_antisimetrica hno hm, hxy⟩

/-- Si tomo el de la derecha, ese va antes: su raiz es menor. -/
theorem antes_de_no_toma {roots : List tipos.H256} {x y : Std.Usize}
    (h : tomaIzq roots x y = false) : Antes roots y x := by
  unfold tomaIzq at h
  exact Or.inl (by simpa using h)

/-- **La mezcla de dos tramos ordenados esta ordenada**, si los indices del
    primero son menores que los del segundo. Esa condicion es la que hace
    que alcance con comparar raices: a igual raiz gana el de la izquierda,
    que es el de indice menor. -/
theorem mezcla_ordenada (roots : List tipos.H256) (l r : List Std.Usize)
    (hl : l.Pairwise (Antes roots)) (hr : r.Pairwise (Antes roots))
    (hlr : ∀ x ∈ l, ∀ y ∈ r, x.val < y.val) :
    (l.merge r (tomaIzq roots)).Pairwise (Antes roots) := by
  induction l generalizing r with
  | nil => simpa using hr
  | cons a l ihl =>
    induction r with
    | nil => simpa using hl
    | cons b r ihr =>
      rw [List.cons_merge_cons]
      obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
      obtain ⟨hb, hr'⟩ := List.pairwise_cons.mp hr
      by_cases ht : tomaIzq roots a b = true
      · rw [if_pos ht]
        have hab : Antes roots a b := antes_de_toma ht (hlr a (by simp) b (by simp))
        refine List.pairwise_cons.mpr ⟨?_, ihl (b :: r) hl' hr
          (fun x hx y hy => hlr x (List.mem_cons_of_mem _ hx) y hy)⟩
        intro c hc
        rcases List.mem_merge.mp hc with hc | hc
        · exact ha c hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact hab
          · exact antes_trans hab (hb c hc)
      · rw [if_neg ht]
        have hba : Antes roots b a := antes_de_no_toma (by simpa using ht)
        refine List.pairwise_cons.mpr ⟨?_, ihr hr'
          (fun x hx y hy => hlr x hx y (List.mem_cons_of_mem _ hy))⟩
        intro c hc
        rcases List.mem_merge.mp hc with hc | hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact hba
          · exact antes_trans hba (ha c hc)
        · exact hb c hc

/- --------------------------------------------------------------------
   2. Una pasada, vista sobre los bloques.
   -------------------------------------------------------------------- -/

/-- Induccion de a dos elementos. -/
theorem de_a_dos {α : Type} {P : List α → Prop} (h0 : P [])
    (h1 : ∀ x, P [x]) (h2 : ∀ x y r, P r → P (x :: y :: r)) : ∀ l, P l
  | [] => h0
  | [x] => h1 x
  | x :: y :: r => h2 x y r (de_a_dos h0 h1 h2 r)

/-- Una pasada sobre los bloques: mezcla cada bloque con el que le sigue.
    Si queda uno suelto al final, queda como esta. -/
def pares (roots : List tipos.H256) : List (List Std.Usize) → List (List Std.Usize)
  | x :: y :: r => x.merge y (tomaIzq roots) :: pares roots r
  | [x] => [x]
  | [] => []

/-- Bloques de ancho `w`: todos miden `w` salvo el ultimo, que mide entre
    uno y `w`. -/
def Forma (w : ℕ) : List (List Std.Usize) → Prop
  | [] => True
  | [x] => 0 < x.length ∧ x.length ≤ w
  | x :: y :: r => x.length = w ∧ Forma w (y :: r)

/-- Cada bloque esta ordenado, y los indices de un bloque son menores que
    los de los bloques que le siguen. -/
def Buenos (roots : List tipos.H256) (bs : List (List Std.Usize)) : Prop :=
  (∀ b ∈ bs, b.Pairwise (Antes roots)) ∧
  bs.Pairwise (fun x y => ∀ a ∈ x, ∀ c ∈ y, a.val < c.val)

theorem forma_cola {w : ℕ} {x : List Std.Usize} {r : List (List Std.Usize)}
    (h : Forma w (x :: r)) : Forma w r := by
  cases r with
  | nil => trivial
  | cons y r' => exact h.2

theorem forma_cons {w : ℕ} {x : List Std.Usize} {p : List (List Std.Usize)}
    (hp : p ≠ []) : Forma w (x :: p) ↔ x.length = w ∧ Forma w p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons y r => exact Iff.rfl

theorem forma_largo_pos {w : ℕ} (bs : List (List Std.Usize)) (h : Forma w bs)
    (hne : bs ≠ []) : 0 < bs.flatten.length := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons x r ih =>
    cases r with
    | nil =>
      have h0 : 0 < x.length := h.1
      simpa using h0
    | cons y r' =>
      have h1 := ih h.2 (by simp)
      simp only [List.flatten_cons, List.length_append] at h1 ⊢
      omega

/-- Si todo entra en un ancho, hay a lo sumo un bloque. -/
theorem forma_un_bloque {w : ℕ} (bs : List (List Std.Usize)) (h : Forma w bs)
    (hl : bs.flatten.length ≤ w) : bs = [] ∨ ∃ x, bs = [x] := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons x r =>
    cases r with
    | nil => exact Or.inr ⟨x, rfl⟩
    | cons y r' =>
      exfalso
      have hx : x.length = w := h.1
      have h1 := forma_largo_pos (y :: r') h.2 (by simp)
      simp only [List.flatten_cons, List.length_append] at hl h1
      omega

/-- Y entonces el ancho se puede bajar al largo total. -/
theorem forma_todo {w : ℕ} (bs : List (List Std.Usize)) (h : Forma w bs)
    (hl : bs.flatten.length ≤ w) : Forma bs.flatten.length bs := by
  rcases forma_un_bloque bs h hl with rfl | ⟨x, rfl⟩
  · trivial
  · have h0 : 0 < x.length := h.1
    refine ⟨h0, ?_⟩
    simp

theorem pares_no_vacio (roots : List tipos.H256) (bs : List (List Std.Usize))
    (h : bs ≠ []) : pares roots bs ≠ [] := by
  cases bs with
  | nil => exact absurd rfl h
  | cons x r =>
    cases r with
    | nil => simp [pares]
    | cons y r' => simp [pares]

/-- Los indices de los bloques que deja una pasada son los que habia. -/
theorem pares_miembro (roots : List tipos.H256) :
    ∀ bs, ∀ b ∈ pares roots bs, ∀ e ∈ b, ∃ b' ∈ bs, e ∈ b' := by
  intro bs
  induction bs using de_a_dos with
  | h0 =>
    intro b hb
    simp [pares] at hb
  | h1 x =>
    intro b hb e he
    exact ⟨b, hb, he⟩
  | h2 x y r ih =>
    intro b hb e he
    have hb' : b ∈ x.merge y (tomaIzq roots) :: pares roots r := hb
    rcases List.mem_cons.mp hb' with rfl | hb'
    · rcases List.mem_merge.mp he with he | he
      · exact ⟨x, by simp, he⟩
      · exact ⟨y, by simp, he⟩
    · obtain ⟨b', hb'', he'⟩ := ih b hb' e he
      exact ⟨b', by simp [hb''], he'⟩

/-- **Una pasada conserva lo que hace falta de los bloques.** -/
theorem pares_buenos (roots : List tipos.H256) :
    ∀ bs, Buenos roots bs → Buenos roots (pares roots bs) := by
  intro bs
  induction bs using de_a_dos with
  | h0 => exact fun h => h
  | h1 x => exact fun h => h
  | h2 x y r ih =>
    intro h
    obtain ⟨hs, hp⟩ := h
    obtain ⟨hx, hp'⟩ := List.pairwise_cons.mp hp
    obtain ⟨hy, hp''⟩ := List.pairwise_cons.mp hp'
    obtain ⟨ihs, ihp⟩ := ih ⟨fun b hb => hs b (by simp [hb]), hp''⟩
    show Buenos roots (x.merge y (tomaIzq roots) :: pares roots r)
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact mezcla_ordenada roots x y (hs x (by simp)) (hs y (by simp)) (hx y (by simp))
      · exact ihs b hb
    · refine List.pairwise_cons.mpr ⟨?_, ihp⟩
      intro z hz a ha c hc
      obtain ⟨b', hb', hc'⟩ := pares_miembro roots r z hz c hc
      rcases List.mem_merge.mp ha with ha | ha
      · exact hx b' (List.mem_cons_of_mem _ hb') a ha c hc'
      · exact hy b' hb' a ha c hc'

/-- Una pasada no pierde ni repite indices. -/
theorem pares_perm (roots : List tipos.H256) :
    ∀ bs, (pares roots bs).flatten.Perm bs.flatten := by
  intro bs
  induction bs using de_a_dos with
  | h0 => exact List.Perm.refl _
  | h1 x => exact List.Perm.refl _
  | h2 x y r ih =>
    show (x.merge y (tomaIzq roots) :: pares roots r).flatten.Perm (x :: y :: r).flatten
    simp only [List.flatten_cons]
    rw [← List.append_assoc]
    exact (List.merge_perm_append _).append ih

/-- Y deja bloques del doble de ancho. -/
theorem pares_forma (roots : List tipos.H256) (w : ℕ) :
    ∀ bs, Forma w bs → Forma (2 * w) (pares roots bs) := by
  intro bs
  induction bs using de_a_dos with
  | h0 => exact fun _ => trivial
  | h1 x =>
    intro h
    exact ⟨h.1, by have := h.2; omega⟩
  | h2 x y r ih =>
    intro hf
    have hx : x.length = w := hf.1
    have hf' : Forma w (y :: r) := hf.2
    show Forma (2 * w) (x.merge y (tomaIzq roots) :: pares roots r)
    cases r with
    | nil =>
      have h0 : 0 < y.length := hf'.1
      have hw : y.length ≤ w := hf'.2
      show 0 < (x.merge y (tomaIzq roots)).length ∧
        (x.merge y (tomaIzq roots)).length ≤ 2 * w
      rw [List.length_merge]
      omega
    | cons z r' =>
      have hy : y.length = w := hf'.1
      rw [forma_cons (pares_no_vacio roots _ (by simp))]
      refine ⟨?_, ih hf'.2⟩
      rw [List.length_merge]
      omega

/-- El primer bloque, leido de la lista aplanada: es lo que la pasada
    calcula con `n - lo > ancho`. -/
theorem primer_bloque (w : ℕ) (x : List Std.Usize) (r : List (List Std.Usize))
    (hf : Forma w (x :: r)) :
    (x :: r).flatten.take (if (x :: r).flatten.length > w then w
        else (x :: r).flatten.length) = x ∧
    (x :: r).flatten.drop (if (x :: r).flatten.length > w then w
        else (x :: r).flatten.length) = r.flatten := by
  cases r with
  | nil =>
    have hw : x.length ≤ w := hf.2
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [if_neg (by omega)]
    simp
  | cons y r' =>
    have hx : x.length = w := hf.1
    have hpos := forma_largo_pos (y :: r') hf.2 (by simp)
    rw [List.flatten_cons]
    rw [if_pos (by rw [List.length_append]; omega)]
    exact ⟨List.take_left' hx, List.drop_left' hx⟩

/-- Los bloques de una lista de a uno. -/
theorem forma_unos (l : List Std.Usize) : Forma 1 (l.map (fun x => [x])) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => exact ⟨by simp, by simp⟩
    | cons b l => exact ⟨rfl, ih⟩

theorem flatten_unos (l : List Std.Usize) : (l.map (fun x => [x])).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem buenos_unos (roots : List tipos.H256) (l : List Std.Usize)
    (h : l.Pairwise (fun x y => x.val < y.val)) :
    Buenos roots (l.map (fun x => [x])) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
    exact List.pairwise_singleton _ _
  · rw [List.pairwise_map]
    refine h.imp ?_
    intro x y hxy a ha c hc
    rw [List.mem_singleton] at ha hc
    subst ha
    subst hc
    exact hxy

/- --------------------------------------------------------------------
   3. `mezclar`, exacta: es la mezcla de los dos tramos.
   -------------------------------------------------------------------- -/

/-- El tramo `[x, y)` de una lista. -/
def tramo {α : Type} (l : List α) (x y : ℕ) : List α := (l.drop x).take (y - x)

theorem tramo_cons {α : Type} (l : List α) (x y : ℕ) (h1 : x < y)
    (h2 : y ≤ l.length) : tramo l x y = l[x] :: tramo l (x + 1) y := by
  unfold tramo
  rw [List.drop_eq_getElem_cons (by omega)]
  have e : y - x = (y - (x + 1)) + 1 := by omega
  rw [e, List.take_succ_cons]

theorem tramo_vacio {α : Type} (l : List α) (x y : ℕ) (h : y ≤ x) :
    tramo l x y = [] := by
  unfold tramo
  simp [Nat.sub_eq_zero_of_le h]

/-- Un paso de la mezcla que toma de la izquierda. -/
theorem paso_izquierda {α : Type} (le : α → α → Bool) (d : α) (a : List α)
    (i mid j hi : ℕ) (h1 : i < mid) (hm : mid ≤ a.length) (hh : hi ≤ a.length)
    (h : hi ≤ j ∨ le ((a[i]?).getD d) ((a[j]?).getD d) = true) :
    (tramo a i mid).merge (tramo a j hi) le =
      (a[i]?).getD d :: (tramo a (i + 1) mid).merge (tramo a j hi) le := by
  have hi' : i < a.length := by omega
  have e : (a[i]?).getD d = a[i] := by simp [hi']
  rw [tramo_cons a i mid h1 hm]
  by_cases hj : hi ≤ j
  · rw [tramo_vacio a j hi hj, List.merge_right, List.merge_right, e]
  · have hj' : j < hi := by omega
    rcases h with h | h
    · exact absurd h hj
    · have e2 : (a[j]?).getD d = a[j] := by simp [show j < a.length by omega]
      rw [e, e2] at h
      rw [tramo_cons a j hi hj' hh, List.cons_merge_cons, if_pos h, e]

/-- Y uno que toma de la derecha. -/
theorem paso_derecha {α : Type} (le : α → α → Bool) (d : α) (a : List α)
    (i mid j hi : ℕ) (hj : j < hi) (hm : mid ≤ a.length) (hh : hi ≤ a.length)
    (h : mid ≤ i ∨ le ((a[i]?).getD d) ((a[j]?).getD d) = false) :
    (tramo a i mid).merge (tramo a j hi) le =
      (a[j]?).getD d :: (tramo a i mid).merge (tramo a (j + 1) hi) le := by
  have hj' : j < a.length := by omega
  have e : (a[j]?).getD d = a[j] := by simp [hj']
  rw [tramo_cons a j hi hj hh]
  by_cases hi' : mid ≤ i
  · rw [tramo_vacio a i mid hi', List.nil_merge, List.nil_merge, e]
  · have hi2 : i < mid := by omega
    rcases h with h | h
    · exact absurd h hi'
    · have e2 : (a[i]?).getD d = a[i] := by simp [show i < a.length by omega]
      rw [e2, e] at h
      rw [tramo_cons a i mid hi2 hm, List.cons_merge_cons, if_neg (by simp [h]), e]

theorem indice_en_exacta (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.indice_en v i
    ⦃ ⇓ r => ⌜ r = (v.val[i.val]?).getD 0#usize ⌝ ⦄ :=
  triple_total_of ⟨_, NP6.indice_en_eq v i, rfl⟩

section
attribute [local spec] ssz_get_total

/-- `raiz_justificacion_en` devuelve la raiz de esa posicion, o la raiz
    cero si no hay. -/
theorem raiz_justificacion_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raiz_justificacion_en roots i
    ⦃ ⇓ r => ⌜ r = raizDe roots.items.val i.val ⌝ ⦄ := by
  unfold stf.raiz_justificacion_en
  hax_mvcgen
  all_goals (rename_i h; simp [raizDe, ← h])
end

section
attribute [local spec] indice_en_exacta raiz_justificacion_exacta ORD.lt_default_orden

/-- `toma_izquierda`, exacta: hay algo a la izquierda, y o no queda nada a
    la derecha o la regla elige el de la izquierda. -/
theorem toma_izquierda_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (i mid j hi : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.toma_izquierda roots a i mid j hi
    ⦃ ⇓ r => ⌜ r = true ↔ (i.val < mid.val ∧ (hi.val ≤ j.val ∨
        tomaIzq roots.items.val ((a.val[i.val]?).getD 0#usize)
          ((a.val[j.val]?).getD 0#usize) = true)) ⌝ ⦄ := by
  unfold stf.toma_izquierda
  hax_mvcgen
  · rename_i h
    have h' : ¬ i.val < mid.val := by scalar_tac
    simp [h']
  · rename_i h1 h2
    have h1' : i.val < mid.val := by scalar_tac
    have h2' : hi.val ≤ j.val := by scalar_tac
    simp [h1', h2']
  · rename_i h1 h2 x hx rx hrx y hy ry hry b hb
    have h1' : i.val < mid.val := by scalar_tac
    have h2' : ¬ hi.val ≤ j.val := by scalar_tac
    subst hx hy hrx hry
    simp [h1', h2', tomaIzq, hb]
end

section
attribute [local spec] indice_en_exacta toma_izquierda_exacta HC.push_exacto_spec

theorem mezclar_loop_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (lo mid hi : Std.Usize)
    (s0 : alloc.vec.Vec Std.Usize)
    (h1 : lo.val ≤ mid.val) (h2 : mid.val ≤ hi.val) (h3 : hi.val ≤ a.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    stf.mezclar_loop { start := lo, «end» := hi } roots a mid hi s0 lo mid
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = s0.val ++
        (tramo a.val lo.val mid.val).merge (tramo a.val mid.val hi.val)
          (tomaIzq roots.items.val) ⌝) ⦄ := by
  unfold stf.mezclar_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Std.Usize) ×
              Std.Usize × Std.Usize =>
       x.1.«end» = hi ∧ x.1.start.val ≤ hi.val ∧
       x.2.2.1.val ≤ mid.val ∧ x.2.2.2.val ≤ hi.val ∧
       x.2.2.1.val + x.2.2.2.val = mid.val + x.1.start.val ∧
       x.2.1.val ++ (tramo a.val x.2.2.1.val mid.val).merge
           (tramo a.val x.2.2.2.val hi.val) (tomaIzq roots.items.val) =
         s0.val ++ (tramo a.val lo.val mid.val).merge (tramo a.val mid.val hi.val)
           (tomaIzq roots.items.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩ <;> (try simp) <;> omega
  · intro x hinv
    obtain ⟨iter, s, i, j⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hb, hi', hj, hij, heq⟩ := hinv
    simp only at hend hb hi' hj hij heq
    subst hend
    unfold stf.mezclar_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    -- 1. Toma el de la izquierda.
    · rename_i hlt d hd b hbt hbiff x hx s1 hs1 i1 hi1
      obtain ⟨him, hor⟩ := hbiff.mp hbt
      have e1 : i1.val = i.val + 1 := by scalar_tac
      refine ⟨trivial, by scalar_tac, by scalar_tac, hj, by scalar_tac, ?_⟩
      rw [hs1, hx, e1, List.append_assoc, List.singleton_append,
        ← paso_izquierda (tomaIzq roots.items.val) 0#usize a.val i.val mid.val j.val
          hasta.val him (by omega) h3 hor]
      exact heq
    -- 2. Toma el de la derecha.
    · rename_i hlt d hd b hbf hbiff x hx s1 hs1 j1 hj1
      have e1 : j1.val = j.val + 1 := by scalar_tac
      have hno : ¬ (i.val < mid.val ∧ (hasta.val ≤ j.val ∨
          tomaIzq roots.items.val ((a.val[i.val]?).getD 0#usize)
            ((a.val[j.val]?).getD 0#usize) = true)) := fun h => hbf (hbiff.mpr h)
      have hjh : j.val < hasta.val := by
        by_contra hc
        exact hno ⟨by omega, Or.inl (by omega)⟩
      have hor : mid.val ≤ i.val ∨
          tomaIzq roots.items.val ((a.val[i.val]?).getD 0#usize)
            ((a.val[j.val]?).getD 0#usize) = false := by
        by_cases him : i.val < mid.val
        · right
          cases ht : tomaIzq roots.items.val ((a.val[i.val]?).getD 0#usize)
              ((a.val[j.val]?).getD 0#usize)
          · rfl
          · exact absurd ⟨him, Or.inr ht⟩ hno
        · left
          omega
      refine ⟨trivial, by scalar_tac, hi', by scalar_tac, by scalar_tac, ?_⟩
      rw [hs1, hx, e1, List.append_assoc, List.singleton_append,
        ← paso_derecha (tomaIzq roots.items.val) 0#usize a.val i.val mid.val j.val
          hasta.val hjh (by omega) h3 hor]
      exact heq
    -- 3. Se recorrieron los dos tramos.
    · rename_i hge
      show s.val = s0.val ++ (tramo a.val lo.val mid.val).merge
        (tramo a.val mid.val hasta.val) (tomaIzq roots.items.val)
      have ei : i.val = mid.val := by omega
      have ej : j.val = hasta.val := by omega
      rw [ei, ej, tramo_vacio _ _ _ (Nat.le_refl _),
        tramo_vacio _ _ _ (Nat.le_refl _)] at heq
      simpa using heq

/-- **`mezclar`, exacta**: agrega a la salida la mezcla de los dos tramos. -/
theorem mezclar_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (lo mid hi : Std.Usize)
    (s0 : alloc.vec.Vec Std.Usize)
    (h1 : lo.val ≤ mid.val) (h2 : mid.val ≤ hi.val) (h3 : hi.val ≤ a.val.length) :
    ⦃ ⌜ True ⌝ ⦄ stf.mezclar roots a lo mid hi s0
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = s0.val ++
        (tramo a.val lo.val mid.val).merge (tramo a.val mid.val hi.val)
          (tomaIzq roots.items.val) ⌝) ⦄ :=
  mezclar_loop_exacta roots a lo mid hi s0 h1 h2 h3
end

/- --------------------------------------------------------------------
   4. `pasada`, exacta: es `pares` sobre los bloques.
   -------------------------------------------------------------------- -/

/-- Un paso de la pasada: los dos tramos que mezcla son los dos primeros
    bloques de lo que falta. -/
theorem paso_pasada (roots : List tipos.H256) (w : ℕ) (a : List Std.Usize)
    (lo mid hi : ℕ) (rest : List (List Std.Usize))
    (hlo : lo < a.length) (hr : a.drop lo = rest.flatten) (hf : Forma w rest)
    (hmid : mid = if a.length - lo > w then lo + w else a.length)
    (hhi : hi = if a.length - mid > w then mid + w else a.length) :
    lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ a.length ∧
    ∃ rest', a.drop hi = rest'.flatten ∧ Forma w rest' ∧
      (pares roots rest).flatten =
        (tramo a lo mid).merge (tramo a mid hi) (tomaIzq roots) ++
          (pares roots rest').flatten := by
  have hmid1 : lo ≤ mid ∧ mid ≤ a.length := by
    rw [hmid]
    split <;> omega
  have hhi1 : mid ≤ hi ∧ hi ≤ a.length := by
    rw [hhi]
    split <;> omega
  refine ⟨hmid1.1, hhi1.1, hhi1.2, ?_⟩
  cases rest with
  | nil =>
    exfalso
    have e : (a.drop lo).length = 0 := by rw [hr]; rfl
    rw [List.length_drop] at e
    omega
  | cons x r =>
    obtain ⟨hx, hd⟩ := primer_bloque w x r hf
    rw [← hr, List.length_drop] at hx hd
    have ec : (if a.length - lo > w then w else a.length - lo) = mid - lo := by
      rw [hmid]
      split <;> omega
    rw [ec] at hx hd
    have hx' : tramo a lo mid = x := hx
    have hd' : a.drop mid = r.flatten := by
      rw [← hd, List.drop_drop]
      congr 1
      omega
    cases r with
    | nil =>
      have hmn : mid = a.length := by
        have e : (a.drop mid).length = 0 := by rw [hd']; rfl
        rw [List.length_drop] at e
        omega
      have hhn : hi = a.length := by
        rw [hhi, hmn]
        simp
      refine ⟨[], ?_, trivial, ?_⟩
      · rw [hhn]
        simp
      · rw [hx', hhn, hmn, tramo_vacio _ _ _ (Nat.le_refl _)]
        simp [pares]
    | cons y r' =>
      have hf' : Forma w (y :: r') := forma_cola hf
      obtain ⟨hy, hd2⟩ := primer_bloque w y r' hf'
      rw [← hd', List.length_drop] at hy hd2
      have ec2 : (if a.length - mid > w then w else a.length - mid) = hi - mid := by
        rw [hhi]
        split <;> omega
      rw [ec2] at hy hd2
      have hy' : tramo a mid hi = y := hy
      have hd2' : a.drop hi = r'.flatten := by
        rw [← hd2, List.drop_drop]
        congr 1
        omega
      refine ⟨r', hd2', forma_cola hf', ?_⟩
      rw [hx', hy']
      simp [pares]

theorem paso_pasada' (roots : List tipos.H256) (w : ℕ) (a : List Std.Usize)
    (lo mid hi : ℕ) (rest : List (List Std.Usize)) (s r total : List Std.Usize)
    (hlo : lo < a.length) (hr : a.drop lo = rest.flatten) (hf : Forma w rest)
    (hmid : mid = if a.length - lo > w then lo + w else a.length)
    (hhi : hi = if a.length - mid > w then mid + w else a.length)
    (hs : r = s ++ (tramo a lo mid).merge (tramo a mid hi) (tomaIzq roots))
    (heq : s ++ (pares roots rest).flatten = total) :
    ∃ rest', a.drop hi = rest'.flatten ∧ Forma w rest' ∧
      r ++ (pares roots rest').flatten = total := by
  obtain ⟨-, -, -, rest', h1, h2, h3⟩ :=
    paso_pasada roots w a lo mid hi rest hlo hr hf hmid hhi
  refine ⟨rest', h1, h2, ?_⟩
  rw [hs, List.append_assoc, ← h3]
  exact heq

theorem pasada_loop_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (ancho n : Std.Usize)
    (hn : n.val = a.val.length)
    (bs : List (List Std.Usize)) (hbs : a.val = bs.flatten)
    (hf : Forma ancho.val bs)
    (s0 : alloc.vec.Vec Std.Usize) (hs0 : s0.val = []) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasada_loop roots a ancho n s0 0#usize
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = (pares roots.items.val bs).flatten ⌝) ⦄ := by
  unfold stf.pasada_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec Std.Usize) × Std.Usize =>
       ∃ rest, a.val.drop x.2.val = rest.flatten ∧ Forma ancho.val rest ∧
         x.1.val ++ (pares roots.items.val rest).flatten =
           (pares roots.items.val bs).flatten)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨bs, by simpa using hbs, hf, by simp [hs0]⟩
  · intro x hinv
    obtain ⟨s, lo⟩ := x
    obtain ⟨rest, hr, hfr, heq⟩ := hinv
    simp only at hr hfr heq
    unfold stf.pasada_loop.body
    hax_mvcgen [mezclar_exacta]
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    all_goals try scalar_tac
    -- Una mezcla mas: son los dos primeros bloques de lo que falta.
    all_goals try (
      rename_i hs
      exact paso_pasada' roots.items.val ancho.val a.val lo.val _ _ rest _ _ _
        (by scalar_tac) hr hfr (by split <;> scalar_tac) (by split <;> scalar_tac)
        hs heq)
    -- Se recorrio todo: no queda ningun bloque.
    · rename_i hge
      show s.val = (pares roots.items.val bs).flatten
      have hrest : rest = [] := by
        by_contra hne
        have hp := forma_largo_pos rest hfr hne
        rw [← hr, List.length_drop] at hp
        scalar_tac
      rw [hrest] at heq
      simpa [pares] using heq

/-- **`pasada`, exacta.** Si el arreglo son bloques de ancho `ancho`,
    devuelve los bloques mezclados de a pares. -/
theorem pasada_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (a : alloc.vec.Vec Std.Usize) (ancho : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.pasada roots a ancho
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ bs, a.val = bs.flatten → Forma ancho.val bs →
        r.val = (pares roots.items.val bs).flatten ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr bs hbs hf => by
    unfold stf.pasada at hr
    obtain ⟨n, hn, hr⟩ := bind_da_ok hr
    obtain ⟨s0, hs0, hr⟩ := bind_da_ok hr
    have en : n.val = a.val.length := NP4.de_total (vec_len_total a) hn
    have es : s0.val = [] :=
      List.length_eq_zero_iff.mp (NP4.de_total (vec_new_total _) hs0)
    exact of_triple_mayThrow (pasada_loop_exacta roots a ancho n en bs hbs hf s0 es) hr)

/- --------------------------------------------------------------------
   5. `ordenar_indices` ordena.
   -------------------------------------------------------------------- -/

section
attribute [local spec] HC.push_exacto_spec

theorem ordenar_loop0_exacta (n : Std.Usize) (a0 : alloc.vec.Vec Std.Usize)
    (h0 : a0.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.ordenar_indices_loop0 { start := 0#usize, «end» := n } a0
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.map (·.val) = List.range n.val ⌝) ⦄ := by
  unfold stf.ordenar_indices_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Std.Usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val.map (·.val) = List.range x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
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
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    · rename_i hlt d hd r hr
      refine ⟨trivial, by scalar_tac, ?_⟩
      rw [hr, List.map_append, hl, hd, List.range_succ]
      rfl
    · rename_i hge
      show List.map (fun x => x.val) a.val = List.range hasta.val
      have e : hasta.val = desde.val := by omega
      rw [e]
      exact hl
end

theorem ordenar_loop1_exacta (roots : ssz.SszList tipos.H256 262144#usize)
    (n : Std.Usize) (a0 : alloc.vec.Vec Std.Usize)
    (h0 : a0.val.length = n.val)
    (hinc : a0.val.Pairwise (fun x y => x.val < y.val)) :
    ⦃ ⌜ True ⌝ ⦄ stf.ordenar_indices_loop1 roots n a0 1#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val.Pairwise (Antes roots.items.val) ∧
        r.val.Perm a0.val ⌝) ⦄ := by
  unfold stf.ordenar_indices_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec Std.Usize) × Std.Usize =>
       1 ≤ x.2.val ∧ x.1.val.Perm a0.val ∧
       ∃ bs, x.1.val = bs.flatten ∧ Forma x.2.val bs ∧ Buenos roots.items.val bs)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨by simp, List.Perm.refl _, a0.val.map (fun x => [x]),
      (flatten_unos _).symm, forma_unos _, buenos_unos _ _ hinc⟩
  · intro x hinv
    obtain ⟨a, w⟩ := x
    obtain ⟨hw, hperm, bs, hbs, hf, hbu⟩ := hinv
    simp only at hw hperm hbs hf hbu
    unfold stf.ordenar_indices_loop1.body
    hax_mvcgen [pasada_exacta]
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    -- 1. El ancho se duplica.
    · rename_i hlt a1 ha1 i hi hwn hgt w1 hw1
      have e := ha1 bs hbs hf
      refine ⟨by scalar_tac, ?_, pares roots.items.val bs, e, ?_, pares_buenos _ bs hbu⟩
      · rw [e]
        exact (pares_perm _ bs).trans (hbs ▸ hperm)
      · have e2 : w1.val = 2 * w.val := by scalar_tac
        rw [e2]
        exact pares_forma _ _ bs hf
    -- 2. El ancho llega al largo: queda un solo bloque.
    · rename_i hlt a1 ha1 i hi hwn hngt
      have e := ha1 bs hbs hf
      have hp : a1.val.Perm a0.val := by
        rw [e]
        exact (pares_perm _ bs).trans (hbs ▸ hperm)
      have hl : (pares roots.items.val bs).flatten.length = n.val := by
        rw [← e, hp.length_eq, h0]
      refine ⟨by scalar_tac, hp, pares roots.items.val bs, e, ?_, pares_buenos _ bs hbu⟩
      have hft := forma_todo _ (pares_forma roots.items.val _ bs hf)
        (by rw [hl]; scalar_tac)
      rw [hl] at hft
      exact hft
    -- 3. El ancho ya cubre todo.
    · rename_i hge
      show a.val.Pairwise (Antes roots.items.val) ∧ a.val.Perm a0.val
      refine ⟨?_, hperm⟩
      have hl : bs.flatten.length ≤ w.val := by
        rw [← hbs, hperm.length_eq, h0]
        scalar_tac
      rcases forma_un_bloque bs hf hl with rfl | ⟨x, rfl⟩
      · rw [hbs]
        exact List.Pairwise.nil
      · have e : a.val = x := by simpa using hbs
        rw [e]
        exact hbu.1 x (by simp)

/-- **El ordenamiento por mezcla ordena.** Lo que devuelve `ordenar_indices`
    tiene todos los indices, una vez cada uno, y en orden: por raiz, y a
    igual raiz por indice. -/
theorem ordenar_indices_ordena (roots : ssz.SszList tipos.H256 262144#usize)
    (o : alloc.vec.Vec Std.Usize) (h : stf.ordenar_indices roots = ok o) :
    o.val.Pairwise (Antes roots.items.val) ∧
    (o.val.map (·.val)).Perm (List.range roots.items.val.length) := by
  unfold stf.ordenar_indices at h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  obtain ⟨a, ha, h⟩ := bind_da_ok h
  obtain ⟨a1, ha1, h⟩ := bind_da_ok h
  have en : n.val = roots.items.val.length := NP4.de_total (ssz_len_total roots) hn
  have ea : a.val = [] :=
    List.length_eq_zero_iff.mp (NP4.de_total (vec_new_total _) ha)
  have e1 : a1.val.map (·.val) = List.range n.val :=
    of_triple_mayThrow (ordenar_loop0_exacta n a ea) ha1
  have hl : a1.val.length = n.val := by
    have e := congrArg List.length e1
    simpa using e
  have hinc : a1.val.Pairwise (fun x y => x.val < y.val) := by
    have hr := List.pairwise_lt_range (n := n.val)
    rw [← e1, List.pairwise_map] at hr
    exact hr
  obtain ⟨hs, hp⟩ := of_triple_mayThrow (ordenar_loop1_exacta roots n a1 hl hinc) h
  refine ⟨hs, ?_⟩
  rw [← en, ← e1]
  exact hp.map _

/- --------------------------------------------------------------------
   6. Y entonces el chequeo dice que si.
   -------------------------------------------------------------------- -/

section
attribute [local spec] HC.push_exacto_spec

theorem orden_valido_loop0_exacta (n : Std.Usize) (v0 : alloc.vec.Vec Bool)
    (h0 : v0.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_valido_loop0 { start := 0#usize, «end» := n } v0
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = List.replicate n.val false ⌝) ⦄ := by
  unfold stf.orden_valido_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = List.replicate x.1.start.val false)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [h0]⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl⟩ := hinv
    simp only at hend hle hl
    subst hend
    unfold stf.orden_valido_loop0.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    · rename_i hlt d hd r hr
      refine ⟨trivial, by scalar_tac, ?_⟩
      rw [hr, hl, hd, List.replicate_succ']
    · rename_i hge
      show v.val = List.replicate hasta.val false
      have e : hasta.val = desde.val := by omega
      rw [e]
      exact hl
end

section
attribute [local spec] NP6.indice_en_total NP6.visto_en_total NP6.marcar_visto_total

theorem orden_valido_loop1_si (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize)
    (ok0 : Bool) (v0 : alloc.vec.Vec Bool)
    (hv : v0.val = List.replicate n.val false)
    (hran : ∀ k, k < n.val → indiceDe orden.val k < n.val)
    (hinj : ∀ k1 k2, k1 < k2 → k2 < n.val →
      indiceDe orden.val k1 ≠ indiceDe orden.val k2) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_valido_loop1 { start := 0#usize, «end» := n } orden n ok0 v0
    ⦃ PostCond.mayThrow (fun r => ⌜ r = ok0 ⌝) ⦄ := by
  unfold stf.orden_valido_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.1 = ok0 ∧
       x.2.2.val.length = n.val ∧
       ∀ j, x.2.2.val[j]? = some true →
         ∃ k, k < x.1.start.val ∧ indiceDe orden.val k = j)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, rfl, by simp [hv], ?_⟩
    intro j hj
    rw [hv] at hj
    simp [List.getElem?_replicate] at hj
  · intro x hinv
    obtain ⟨iter, eo, vis⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, heo, hl, hinv⟩ := hinv
    simp only at hend hle heo hl hinv
    subst hend
    unfold stf.orden_valido_loop1.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
    -- 1. El indice se sale de rango: no puede pasar.
    · rename_i hlt s hs i hige hi
      exfalso
      have hr := hran _ hlt
      scalar_tac
    -- 2. El indice ya estaba visto: tampoco, porque no se repiten.
    · rename_i hlt s hs i hige hi b hb hbv
      exfalso
      obtain ⟨k, hk, hki⟩ := hinv _ (hbv.mp hb)
      exact hinj k desde.val hk hlt (by rw [hki, hi])
    -- 3. Indice nuevo y en rango: se marca, y la bandera queda como estaba.
    · rename_i hlt s hs i hige hi b hb hbv vis1 hvis1
      refine ⟨trivial, by scalar_tac, heo, by rw [hvis1, List.length_set]; exact hl, ?_⟩
      intro j hj
      rw [hvis1, List.getElem?_set] at hj
      by_cases hij : i.val = j
      · exact ⟨desde.val, by scalar_tac, by rw [← hi, hij]⟩
      · rw [if_neg hij] at hj
        obtain ⟨k, hk, hkj⟩ := hinv j hj
        exact ⟨k, by scalar_tac, hkj⟩
end

/-- Si un indice va antes que otro, la raiz del segundo no es menor. -/
theorem antes_no_menor {roots : List tipos.H256} {x y : Std.Usize}
    (h : Antes roots x y) :
    ¬ ORD.Menor (raizDe roots y.val) (raizDe roots x.val) := by
  intro hm
  rcases h with h | ⟨e, -⟩
  · exact RZ.menor_irrefl _ (RZ.menor_trans h hm)
  · rw [e] at hm
    exact RZ.menor_irrefl _ hm

/-- Y si las raices son iguales, el primero tiene el indice menor. -/
theorem antes_iguales {roots : List tipos.H256} {x y : Std.Usize}
    (h : Antes roots x y) (e : raizDe roots x.val = raizDe roots y.val) :
    x.val < y.val := by
  rcases h with h | ⟨-, hl⟩
  · rw [e] at h
    exact absurd h (RZ.menor_irrefl _)
  · exact hl

section
attribute [local spec] indice_en_exacta raiz_justificacion_exacta ORD.lt_default_orden
  EX.h256_eq_exacta_spec

theorem orden_valido_loop2_si (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize) (ok0 : Bool)
    (hord : ∀ k, 1 ≤ k → k < n.val →
      Antes roots.items.val ((orden.val[k - 1]?).getD 0#usize)
        ((orden.val[k]?).getD 0#usize)) :
    ⦃ ⌜ True ⌝ ⦄
    stf.orden_valido_loop2 { start := 1#usize, «end» := n } roots orden ok0
    ⦃ PostCond.mayThrow (fun r => ⌜ r = ok0 ⌝) ⦄ := by
  unfold stf.orden_valido_loop2
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Bool =>
       x.1.«end» = n ∧ 1 ≤ x.1.start.val ∧ x.2 = ok0)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, rfl⟩
  · intro x hinv
    obtain ⟨iter, eo⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, h1, heo⟩ := hinv
    simp only at hend h1 heo
    subst hend
    unfold stf.orden_valido_loop2.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
    -- 1. El par esta al reves: no puede pasar.
    · rename_i hlt s hs p hp hp1 i0 hi0 i1 hi1 x hx y hy b hb hbl
      exfalso
      have ha := hord desde.val h1 hlt
      have ep : p.val = desde.val - 1 := by scalar_tac
      rw [← ep, ← hi0, ← hi1] at ha
      rw [hx, hy] at hbl
      exact antes_no_menor ha (hbl.mp hb)
    -- 2. Raices iguales con los indices en orden.
    · exact ⟨trivial, by scalar_tac, heo⟩
    -- 3. Raices iguales con los indices al reves: tampoco.
    · rename_i hlt s hs p hp hp1 i0 hi0 i1 hi1 x hx y hy b hb hbl b1 hb1 hno hb1l
      exfalso
      have ha := hord desde.val h1 hlt
      have ep : p.val = desde.val - 1 := by scalar_tac
      rw [← ep, ← hi0, ← hi1] at ha
      have e := hb1l.mp hb1
      rw [hx, hy] at e
      have hlt' := antes_iguales ha e
      scalar_tac
    -- 4. Raices distintas y en orden.
    · exact ⟨trivial, by scalar_tac, heo⟩
end

/-- **`orden_valido` dice que si** a un orden que tiene todos los indices
    una vez y en orden. Es la vuelta de `NP6.orden_valido_total`. -/
theorem orden_valido_si (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize)
    (hs : orden.val.Pairwise (Antes roots.items.val))
    (hp : (orden.val.map (·.val)).Perm (List.range roots.items.val.length))
    (r : Bool) (h : stf.orden_valido roots orden = ok r) : r = true := by
  unfold stf.orden_valido at h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  obtain ⟨i, hi, h⟩ := bind_da_ok h
  obtain ⟨v, hv, h⟩ := bind_da_ok h
  obtain ⟨v1, hv1, h⟩ := bind_da_ok h
  obtain ⟨b1, hb1, h⟩ := bind_da_ok h
  have en : n.val = roots.items.val.length := NP4.de_total (ssz_len_total roots) hn
  have ei : i.val = orden.val.length := NP4.de_total (vec_len_total orden) hi
  have ev : v.val = [] :=
    List.length_eq_zero_iff.mp (NP4.de_total (vec_new_total _) hv)
  have ev1 : v1.val = List.replicate n.val false :=
    of_triple_mayThrow (orden_valido_loop0_exacta n v ev) hv1
  have hlen : orden.val.length = n.val := by
    have e := hp.length_eq
    simpa [en] using e
  have hin : i = n := by scalar_tac
  have hmem : ∀ k, k < n.val → indiceDe orden.val k ∈ orden.val.map (·.val) := by
    intro k hk
    have hk' : k < orden.val.length := by omega
    simp only [indiceDe, List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩
  have hran : ∀ k, k < n.val → indiceDe orden.val k < n.val := by
    intro k hk
    have hm := (hp.mem_iff).mp (hmem k hk)
    rw [List.mem_range] at hm
    omega
  have hnd : (orden.val.map (·.val)).Nodup := (hp.nodup_iff).mpr List.nodup_range
  have hinj : ∀ k1 k2, k1 < k2 → k2 < n.val →
      indiceDe orden.val k1 ≠ indiceDe orden.val k2 := by
    intro k1 k2 h12 hk2 heq
    have hk1' : k1 < orden.val.length := by omega
    have hk2' : k2 < orden.val.length := by omega
    simp only [indiceDe, List.getElem?_eq_getElem hk1', List.getElem?_eq_getElem hk2',
      Option.getD_some] at heq
    have e : (orden.val.map (·.val))[k1]'(by simpa using hk1') =
        (orden.val.map (·.val))[k2]'(by simpa using hk2') := by
      simpa using heq
    have e' := (List.Nodup.getElem_inj_iff hnd).mp e
    omega
  have hord : ∀ k, 1 ≤ k → k < n.val →
      Antes roots.items.val ((orden.val[k - 1]?).getD 0#usize)
        ((orden.val[k]?).getD 0#usize) := by
    intro k hk1 hk
    have hk' : k < orden.val.length := by omega
    have hk0 : k - 1 < orden.val.length := by omega
    rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk0]
    exact List.pairwise_iff_getElem.mp hs (k - 1) k hk0 hk' (by omega)
  have e1 : b1 = decide (i = n) :=
    of_triple_mayThrow (orden_valido_loop1_si orden n _ v1 ev1 hran hinj) hb1
  have e2 : r = b1 :=
    of_triple_mayThrow (orden_valido_loop2_si roots orden n b1 hord) h
  rw [e2, e1]
  simp [hin]

/- --------------------------------------------------------------------
   7. Los enunciados.
   -------------------------------------------------------------------- -/

/-- **El chequeo siempre dice que si** a lo que devuelve `ordenar_indices`. -/
theorem orden_valido_de_ordenar (roots : ssz.SszList tipos.H256 262144#usize)
    (o : alloc.vec.Vec Std.Usize) (h : stf.ordenar_indices roots = ok o) :
    stf.orden_valido roots o = ok true := by
  obtain ⟨hs, hp⟩ := ordenar_indices_ordena roots o h
  obtain ⟨r, hr, -⟩ := of_triple_total (NP6.orden_valido_total roots o)
  rw [hr, orden_valido_si roots o hs hp r hr]

/-- **El camino que busca no corre nunca.** Armar el mapa de votos es, en
    cualquier estado, o la version de una pasada o la que recorre las
    raices en el orden que dio el ordenamiento. -/
theorem construir_mapa_sin_buscar (st : tipos.State) (vc : Std.Usize) :
    stf.construir_mapa_de_votos st vc =
      (do
        let b ← stf.raices_en_orden st.justifications_roots
        if b then stf.construir_mapa_directo st vc
        else do
          let orden ← stf.ordenar_indices st.justifications_roots
          stf.construir_mapa_desde_orden st vc orden) := by
  unfold stf.construir_mapa_de_votos
  obtain ⟨b, hb, -⟩ :=
    of_triple_total (NP6.raices_en_orden_total st.justifications_roots)
  rw [bind_de_ok hb, bind_de_ok hb]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho, -⟩ :=
      of_triple_total (NP6.ordenar_indices_total st.justifications_roots)
    rw [bind_de_ok ho, bind_de_ok ho, bind_de_ok (orden_valido_de_ordenar _ o ho)]
    simp only [↓reduceIte]
  · simp only [↓reduceIte]

end MZ
