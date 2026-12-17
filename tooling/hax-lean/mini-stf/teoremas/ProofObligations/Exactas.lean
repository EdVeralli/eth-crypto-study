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
import MiniStf.Verification.ProofObligations.Raices

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 27 — `serialize_justifications` no depende del orden del mapa

   El teorema 25 probo que `justifications_roots` no depende del orden en
   que el mapa de votos tenia las raices. Faltaba el otro campo que escribe
   `serialize_justifications`, `justifications_validators`: la lista plana de
   votos, volcada raiz por raiz en el orden de las raices ordenadas.

   Por que importa. En ethlambda `justifications` es un `HashMap`, y un
   `HashMap` se recorre en un orden que no esta fijado. Ordenar las raices
   es lo que hace que dos nodos escriban el mismo estado. Aca el mapa es una
   lista de pares; el enunciado es el mismo: dos listas con las mismas
   entradas, en cualquier orden, dan el mismo estado.

   Que se prueba:

   - `volcar_votos_mismas`: volcar los votos de una raiz da lo mismo desde
     cualquiera de los dos mapas.
   - `serialize_no_depende_del_orden`: `serialize_justifications s m1 vc` y
     `serialize_justifications s m2 vc` son LA MISMA cuenta. Es una igualdad
     entre los dos programas, no solo entre lo que devuelven: si uno aborta,
     el otro tambien.
   - `serialize_canonica`: dicho sobre lo que devuelven. El estado que
     queda es el mismo, entero.

   `MismasEntradas m1 m2` dice que los dos mapas representan el mismo
   diccionario: las listas de pares (clave, votos) son permutacion una de
   la otra, las claves no se repiten, y hay tantas claves como listas de
   votos.

   Como. No se describe bit por bit lo que se escribe. `voto` y
   `largo_votos` solo miran la lista de votos de la posicion que les pasan
   (`voto_eq`, `largo_eq`), asi que el lazo que vuelca una raiz depende
   nada mas que de esa lista (`volcar_loop_eq`: los dos cuerpos son la
   misma funcion, por `funext`). Y la lista de votos de una raiz es la
   misma en los dos mapas (`busqueda_mismas`), que es un hecho de listas
   (`mismos_votos`) mas lo que hace la busqueda: si encuentra una posicion,
   ahi esta la clave (`posicion_esta_spec`, nuevo), y si no encuentra es
   que no esta (teorema 26).

   Usa el teorema 25 para las raices ordenadas, y por lo tanto la misma
   afirmacion de modelado: que el `Ord` de `[u8; 32]` es el lexicografico.

   Lo que NO esta: que los mapas que arma `process_attestations` esten bien
   formados en el sentido de `MismasEntradas`. Que las claves no se repiten
   esta (teorema 26); que haya tantas claves como listas de votos, no. Para
   este enunciado no hace falta: habla de dos representaciones cualesquiera
   del mismo diccionario.

   Controles negativos, en la bitacora: sin usar que las dos posiciones
   tienen la misma lista de votos, los cuerpos del lazo no coinciden; y si
   la busqueda devolviera la posicion siguiente, `posicion_esta_spec` no
   cierra.
   =========================================================================== -/

namespace CAN
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 VC VI HC ORD

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   Lo que `voto` y `largo_votos` miran del mapa: nada mas que la lista de
   votos de la posicion pedida.
   ==================================================================== -/

/-- `voto`, como funcion de la lista de votos de la posicion. -/
def votoDe (o : Option (alloc.vec.Vec Bool)) (i : Std.Usize) : RustM Bool :=
  match o with
  | none => ok false
  | some votos => do
    let s1 ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref votos
    let o1 ←
      core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT
        Bool) s1 i
    match o1 with
    | core.option.Option.None => ok false
    | core.option.Option.Some b => if b
                                   then ok true
                                   else ok false

/-- `largo_votos`, como funcion de la lista de votos de la posicion. -/
def largoDe (o : Option (alloc.vec.Vec Bool)) : RustM Std.Usize :=
  match o with
  | none => ok 0#usize
  | some votos => alloc.vec.Vec.len votos

theorem bind_ok_eq {α β : Type} {x : RustM α} {a : α} (h : x = ok a)
    (k : α → RustM β) : (x >>= k) = k a := by
  subst h
  rfl

theorem voto_eq (m : mapa.MapaVotos) (p i : Std.Usize) :
    mapa.MapaVotos.voto m p i = votoDe (m.valores.val[p.val]?) i := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq m.valores
  unfold mapa.MapaVotos.voto
  rw [bind_ok_eq hs, bind_ok_eq (slice_get_eq s p), hv]
  cases m.valores.val[p.val]? <;> rfl

theorem largo_eq (m : mapa.MapaVotos) (p : Std.Usize) :
    mapa.MapaVotos.largo_votos m p = largoDe (m.valores.val[p.val]?) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq m.valores
  unfold mapa.MapaVotos.largo_votos
  rw [bind_ok_eq hs, bind_ok_eq (slice_get_eq s p), hv]
  cases m.valores.val[p.val]? <;> rfl

/-- El lazo que vuelca los votos de una entrada solo depende de esa lista. -/
theorem volcar_loop_eq (m1 m2 : mapa.MapaVotos) (p1 p2 : Std.Usize)
    (h : m1.valores.val[p1.val]? = m2.valores.val[p2.val]?)
    (it : core.ops.range.Range Std.Usize)
    (d : ssz.SszBitlist 1073741824#usize) (b : Std.Usize) :
    stf.volcar_votos_loop it d m1 p1 b = stf.volcar_votos_loop it d m2 p2 b := by
  unfold stf.volcar_votos_loop
  congr 1
  funext x
  obtain ⟨it1, d1⟩ := x
  simp only [stf.volcar_votos_loop.body, voto_eq, h]

/- ====================================================================
   La busqueda: si encuentra una posicion, ahi esta la clave.
   ==================================================================== -/

section
attribute [local spec] vec_len_total is_none_spec RZ.clave_es_exacta_spec

theorem posicion_esta_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.posicion_loop m k 0#usize core.option.Option.None
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ p, r = some p → m.claves.val[p.val]? = some k ⌝) ⦄ := by
  unfold mapa.MapaVotos.posicion_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Std.Usize × (core.option.Option Std.Usize) =>
       ∀ p, x.2 = some p → m.claves.val[p.val]? = some k)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro p hp
    cases hp
  · intro x hinv
    obtain ⟨i, enc⟩ := x
    simp only at hinv
    unfold mapa.MapaVotos.posicion_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp
    -- La unica vuelta que cambia `encontrado`: la clave de la posicion `i`
    -- es la buscada.
    rename_i b hbt hb n hlt hn b1 hb1 hbt1 i2 hi2
    exact hb1.mp hbt1
end

/- ====================================================================
   Listas: dos listas de pares con los mismos pares y claves sin repetir
   asocian lo mismo a cada clave.
   ==================================================================== -/

theorem mismos_votos {α β : Type} (k1 k2 : List α) (v1 v2 : List β)
    (hn2 : k2.Nodup) (hl1 : k1.length = v1.length)
    (hp : (k1.zip v1).Perm (k2.zip v2))
    (p1 p2 : Nat) (r : α) (h1 : k1[p1]? = some r) (h2 : k2[p2]? = some r) :
    v1[p1]? = v2[p2]? := by
  obtain ⟨hp1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  have hv1 : p1 < v1.length := by omega
  have hz : (k1.zip v1)[p1]? = some (r, v1[p1]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨h1, by simp [hv1]⟩
  have hmem := hp.subset (List.mem_of_getElem? hz)
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_zip_eq_some] at hq
  obtain ⟨hq1, hq2⟩ := hq
  have e : q = p2 := by
    obtain ⟨hql, eq⟩ := List.getElem?_eq_some_iff.mp hq1
    obtain ⟨hpl, ep⟩ := List.getElem?_eq_some_iff.mp h2
    exact (hn2.getElem_inj_iff).mp (eq.trans ep.symm)
  subst e
  rw [hq2]
  simp [hv1]

theorem mismas_claves {α β : Type} (k1 k2 : List α) (v1 v2 : List β)
    (hl1 : k1.length = v1.length) (hl2 : k2.length = v2.length)
    (hp : (k1.zip v1).Perm (k2.zip v2)) : k1.Perm k2 := by
  have h := hp.map Prod.fst
  rw [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at h
  exact h

/- ====================================================================
   Dos mapas con las mismas entradas.
   ==================================================================== -/

/-- Los dos mapas tienen las mismas entradas (clave y votos), en cualquier
    orden, y estan bien formados: claves sin repetir, y tantas claves como
    listas de votos. -/
def MismasEntradas (m1 m2 : mapa.MapaVotos) : Prop :=
  m1.claves.val.Nodup ∧ m2.claves.val.Nodup ∧
  m1.claves.val.length = m1.valores.val.length ∧
  m2.claves.val.length = m2.valores.val.length ∧
  (m1.claves.val.zip m1.valores.val).Perm (m2.claves.val.zip m2.valores.val)

theorem mismasEntradas_claves {m1 m2 : mapa.MapaVotos} (he : MismasEntradas m1 m2) :
    m1.claves.val.Perm m2.claves.val :=
  mismas_claves _ _ _ _ he.2.2.1 he.2.2.2.1 he.2.2.2.2

/-- Dos resultados de buscar la misma raiz, uno en cada mapa: o no esta en
    ninguno, o esta en los dos y con la misma lista de votos. -/
theorem mismas_posiciones {m1 m2 : mapa.MapaVotos} (he : MismasEntradas m1 m2)
    (root : tipos.H256) (o1 o2 : core.option.Option Std.Usize)
    (a1 : ∀ p, o1 = some p → m1.claves.val[p.val]? = some root)
    (b1 : o1 = none → root ∉ m1.claves.val)
    (a2 : ∀ p, o2 = some p → m2.claves.val[p.val]? = some root)
    (b2 : o2 = none → root ∉ m2.claves.val) :
    (o1 = none ∧ o2 = none) ∨
    (∃ p1 p2, o1 = some p1 ∧ o2 = some p2 ∧
      m1.valores.val[p1.val]? = m2.valores.val[p2.val]?) := by
  have hperm := mismasEntradas_claves he
  obtain ⟨hn1, hn2, hl1, hl2, hp⟩ := he
  cases o1 with
  | none =>
    cases o2 with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some p2 =>
      exfalso
      exact b1 rfl (hperm.mem_iff.mpr (List.mem_of_getElem? (a2 p2 rfl)))
  | some p1 =>
    cases o2 with
    | none =>
      exfalso
      exact b2 rfl (hperm.mem_iff.mp (List.mem_of_getElem? (a1 p1 rfl)))
    | some p2 =>
      exact Or.inr ⟨p1, p2, rfl, rfl,
        mismos_votos _ _ _ _ hn2 hl1 hp p1.val p2.val root (a1 p1 rfl) (a2 p2 rfl)⟩

/-- Buscar la misma raiz en los dos mapas: o no esta en ninguno, o esta en
    los dos y con la misma lista de votos. -/
theorem busqueda_mismas {m1 m2 : mapa.MapaVotos} (he : MismasEntradas m1 m2)
    (root : tipos.H256) (o1 o2 : core.option.Option Std.Usize)
    (h1 : mapa.MapaVotos.posicion_loop m1 root 0#usize core.option.Option.None = ok o1)
    (h2 : mapa.MapaVotos.posicion_loop m2 root 0#usize core.option.Option.None = ok o2) :
    (o1 = none ∧ o2 = none) ∨
    (∃ p1 p2, o1 = some p1 ∧ o2 = some p2 ∧
      m1.valores.val[p1.val]? = m2.valores.val[p2.val]?) :=
  mismas_posiciones he root o1 o2
    (of_triple_mayThrow (posicion_esta_spec m1 root) h1)
    (of_triple_mayThrow (RZ.posicion_falta_spec m1 root) h1)
    (of_triple_mayThrow (posicion_esta_spec m2 root) h2)
    (of_triple_mayThrow (RZ.posicion_falta_spec m2 root) h2)

/-- Lo que devuelve `posiciones_de`, bien: una posicion por clave buscada, y
    cada una es lo que devolveria buscar esa clave. Si dice una posicion, ahi
    esta la clave; si no dice ninguna, la clave no esta. -/
def PosicionesBien (m : mapa.MapaVotos) (bs : List tipos.H256)
    (ps : List (core.option.Option Std.Usize)) : Prop :=
  ps.length = bs.length ∧
  ∀ (i : ℕ) (k : tipos.H256) (o : core.option.Option Std.Usize),
    bs[i]? = some k → ps[i]? = some o →
    (∀ p : Std.Usize, o = some p → m.claves.val[p.val]? = some k) ∧
    (o = none → k ∉ m.claves.val)

/-- La busqueda, con las dos mitades juntas. -/
theorem posicion_exacta_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.posicion m k
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ (∀ p, r = some p → m.claves.val[p.val]? = some k) ∧
          (r = none → k ∉ m.claves.val) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold mapa.MapaVotos.posicion at hr
    exact ⟨of_triple_mayThrow (posicion_esta_spec m k) hr,
           of_triple_mayThrow (RZ.posicion_falta_spec m k) hr⟩)

/-- Agregar una posicion mas a una lista de posiciones que estaba bien. -/
theorem bien_push (m : mapa.MapaVotos) (bs : List tipos.H256)
    (sal : List (core.option.Option Std.Usize)) (o' : core.option.Option Std.Usize)
    (kk : tipos.H256)
    (hkk : ∀ x, bs[sal.length]? = some x → kk = x)
    (hbien : ∀ (i : ℕ) (k : tipos.H256) (o : core.option.Option Std.Usize),
      bs[i]? = some k → sal[i]? = some o →
      (∀ p : Std.Usize, o = some p → m.claves.val[p.val]? = some k) ∧
      (o = none → k ∉ m.claves.val))
    (ho' : (∀ p : Std.Usize, o' = some p → m.claves.val[p.val]? = some kk) ∧
           (o' = none → kk ∉ m.claves.val)) :
    ∀ (i : ℕ) (k : tipos.H256) (o : core.option.Option Std.Usize),
      bs[i]? = some k → (sal ++ [o'])[i]? = some o →
      (∀ p : Std.Usize, o = some p → m.claves.val[p.val]? = some k) ∧
      (o = none → k ∉ m.claves.val) := by
  intro i k o hk ho
  by_cases hi : i < sal.length
  · rw [List.getElem?_append_left hi] at ho
    exact hbien i k o hk ho
  · by_cases hi2 : i = sal.length
    · subst hi2
      simp at ho
      subst ho
      have e := hkk k hk
      subst e
      exact ho'
    · rw [List.getElem?_eq_none (by simp; omega)] at ho
      cases ho

section
attribute [local spec] ORD.raiz_de_contenido RZ.clave_es_exacta_spec
  posicion_exacta_spec MV.push_largo_spec

theorem posiciones_de_loop_bien_spec (n : Std.Usize) (m : mapa.MapaVotos)
    (bs : alloc.vec.Vec tipos.H256)
    (s0 : alloc.vec.Vec (core.option.Option Std.Usize)) (hs0 : s0.val = [])
    (hn : n.val = bs.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.posiciones_de_loop { start := 0#usize, «end» := n } m bs s0 0#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ PosicionesBien m bs.val r.val ⌝) ⦄ := by
  unfold mapa.MapaVotos.posiciones_de_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
              (alloc.vec.Vec (core.option.Option Std.Usize)) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.1.val.length = x.1.start.val ∧
       ∀ (i : ℕ) (k : tipos.H256) (o : core.option.Option Std.Usize),
         bs.val[i]? = some k → x.2.1.val[i]? = some o →
         (∀ p : Std.Usize, o = some p → m.claves.val[p.val]? = some k) ∧
         (o = none → k ∉ m.claves.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, by simp [hs0], ?_⟩
    intro i k o _ ho
    simp [hs0] at ho
  · intro x hinv
    obtain ⟨iter, sal, pista⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hl, hbien⟩ := hinv
    simp only at hend hle hl hbien
    subst hend
    unfold mapa.MapaVotos.posiciones_de_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. La pista acierta: esa es la posicion.
    · rename_i hlt s hs kk hkk b hbt hb sal1 hsal1 pista1 hp1
      refine ⟨by omega, by simp [hsal1]; omega, ?_⟩
      rw [hsal1]
      refine bien_push m bs.val sal.val _ kk (by rw [hl]; exact hkk) hbien ⟨?_, ?_⟩
      · intro p hp
        cases hp
        exact hb.mp hbt
      · intro h
        cases h
    -- 2. La pista falla: la posicion es la que da la busqueda.
    · rename_i hlt s hs kk hkk b hbf hb o1 ho1 sal1 hsal1
      refine ⟨by omega, by simp [hsal1]; omega, ?_⟩
      rw [hsal1]
      exact bien_push m bs.val sal.val o1 kk (by rw [hl]; exact hkk) hbien ho1
    -- 3. Se recorrieron todas las claves buscadas.
    · rename_i hge
      show PosicionesBien m bs.val sal.val
      exact ⟨by omega, hbien⟩
end

/-- `posiciones_de` devuelve eso. -/
theorem posiciones_de_bien_spec (m : mapa.MapaVotos) (bs : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.posiciones_de m bs
    ⦃ PostCond.mayThrow (fun r => ⌜ PosicionesBien m bs.val r.val ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold mapa.MapaVotos.posiciones_de at hr
    obtain ⟨s0, hs0, hr⟩ := bind_da_ok hr
    obtain ⟨n, hn, hr⟩ := bind_da_ok hr
    have e0 : s0.val = [] :=
      List.eq_nil_of_length_eq_zero (NP4.de_total (vec_new_total _) hs0)
    have en : n.val = bs.val.length := NP4.de_total (vec_len_total bs) hn
    exact of_triple_mayThrow (posiciones_de_loop_bien_spec n m bs s0 e0 en) hr)

/-- Volcar los votos de una raiz da lo mismo desde cualquiera de los dos,
    cada uno con la posicion donde la tiene. -/
theorem volcar_votos_mismas (m1 m2 : mapa.MapaVotos)
    (o1 o2 : core.option.Option Std.Usize)
    (h : (o1 = none ∧ o2 = none) ∨
         (∃ p1 p2, o1 = some p1 ∧ o2 = some p2 ∧
           m1.valores.val[p1.val]? = m2.valores.val[p2.val]?))
    (d : ssz.SszBitlist 1073741824#usize) (b : Std.Usize) :
    stf.volcar_votos d m1 o1 b = stf.volcar_votos d m2 o2 b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨p1, p2, rfl, rfl, hv⟩
  · rfl
  · unfold stf.volcar_votos
    simp only [largo_eq, hv]
    congr 1
    funext n
    exact volcar_loop_eq m1 m2 p1 p2 hv _ d b

theorem ok_bind_eq {α β : Type} (a : α) (k : α → RustM β) :
    ((ok a : RustM α) >>= k) = k a := rfl

/-- El lazo de `serialize_justifications` tambien, cada uno con sus
    posiciones. -/
theorem serialize_loop_mismas {m1 m2 : mapa.MapaVotos} (he : MismasEntradas m1 m2)
    (bs : List tipos.H256)
    (ps1 ps2 : alloc.vec.Vec (core.option.Option Std.Usize))
    (h1 : PosicionesBien m1 bs ps1.val) (h2 : PosicionesBien m2 bs ps2.val)
    (it : core.ops.range.Range Std.Usize) (vc : Std.Usize)
    (jv : ssz.SszBitlist 1073741824#usize) (b : Std.Usize) :
    stf.serialize_justifications_loop it m1 vc jv ps1 b =
    stf.serialize_justifications_loop it m2 vc jv ps2 b := by
  have hG : ∀ (i : Std.Usize) (d : ssz.SszBitlist 1073741824#usize) (bb : Std.Usize),
      stf.volcar_votos d m1 (NP4.posDe ps1 i) bb = stf.volcar_votos d m2 (NP4.posDe ps2 i) bb := by
    intro i d bb
    apply volcar_votos_mismas
    unfold NP4.posDe
    by_cases hi : i.val < bs.length
    · have hk : bs[i.val]? = some bs[i.val] := List.getElem?_eq_getElem hi
      have hi1 : i.val < ps1.val.length := by rw [h1.1]; exact hi
      have hi2 : i.val < ps2.val.length := by rw [h2.1]; exact hi
      have ho1 : ps1.val[i.val]? = some ps1.val[i.val] := List.getElem?_eq_getElem hi1
      have ho2 : ps2.val[i.val]? = some ps2.val[i.val] := List.getElem?_eq_getElem hi2
      rw [ho1, ho2]
      obtain ⟨a1, b1⟩ := h1.2 i.val _ _ hk ho1
      obtain ⟨a2, b2⟩ := h2.2 i.val _ _ hk ho2
      exact mismas_posiciones he _ _ _ a1 b1 a2 b2
    · rw [List.getElem?_eq_none (by rw [h1.1]; omega),
        List.getElem?_eq_none (by rw [h2.1]; omega)]
      exact Or.inl ⟨rfl, rfl⟩
  unfold stf.serialize_justifications_loop
  congr 1
  funext x
  obtain ⟨it1, jv1, b1⟩ := x
  simp only [stf.serialize_justifications_loop.body, NP4.posicion_en_eq, ok_bind_eq, hG]

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- `serialize_justifications` no depende del orden de las entradas del
    mapa: con las mismas entradas da exactamente lo mismo. -/
theorem serialize_no_depende_del_orden {m1 m2 : mapa.MapaVotos}
    (he : MismasEntradas m1 m2) (s : tipos.State) (vc : Std.Usize) :
    stf.serialize_justifications s m1 vc = stf.serialize_justifications s m2 vc := by
  obtain ⟨r1, h1, -⟩ := claves_ordenadas_devuelve m1
  obtain ⟨r2, h2, -⟩ := claves_ordenadas_devuelve m2
  have e : r1 = r2 :=
    ORD.claves_ordenadas_canonica m1 m2 r1 r2 (mismasEntradas_claves he) h1 h2
  subst e
  obtain ⟨ps1, hp1, -⟩ := of_triple_total (NP4.posiciones_de_total m1 r1)
  obtain ⟨ps2, hp2, -⟩ := of_triple_total (NP4.posiciones_de_total m2 r1)
  have b1 := of_triple_mayThrow (posiciones_de_bien_spec m1 r1) hp1
  have b2 := of_triple_mayThrow (posiciones_de_bien_spec m2 r1) hp2
  unfold stf.serialize_justifications
  rw [bind_ok_eq h1, bind_ok_eq h2]
  simp only [hp1, hp2, ok_bind_eq, serialize_loop_mismas he r1.val ps1 ps2 b1 b2]

/-- Dicho sobre lo que devuelve: dos nodos que parten del mismo estado y
    llegan al mismo mapa de votos, armado en distinto orden, escriben el
    mismo estado. -/
theorem serialize_canonica {m1 m2 : mapa.MapaVotos} (he : MismasEntradas m1 m2)
    (s s1 s2 : tipos.State) (vc : Std.Usize)
    (h1 : stf.serialize_justifications s m1 vc = ok s1)
    (h2 : stf.serialize_justifications s m2 vc = ok s2) : s1 = s2 := by
  rw [serialize_no_depende_del_orden he] at h1
  have e := h1.symm.trans h2
  simpa using e

end CAN

/- ===========================================================================
   Teorema 28 — `slot_is_justifiable_after` responde lo que dice la regla

   Hasta aca, sobre esta funcion habia dos cosas: la identidad aritmetica de
   su comentario (teorema 1) y que nunca entra en panico (teorema 14).
   Ninguna dice QUE devuelve. Un teorema de "no entra en panico" lo cumple
   igual una funcion que devuelve siempre `false`.

   Este dice que devuelve, exacto:

   - `slot_is_justifiable_exacta`: devuelve siempre, y responde `true`
     exactamente cuando el slot no esta antes del finalizado y la distancia
     cumple `Regla`.
   - `slot_is_justifiable_regla`: por debajo de `2^62` slots de distancia,
     `Regla` es la regla del comentario y de la especificacion
     (`Justificable`): hasta 5, o cuadrado perfecto, o pronic.
   - `slot_is_justifiable_pronic_grande`: por encima no. Hay una distancia
     pronic, `2^31 · (2^31 + 1)`, sobre la que el codigo responde `false`.

   El motivo del tope esta en el codigo. La tercera regla se chequea con
   `delta.checked_mul(4).and_then(|v| v.checked_add(1))`, y cuando `4·delta`
   no entra en 64 bits eso da `None` y la funcion responde `false`. La
   especificacion en Python usa enteros sin tope y ahi responde `True`. Es
   una diferencia entre el codigo y la especificacion que no se puede
   alcanzar: `2^62` slots de cuatro segundos son mas de cinco mil millones
   de siglos. Pero es exactamente "el comportamiento ante overflow", y ahora
   esta enunciado.

   Como. Especificaciones exactas de `checked_sub`, `checked_mul` y
   `checked_add` (que devuelven y cuando dan `None`), mas las que ya habia de
   `isqrt` y `pow`. Con eso `hax_mvcgen` deja diez metas, una por camino:
   en cada una se muestra que lo que el codigo responde coincide con
   `Regla`. Las dos mitades aritmeticas son `cuadrado_iff` y `pronic_iff`;
   la segunda usa el teorema 1.
   =========================================================================== -/

namespace EX
open mini_stf
open Std.Tactic
open NP NP2 JS

theorem cuadrado_iff (d : ℕ) : d.sqrt ^ 2 = d ↔ ∃ k, d = k * k := by
  rw [pow_two]
  constructor
  · intro h; exact ⟨d.sqrt, h.symm⟩
  · rintro ⟨k, hk⟩; exact (Nat.exists_mul_self d).mp ⟨k, hk.symm⟩

theorem pronic_iff (d : ℕ) : (4 * d + 1).sqrt ^ 2 = 4 * d + 1 ↔ ∃ k, d = k * (k + 1) := by
  rw [cuadrado_iff]
  constructor
  · rintro ⟨m, hm⟩; exact (pronic_iff_cuadrado d).mp ⟨m, hm.symm⟩
  · intro h
    obtain ⟨m, hm⟩ := (pronic_iff_cuadrado d).mpr h
    exact ⟨m, hm.symm⟩

theorem checked_sub_exacta (x y : Std.U64) :
    ∃ o, core.num.U64.checked_sub x y = ok o ∧
      (o = none ↔ x.val < y.val) ∧ (∀ d, o = some d → d.val = x.val - y.val) := by
  rw [checked_sub_eq]
  by_cases h : x.val < y.val
  · exact ⟨none, by simp [h], by simp [h], by intro d hd; cases hd⟩
  · refine ⟨some ⟨x.bv - y.bv⟩, by simp [h], by simp [h], ?_⟩
    intro d hd
    cases hd
    exact sub_val x y (by omega)

theorem checked_mul_exacta (x y : Std.U64) :
    ∃ o, core.num.U64.checked_mul x y = ok o ∧
      (o = none ↔ 2 ^ 64 ≤ x.val * y.val) ∧ (∀ p, o = some p → p.val = x.val * y.val) := by
  by_cases h : 18446744073709551616 ≤ x.val * y.val
  · refine ⟨none, ?_, by simp [h], by intro p hp; cases hp⟩
    simp [core.num.U64.checked_mul, core.num.U64.overflowing_mul,
      rust_primitives.arithmetic.overflowing_mul_u64, uoverflowing_mul, h]
  · refine ⟨some (uoverflowing_mul x y).1, ?_, by simp [h], ?_⟩
    · simp [core.num.U64.checked_mul, core.num.U64.overflowing_mul,
        rust_primitives.arithmetic.overflowing_mul_u64, uoverflowing_mul, h]
    · intro p hp
      cases hp
      show (BitVec.ofNat 64 (x.val * y.val)).toNat = x.val * y.val
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)

theorem checked_add_exacta (x y : Std.U64) :
    ∃ o, core.num.U64.checked_add x y = ok o ∧
      (o = none ↔ 2 ^ 64 ≤ x.val + y.val) ∧ (∀ p, o = some p → p.val = x.val + y.val) := by
  have hx : x.bv.toNat = x.val := rfl
  have hy : y.bv.toNat = y.val := rfl
  by_cases h : 18446744073709551616 ≤ x.val + y.val
  · refine ⟨none, ?_, by simp [h], by intro p hp; cases hp⟩
    simp [core.num.U64.checked_add, core.num.U64.overflowing_add,
      rust_primitives.arithmetic.overflowing_add_u64, UScalar.overflowing_add,
      BitVec.uaddOverflow, hx, hy, h]
  · refine ⟨some (UScalar.overflowing_add x y).1, ?_, by simp [h], ?_⟩
    · simp [core.num.U64.checked_add, core.num.U64.overflowing_add,
        rust_primitives.arithmetic.overflowing_add_u64, UScalar.overflowing_add,
        BitVec.uaddOverflow, hx, hy, h]
    · intro p hp
      cases hp
      show (x.bv + y.bv).toNat = x.val + y.val
      rw [BitVec.toNat_add, hx, hy]
      exact Nat.mod_eq_of_lt (by omega)

theorem checked_sub_exacta_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_sub x y
    ⦃ ⇓ o => ⌜ (o = none ↔ x.val < y.val) ∧ (∀ d, o = some d → d.val = x.val - y.val) ⌝ ⦄ :=
  triple_total_of (checked_sub_exacta x y)

theorem checked_mul_exacta_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_mul x y
    ⦃ ⇓ o => ⌜ (o = none ↔ 2 ^ 64 ≤ x.val * y.val) ∧ (∀ p, o = some p → p.val = x.val * y.val) ⌝ ⦄ :=
  triple_total_of (checked_mul_exacta x y)

theorem checked_add_exacta_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add x y
    ⦃ ⇓ o => ⌜ (o = none ↔ 2 ^ 64 ≤ x.val + y.val) ∧ (∀ p, o = some p → p.val = x.val + y.val) ⌝ ⦄ :=
  triple_total_of (checked_add_exacta x y)

/-- Lo que `slot_is_justifiable_after` responde sobre una distancia. -/
def Regla (delta : ℕ) : Prop :=
  delta ≤ 5 ∨ (∃ k, delta = k * k) ∨ (delta < 2 ^ 62 ∧ ∃ k, delta = k * (k + 1))

theorem no_regla (δ : ℕ) (h5 : ¬ δ ≤ 5) (hc : δ.sqrt ^ 2 ≠ δ)
    (hp : δ < 2 ^ 62 → (4 * δ + 1).sqrt ^ 2 ≠ 4 * δ + 1) : ¬ Regla δ := by
  rintro (h | h | ⟨hlt, h⟩)
  · exact h5 h
  · exact hc ((cuadrado_iff δ).mpr h)
  · exact hp hlt ((pronic_iff δ).mpr h)

theorem u64_ne_val {a b : Std.U64} (h : ¬ a = b) : a.val ≠ b.val :=
  fun hv => h (UScalar.eq_of_val_eq hv)

section
attribute [local spec] checked_sub_exacta_spec isqrt_total pow_total
  checked_mul_exacta_spec checked_add_exacta_spec

theorem slot_is_justifiable_exacta_spec (s f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_is_justifiable_after s f
    ⦃ ⇓ b => ⌜ b = true ↔ f.val ≤ s.val ∧ Regla (s.val - f.val) ⌝ ⦄ := by
  have h2 : (2#u32 : Std.U32).val = 2 := rfl
  have h4 : (4#u64 : Std.U64).val = 4 := rfl
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  have h2u : (2#u64 : Std.U64).val = 2 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by norm_num
  unfold stf.slot_is_justifiable_after
  simp only [core.option.Option.and_then, core.option.Option.is_some_and,
    stf.slot_is_justifiable_after.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    stf.slot_is_justifiable_after.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]
  hax_mvcgen
  -- 1. el slot esta antes del finalizado
  · rename_i r hx h
    have hlt : s.val < f.val := h.1.mp trivial
    constructor
    · intro hc; cases hc
    · rintro ⟨hle, -⟩; omega
  -- 2. distancia de 5 o menos
  · rename_i r delta hx hle h
    have hfs : f.val ≤ s.val := by
      by_contra hc
      have := h.1.mpr (by omega)
      cases this
    have hd := h.2 delta rfl
    refine ⟨fun _ => ⟨hfs, Or.inl ?_⟩, fun _ => trivial⟩
    rw [← hd]
    scalar_tac
  -- 3. el cuadrado de la raiz no desborda
  · rename_i r hr
    rw [hr, h2]
    refine le_trans (Nat.sqrt_le' _) ?_
    scalar_tac
  -- 4. cuadrado perfecto
  · rename_i r0 delta hx hn5 hsub r1 hr1 r2 heq hpow
    have hfs : f.val ≤ s.val := by
      by_contra hc
      have := hsub.1.mpr (by omega)
      cases this
    have hd := hsub.2 delta rfl
    refine ⟨fun _ => ⟨hfs, Or.inr (Or.inl ⟨r1.val, ?_⟩)⟩, fun _ => trivial⟩
    rw [h2] at hpow
    rw [← hd, ← congrArg UScalar.val heq, hpow, pow_two]
  -- 5. el cuadrado de la otra raiz tampoco desborda
  · rename_i r hr
    rw [hr, h2]
    refine le_trans (Nat.sqrt_le' _) ?_
    scalar_tac
  -- 6. pronic: `4·delta + 1` entra en 64 bits y es un cuadrado perfecto
  · rename_i r0 delta hx hn5 hsub r1 hr1 r2 hne hpow om hmul m hm oa a ha hadd q hq q2 hq2 hpow2 rr hrem
    have hfs : f.val ≤ s.val := by
      by_contra hc
      have := hsub.1.mpr (by omega)
      cases this
    have hd := hsub.2 delta rfl
    have hmv : m.val = delta.val * 4 := by
      have := hmul.2 m hm
      rwa [h4] at this
    have hav : a.val = m.val + 1 := by
      have := hadd.2 a rfl
      rwa [h1] at this
    have ha4 : a.val = 4 * delta.val + 1 := by omega
    have hab : a.val < 18446744073709551616 := by scalar_tac
    have hsq2 : a.val = a.val.sqrt ^ 2 := by
      rw [← hq, ← congrArg UScalar.val hq2, hpow2, h2]
    have hrr : rr = 1#u64 := by
      apply UScalar.eq_of_val_eq
      rw [hrem, h1, h2u]
      omega
    rw [hrr]
    simp only [decide_true, true_iff]
    refine ⟨hfs, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [← hd, e62]; omega
    · rw [← hd]
      refine (pronic_iff delta.val).mp ?_
      rw [← ha4]
      exact hsq2.symm
  -- 8. `4·delta + 1` entra en 64 bits pero no es un cuadrado perfecto
  · rename_i r0 delta hx hn5 hsub r1 hr1 r2 hne hpow om hmul m hm oa a ha hadd q hq q2 hne2 hpow2
    have hd := hsub.2 delta rfl
    have hmv : m.val = delta.val * 4 := by
      have := hmul.2 m hm
      rwa [h4] at this
    have hav : a.val = m.val + 1 := by
      have := hadd.2 a rfl
      rwa [h1] at this
    have ha4 : a.val = 4 * delta.val + 1 := by omega
    have hn5v : ¬ delta.val ≤ 5 := by scalar_tac
    have hsq : delta.val.sqrt ^ 2 ≠ delta.val := by
      have := u64_ne_val hne
      rwa [hpow, h2, hr1] at this
    have hpr : (4 * delta.val + 1).sqrt ^ 2 ≠ 4 * delta.val + 1 := by
      have := u64_ne_val hne2
      rwa [hpow2, h2, hq, ha4] at this
    constructor
    · intro hc; cases hc
    · rintro ⟨-, hR⟩
      rw [← hd] at hR
      exact absurd hR (no_regla delta.val hn5v hsq (fun _ => hpr))
  -- 9. `4·delta` entra en 64 bits y `4·delta + 1` no
  · rename_i r0 delta hx hn5 hsub r1 hr1 r2 hne hpow om hmul m hm oa hoa hadd
    have hd := hsub.2 delta rfl
    have hmv : m.val = delta.val * 4 := by
      have := hmul.2 m hm
      rwa [h4] at this
    have hgr := hadd.1.mp trivial
    rw [h1, e64] at hgr
    have hn5v : ¬ delta.val ≤ 5 := by scalar_tac
    have hsq : delta.val.sqrt ^ 2 ≠ delta.val := by
      have := u64_ne_val hne
      rwa [hpow, h2, hr1] at this
    constructor
    · intro hc; cases hc
    · rintro ⟨-, hR⟩
      rw [← hd] at hR
      refine absurd hR (no_regla delta.val hn5v hsq (fun hlt => ?_))
      rw [e62] at hlt
      omega
  -- 10. `4·delta` ya no entra en 64 bits
  · rename_i r0 delta hx hn5 hsub r1 hr1 r2 hne hpow om hmul hom
    have hd := hsub.2 delta rfl
    have hgr := hmul.1.mp hom
    rw [h4, e64] at hgr
    have hn5v : ¬ delta.val ≤ 5 := by scalar_tac
    have hsq : delta.val.sqrt ^ 2 ≠ delta.val := by
      have := u64_ne_val hne
      rwa [hpow, h2, hr1] at this
    constructor
    · intro hc; cases hc
    · rintro ⟨-, hR⟩
      rw [← hd] at hR
      refine absurd hR (no_regla delta.val hn5v hsq (fun hlt => ?_))
      rw [e62] at hlt
      omega
end

/-- `slot_is_justifiable_after`, exacto: devuelve siempre, y responde `true`
    exactamente cuando el slot no esta antes del finalizado y la distancia
    cumple la regla. -/
theorem slot_is_justifiable_exacta (s f : Std.U64) :
    ∃ b, stf.slot_is_justifiable_after s f = ok b ∧
      (b = true ↔ f.val ≤ s.val ∧ Regla (s.val - f.val)) :=
  of_triple_total (slot_is_justifiable_exacta_spec s f)

/-- La regla como la dice el comentario del codigo y la especificacion. -/
def Justificable (delta : ℕ) : Prop :=
  delta ≤ 5 ∨ (∃ k, delta = k * k) ∨ (∃ k, delta = k * (k + 1))

/-- Por debajo de `2^62` slots de distancia, el codigo y la regla coinciden. -/
theorem slot_is_justifiable_regla (s f : Std.U64) (h : s.val - f.val < 2 ^ 62) :
    ∃ b, stf.slot_is_justifiable_after s f = ok b ∧
      (b = true ↔ f.val ≤ s.val ∧ Justificable (s.val - f.val)) := by
  obtain ⟨b, hb, hiff⟩ := slot_is_justifiable_exacta s f
  refine ⟨b, hb, hiff.trans (and_congr_right fun _ => ?_)⟩
  unfold Regla Justificable
  constructor
  · rintro (h5 | hc | ⟨-, hp⟩)
    · exact Or.inl h5
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hp)
  · rintro (h5 | hc | hp)
    · exact Or.inl h5
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr ⟨h, hp⟩)

/-- Y por encima no: `2^31 · (2^31 + 1)` es pronic, y el codigo responde que
    no es justificable, porque `4·delta` ya no entra en 64 bits. -/
theorem slot_is_justifiable_pronic_grande :
    Justificable (2 ^ 31 * (2 ^ 31 + 1)) ∧
    stf.slot_is_justifiable_after 4611686020574871552#u64 0#u64 = ok false := by
  refine ⟨Or.inr (Or.inr ⟨2 ^ 31, rfl⟩), ?_⟩
  obtain ⟨b, hb, hiff⟩ := slot_is_justifiable_exacta 4611686020574871552#u64 0#u64
  have hv : (4611686020574871552#u64 : Std.U64).val - (0#u64 : Std.U64).val
      = 4611686020574871552 := rfl
  rw [hv] at hiff
  have hno : ¬ Regla 4611686020574871552 := by
    rintro (h | ⟨k, hk⟩ | ⟨h, -⟩)
    · omega
    · have h1 : 2147483648 < k := by nlinarith
      have h2 : k < 2147483649 := by nlinarith
      omega
    · norm_num at h
  cases b with
  | false => exact hb
  | true => exact absurd (hiff.mp rfl).2 hno

/- ===========================================================================
   Teorema 29 — `attestation_data_matches_chain`, caracterizada

   De esta funcion habia una implicacion (teorema 5: si responde `true`, el
   target esta en el historial, que es lo que necesitaba `ST-7`) y que nunca
   entra en panico. Esto es la caracterizacion completa, en los dos sentidos:

   - `matches_chain_exacta`: devuelve siempre, y responde `true` exactamente
     cuando ninguna de las tres raices (source, target, head) es cero y cada
     uno de los tres checkpoints coincide con el historial en su slot.
   - `coincide_64`: "coincide" se lee directo sobre el slot, sin ninguna
     conversion en el medio.

   `Coincide hist c` usa `getElem?`, asi que "el slot tiene entrada" y "la
   entrada es esa raiz" son una sola condicion: un slot mas alla del
   historial no coincide con nada.

   Como. La igualdad traducida de `H256` ya estaba demostrada total
   (teorema 14) y exacta en los dos sentidos (teorema 26); juntas dan una
   especificacion total y exacta. Con ella, `hax_mvcgen` y `simp_all`.
   =========================================================================== -/

/-- La igualdad traducida de `H256`, total y exacta. -/
theorem h256_eq_exacta_spec (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
    ⦃ ⇓ r => ⌜ r = true ↔ a = b ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := NP5.h256_eq_devuelve a b
  exact triple_total_of ⟨r, hr, RZ.h256_eq_iff a b r hr⟩

/-- El checkpoint coincide con el historial: su slot tiene entrada, y la raiz
    de esa entrada es la del checkpoint. -/
def Coincide (hist : List tipos.H256) (c : tipos.Checkpoint) : Prop :=
  hist[c.slot.val]? = some c.root

/-- Si `a_usize` no devuelve un indice, el numero no entra en un `usize`. -/
theorem a_usize_none_val (x : Std.U64)
    (h : justified_slots_ops.a_usize x = ok none) : Usize.max < x.val := by
  by_contra hle
  have he := (a_usize_entra x (by scalar_tac)).1
  rw [h] at he
  simp at he

/-- `a_usize`, total y exacta, en la forma que sirve para leer una lista: si
    no devuelve un indice, el numero cae fuera de cualquier lista que entre
    en memoria; si lo devuelve, vale lo mismo. -/
theorem a_usize_exacta_spec (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.a_usize x
    ⦃ ⇓ r => ⌜ match r with
        | none => ∀ l : List tipos.H256, l.length ≤ Usize.max → l[x.val]? = none
        | some i => i.val = x.val ⌝ ⦄ := by
  refine triple_total_of ⟨_, a_usize_eq x, ?_⟩
  generalize hr : (if x ≤ UScalar.cast .U64 core.num.Usize.MAX
      then some (UScalar.cast .Usize x) else none) = r
  have h : justified_slots_ops.a_usize x = ok r := by rw [a_usize_eq, hr]
  cases r with
  | none =>
    intro l hl
    have := a_usize_none_val x h
    exact List.getElem?_eq_none (by omega)
  | some i => exact a_usize_some_val x i h

section
attribute [local spec] h256_eq_exacta_spec a_usize_exacta_spec

theorem matches_chain_exacta_spec (s : Slice tipos.H256) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.attestation_data_matches_chain s d
    ⦃ ⇓ b => ⌜ b = true ↔
        d.source.root ≠ tipos.H256.ZERO ∧ d.target.root ≠ tipos.H256.ZERO ∧
        d.head.root ≠ tipos.H256.ZERO ∧
        Coincide s.val d.source ∧ Coincide s.val d.target ∧ Coincide s.val d.head ⌝ ⦄ := by
  unfold stf.attestation_data_matches_chain
  simp only [core.slice.Slice.len]
  hax_mvcgen
  all_goals (
    have hsl := s.property
    simp only [Coincide] at *
    try subst_vars
    simp_all)
end

/-- `attestation_data_matches_chain`, exacta: devuelve siempre, y responde
    `true` exactamente cuando ninguna de las tres raices es cero y cada
    checkpoint coincide con el historial en su slot. -/
theorem matches_chain_exacta (s : Slice tipos.H256) (d : tipos.AttestationData) :
    ∃ b, stf.attestation_data_matches_chain s d = ok b ∧
      (b = true ↔
        d.source.root ≠ tipos.H256.ZERO ∧ d.target.root ≠ tipos.H256.ZERO ∧
        d.head.root ≠ tipos.H256.ZERO ∧
        Coincide s.val d.source ∧ Coincide s.val d.target ∧ Coincide s.val d.head) :=
  of_triple_total (matches_chain_exacta_spec s d)

/-- `Coincide` se lee directo sobre el slot. Desde dic 2026 es la definicion:
    el slot pasa por `a_usize`, que no trunca. El nombre es de cuando pedia
    `usize` de 64 bits. -/
theorem coincide_64 (hist : List tipos.H256) (c : tipos.Checkpoint) : Coincide hist c ↔ hist[c.slot.val]? = some c.root :=
  Iff.rfl

/- ===========================================================================
   Teorema 30 — `is_valid_vote`: que devuelve, en funcion de sus cinco guardas

   De `is_valid_vote` habia cuatro implicaciones parciales, cada una hecha
   para un teorema que la necesitaba, y que nunca entra en panico. Esto dice
   que devuelve en cada caso. Tiene tres salidas y las tres quedan
   caracterizadas:

   - `is_valid_vote_guardas`: lo que devuelve es `veredicto` aplicado a lo
     que responden sus cinco guardas. No pide nada sobre `usize`.
   - `is_slot_justified_exacta`: que responde la ventana sobre un slot.
     `Ok(true)` si no supera al finalizado o su bit esta prendido,
     `Ok(false)` si esta dentro de la ventana con el bit apagado, y `Err`
     si cae mas alla, con el error que corresponde.
   - `is_valid_vote_acepta_iff`: responde `Ok(true)` exactamente cuando
     `VotoCuenta`: el source esta justificado, el target esta en la ventana
     sin justificar, los tres checkpoints coinciden con el historial, el
     target es posterior al source, y la distancia del target al finalizado
     cumple `Regla`.
   - `is_valid_vote_error_iff`: devuelve `Err(e)` exactamente cuando el
     source cae fuera de la ventana, o el source esta justificado y es el
     target el que cae fuera; y dice que error es: `JustifiedSlotOutOfRange`
     con ese slot, el finalizado y el largo de la ventana.
   - `is_valid_vote_rechaza_iff`: lo mismo sin el contenido del error.
   - `is_valid_vote_descarta_iff`: en todos los demas casos responde
     `Ok(false)`: descarta el voto sin rechazar el bloque.

   El orden importa y queda dicho. Si el source no esta justificado el voto
   se descarta, aunque el target este fuera de la ventana: el error del
   target solo aparece cuando el source paso.

   Hasta el 16 dic 2026 los ultimos cuatro pedian `usize` de 64 bits. No hace
   falta: un indice que no entra en un `usize` cae fuera de cualquier ventana,
   y el codigo devuelve el mismo error.
   =========================================================================== -/

theorem deref_eq {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ∃ s, ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref l = ok s ∧ s.val = l.items.val := by
  simp [ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]

/-- Lo que `is_valid_vote` devuelve, a partir de lo que responden sus cinco
    guardas: la ventana sobre el source, la ventana sobre el target, la
    coincidencia con el historial, el orden de los slots y la regla de
    justificabilidad. -/
def veredicto (rs rt : core.result.Result Bool stf.Error) (historial orden regla : Bool) :
    core.result.Result Bool stf.Error :=
  match rs with
  | .Err e => .Err e
  | .Ok false => .Ok false
  | .Ok true =>
    match rt with
    | .Err e => .Err e
    | .Ok true => .Ok false
    | .Ok false => .Ok (historial && orden && regla)

theorem is_valid_vote_guardas (st : tipos.State) (d : tipos.AttestationData)
    (rs rt : core.result.Result Bool stf.Error) (s : Slice tipos.H256) (bm bj : Bool)
    (hrs : justified_slots_ops.is_slot_justified st.justified_slots
             st.latest_finalized.slot d.source.slot = ok rs)
    (hrt : justified_slots_ops.is_slot_justified st.justified_slots
             st.latest_finalized.slot d.target.slot = ok rt)
    (hs : ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref st.historical_block_hashes = ok s)
    (hbm : stf.attestation_data_matches_chain s d = ok bm)
    (hbj : stf.slot_is_justifiable_after d.target.slot st.latest_finalized.slot = ok bj) :
    stf.is_valid_vote st d =
      ok (veredicto rs rt bm (decide (d.source.slot.val < d.target.slot.val)) bj) := by
  unfold stf.is_valid_vote veredicto
  rw [hrs]
  rcases rs with (_ | _) | e
  · simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  · rcases rt with (_ | _) | e'
    · by_cases ho : d.target.slot ≤ d.source.slot
      · have hno : ¬ d.source.slot.val < d.target.slot.val := by scalar_tac
        cases bm <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, hrt, hs, hbm, ho, hno]
      · have hsi : d.source.slot.val < d.target.slot.val := by scalar_tac
        cases bm <;> cases bj <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, hrt, hs, hbm, hbj, ho, hsi]
    · simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, hrt]
    · simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, hrt,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from]
  · simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from]

theorem veredicto_acepta (rs rt : core.result.Result Bool stf.Error) (a b c : Bool) :
    veredicto rs rt a b c = .Ok true ↔
      rs = .Ok true ∧ rt = .Ok false ∧ a = true ∧ b = true ∧ c = true := by
  unfold veredicto
  rcases rs with (_ | _) | e <;> rcases rt with (_ | _) | e' <;>
    cases a <;> cases b <;> cases c <;> simp

theorem veredicto_error (rs rt : core.result.Result Bool stf.Error) (a b c : Bool)
    (e : stf.Error) :
    veredicto rs rt a b c = .Err e ↔ rs = .Err e ∨ (rs = .Ok true ∧ rt = .Err e) := by
  unfold veredicto
  rcases rs with (_ | _) | e1 <;> rcases rt with (_ | _) | e2 <;> simp

/-- Lo que `is_slot_justified` responde, exacto. -/
theorem is_slot_justified_exacta
    (slots : ssz.SszBitlist 262144#usize) (f s : Std.U64) :
    ∃ r, justified_slots_ops.is_slot_justified slots f s = ok r ∧
      (r = .Ok true ↔ s.val ≤ f.val ∨ slots.bits.val[s.val - f.val - 1]? = some true) ∧
      (r = .Ok false ↔ f.val < s.val ∧ slots.bits.val[s.val - f.val - 1]? = some false) ∧
      (∀ e, r = .Err e ↔
        (f.val < s.val ∧ slots.bits.val.length ≤ s.val - f.val - 1) ∧
        ∃ n : Std.Usize, n.val = slots.bits.val.length ∧
          e = stf.Error.JustifiedSlotOutOfRange s f n) := by
  by_cases hle : s.val ≤ f.val
  · obtain ⟨o, ho, hnone, -⟩ := relative_index_eq s f
    have : o = none := hnone.mpr hle
    subst this
    refine ⟨.Ok true, ?_, ?_, ?_, ?_⟩
    · unfold justified_slots_ops.is_slot_justified
      rw [ho]
      rfl
    · simp [hle]
    · simp; omega
    · intro e; simp; omega
  · have hlargo : slots.bits.val.length ≤ Usize.max := slots.bits.property
    by_cases hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits
    swap
    · -- El indice no entra en un `usize`: cae fuera de la ventana.
      have hfuera : slots.bits.val.length ≤ s.val - f.val - 1 := by scalar_tac
      have hnone' : slots.bits.val[s.val - f.val - 1]? = none :=
        List.getElem?_eq_none hfuera
      obtain ⟨o, ho, hnone, hval⟩ := relative_index_eq s f
      obtain ⟨n, hn, hoor⟩ := out_of_range_eq slots f s
      cases o with
      | none => have := hnone.mp rfl; omega
      | some k =>
        have hk := hval k rfl
        have ha := JS.a_usize_no_entra k (by rw [hk]; exact hfit)
        refine ⟨.Err (stf.Error.JustifiedSlotOutOfRange s f n), ?_, ?_, ?_, ?_⟩
        · unfold justified_slots_ops.is_slot_justified
          simp [ho, ha, hoor]
        · simp [hnone']; omega
        · simp [hnone']
        · intro e
          constructor
          · intro h
            injection h with h
            exact ⟨⟨by omega, hfuera⟩, n, hn, h.symm⟩
          · rintro ⟨-, n', hn', rfl⟩
            have : n' = n := UScalar.eq_of_val_eq (by rw [hn', hn])
            rw [this]
    obtain ⟨idx, hidx, hv⟩ := relative_index_arriba s f (by omega) hfit
    by_cases hin : idx.val < slots.bits.val.length
    · have hbit := List.getElem?_eq_getElem hin
      have hr := is_slot_justified_de_bit slots f s idx _ hidx hbit
      refine ⟨_, hr, ?_, ?_, ?_⟩
      · rw [← hv, hbit]; simp; omega
      · rw [← hv, hbit]; simp; omega
      · intro e; simp; omega
    · obtain ⟨n, hn, hnv⟩ := len_eq slots
      have hnone : slots.bits.val[idx.val]? = none := List.getElem?_eq_none (by omega)
      have he : justified_slots_ops.is_slot_justified slots f s =
          ok (.Err (stf.Error.JustifiedSlotOutOfRange s f n)) := by
        obtain ⟨k, hk, hak⟩ := hidx
        obtain ⟨n', hn', hoor⟩ := out_of_range_eq slots f s
        have hnn : n' = n := UScalar.eq_of_val_eq (by rw [hn', hnv])
        subst hnn
        unfold justified_slots_ops.is_slot_justified
        simp [hk, hak, get_eq, hnone, hoor]
      refine ⟨_, he, ?_, ?_, ?_⟩
      · rw [← hv, hnone]; simp; omega
      · rw [← hv, hnone]; simp
      · intro e
        constructor
        · intro h
          injection h with h
          exact ⟨⟨by omega, by omega⟩, n, hnv, h.symm⟩
        · rintro ⟨-, m, hm, rfl⟩
          have : m = n := UScalar.eq_of_val_eq (by rw [hm, hnv])
          rw [this]

/-- La ventana dice que el slot esta justificado: no supera al finalizado, o
    su bit esta prendido. -/
def Justificado (st : tipos.State) (slot : ℕ) : Prop :=
  slot ≤ st.latest_finalized.slot.val ∨
    st.justified_slots.bits.val[slot - st.latest_finalized.slot.val - 1]? = some true

/-- El slot esta dentro de la ventana y su bit esta apagado. -/
def SinJustificar (st : tipos.State) (slot : ℕ) : Prop :=
  st.latest_finalized.slot.val < slot ∧
    st.justified_slots.bits.val[slot - st.latest_finalized.slot.val - 1]? = some false

/-- El slot esta mas alla de la ventana: no hay bit que leer. -/
def FueraDeLaVentana (st : tipos.State) (slot : ℕ) : Prop :=
  st.latest_finalized.slot.val < slot ∧
    st.justified_slots.bits.val.length ≤ slot - st.latest_finalized.slot.val - 1

/-- Ninguna de las tres raices es cero y los tres checkpoints coinciden con el
    historial. Es lo que responde `attestation_data_matches_chain`. -/
def CoincideConElHistorial (hist : List tipos.H256) (d : tipos.AttestationData) : Prop :=
  d.source.root ≠ tipos.H256.ZERO ∧ d.target.root ≠ tipos.H256.ZERO ∧
  d.head.root ≠ tipos.H256.ZERO ∧
  Coincide hist d.source ∧ Coincide hist d.target ∧ Coincide hist d.head

/-- El voto cuenta: las cinco guardas de `is_valid_vote`, en su orden. -/
def VotoCuenta (st : tipos.State) (d : tipos.AttestationData) : Prop :=
  Justificado st d.source.slot.val ∧
  SinJustificar st d.target.slot.val ∧
  CoincideConElHistorial st.historical_block_hashes.items.val d ∧
  d.source.slot.val < d.target.slot.val ∧
  Regla (d.target.slot.val - st.latest_finalized.slot.val)

/-- El voto invalida el bloque entero: el source cae fuera de la ventana, o el
    source esta justificado y es el target el que cae fuera. -/
def VotoInvalidaElBloque (st : tipos.State) (d : tipos.AttestationData) : Prop :=
  FueraDeLaVentana st d.source.slot.val ∨
    (Justificado st d.source.slot.val ∧ FueraDeLaVentana st d.target.slot.val)

theorem ok_inj {α : Type} (a b : α) : (ok a : RustM α) = ok b ↔ a = b := by
  constructor
  · intro h; injection h
  · rintro rfl; rfl

/-- `is_valid_vote` responde `Ok(true)` exactamente cuando el voto cuenta. -/
theorem is_valid_vote_acepta_iff
    (st : tipos.State) (d : tipos.AttestationData) :
    stf.is_valid_vote st d = ok (.Ok true) ↔ VotoCuenta st d := by
  obtain ⟨rs, hrs, hs1, -, -⟩ :=
    is_slot_justified_exacta st.justified_slots st.latest_finalized.slot d.source.slot
  obtain ⟨rt, hrt, -, ht2, -⟩ :=
    is_slot_justified_exacta st.justified_slots st.latest_finalized.slot d.target.slot
  obtain ⟨s, hs, hsv⟩ := deref_eq st.historical_block_hashes
  obtain ⟨bm, hbm, hm⟩ := matches_chain_exacta s d
  obtain ⟨bj, hbj, hj⟩ := slot_is_justifiable_exacta d.target.slot st.latest_finalized.slot
  rw [is_valid_vote_guardas st d rs rt s bm bj hrs hrt hs hbm hbj, ok_inj, veredicto_acepta,
    hs1, ht2, hm, hsv]
  unfold VotoCuenta Justificado SinJustificar CoincideConElHistorial
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, of_decide_eq_true h4, (hj.mp h5).2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, decide_eq_true h4, hj.mpr ⟨by have := h2.1; omega, h5⟩⟩

/-- `is_valid_vote` devuelve un error exactamente cuando el voto invalida el
    bloque, y el error dice que slot cayo fuera, con que finalizado y con que
    largo de ventana. -/
theorem is_valid_vote_error_iff
    (st : tipos.State) (d : tipos.AttestationData) (e : stf.Error) :
    stf.is_valid_vote st d = ok (.Err e) ↔
      ∃ n : Std.Usize, n.val = st.justified_slots.bits.val.length ∧
        ((FueraDeLaVentana st d.source.slot.val ∧
            e = stf.Error.JustifiedSlotOutOfRange d.source.slot st.latest_finalized.slot n) ∨
         (Justificado st d.source.slot.val ∧ FueraDeLaVentana st d.target.slot.val ∧
            e = stf.Error.JustifiedSlotOutOfRange d.target.slot st.latest_finalized.slot n)) := by
  obtain ⟨rs, hrs, hs1, -, hs3⟩ :=
    is_slot_justified_exacta st.justified_slots st.latest_finalized.slot d.source.slot
  obtain ⟨rt, hrt, -, -, ht3⟩ :=
    is_slot_justified_exacta st.justified_slots st.latest_finalized.slot d.target.slot
  obtain ⟨s, hs, -⟩ := deref_eq st.historical_block_hashes
  obtain ⟨bm, hbm, -⟩ := matches_chain_exacta s d
  obtain ⟨bj, hbj, -⟩ := slot_is_justifiable_exacta d.target.slot st.latest_finalized.slot
  rw [is_valid_vote_guardas st d rs rt s bm bj hrs hrt hs hbm hbj, ok_inj, veredicto_error,
    hs3, hs1, ht3]
  unfold FueraDeLaVentana Justificado
  constructor
  · rintro (⟨hf, n, hn, he⟩ | ⟨hj, hf, n, hn, he⟩)
    · exact ⟨n, hn, Or.inl ⟨hf, he⟩⟩
    · exact ⟨n, hn, Or.inr ⟨hj, hf, he⟩⟩
  · rintro ⟨n, hn, (⟨hf, he⟩ | ⟨hj, hf, he⟩)⟩
    · exact Or.inl ⟨hf, n, hn, he⟩
    · exact Or.inr ⟨hj, hf, n, hn, he⟩

/-- La version sin el contenido del error. -/
theorem is_valid_vote_rechaza_iff
    (st : tipos.State) (d : tipos.AttestationData) :
    (∃ e, stf.is_valid_vote st d = ok (.Err e)) ↔ VotoInvalidaElBloque st d := by
  obtain ⟨n, -, hn⟩ := len_eq st.justified_slots
  unfold VotoInvalidaElBloque
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨m, -, (⟨hf, -⟩ | ⟨hj, hf, -⟩)⟩ := (is_valid_vote_error_iff st d e).mp he
    · exact Or.inl hf
    · exact Or.inr ⟨hj, hf⟩
  · rintro (hf | ⟨hj, hf⟩)
    · exact ⟨_, (is_valid_vote_error_iff st d _).mpr ⟨n, hn, Or.inl ⟨hf, rfl⟩⟩⟩
    · exact ⟨_, (is_valid_vote_error_iff st d _).mpr ⟨n, hn, Or.inr ⟨hj, hf, rfl⟩⟩⟩

/-- Y en todos los demas casos descarta el voto sin rechazar el bloque. -/
theorem is_valid_vote_descarta_iff
    (st : tipos.State) (d : tipos.AttestationData) :
    stf.is_valid_vote st d = ok (.Ok false) ↔
      ¬ VotoCuenta st d ∧ ¬ VotoInvalidaElBloque st d := by
  have ha := is_valid_vote_acepta_iff st d
  have hre := is_valid_vote_rechaza_iff st d
  obtain ⟨r, hr⟩ := NP2.is_valid_vote_total st d
  rw [hr] at ha hre ⊢
  simp only [ok_inj] at ha hre ⊢
  rcases r with (_ | _) | e
  · have h1 : ¬ VotoCuenta st d := fun h => by
      have := ha.mpr h
      simp at this
    have h2 : ¬ VotoInvalidaElBloque st d := fun h => by
      obtain ⟨e, he⟩ := hre.mpr h
      cases he
    exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
  · refine ⟨fun h => ?_, fun h => absurd (ha.mp rfl) h.1⟩
    simp at h
  · refine ⟨fun h => ?_, fun h => absurd (hre.mp ⟨e, rfl⟩) h.2⟩
    cases h

end EX

/- ===========================================================================
   Teorema 31 — `try_finalize`: cuando finaliza y que deja

   De `try_finalize` habia invariantes (la finalidad no retrocede, no toca
   el justificado, conserva las hipotesis) y que no entra en panico. Nada de
   eso dice CUANDO finaliza ni QUE DEJA. Este si.

   Cuando finaliza (`Finaliza`): el source esta por encima del finalizado y
   no hay ningun slot justificable entre el source y el target. La segunda
   mitad sale de `hay_slot_justificable`, que ahora esta especificada
   exacta (`hay_slot_justificable_exacta`), sobre la regla del teorema 28.

   Que deja:

   - `try_finalize_no_finaliza`: si no finaliza, devuelve el estado y el
     mapa de votos tal como estaban. No toca nada.
   - `try_finalize_finaliza`: si finaliza, el finalizado pasa a ser el
     source; la ventana de slots justificados pierde exactamente los bits de
     los slots que quedaron atras (`drop` de la distancia); TODOS los demas
     campos del estado quedan igual; y del mapa de votos quedan las
     posiciones `quedan`, en su orden, cada raiz con su lista de votos.
   - `try_finalize_raices`: lo mismo sobre las raices, sin posiciones: son
     las del mapa que cumplen `Queda`, filtradas en orden.
   - `try_finalize_exacta`: todo junto con la funcion devolviendo, bajo la
     hipotesis del teorema 18.

   Lo que deja al finalizar pide que el source sea anterior al target. No
   sobra: si `source.slot` es el maximo de un `u64`, `source.slot + 1`
   desborda y el codigo no finaliza, aunque no haya ningun slot justificable
   en el medio. Que sin finalizar no toca nada no pide ninguna de las dos.

   `Queda rts fs root` dice que `root_to_slot` le da a la raiz un slot
   posterior al finalizado nuevo. Esta dicho sobre lo que responde
   `slot_de_raiz`, la busqueda traducida; no se abre el modelo del `HashMap`.
   Una raiz que `root_to_slot` no tiene no queda: es la rama del `warn!`.

   Como. Tres lazos, cada uno con su invariante exacto:

   - el que busca un slot justificable (`hay_slot_loop_exacta`): la bandera
     vale `true` sii hay uno entre el principio y donde va;
   - el que decide que raices quedan (`tf_loop_exacta`): la lista de banderas
     es `quedaB` aplicado a las claves recorridas;
   - el de `filtrado` (`filtrado_loop_exacta`): claves y votos son los de las
     posiciones marcadas hasta ahi.

   Para los votos hizo falta que copiar una lista de votos de la misma lista
   (`clone_exacta`); lo que habia solo decia que no la alarga.

   Desde el 3 dic 2026 `sin` y `filtrado` ya no copian: sacan cada lista
   del mapa viejo con `tomar_votos` (`NP4.tomar_votos_total`), y sus loops
   llevan en el invariante que las claves del mapa viejo no cambian y que
   de la posicion actual en adelante sus votos siguen siendo los de antes.
   Los enunciados sobre `sin` y `filtrado` son los mismos.

   Hasta el 16 dic 2026 los cuatro resultados sobre `try_finalize` pedian
   `usize` de 64 bits. No hace falta: si la distancia que se corre la ventana
   no entra en un `usize`, el codigo corre el maximo, y las dos cosas vacian
   la ventana.
   =========================================================================== -/

namespace FIN
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX

/-- Hay un slot justificable en `[a, b)`, contando desde el finalizado `f`. -/
def HayJustificable (a b f : ℕ) : Prop :=
  ∃ slot, a ≤ slot ∧ slot < b ∧ f ≤ slot ∧ Regla (slot - f)

theorem hay_extiende (a f d : ℕ) (had : a ≤ d) :
    HayJustificable a (d + 1) f ↔ HayJustificable a d f ∨ (f ≤ d ∧ Regla (d - f)) := by
  constructor
  · rintro ⟨slot, h1, h2, h3, h4⟩
    by_cases h : slot = d
    · subst h; exact Or.inr ⟨h3, h4⟩
    · exact Or.inl ⟨slot, h1, by omega, h3, h4⟩
  · rintro (⟨slot, h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨slot, h1, by omega, h3, h4⟩
    · exact ⟨d, had, by omega, h3, h4⟩

section
attribute [local spec] EX.slot_is_justifiable_exacta_spec

theorem hay_slot_loop_exacta (a b f : Std.U64) (h0 : Bool) :
    ⦃ ⌜ True ⌝ ⦄
    stf.hay_slot_justificable_loop b f h0 a
    ⦃ ⇓ r => ⌜ r = true ↔ h0 = true ∨ HayJustificable a.val b.val f.val ⌝ ⦄ := by
  unfold stf.hay_slot_justificable_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Bool × Std.U64 =>
       a.val ≤ x.2.val ∧
       (x.1 = true ↔ h0 = true ∨
          FIN.HayJustificable a.val (min x.2.val b.val) f.val))
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => b.val - x.2.val)
  · exact Nat.lt_wfRel.wf
  · refine ⟨Nat.le_refl _, ?_⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨slot, h1, h2, -⟩)
      · exact h
      · exfalso; simp at h2; omega
  · intro x hinv
    obtain ⟨hay, slot⟩ := x
    obtain ⟨hle, hiff⟩ := hinv
    simp only at hle hiff
    unfold stf.hay_slot_justificable_loop.body
    hax_mvcgen
    -- 1. Ya habia uno: corta, y lo que habia sigue estando en el rango entero.
    · rename_i hh
      show (true = true ↔ h0 = true ∨ FIN.HayJustificable a.val b.val f.val)
      constructor
      · intro _
        rcases hiff.mp hh with h | ⟨s, h1, h2, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, h1, by omega, h3, h4⟩
      · intro _
        rfl
    -- 2. El slot es justificable: la bandera queda prendida.
    · rename_i hhf hlt r hr hrt s hs
      have hlt' : slot.val < b.val := by scalar_tac
      have hs' : s.val = slot.val + 1 := by scalar_tac
      have hm : min s.val b.val = slot.val + 1 := by omega
      refine ⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hm, FIN.hay_extiende _ _ _ hle]
      exact ⟨fun _ => Or.inr (Or.inr (hr.mp hrt)), fun _ => trivial⟩
    -- 3. `slot + 1` no desborda: `slot` es menor que `hasta`.
    · exfalso; scalar_tac
    -- 4. No lo es: la bandera sigue apagada.
    · rename_i hhf hlt r hr hrf s hs
      have hlt' : slot.val < b.val := by scalar_tac
      have hs' : s.val = slot.val + 1 := by scalar_tac
      have hm : min s.val b.val = slot.val + 1 := by omega
      have hm0 : min slot.val b.val = slot.val := by omega
      rw [hm0] at hiff
      have hno : ¬ (f.val ≤ slot.val ∧ EX.Regla (slot.val - f.val)) := fun h => hrf (hr.mpr h)
      refine ⟨⟨by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hm, FIN.hay_extiende _ _ _ hle]
      constructor
      · intro h
        cases h
      · rintro (h | h | h)
        · exact absurd (hiff.mpr (Or.inl h)) hhf
        · exact absurd (hiff.mpr (Or.inr h)) hhf
        · exact absurd h hno
    -- 5. Idem 3.
    · exfalso; scalar_tac
    -- 6. Se termino el rango sin encontrar ninguno.
    · rename_i hhf hge
      show (false = true ↔ h0 = true ∨ FIN.HayJustificable a.val b.val f.val)
      have hge' : b.val ≤ slot.val := by scalar_tac
      have hm : min slot.val b.val = b.val := by omega
      rw [hm] at hiff
      constructor
      · intro h
        cases h
      · intro h
        exact absurd (hiff.mpr h) hhf
end

/-- `hay_slot_justificable`, exacta: devuelve siempre, y responde `true`
    exactamente cuando hay un slot justificable en el rango. -/
theorem hay_slot_justificable_exacta (a b f : Std.U64) :
    ∃ r, stf.hay_slot_justificable a b f = ok r ∧
      (r = true ↔ HayJustificable a.val b.val f.val) := by
  obtain ⟨r, hr, h⟩ := of_triple_total (hay_slot_loop_exacta a b f false)
  refine ⟨r, ?_, ?_⟩
  · unfold stf.hay_slot_justificable
    exact hr
  · simpa using h

/- La copia de una lista de votos es la misma lista. -/

theorem iter_next_exacta {T : Type} (it : core.slice.iter.Iter T) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ it.val = r.1.toList ++ r.2.val ∧ (r.1 = none → it.val = []) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next at hr
    simp [rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove] at hr
    by_cases h0 : Slice.len it = 0#usize
    · simp [h0] at hr
      subst hr
      have hl : it.val.length = 0 := by
        have := congrArg UScalar.val h0
        simpa using this
      simp [List.length_eq_zero_iff.mp hl]
    · by_cases h : 0 < it.val.length
      · simp [h0, h] at hr
        subst hr
        obtain ⟨l, hl⟩ := it
        cases l <;> simp_all
      · simp [h0, h] at hr)

theorem seq_push_exacta {T : Type} (s : rust_primitives.sequence.Seq T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ rust_primitives.sequence.seq_push s x
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = s.val ++ [x] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold rust_primitives.sequence.seq_push at hr
    dsimp only at hr
    split at hr
    · simp only [RustM.ok.injEq] at hr
      subst hr
      rfl
    · cases hr)

theorem bool_clone_exacta (b : Bool) :
    ⦃ ⌜ True ⌝ ⦄ core.Bool.Insts.CoreCloneClone.clone b
    ⦃ PostCond.mayThrow (fun r => ⌜ r = b ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    simp [core.Bool.Insts.CoreCloneClone.clone] at hr
    exact hr.symm)

section
attribute [local spec] iter_next_exacta seq_push_exacta bool_clone_exacta

theorem clone_loop_exacta (it : core.slice.iter.Iter Bool)
    (nv : rust_primitives.sequence.Seq Bool) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreCloneClone.clone_loop core.Bool.Insts.CoreCloneClone it nv
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = nv.val ++ it.val ⌝) ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.slice.iter.Iter Bool) × (rust_primitives.sequence.Seq Bool) =>
       x.2.val ++ x.1.val = nv.val ++ it.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · rfl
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
    -- se termino el iterador: no quedaba nada por copiar
    · rename_i r hx h
      show nv1.val = nv.val ++ it.val
      rw [← hinv, h.2 hx]
      simp
    -- se copio un elemento
    · rename_i r b hx h c hc ext hext
      rw [hx] at h
      show (nv1.val ++ [c]) ++ r.2.val = nv.val ++ it.val
      rw [← hinv, h.1, hc]
      simp
end

section
attribute [local spec] seq_empty_spec vec_deref_total slice_iter_spec clone_loop_exacta

/-- Copiar una lista de votos da la misma lista. -/
theorem clone_exacta (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreCloneClone.clone core.Bool.Insts.CoreCloneClone v
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = v.val ⌝) ⦄ := by
  unfold alloc.vec.Vec.Insts.CoreCloneClone.clone
  hax_mvcgen
  rename_i e he s hs it hit r hr
  rw [hit, hs] at hr
  rw [hr, List.length_eq_zero_iff.mp he]
  simp
end

theorem bandera_exacta (v : Slice Bool) (i : Std.Usize) :
    ∃ b, mapa.bandera v i = ok b ∧ (b = true ↔ v.val[i.val]? = some true) := by
  unfold mapa.bandera
  rw [slice_get_eq]
  cases h : v.val[i.val]? with
  | none => exact ⟨false, by simp, by simp⟩
  | some b => cases b <;> simp

theorem bandera_exacta_spec (v : Slice Bool) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.bandera v i
    ⦃ ⇓ b => ⌜ b = true ↔ v.val[i.val]? = some true ⌝ ⦄ :=
  triple_total_of (bandera_exacta v i)

theorem slice_get_exacta_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ r = s.val[i.val]? ⌝ ⦄ :=
  triple_total_of ⟨_, slice_get_eq s i, rfl⟩

/-- La lista de votos de la posicion `i`, como lista. Vacia si no hay. -/
def votosDe (m : mapa.MapaVotos) (i : ℕ) : List Bool :=
  ((m.valores.val[i]?).map (·.val)).getD []

section
attribute [local spec] vec_deref_total slice_get_exacta_spec vec_new_total clone_exacta

theorem votos_exacta_spec (m : mapa.MapaVotos) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votos m i
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = votosDe m i.val ⌝) ⦄ := by
  unfold mapa.MapaVotos.votos
  hax_mvcgen
  · rename_i s hs o ho hget w hw
    unfold votosDe
    rw [← hs, ← hget]
    simpa using List.length_eq_zero_iff.mp hw
  · rename_i s hs o v ho hget w hw
    unfold votosDe
    rw [← hs, ← hget]
    simpa using hw
end

/-- Los indices por debajo de `k` con la bandera prendida. -/
def marcados (cons : List Bool) (k : ℕ) : List ℕ :=
  (List.range k).filter (fun i => cons[i]? = some true)

theorem marcados_succ (cons : List Bool) (k : ℕ) :
    marcados cons (k + 1) =
      marcados cons k ++ (if cons[k]? = some true then [k] else []) := by
  unfold marcados
  rw [List.range_succ, List.filter_append]
  by_cases h : cons[k]? = some true <;> simp [h]

/-- Sacar los votos de la posicion `i` no cambia los de las otras. -/
theorem tomado_votosDe (m m' : mapa.MapaVotos) (i j : ℕ)
    (hv : m'.valores.val.map (·.val) = (m.valores.val.map (·.val)).set i [])
    (hij : j ≠ i) : votosDe m' j = votosDe m j := by
  unfold votosDe
  rw [← List.getElem?_map, ← List.getElem?_map, hv,
    List.getElem?_set_ne (Ne.symm hij)]

section
attribute [local spec] bandera_exacta_spec ORD.clave_contenido MV.push_largo_spec
  tomar_votos_total

theorem filtrado_loop_exacta (n : Std.Usize) (s : mapa.MapaVotos)
    (cons : Slice Bool) (m0 : mapa.MapaVotos) (hn : n.val ≤ s.claves.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.filtrado_loop { start := 0#usize, «end» := n } s cons m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves.val = m0.claves.val ++
            (marcados cons.val n.val).filterMap (fun i => s.claves.val[i]?) ∧
          r.valores.val.map (·.val) = m0.valores.val.map (·.val) ++
            (marcados cons.val n.val).map (votosDe s) ⌝) ⦄ := by
  unfold mapa.MapaVotos.filtrado_loop
  -- Del mapa viejo se van sacando los votos de las posiciones ya recorridas:
  -- el invariante dice que las claves siguen siendo las de `s` y que de la
  -- posicion `start` en adelante los votos todavia son los de `s`.
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.1.claves = s.claves ∧
       (∀ j, x.1.start.val ≤ j → votosDe x.2.1 j = votosDe s j) ∧
       x.2.2.claves.val = m0.claves.val ++
         (marcados cons.val x.1.start.val).filterMap (fun i => s.claves.val[i]?) ∧
       x.2.2.valores.val.map (·.val) = m0.valores.val.map (·.val) ++
         (marcados cons.val x.1.start.val).map (votosDe s))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, rfl, fun _ _ => rfl, by simp [marcados], by simp [marcados]⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcl, hvd, hc, hv⟩ := hinv
    simp only at hend hle hcl hvd hc hv
    subst hend
    unfold mapa.MapaVotos.filtrado_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    -- 1. la posicion esta marcada: se agregan su clave y sus votos
    · rename_i hlt j hj b hbt hb c hc' cl2 hcl2 tv htv vl2 hvl2
      rw [hcl] at hc'
      have e : s.claves.val[desde.val]? = some c :=
        ORD.leido s.claves.val desde.val c (by omega) hc'
      have hflag : cons.val[desde.val]? = some true := hb.mp hbt
      obtain ⟨htc, htw, htv'⟩ := htv
      have hw : tv.1.val = votosDe s desde.val := by
        rw [← hvd desde.val (Nat.le_refl _)]
        exact htw
      refine ⟨trivial, ?_, htc.trans hcl, ?_, ?_, ?_⟩
      · show j.val ≤ hasta.val
        omega
      · intro i hi
        show votosDe tv.2 i = votosDe s i
        rw [tomado_votosDe s1 tv.2 desde.val i htv' (by omega)]
        exact hvd i (by omega)
      · show cl2.val = _
        rw [hcl2, hc, hj, marcados_succ, if_pos hflag, List.filterMap_append]
        simp [e]
      · show vl2.val.map (·.val) = _
        rw [hvl2, List.map_append, hv, hj, marcados_succ, if_pos hflag, List.map_append]
        simp [hw]
    -- 2. no esta marcada
    · rename_i hlt j hj b hbf hb
      have hflag : ¬ cons.val[desde.val]? = some true := fun h => hbf (hb.mpr h)
      refine ⟨trivial, ?_, hcl, ?_, ?_, ?_⟩
      · show j.val ≤ hasta.val
        omega
      · intro i hi
        exact hvd i (by omega)
      · show m.claves.val = _
        rw [hj, marcados_succ, if_neg hflag]
        simpa using hc
      · show m.valores.val.map (·.val) = _
        rw [hj, marcados_succ, if_neg hflag]
        simpa using hv
    -- 3. se termino el rango
    · rename_i hge
      have he : hasta.val = desde.val := by omega
      show m.claves.val = m0.claves.val ++
          (marcados cons.val hasta.val).filterMap (fun i => s.claves.val[i]?) ∧
        m.valores.val.map (·.val) = m0.valores.val.map (·.val) ++
          (marcados cons.val hasta.val).map (votosDe s)
      rw [he]
      exact ⟨hc, hv⟩
end

section
attribute [local spec] nuevo_total vec_len_total filtrado_loop_exacta

/-- `filtrado`, exacto: quedan las claves de las posiciones marcadas, en su
    orden, cada una con su lista de votos. -/
theorem filtrado_exacta_spec (m : mapa.MapaVotos) (cons : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m cons
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves.val =
            (marcados cons.val m.claves.val.length).filterMap (fun i => m.claves.val[i]?) ∧
          r.valores.val.map (·.val) =
            (marcados cons.val m.claves.val.length).map (votosDe m) ⌝) ⦄ := by
  unfold mapa.MapaVotos.filtrado
  hax_mvcgen
  · rename_i m1 hm1 n hn r hc hv
    refine ⟨?_, ?_⟩
    · rw [hc, hn, List.length_eq_zero_iff.mp hm1.1]
      simp only [List.nil_append]
    · rw [hv, hn, List.length_eq_zero_iff.mp hm1.2]
      simp only [List.map_nil, List.nil_append]
  · omega
end

/-- `root_to_slot` le da a la raiz un slot posterior a `fs`. -/
def Queda (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (fs : Std.U64) (root : tipos.H256) : Prop :=
  ∃ slot : Std.U64, stf.slot_de_raiz rts root = ok (some slot) ∧ fs.val < slot.val

open Classical in
/-- Lo mismo, como bandera. -/
noncomputable def quedaB (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (fs : Std.U64) (root : tipos.H256) : Bool :=
  decide (Queda rts fs root)

theorem slot_de_raiz_refleja (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) (root : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_de_raiz rts root
    ⦃ ⇓ o => ⌜ stf.slot_de_raiz rts root = ok o ⌝ ⦄ := by
  obtain ⟨o, ho⟩ := slot_de_raiz_devuelve rts root
  exact triple_total_of ⟨o, ho, ho⟩

section
attribute [local spec] ORD.clave_contenido slot_de_raiz_refleja MV.push_largo_spec

theorem tf_loop_exacta (n : Std.Usize) (fs : Std.U64) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (c0 : alloc.vec.Vec Bool) (hn : n.val ≤ j.claves.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize_loop { start := 0#usize, «end» := n } fs j rts c0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = c0.val ++ (j.claves.val.take n.val).map (quedaB rts fs) ⌝) ⦄ := by
  unfold stf.try_finalize_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = c0.val ++ (j.claves.val.take x.1.start.val).map (quedaB rts fs))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hv⟩ := hinv
    simp only at hend hle hv
    subst hend
    unfold stf.try_finalize_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. `root_to_slot` no tiene la raiz: no queda
    · rename_i hlt s hs root hroot o ho hnone w hw
      have e : j.claves.val[desde.val]? = some root :=
        ORD.leido j.claves.val desde.val root (by omega) hroot
      have hq : quedaB rts fs root = false := by
        unfold quedaB
        rw [decide_eq_false_iff_not]
        rintro ⟨slot, h1, -⟩
        rw [ho, hnone] at h1
        simp at h1
      refine ⟨by omega, ?_⟩
      rw [hw, hv, hs, ← List.map_take, List.take_add_one, e]
      simp [hq]
    -- 2. la tiene: queda si su slot es posterior al finalizado
    · rename_i hlt s hs root hroot o ho slot hsome w hw
      have e : j.claves.val[desde.val]? = some root :=
        ORD.leido j.claves.val desde.val root (by omega) hroot
      have hq : quedaB rts fs root = decide (slot > fs) := by
        unfold quedaB
        rw [decide_eq_decide]
        constructor
        · rintro ⟨s', h1, h2⟩
          rw [ho, hsome] at h1
          simp at h1
          subst h1
          scalar_tac
        · intro h
          exact ⟨slot, by rw [ho, hsome], by scalar_tac⟩
      refine ⟨by omega, ?_⟩
      rw [hw, hv, hs, ← List.map_take, List.take_add_one, e]
      simp [hq]
    -- 3. se termino el rango
    · rename_i hge
      have he : hasta.val = desde.val := by omega
      show v.val = c0.val ++ List.take hasta.val (List.map (quedaB rts fs) j.claves.val)
      rw [he, hv, List.map_take]
end

/-- Las posiciones que marcan las banderas de `p` son las de los elementos que
    cumplen `p`. -/
theorem marcados_filtra {α : Type} (l : List α) (p : α → Bool) (k : ℕ)
    (hk : k ≤ l.length) :
    (marcados (l.map p) k).filterMap (fun i => l[i]?) = (l.take k).filter p := by
  induction k with
  | zero => simp [marcados]
  | succ k ih =>
    have hlt : k < l.length := by omega
    have hg : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
    have hm : (l.map p)[k]? = some (p l[k]) := by simp [hg]
    rw [marcados_succ, List.filterMap_append, ih (by omega), List.take_add_one,
      List.filter_append, hm, hg]
    cases h : p l[k] <;> simp [h, hg]

/-- Las posiciones del mapa cuyas raices quedan despues de finalizar `fs`. -/
noncomputable def quedan (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (fs : Std.U64) : List ℕ :=
  marcados (j.claves.val.map (quedaB rts fs)) j.claves.val.length

/-- `try_finalize` finaliza: el source esta por encima del finalizado y no hay
    ningun slot justificable entre el source y el target. -/
def Finaliza (state : tipos.State) (source target : tipos.Checkpoint) : Prop :=
  state.latest_finalized.slot.val < source.slot.val ∧
  ¬ HayJustificable (source.slot.val + 1) target.slot.val
      state.latest_finalized.slot.val

/-- La suma chequeada de `u64`, total y exacta: no devuelve nada solo si la
    suma desborda, y si devuelve algo es la suma. -/
theorem suma_u64_exacta_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ core.num.U64.checked_add x y
    ⦃ ⇓ r => ⌜ (r = none → x.val + y.val > UScalar.max .U64) ∧
        ∀ s, r = some s → s.val = x.val + y.val ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := suma_u64_devuelve x y
  refine triple_total_of ⟨r, hr, ?_, ?_⟩
  · intro hn
    rcases suma_chequeada_u64_da x y r hr with ⟨-, hgt⟩ | ⟨s', e, -⟩
    · exact hgt
    · rw [e] at hn; cases hn
  · intro s hs
    rcases suma_chequeada_u64_da x y r hr with ⟨e, -⟩ | ⟨s', e, hval⟩
    · rw [e] at hs; cases hs
    · rw [e] at hs; injection hs with hs; rw [← hs]; exact hval

theorem hay_slot_exacta_spec (a b f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_slot_justificable a b f
    ⦃ ⇓ r => ⌜ r = true ↔ HayJustificable a.val b.val f.val ⌝ ⦄ :=
  triple_total_of (hay_slot_justificable_exacta a b f)

section
attribute [local spec] hay_slot_exacta_spec inc_fin_total JS.shift_window_spec
  vec_new_total largo_total tf_loop_exacta vec_deref_total filtrado_exacta_spec
  suma_u64_exacta_spec VI.a_usize_valor_spec

theorem try_finalize_exacta_spec
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r => ⌜
        (¬ Finaliza state source target → r = (state, j)) ∧
        (source.slot.val < target.slot.val → Finaliza state source target →
          r.1 = { state with latest_finalized := source,
                             justified_slots := r.1.justified_slots } ∧
          r.1.justified_slots.bits.val = state.justified_slots.bits.val.drop
            (source.slot.val - state.latest_finalized.slot.val) ∧
          r.2.claves.val = (quedan j rts source.slot).filterMap (fun i => j.claves.val[i]?) ∧
          r.2.valores.val.map (·.val) = (quedan j rts source.slot).map (votosDe j)) ⌝) ⦄ := by
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  unfold stf.try_finalize
  hax_mvcgen
  -- 1. el source no supera al finalizado: no hace nada
  · rename_i hle
    exact ⟨fun _ => trivial, fun _ hf => absurd hf.1 (by scalar_tac)⟩
  -- 2. `source.slot + 1` desborda: no hace nada. No pasa con el source
  --    anterior al target, y por eso la segunda parte lo pide: aca
  --    `Finaliza` vale (no hay ningun slot despues del source) y el codigo
  --    no finaliza.
  · rename_i hgt o ho u hsum
    exact ⟨fun _ => trivial, fun horden _ => absurd hsum.1 (by scalar_tac)⟩
  -- 3. hay un slot justificable en el medio: no hace nada
  · rename_i hgt o s1 ho hsum b hbt hiff u
    have hs1 := hsum.2 s1 rfl
    refine ⟨fun _ => trivial, fun _ hf => absurd (hiff.mp hbt) ?_⟩
    rw [hs1, h1]
    exact hf.2
  -- 4. la lista de banderas tiene una por raiz
  · omega
  -- 5. finaliza, y la distancia no entra en un `usize`: se corre el maximo,
  --    que vacia la ventana, igual que correrla la distancia
  · rename_i hgt o s1 ho hsum b hbf hiff u i1 hi1 hle od hod hnone sb hdrop
      c0 hc0 n hn c1 hc1 cons hcons r h
    have hs1 := hsum.2 s1 rfl
    have hfin : Finaliza state source target := by
      refine ⟨by scalar_tac, fun hh => hbf (hiff.mpr ?_)⟩
      rw [hs1, h1]
      exact hh
    have hb : cons.val = j.claves.val.map (quedaB rts source.slot) := by
      rw [hcons, hc1, List.length_eq_zero_iff.mp hc0, hn, List.take_length]
      simp
    have hgrande := hod.1 hnone
    have hlargo : state.justified_slots.bits.val.length ≤ Usize.max :=
      state.justified_slots.bits.property
    refine ⟨fun hn => absurd hfin hn, fun _ _ => ⟨trivial, ?_, ?_, ?_⟩⟩
    · rw [hdrop, VI.usize_max_val, List.drop_eq_nil_of_le hlargo,
        List.drop_eq_nil_of_le (by omega)]
    · rw [h.1, hb]
      rfl
    · rw [h.2, hb]
      rfl
  -- 6. la lista de banderas tiene una por raiz
  · omega
  -- 7. finaliza
  · rename_i hgt o s1 ho hsum b hbf hiff u i1 hi1 hle od hod delta hdelta sb hdrop
      c0 hc0 n hn c1 hc1 cons hcons r h
    have hs1 := hsum.2 s1 rfl
    have hfin : Finaliza state source target := by
      refine ⟨by scalar_tac, fun hh => hbf (hiff.mpr ?_)⟩
      rw [hs1, h1]
      exact hh
    have hb : cons.val = j.claves.val.map (quedaB rts source.slot) := by
      rw [hcons, hc1, List.length_eq_zero_iff.mp hc0, hn, List.take_length]
      simp
    have hdv := hod.2 delta hdelta
    refine ⟨fun hn => absurd hfin hn, fun _ _ => ⟨trivial, ?_, ?_, ?_⟩⟩
    · rw [hdrop, hdv, hi1]
    · rw [h.1, hb]
      rfl
    · rw [h.2, hb]
      rfl
end

open Classical in
/-- La bandera `quedaB` dice lo que dice `Queda`. -/
theorem quedaB_iff (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (fs : Std.U64) (root : tipos.H256) :
    quedaB rts fs root = true ↔ Queda rts fs root := by
  unfold quedaB
  exact decide_eq_true_iff

/-- Cuando no finaliza, `try_finalize` no toca nada: ni el estado ni el mapa
    de votos. -/
theorem try_finalize_no_finaliza
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (r : tipos.State × mapa.MapaVotos)
    (h : stf.try_finalize state source target j rts = ok r)
    (hno : ¬ Finaliza state source target) : r = (state, j) :=
  (of_triple_mayThrow
    (try_finalize_exacta_spec state source target j rts) h).1 hno

/-- Cuando finaliza, lo que deja: el finalizado pasa a ser el source, la
    ventana pierde los bits de los slots que quedaron atras, el resto del
    estado no cambia, y del mapa quedan las posiciones cuyas raices
    `root_to_slot` pone despues del source, en su orden y con sus votos. -/
theorem try_finalize_finaliza
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (r : tipos.State × mapa.MapaVotos)
    (h : stf.try_finalize state source target j rts = ok r)
    (hsi : Finaliza state source target) :
    r.1 = { state with latest_finalized := source,
                       justified_slots := r.1.justified_slots } ∧
    r.1.justified_slots.bits.val = state.justified_slots.bits.val.drop
      (source.slot.val - state.latest_finalized.slot.val) ∧
    r.2.claves.val = (quedan j rts source.slot).filterMap (fun i => j.claves.val[i]?) ∧
    r.2.valores.val.map (·.val) = (quedan j rts source.slot).map (votosDe j) :=
  (of_triple_mayThrow
    (try_finalize_exacta_spec state source target j rts) h).2 horden hsi

/-- Las raices que quedan, dicho sin posiciones: las del mapa que cumplen
    `Queda`, en el mismo orden. -/
theorem try_finalize_raices
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (r : tipos.State × mapa.MapaVotos)
    (h : stf.try_finalize state source target j rts = ok r)
    (hsi : Finaliza state source target) :
    r.2.claves.val = j.claves.val.filter (quedaB rts source.slot) := by
  rw [(try_finalize_finaliza state source target j rts horden r h hsi).2.2.1]
  unfold quedan
  rw [marcados_filtra _ _ _ (Nat.le_refl _), List.take_length]

/-- Todo junto, con la funcion devolviendo: bajo la hipotesis con que
    `try_finalize` no entra en panico, devuelve, y lo que devuelve es lo de
    arriba. Lo que deja al finalizar pide ademas que el source sea anterior
    al target. -/
theorem try_finalize_exacta
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ∃ r, stf.try_finalize state source target j rts = ok r ∧
      (¬ Finaliza state source target → r = (state, j)) ∧
      (source.slot.val < target.slot.val → Finaliza state source target →
        r.1.latest_finalized = source ∧
        r.1.justified_slots.bits.val = state.justified_slots.bits.val.drop
          (source.slot.val - state.latest_finalized.slot.val) ∧
        r.2.claves.val = j.claves.val.filter (quedaB rts source.slot)) := by
  obtain ⟨r, hr⟩ := try_finalize_devuelve state source target j rts hcap
  refine ⟨r, hr, try_finalize_no_finaliza state source target j rts r hr,
    fun horden hsi => ?_⟩
  obtain ⟨h1, h2, -, -⟩ :=
    try_finalize_finaliza state source target j rts horden r hr hsi
  exact ⟨by rw [h1], h2,
    try_finalize_raices state source target j rts horden r hr hsi⟩

end FIN

/- ===========================================================================
   Teorema 32 — `process_slots`: que deja, y que es el lazo de la especificacion

   De `process_slots` habia dos enunciados (`ST-1`): si acepta, el estado
   queda en el slot pedido; y si el slot pedido no esta en el futuro, rechaza
   sin tocar el estado. Ninguno dice que estado deja cuando acepta.

   - `process_slots_exacta`: el estado que deja es el de antes con dos
     cambios y nada mas. El slot pasa a ser el pedido, y el ultimo header
     tiene guardada la raiz del estado: el hash del estado si el header no
     la tenia, y la que ya tenia si la tenia.

   Y hay un comentario de ethlambda sobre esta funcion. La especificacion
   avanza de a un slot, en un `while`; el codigo salta directo al slot
   pedido, y el comentario dice que es equivalente y da tres razones. Aca
   esta enunciado y demostrado, con la condicion que le hacia falta:

   - `process_slots_es_el_lazo`: lo que devuelve es lo mismo que correr el
     lazo de la especificacion (`lazo`), siempre que, si el header no tenia
     guardada la raiz, el hash del estado no sea cero.
   - `process_slots_no_es_el_lazo`: y la condicion hace falta. Si el hash
     del estado es cero y hay mas de un slot que avanzar, el lazo vuelve a
     calcular el hash en la segunda vuelta, sobre el estado con el slot ya
     incrementado, y el codigo no. Quedan dos estados distintos.

   El motivo esta en como se sabe si la raiz ya esta guardada: tanto el
   codigo como la especificacion preguntan si es cero. Un hash que da cero
   se confunde con "todavia no se guardo". Con SHA-256 eso no pasa en la
   practica; pero la primera razon del comentario ("the state root is only
   cached on the first iteration") lo esta suponiendo sin decirlo.

   `lazo` es el `while` de `process_slots` en leanSpec, leido en `0b7d33e`:
   mientras el slot sea menor que el pedido, guardar el hash si el header no
   tiene raiz, y sumar uno al slot. Lleva la cantidad de vueltas como
   argumento para que Lean vea que termina.

   El hash entra como una funcion `H` cualquiera, con una sola hipotesis:
   que el hash traducido del estado de partida devuelva `H state`. No se
   usa nada mas del hash.
   =========================================================================== -/

namespace PS
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 JS EX

/-- El hash traducido del estado, "reflejado": lo que devuelve es lo que
    devuelve. Sirve para nombrar la raiz sin suponer nada del hash. -/
theorem state_hash_refleja (s : tipos.State) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hr => hr)

/-- El estado con el slot en `t` y la raiz `raiz` guardada en el ultimo
    header. Todo lo demas, igual. -/
def conRaiz (s : tipos.State) (raiz : tipos.H256) (t : Std.U64) : tipos.State :=
  { s with slot := t,
           latest_block_header := { s.latest_block_header with state_root := raiz } }

section
attribute [local spec] EX.h256_eq_exacta_spec state_hash_refleja time_slots_total
  inc_slots_total

theorem process_slots_exacta_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜
        (t.val ≤ state.slot.val →
          r = (.Err (stf.Error.StateSlotIsNewer t state.slot), state)) ∧
        (state.slot.val < t.val →
          ∃ raiz,
            (state.latest_block_header.state_root = tipos.H256.ZERO →
              tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok raiz) ∧
            (state.latest_block_header.state_root ≠ tipos.H256.ZERO →
              raiz = state.latest_block_header.state_root) ∧
            r = (.Ok (), conRaiz state raiz t)) ⌝) ⦄ := by
  unfold stf.process_slots
  hax_mvcgen
  -- 1. el slot pedido no esta en el futuro: rechaza sin tocar el estado
  · rename_i g hge
    exact ⟨fun _ => trivial, fun hlt => absurd hlt (by scalar_tac)⟩
  -- 2. el header no tenia la raiz: se guarda el hash del estado
  · rename_i g hnge b hb hbt raiz hraiz d hd hle u
    exact ⟨fun h => absurd h (by scalar_tac),
      fun _ => ⟨raiz, fun _ => hraiz, fun hne => absurd (hb.mp hbt) hne, rfl⟩⟩
  -- 3. ya la tenia: queda la que estaba
  · rename_i g hnge b hb hbf d hd hle u
    exact ⟨fun h => absurd h (by scalar_tac),
      fun _ => ⟨state.latest_block_header.state_root,
        fun hz => absurd (hb.mpr hz) hbf, fun _ => rfl, rfl⟩⟩
end

/-- `process_slots`, exacta. Si el slot pedido no esta en el futuro, rechaza
    con `StateSlotIsNewer` y devuelve el estado sin tocar. Si esta en el
    futuro, acepta, y el estado que deja es el de antes con dos cambios: el
    slot es el pedido, y el ultimo header tiene guardada la raiz del estado
    (el hash, si no la tenia; la que ya tenia, si la tenia). -/
theorem process_slots_exacta (state : tipos.State) (t : Std.U64)
    (r : (core.result.Result Unit stf.Error) × tipos.State)
    (h : stf.process_slots state t = ok r) :
    (t.val ≤ state.slot.val →
      r = (.Err (stf.Error.StateSlotIsNewer t state.slot), state)) ∧
    (state.slot.val < t.val →
      ∃ raiz,
        (state.latest_block_header.state_root = tipos.H256.ZERO →
          tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok raiz) ∧
        (state.latest_block_header.state_root ≠ tipos.H256.ZERO →
          raiz = state.latest_block_header.state_root) ∧
        r = (.Ok (), conRaiz state raiz t)) :=
  of_triple_mayThrow (process_slots_exacta_spec state t) h

open Classical in
/-- Un paso del lazo de la especificacion: si el header no tiene guardada la
    raiz del estado la guarda, y avanza un slot. -/
noncomputable def paso (H : tipos.State → tipos.H256) (s : tipos.State) (t : Std.U64)
    (h : s.slot.val < t.val) : tipos.State :=
  { s with
    slot := Aeneas.Std.U64.ofNatCore (s.slot.val + 1)
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) t.hBounds),
    latest_block_header :=
      { s.latest_block_header with
        state_root :=
          if s.latest_block_header.state_root = tipos.H256.ZERO then H s
          else s.latest_block_header.state_root } }

/-- El lazo de la especificacion: mientras el slot sea menor que `t`, un
    paso. El primer argumento es el tope de vueltas. -/
noncomputable def lazo (H : tipos.State → tipos.H256) :
    ℕ → tipos.State → Std.U64 → tipos.State
  | 0, s, _ => s
  | k + 1, s, t => if h : s.slot.val < t.val then lazo H k (paso H s t h) t else s

theorem paso_slot (H : tipos.State → tipos.H256) (s : tipos.State) (t : Std.U64)
    (h : s.slot.val < t.val) : (paso H s t h).slot.val = s.slot.val + 1 := by
  simp [paso]

theorem lazo_solo_avanza (H : tipos.State → tipos.H256) (k : ℕ) :
    ∀ (s : tipos.State) (t : Std.U64),
      s.latest_block_header.state_root ≠ tipos.H256.ZERO →
      s.slot.val ≤ t.val → k = t.val - s.slot.val →
      lazo H k s t = { s with slot := t } := by
  induction k with
  | zero =>
    intro s t _ hle hk
    have ht : t = s.slot := UScalar.eq_of_val_eq (by omega)
    subst ht
    rfl
  | succ k ih =>
    intro s t hne hle hk
    have hlt : s.slot.val < t.val := by omega
    unfold lazo
    rw [dif_pos hlt]
    have hs := paso_slot H s t hlt
    rw [ih (paso H s t hlt) t (by simp [paso, hne]) (by omega) (by omega)]
    simp [paso, hne]

open Classical in
/-- `process_slots` hace lo mismo que el lazo de la especificacion, que avanza
    de a un slot. Pide una sola cosa: que si el header no tenia guardada la
    raiz, el hash del estado no sea cero. -/
theorem process_slots_es_el_lazo (H : tipos.State → tipos.H256)
    (state : tipos.State) (t : Std.U64)
    (r : (core.result.Result Unit stf.Error) × tipos.State)
    (h : stf.process_slots state t = ok r)
    (hlt : state.slot.val < t.val)
    (hH : tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok (H state))
    (hno : state.latest_block_header.state_root = tipos.H256.ZERO →
      H state ≠ tipos.H256.ZERO) :
    r = (.Ok (), lazo H (t.val - state.slot.val) state t) := by
  obtain ⟨raiz, hz, hnz, hr⟩ := (process_slots_exacta state t r h).2 hlt
  rw [hr]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, t.val - state.slot.val = k + 1 :=
    ⟨t.val - state.slot.val - 1, by omega⟩
  rw [hk]
  unfold lazo
  rw [dif_pos hlt]
  have hs := paso_slot H state t hlt
  have hraiz : (paso H state t hlt).latest_block_header.state_root = raiz := by
    by_cases hc : state.latest_block_header.state_root = tipos.H256.ZERO
    · have he := hz hc
      rw [hH] at he
      simp only [RustM.ok.injEq] at he
      simp [paso, hc, he]
    · simp [paso, hc, hnz hc]
  have hne : (paso H state t hlt).latest_block_header.state_root ≠ tipos.H256.ZERO := by
    rw [hraiz]
    by_cases hc : state.latest_block_header.state_root = tipos.H256.ZERO
    · have he := hz hc
      rw [hH] at he
      simp only [RustM.ok.injEq] at he
      rw [← he]
      exact hno hc
    · rw [hnz hc]
      exact hc
  rw [lazo_solo_avanza H k _ t hne (by omega) (by omega)]
  have hp : paso H state t hlt =
      { state with slot := (paso H state t hlt).slot,
                   latest_block_header :=
                     { state.latest_block_header with state_root := raiz } } := by
    rw [← hraiz]
    rfl
  rw [hp]
  rfl

open Classical in
/-- Y la condicion hace falta. Si el header no tenia la raiz, el hash del
    estado es cero y hay mas de un slot que avanzar, el lazo de la
    especificacion vuelve a calcular el hash en la segunda vuelta y
    `process_slots` no: quedan dos estados distintos. -/
theorem process_slots_no_es_el_lazo (H : tipos.State → tipos.H256)
    (state : tipos.State) (t : Std.U64)
    (r : (core.result.Result Unit stf.Error) × tipos.State)
    (h : stf.process_slots state t = ok r)
    (hlt1 : state.slot.val < t.val)
    (hlt2 : (paso H state t hlt1).slot.val < t.val)
    (hH : tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok (H state))
    (hz : state.latest_block_header.state_root = tipos.H256.ZERO)
    (hcero : H state = tipos.H256.ZERO)
    (hsig : H (paso H state t hlt1) ≠ tipos.H256.ZERO) :
    r.2 ≠ lazo H (t.val - state.slot.val) state t := by
  obtain ⟨raiz, hz', -, hr⟩ := (process_slots_exacta state t r h).2 hlt1
  have hraiz : raiz = tipos.H256.ZERO := by
    have he := hz' hz
    rw [hH] at he
    simp only [RustM.ok.injEq] at he
    rw [← he, hcero]
  intro heq
  have h1 : r.2.latest_block_header.state_root = tipos.H256.ZERO := by
    rw [hr]
    simp [conRaiz, hraiz]
  have hs1 := paso_slot H state t hlt1
  have hs2 := paso_slot H (paso H state t hlt1) t hlt2
  obtain ⟨k, hk⟩ : ∃ k, t.val - state.slot.val = k + 2 :=
    ⟨t.val - state.slot.val - 2, by omega⟩
  have h2 : (lazo H (t.val - state.slot.val) state t).latest_block_header.state_root =
      H (paso H state t hlt1) := by
    rw [hk]
    unfold lazo
    rw [dif_pos hlt1]
    unfold lazo
    rw [dif_pos hlt2]
    have hr2 : (paso H (paso H state t hlt1) t hlt2).latest_block_header.state_root =
        H (paso H state t hlt1) := by
      simp [paso, hz, hcero]
    rw [lazo_solo_avanza H k _ t (by rw [hr2]; exact hsig) (by omega) (by omega)]
    exact hr2
  rw [heq, h2] at h1
  exact hsig h1

end PS

/- ===========================================================================
   Teorema 33 — `serialize_justifications`, exacta

   De la serializacion habia tres cosas: que las raices salen ordenadas
   (teorema 25), que el resultado no depende del orden del mapa (teorema 27)
   y que no entra en panico (teorema 16). Ninguna dice QUE BITS se escriben.

   - `serialize_exacta`: del estado solo cambian los dos campos de las
     justificaciones pendientes. Las raices quedan ordenadas y son las del
     mapa. Y la lista plana de votos tiene un tramo de `vc` bits por raiz, en
     ese mismo orden: el bit `k` del tramo `i` es el voto `k` de la raiz que
     quedo en el lugar `i` (`TramoBien`), y `false` si esa raiz no tiene voto
     `k`.
   - `voto_exacta`: la lectura de un voto, exacta. Es la pieza de abajo.

   Pide dos cosas del mapa: que las raices no se repitan y que ninguna lista
   de votos sea mas larga que `vc`. Las dos estan demostradas para el mapa
   que arma `process_attestations` (teoremas 26 y 17). Sin la segunda, los
   votos de una raiz se pisarian con el tramo de la siguiente.

   Como. `escribir` dice que queda en la lista despues de volcar una raiz:
   se prenden las posiciones `base + k` con el voto `k` en uno. Su lectura
   bit por bit es `escribir_get`. El lazo de adentro lleva `escribir` como
   invariante. El de afuera lleva tres cosas: los tramos ya recorridos
   estan bien, lo que viene despues sigue todo en cero, y `base` es el
   principio del tramo que toca.
   =========================================================================== -/

namespace SER
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX FIN

/-- `voto`, exacto: el voto `i` de la posicion `p` es el bit `i` de su lista
    de votos, y `false` si no hay tal bit. -/
theorem voto_exacta (m : mapa.MapaVotos) (p i : Std.Usize) :
    mapa.MapaVotos.voto m p i =
      ok (decide ((votosDe m p.val)[i.val]? = some true)) := by
  rw [CAN.voto_eq]
  unfold votosDe CAN.votoDe
  cases h : m.valores.val[p.val]? with
  | none => simp
  | some votos =>
    obtain ⟨s, hs, hv⟩ := vec_deref_eq votos
    simp only [Option.map_some, Option.getD_some]
    rw [CAN.bind_ok_eq hs, CAN.bind_ok_eq (slice_get_eq s i), hv]
    split
    · simp [*]
    · rename_i b hb
      cases b <;> simp [hb]

theorem largo_exacta (m : mapa.MapaVotos) (p : Std.Usize) :
    ∃ n, mapa.MapaVotos.largo_votos m p = ok n ∧
      n.val = (votosDe m p.val).length := by
  rw [CAN.largo_eq]
  unfold votosDe CAN.largoDe
  cases h : m.valores.val[p.val]? with
  | none => exact ⟨0#usize, rfl, by simp⟩
  | some votos =>
    simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len]

/-- `bits` con los votos en uno de `votos` escritos a partir de `base`: las
    posiciones `base + k`, para `k < n` con `votos[k] = true`, pasan a `true`. -/
def escribir (bits : List Bool) (base : ℕ) (votos : List Bool) : ℕ → List Bool
  | 0 => bits
  | k + 1 =>
    if votos[k]? = some true then (escribir bits base votos k).set (base + k) true
    else escribir bits base votos k

theorem escribir_length (bits : List Bool) (base : ℕ) (votos : List Bool) (n : ℕ) :
    (escribir bits base votos n).length = bits.length := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold escribir
    split <;> simp [ih]

theorem escribir_get (bits : List Bool) (base : ℕ) (votos : List Bool) (n j : ℕ) :
    (escribir bits base votos n)[j]? =
      if base ≤ j ∧ j - base < n ∧ votos[j - base]? = some true ∧ j < bits.length
      then some true else bits[j]? := by
  induction n with
  | zero => simp [escribir]
  | succ k ih =>
    unfold escribir
    by_cases hv : votos[k]? = some true
    · rw [if_pos hv, List.getElem?_set, escribir_length]
      by_cases hj : base + k = j
      · subst hj
        have e1 : base + k - base = k := by omega
        by_cases hl : base + k < bits.length
        · simp [hv, hl, e1]
        · simp [hl]
      · rw [if_neg hj, ih]
        by_cases hb : base ≤ j
        · have hne : j - base ≠ k := by omega
          by_cases hc : j - base < k
          · have : j - base < k + 1 := by omega
            simp [hb, hc, this]
          · have : ¬ j - base < k + 1 := by omega
            simp [hb, hc, this]
        · simp [hb]
    · rw [if_neg hv, ih]
      by_cases hb : base ≤ j
      · by_cases hc : j - base < k
        · have : j - base < k + 1 := by omega
          simp [hb, hc, this]
        · by_cases he : j - base = k
          · simp [hb, he, hv]
          · have : ¬ j - base < k + 1 := by omega
            simp [hb, hc, this]
      · simp [hb]

theorem voto_exacta_spec (m : mapa.MapaVotos) (p i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.voto m p i
    ⦃ ⇓ b => ⌜ b = decide ((votosDe m p.val)[i.val]? = some true) ⌝ ⦄ :=
  triple_total_of ⟨_, voto_exacta m p i, rfl⟩

theorem set_exacta_spec {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.set s i v
    ⦃ ⇓ r => ⌜ r.2.bits.val = s.bits.val.set i.val v ⌝ ⦄ := by
  obtain ⟨r, hr, h1, -⟩ := set_eq s i v
  exact triple_total_of ⟨r, hr, h1⟩

section
attribute [local spec] voto_exacta_spec set_exacta_spec ST7.expect_modelo_spec

theorem volcar_loop_exacta (n : Std.Usize) (d0 : ssz.SszBitlist 1073741824#usize)
    (m : mapa.MapaVotos) (base p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.volcar_votos_loop { start := 0#usize, «end» := n } d0 m p base
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.bits.val = escribir d0.bits.val base.val (votosDe m p.val) n.val ⌝) ⦄ := by
  unfold stf.volcar_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 1073741824#usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.bits.val = escribir d0.bits.val base.val (votosDe m p.val) x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [escribir]⟩
  · intro x hinv
    obtain ⟨iter, d⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hb⟩ := hinv
    simp only at hend hle hb
    subst hend
    unfold stf.volcar_votos_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. el voto esta en uno: se escribe su bit
    · rename_i hlt s hs b hbt hb2 i hi r hr u hu
      have hvt : (votosDe m p.val)[desde.val]? = some true :=
        of_decide_eq_true (hb2.symm.trans hbt)
      refine ⟨by omega, ?_⟩
      rw [hr, hi, hb, hs]
      simp [escribir, hvt]
    -- 2. no lo esta
    · rename_i hlt s hs b hbf hb2
      have hvf : ¬ (votosDe m p.val)[desde.val]? = some true :=
        fun h => hbf (hb2.trans (decide_eq_true h))
      refine ⟨by omega, ?_⟩
      rw [hb, hs]
      simp [escribir, hvf]
    -- 3. se termino el rango
    · rename_i hge
      show d.bits.val = escribir d0.bits.val base.val (votosDe m p.val) hasta.val
      rw [show hasta.val = desde.val by omega]
      exact hb
end

theorem largo_exacta_spec (m : mapa.MapaVotos) (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.largo_votos m p
    ⦃ ⇓ n => ⌜ n.val = (votosDe m p.val).length ⌝ ⦄ :=
  triple_total_of (largo_exacta m p)

section
attribute [local spec] largo_exacta_spec volcar_loop_exacta

/-- `volcar_votos`, exacto. Sin posicion no escribe nada. Con la posicion `p`
    escribe los votos de esa entrada del mapa a partir de `base`. -/
theorem volcar_votos_exacta_spec (d : ssz.SszBitlist 1073741824#usize)
    (m : mapa.MapaVotos) (o : core.option.Option Std.Usize) (base : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.volcar_votos d m o base
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ (o = none → r = d) ∧
          ∀ p : Std.Usize, o = some p →
            r.bits.val = escribir d.bits.val base.val (votosDe m p.val)
              (votosDe m p.val).length ⌝) ⦄ := by
  unfold stf.volcar_votos
  hax_mvcgen
  · exact ⟨trivial, fun p hp => by cases hp⟩
  · rename_i p ho n hn r hr
    refine ⟨fun h => ?_, fun q hq => ?_⟩
    · cases h
    · cases hq
      rw [hr, hn]
end

theorem posicion_en_contenido (v : alloc.vec.Vec (core.option.Option Std.Usize))
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.posicion_en v i
    ⦃ ⇓ r => ⌜ (∀ x, v.val[i.val]? = some x → r = x) ∧
               (v.val[i.val]? = none → r = none) ⌝ ⦄ := by
  apply triple_total_of
  refine ⟨_, NP4.posicion_en_eq v i, ?_, ?_⟩
  · intro x hx
    unfold NP4.posDe
    rw [hx]
  · intro hx
    unfold NP4.posDe
    rw [hx]

/-- En una lista sin repetidos, un elemento esta en una sola posicion. -/
theorem unico_de_nodup {α : Type} (l : List α) (hn : l.Nodup) (a : α) (p q : ℕ)
    (hp : l[p]? = some a) (hq : l[q]? = some a) : q = p := by
  obtain ⟨hp1, hp2⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hq1, hq2⟩ := List.getElem?_eq_some_iff.mp hq
  exact (hn.getElem_inj_iff).mp (hq2.trans hp2.symm)

/-- El tramo `i` de la lista plana lleva los votos de la raiz `root`: su bit
    `k` es el voto `k` de esa raiz en el mapa. -/
def TramoBien (bits : List Bool) (m : mapa.MapaVotos) (vc i : ℕ) (root : tipos.H256) : Prop :=
  ∀ p k, m.claves.val[p]? = some root → k < vc →
    bits[i * vc + k]? = some (decide ((votosDe m p)[k]? = some true))

section
attribute [local spec] posicion_en_contenido volcar_votos_exacta_spec

theorem serialize_loop_exacta (n vc : Std.Usize) (m : mapa.MapaVotos)
    (roots : List tipos.H256) (ps : alloc.vec.Vec (core.option.Option Std.Usize))
    (jv0 : ssz.SszBitlist 1073741824#usize)
    (hn : n.val ≤ roots.length)
    (hps : CAN.PosicionesBien m roots ps.val)
    (hnodup : m.claves.val.Nodup)
    (hvc : ∀ q, (votosDe m q).length ≤ vc.val)
    (h0 : jv0.bits.val = List.replicate (n.val * vc.val) false) :
    ⦃ ⌜ True ⌝ ⦄
    stf.serialize_justifications_loop { start := 0#usize, «end» := n } m vc jv0 ps
      0#usize
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.bits.val.length = n.val * vc.val ∧
          ∀ i root, i < n.val → roots[i]? = some root →
            TramoBien r.bits.val m vc.val i root ⌝) ⦄ := by
  unfold stf.serialize_justifications_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
                    (ssz.SszBitlist 1073741824#usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.2.val = x.1.start.val * vc.val ∧
       x.2.1.bits.val.length = n.val * vc.val ∧
       (∀ i root, i < x.1.start.val → roots[i]? = some root →
          TramoBien x.2.1.bits.val m vc.val i root) ∧
       (∀ j, x.1.start.val * vc.val ≤ j → j < n.val * vc.val →
          x.2.1.bits.val[j]? = some false))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, by simp, by rw [h0]; simp, ?_, ?_⟩
    · intro i root hi
      simp at hi
    · intro j _ hj
      rw [h0]
      simp [hj]
  · intro x hinv
    obtain ⟨iter, bits, base⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hbase, hlen, hseg, hresto⟩ := hinv
    simp only at hend hle hbase hlen hseg hresto
    subst hend
    unfold stf.serialize_justifications_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. una raiz mas: se vuelcan sus votos en su tramo
    · rename_i hlt s hs o ho bits' hvol b' hb'
      have hroot : roots[desde.val]? = some roots[desde.val] :=
        List.getElem?_eq_getElem (by omega)
      generalize roots[desde.val] = raiz at hroot
      have hpl : desde.val < ps.val.length := by rw [hps.1]; omega
      have ho' : ps.val[desde.val]? = some ps.val[desde.val] := List.getElem?_eq_getElem hpl
      have eo := ho.1 _ ho'
      rw [← eo] at ho'
      obtain ⟨hesta, hfalta⟩ := hps.2 desde.val raiz o hroot ho'
      have e1 : (desde.val + 1) * vc.val = desde.val * vc.val + vc.val := Nat.succ_mul _ _
      have e2 : (desde.val + 1) * vc.val ≤ hasta.val * vc.val :=
        Nat.mul_le_mul_right _ (by omega)
      have hprev : ∀ i, i < desde.val → i * vc.val + vc.val ≤ desde.val * vc.val := by
        intro i hi'
        have := Nat.mul_le_mul_right vc.val (Nat.succ_le_of_lt hi')
        rw [Nat.succ_mul] at this
        exact this
      rw [hs]
      by_cases hmem : raiz ∈ m.claves.val
      · cases o with
        | none => exact absurd hmem (hfalta rfl)
        | some p0u =>
          have hp0 : m.claves.val[p0u.val]? = some raiz := hesta p0u rfl
          have hbits := hvol.2 p0u rfl
          generalize p0u.val = p0 at hp0 hbits
          have hlen0 := hvc p0
          refine ⟨by omega, by rw [hb', hbase, e1],
            by rw [hbits, escribir_length]; exact hlen, ?_, ?_⟩
          · intro i root hi' hri p k hp hk
            rw [hbits, escribir_get]
            by_cases hc : i < desde.val
            · have hpi := hprev i hc
              rw [if_neg (fun h => by have h1 := h.1; rw [hbase] at h1; omega)]
              exact hseg i root hc hri p k hp hk
            · have hie : i = desde.val := by omega
              subst hie
              have hrr : root = raiz := by
                rw [hroot] at hri
                exact (Option.some.inj hri).symm
              subst hrr
              have hpp : p = p0 := unico_de_nodup _ hnodup root p0 p hp0 hp
              subst hpp
              have ej : desde.val * vc.val + k - base.val = k := by rw [hbase]; omega
              by_cases hvk : (votosDe m p)[k]? = some true
              · have hkl : k < (votosDe m p).length := (List.getElem?_eq_some_iff.mp hvk).1
                rw [if_pos ⟨by rw [hbase]; omega, by rw [ej]; exact hkl,
                  by rw [ej]; exact hvk, by rw [hlen]; omega⟩]
                simp [hvk]
              · rw [if_neg (fun h => hvk (by have h3 := h.2.2.1; rw [ej] at h3; exact h3))]
                rw [hresto _ (by omega) (by omega)]
                simp [hvk]
          · intro j hj1 hj2
            rw [hbits, escribir_get,
              if_neg (fun h => by have h2 := h.2.1; rw [hbase] at h2; omega)]
            exact hresto j (by omega) hj2
      · cases o with
        | some p => exact absurd (List.mem_of_getElem? (hesta p rfl)) hmem
        | none =>
          have hb := hvol.1 rfl
          subst hb
          refine ⟨by omega, by rw [hb', hbase, e1], hlen, ?_, ?_⟩
          · intro i root hi' hri
            by_cases hc : i < desde.val
            · exact hseg i root hc hri
            · have hie : i = desde.val := by omega
              subst hie
              have hrr : root = raiz := by
                rw [hroot] at hri
                exact (Option.some.inj hri).symm
              subst hrr
              intro p k hp _
              exact absurd (List.mem_of_getElem? hp) hmem
          · intro j hj1 hj2
            exact hresto j (by omega) hj2
    -- 2. se terminaron las raices
    · rename_i hge
      show bits.bits.val.length = hasta.val * vc.val ∧
        ∀ i root, i < hasta.val → roots[i]? = some root →
          TramoBien bits.bits.val m vc.val i root
      exact ⟨hlen, fun i root hi hr => hseg i root (by omega) hr⟩
end

/-- Lo mismo, con la lista de raices cuantificada adentro: el lazo no la
    recibe, recibe las posiciones. -/
theorem serialize_loop_exacta_todas (n vc : Std.Usize) (m : mapa.MapaVotos)
    (ps : alloc.vec.Vec (core.option.Option Std.Usize))
    (jv0 : ssz.SszBitlist 1073741824#usize)
    (hnodup : m.claves.val.Nodup)
    (hvc : ∀ q, (votosDe m q).length ≤ vc.val)
    (h0 : jv0.bits.val = List.replicate (n.val * vc.val) false) :
    ⦃ ⌜ True ⌝ ⦄
    stf.serialize_justifications_loop { start := 0#usize, «end» := n } m vc jv0 ps
      0#usize
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ roots : List tipos.H256, n.val ≤ roots.length →
            CAN.PosicionesBien m roots ps.val →
            r.bits.val.length = n.val * vc.val ∧
            ∀ i root, i < n.val → roots[i]? = some root →
              TramoBien r.bits.val m vc.val i root ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr roots hn hps =>
    of_triple_mayThrow (serialize_loop_exacta n vc m roots ps jv0 hn hps hnodup hvc h0) hr)

theorem claves_ordenadas_refleja (m : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.claves_ordenadas m
    ⦃ PostCond.mayThrow (fun r => ⌜ mapa.MapaVotos.claves_ordenadas m = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

section
attribute [local spec] claves_ordenadas_refleja vec_len_total bl_with_length_spec
  ST7.expect_modelo_spec serialize_loop_exacta_todas ST7.try_from_modelo_spec
  CAN.posiciones_de_bien_spec

theorem serialize_exacta_spec (state : tipos.State) (m : mapa.MapaVotos)
    (vc : Std.Usize) (hnodup : m.claves.val.Nodup)
    (hvc : ∀ q, (votosDe m q).length ≤ vc.val) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications state m vc
    ⦃ PostCond.mayThrow (fun st' => ⌜
        st' = { state with justifications_roots := st'.justifications_roots,
                           justifications_validators := st'.justifications_validators } ∧
        mapa.MapaVotos.claves_ordenadas m = ok st'.justifications_roots.items ∧
        st'.justifications_validators.bits.val.length =
          st'.justifications_roots.items.val.length * vc.val ∧
        ∀ i root, st'.justifications_roots.items.val[i]? = some root →
          TramoBien st'.justifications_validators.bits.val m vc.val i root ⌝) ⦄ := by
  unfold stf.serialize_justifications
  hax_mvcgen
  · rename_i roots hro n hn i1 hi1 rb hrb b hb ps hps
    rw [hrb b hb, hi1]
  · rename_i roots hro n hn i1 hi1 rb hrb b hb ps hps bits hbits rl hrl sl hsl
    have hit : sl.items = roots := hrl sl hsl
    obtain ⟨hb1, hb2⟩ := hbits roots.val (by omega) hps
    refine ⟨trivial, by rw [hit]; exact hro, by rw [hit, ← hn]; exact hb1,
      fun i root hr => ?_⟩
    rw [hit] at hr
    exact hb2 i root (by have := (List.getElem?_eq_some_iff.mp hr).1; omega) hr
end

/-- Si ninguna lista de votos del mapa pasa de `c`, tampoco `votosDe`. -/
theorem votosDe_acotados (c : ℕ) (m : mapa.MapaVotos) (h : VotosAcotados c m) (q : ℕ) :
    (votosDe m q).length ≤ c := by
  unfold votosDe
  cases hq : m.valores.val[q]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hq)

/-- `serialize_justifications`, exacta. Del estado solo cambian los dos campos
    de las justificaciones pendientes. Las raices quedan ordenadas y son las
    del mapa. Y la lista plana de votos tiene un tramo de `vc` bits por raiz,
    en ese mismo orden: el bit `k` del tramo `i` es el voto `k` de la raiz
    que quedo en el lugar `i`. -/
theorem serialize_exacta (state state' : tipos.State) (m : mapa.MapaVotos)
    (vc : Std.Usize)
    (h : stf.serialize_justifications state m vc = ok state')
    (hnodup : m.claves.val.Nodup)
    (hvc : ∀ q, (votosDe m q).length ≤ vc.val) :
    state' = { state with justifications_roots := state'.justifications_roots,
                          justifications_validators := state'.justifications_validators } ∧
    state'.justifications_roots.items.val.Pairwise ORD.MenorIgual ∧
    state'.justifications_roots.items.val.Perm m.claves.val ∧
    state'.justifications_validators.bits.val.length = m.claves.val.length * vc.val ∧
    ∀ i root, state'.justifications_roots.items.val[i]? = some root →
      TramoBien state'.justifications_validators.bits.val m vc.val i root := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    of_triple_mayThrow (serialize_exacta_spec state m vc hnodup hvc) h
  obtain ⟨hp, hperm⟩ := ORD.claves_ordenadas_ordena m _ h2
  exact ⟨h1, hp, hperm, by rw [h3, hperm.length_eq], h4⟩

end SER

/- ===========================================================================
   Teorema 34 — El conteo y la agregacion de votos, exactos

   Sobre las tres operaciones del mapa que usa el lazo de attestations
   habia cotas (no alargan las listas, no repiten claves) y que no entran en
   panico. Esto dice que hacen:

   - `cuenta_votos_exacta`: devuelve la cantidad de votos en uno de la lista.
   - `marcar_votos_exacta`: la lista de votos de la posicion pasa a ser
     `agregar` de la que habia con los bits de participacion de la
     attestation. No toca las claves ni las demas listas.
   - `agregar_bit`: `agregar`, bit por bit, es el "o" del voto que habia y
     el bit de participacion. Un bit de participacion mas alla del largo de
     la lista no agrega nada.
   - `agregar_y_contar`: las dos juntas. Despues de sumar una attestation,
     el conteo es la cantidad de validadores que ya habian votado o que
     votan ahora.

   Como. `votar` prende un bit a traves de dos `get_mut` anidados; hizo
   falta la especificacion exacta de `get_mut` (lo que devuelve, y que
   lo que se escribe de vuelta cambia esa posicion y ninguna otra). Con eso
   `votar_exacta_spec`, y sobre ella el lazo de `marcar_votos`, que reusa
   `escribir` del teorema 33 con base cero.
   =========================================================================== -/

namespace VOT
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX FIN SER

/- ====================================================================
   El conteo de votos.
   ==================================================================== -/

section
attribute [local spec] voto_exacta_spec

theorem cuenta_votos_loop_exacta (n : Std.Usize) (m : mapa.MapaVotos) (p : Std.Usize)
    (hn : n.val ≤ (votosDe m p.val).length) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.cuenta_votos_loop { start := 0#usize, «end» := n } m p 0#usize
    ⦃ PostCond.mayThrow (fun c =>
        ⌜ c.val = ((votosDe m p.val).take n.val).count true ⌝) ⦄ := by
  unfold mapa.MapaVotos.cuenta_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = ((votosDe m p.val).take x.1.start.val).count true)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp⟩
  · intro x hinv
    obtain ⟨iter, acc⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    unfold mapa.MapaVotos.cuenta_votos_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. el voto esta en uno: suma
    · rename_i hlt s hs b hbt hb acc' hacc
      have hvt : (votosDe m p.val)[desde.val]? = some true :=
        of_decide_eq_true (hb.symm.trans hbt)
      refine ⟨by omega, ?_⟩
      rw [hacc, hs, List.take_add_one, hvt, List.count_append, hc]
      simp
    -- 2. no lo esta
    · rename_i hlt s hs b hbf hb
      have hlt2 : desde.val < (votosDe m p.val).length := by omega
      have hvf : ¬ (votosDe m p.val)[desde.val]? = some true :=
        fun h => hbf (hb.trans (decide_eq_true h))
      have hg : (votosDe m p.val)[desde.val]? = some false := by
        have hx := List.getElem?_eq_getElem hlt2
        cases hy : (votosDe m p.val)[desde.val] with
        | true => rw [hy] at hx; exact absurd hx hvf
        | false => rw [hy] at hx; exact hx
      refine ⟨by omega, ?_⟩
      rw [hs, List.take_add_one, hg, List.count_append, hc]
      simp
    -- 3. se termino el rango
    · rename_i hge
      show acc.val = ((votosDe m p.val).take hasta.val).count true
      rw [show hasta.val = desde.val by omega]
      exact hc
end

section
attribute [local spec] largo_exacta_spec cuenta_votos_loop_exacta

/-- `cuenta_votos`, exacta: la cantidad de votos en uno de la lista. -/
theorem cuenta_votos_exacta_spec (m : mapa.MapaVotos) (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.cuenta_votos m p
    ⦃ PostCond.mayThrow (fun c => ⌜ c.val = (votosDe m p.val).count true ⌝) ⦄ := by
  unfold mapa.MapaVotos.cuenta_votos
  hax_mvcgen
  · rename_i n hn c hc
    rw [hc, hn, List.take_length]
  · omega
end

/- ====================================================================
   Agregar votos.
   ==================================================================== -/

theorem slice_get_mut_exacta {T : Type} (s : Slice T) (i : Std.Usize) :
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

theorem slice_get_mut_exacta_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ r.1 = s.val[i.val]? ∧
        ∀ o, (r.2 o).val = match o with
                            | some y => s.val.set i.val y
                            | none => s.val ⌝ ⦄ :=
  triple_total_of (slice_get_mut_exacta s i)

theorem votosDe_set (m : mapa.MapaVotos) (vals : alloc.vec.Vec (alloc.vec.Vec Bool))
    (p : ℕ) (v w : alloc.vec.Vec Bool) (j : ℕ)
    (hval : vals.val = m.valores.val.set p w)
    (hsome : m.valores.val[p]? = some v)
    (hw : w.val = v.val.set j true) (q : ℕ) :
    votosDe { claves := m.claves, valores := vals } q =
      if q = p then (votosDe m p).set j true else votosDe m q := by
  unfold votosDe
  simp only []
  rw [hval]
  by_cases hq : q = p
  · subst hq
    have hp : q < m.valores.val.length := (List.getElem?_eq_some_iff.mp hsome).1
    rw [if_pos rfl, List.getElem?_set_self hp, hsome]
    simp [hw]
  · rw [if_neg hq, List.getElem?_set_ne (Ne.symm hq)]

section
attribute [local spec] vec_deref_mut_total slice_get_mut_exacta_spec

/-- `votar`, exacto: prende el bit `j` de la lista de votos de la posicion
    `p`, si existe. No toca las claves ni las demas listas. -/
theorem votar_exacta_spec (m : mapa.MapaVotos) (p j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votar m p j
    ⦃ ⇓ r => ⌜ r.claves = m.claves ∧
        r.valores.val.length = m.valores.val.length ∧
        ∀ q, votosDe r q =
          if q = p.val then (votosDe m p.val).set j.val true else votosDe m q ⌝ ⦄ := by
  unfold mapa.MapaVotos.votar
  hax_mvcgen
  -- 1. no hay lista en la posicion `p`: no cambia nada
  · rename_i d hd g hgn hg
    have hv : (d.2 (g.2 none)).val = m.valores.val := by
      rw [hd.2, show (g.2 none).val = d.1.val from hg.2 none, hd.1]
    have hnone : m.valores.val[p.val]? = none := by
      rw [← hd.1, ← hg.1]
      exact hgn
    refine ⟨trivial, by rw [hv], fun q => ?_⟩
    unfold votosDe
    simp only []
    rw [hv]
    by_cases hq : q = p.val
    · subst hq
      rw [if_pos rfl, hnone]
      simp
    · rw [if_neg hq]
  -- 2. hay lista, pero no tiene el bit `j`: no cambia nada
  · rename_i d hd g v hgs hg d2 hd2 g2 hg2n hg2
    have hsome : m.valores.val[p.val]? = some v := by
      rw [← hd.1, ← hg.1]
      exact hgs
    have hjn : v.val.length ≤ j.val := by
      have h1 : v.val[j.val]? = none := by
        rw [← hd2.1, ← hg2.1]
        exact hg2n
      exact List.getElem?_eq_none_iff.mp h1
    have hw : (d2.2 (g2.2 none)).val = v.val.set j.val true := by
      rw [hd2.2, show (g2.2 none).val = d2.1.val from hg2.2 none, hd2.1,
        List.set_eq_of_length_le hjn]
    have hval : (d.2 (g.2 (some (d2.2 (g2.2 none))))).val =
        m.valores.val.set p.val (d2.2 (g2.2 none)) := by
      rw [hd.2, show (g.2 (some (d2.2 (g2.2 none)))).val =
        d.1.val.set p.val (d2.2 (g2.2 none)) from hg.2 _, hd.1]
    exact ⟨trivial, by rw [hval, List.length_set],
      votosDe_set m _ p.val v _ j.val hval hsome hw⟩
  -- 3. hay lista y tiene el bit: queda en uno
  · rename_i d hd g v hgs hg d2 hd2 g2 b hg2s hg2
    have hsome : m.valores.val[p.val]? = some v := by
      rw [← hd.1, ← hg.1]
      exact hgs
    have hw : (d2.2 (g2.2 (some true))).val = v.val.set j.val true := by
      rw [hd2.2, show (g2.2 (some true)).val = d2.1.val.set j.val true from hg2.2 _,
        hd2.1]
    have hval : (d.2 (g.2 (some (d2.2 (g2.2 (some true)))))).val =
        m.valores.val.set p.val (d2.2 (g2.2 (some true))) := by
      rw [hd.2, show (g.2 (some (d2.2 (g2.2 (some true))))).val =
        d.1.val.set p.val (d2.2 (g2.2 (some true))) from hg.2 _, hd.1]
    exact ⟨trivial, by rw [hval, List.length_set],
      votosDe_set m _ p.val v _ j.val hval hsome hw⟩
end

/-- Los bits de participacion de la attestation `idx`, como lista. Vacia si
    no hay tal attestation. -/
def bitsDe (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : ℕ) :
    List Bool :=
  ((atts.items.val[idx]?).map (fun a => a.aggregation_bits.bits.val)).getD []

section
attribute [local spec] NP6.ssz_get_total bl_get_total opt_eq_true_total bl_len_total

theorem bit_en_exacta_spec
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bit_en atts i j
    ⦃ ⇓ b => ⌜ b = decide ((bitsDe atts i.val)[j.val]? = some true) ⌝ ⦄ := by
  unfold stf.bit_en
  hax_mvcgen
  · rename_i o ho h
    unfold bitsDe
    rw [← h]
    simp
  · rename_i o a ho h o1 h1 b hb
    unfold bitsDe
    rw [← h]
    simp only [Option.map_some, Option.getD_some]
    subst h1
    exact Bool.eq_iff_iff.mpr (hb.trans decide_eq_true_iff.symm)

theorem bits_largo_exacta_spec
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bits_largo_en atts i
    ⦃ ⇓ n => ⌜ n.val = (bitsDe atts i.val).length ⌝ ⦄ := by
  unfold stf.bits_largo_en
  hax_mvcgen
  · rename_i o ho h
    unfold bitsDe
    rw [← h]
    rfl
  · rename_i o a ho h n hn
    unfold bitsDe
    rw [← h]
    simpa using hn
end

section
attribute [local spec] bit_en_exacta_spec votar_exacta_spec

theorem marcar_loop_exacta (n : Std.Usize) (m0 : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.marcar_votos_loop { start := 0#usize, «end» := n } m0 p atts idx
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves = m0.claves ∧
          r.valores.val.length = m0.valores.val.length ∧
          ∀ q, votosDe r q =
            if q = p.val
            then escribir (votosDe m0 p.val) 0 (bitsDe atts idx.val) n.val
            else votosDe m0 q ⌝) ⦄ := by
  unfold stf.marcar_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves = m0.claves ∧
       x.2.valores.val.length = m0.valores.val.length ∧
       ∀ q, votosDe x.2 q =
         if q = p.val
         then escribir (votosDe m0 p.val) 0 (bitsDe atts idx.val) x.1.start.val
         else votosDe m0 q)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, rfl, rfl, fun q => ?_⟩
    by_cases hq : q = p.val
    · subst hq
      simp [escribir]
    · simp [hq]
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcl, hlen, hv⟩ := hinv
    simp only at hend hle hcl hlen hv
    subst hend
    unfold stf.marcar_votos_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. el validador participa: se prende su voto
    · rename_i hlt s hs b hbt hb r hr
      have hbit : (bitsDe atts idx.val)[desde.val]? = some true :=
        of_decide_eq_true (hb.symm.trans hbt)
      refine ⟨by omega, hr.1.trans hcl, hr.2.1.trans hlen, fun q => ?_⟩
      rw [hr.2.2 q, hs]
      by_cases hq : q = p.val
      · rw [if_pos hq, if_pos hq, hv p.val, if_pos rfl]
        simp [escribir, hbit]
      · rw [if_neg hq, if_neg hq, hv q, if_neg hq]
    -- 2. no participa
    · rename_i hlt s hs b hbf hb
      have hnb : ¬ (bitsDe atts idx.val)[desde.val]? = some true :=
        fun h => hbf (hb.trans (decide_eq_true h))
      refine ⟨by omega, hcl, hlen, fun q => ?_⟩
      rw [hv q, hs]
      by_cases hq : q = p.val
      · rw [if_pos hq, if_pos hq]
        simp [escribir, hnb]
      · rw [if_neg hq, if_neg hq]
    -- 3. se termino el rango
    · rename_i hge
      show m.claves = m0.claves ∧ m.valores.val.length = m0.valores.val.length ∧
        ∀ q, votosDe m q =
          if q = p.val
          then escribir (votosDe m0 p.val) 0 (bitsDe atts idx.val) hasta.val
          else votosDe m0 q
      rw [show hasta.val = desde.val by omega]
      exact ⟨hcl, hlen, hv⟩
end

/-- Los votos despues de sumar los de una attestation: cada posicion queda en
    uno si ya lo estaba o si el bit de participacion de esa posicion esta en
    uno. -/
def agregar (votos bits : List Bool) : List Bool :=
  escribir votos 0 bits bits.length

theorem agregar_length (votos bits : List Bool) :
    (agregar votos bits).length = votos.length :=
  escribir_length _ _ _ _

/-- Bit por bit: es el "o" del voto que habia y el bit de participacion. -/
theorem agregar_bit (votos bits : List Bool) (k : ℕ) :
    (agregar votos bits)[k]? =
      if bits[k]? = some true ∧ k < votos.length then some true else votos[k]? := by
  unfold agregar
  rw [escribir_get]
  by_cases hb : bits[k]? = some true
  · have hk : k < bits.length := (List.getElem?_eq_some_iff.mp hb).1
    simp [hk]
  · simp [hb]

section
attribute [local spec] bits_largo_exacta_spec marcar_loop_exacta

/-- `marcar_votos`, exacto: la lista de votos de la posicion `p` pasa a ser
    `agregar` de la que habia con los bits de la attestation. No toca las
    claves ni las demas listas. -/
theorem marcar_votos_exacta_spec (m : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos m p atts idx
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves = m.claves ∧
          r.valores.val.length = m.valores.val.length ∧
          ∀ q, votosDe r q =
            if q = p.val then agregar (votosDe m p.val) (bitsDe atts idx.val)
            else votosDe m q ⌝) ⦄ := by
  unfold stf.marcar_votos
  hax_mvcgen
  rename_i n hn r hcl hlen hv
  exact ⟨hcl, hlen, fun q => by rw [hv q, hn]; rfl⟩
end

/-- `cuenta_votos` devuelve la cantidad de votos en uno de la lista. -/
theorem cuenta_votos_exacta (m : mapa.MapaVotos) (p c : Std.Usize)
    (h : mapa.MapaVotos.cuenta_votos m p = ok c) :
    c.val = (votosDe m p.val).count true :=
  of_triple_mayThrow (cuenta_votos_exacta_spec m p) h

/-- `marcar_votos` suma los votos de la attestation a los de la posicion `p`
    y no toca nada mas. -/
theorem marcar_votos_exacta (m m' : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize)
    (h : stf.marcar_votos m p atts idx = ok m') :
    m'.claves = m.claves ∧
    m'.valores.val.length = m.valores.val.length ∧
    ∀ q, votosDe m' q =
      if q = p.val then agregar (votosDe m p.val) (bitsDe atts idx.val)
      else votosDe m q :=
  of_triple_mayThrow (marcar_votos_exacta_spec m p atts idx) h

/-- Agregar y contar: despues de sumar los votos de una attestation, el
    conteo es la cantidad de validadores que ya habian votado o que votan
    ahora. -/
theorem agregar_y_contar (m m' : mapa.MapaVotos) (p c : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize)
    (h1 : stf.marcar_votos m p atts idx = ok m')
    (h2 : mapa.MapaVotos.cuenta_votos m' p = ok c) :
    c.val = (agregar (votosDe m p.val) (bitsDe atts idx.val)).count true := by
  rw [cuenta_votos_exacta m' p c h2, (marcar_votos_exacta m m' p atts idx h1).2.2 p.val,
    if_pos rfl]

/- ===========================================================================
   Teorema 35 — La justificacion al alcanzar la supermayoria

   Es el corazon de `process_attestations`: que hace una vuelta del lazo
   cuando el voto cuenta. Esta dicho en dos casos, y el caso lo decide una
   sola comparacion.

   `VotoQueCuenta` le pone nombre a los pasos previos: el voto pasa las
   guardas de `is_valid_vote` (teorema 30), tiene al menos un participante
   y ningun bit fuera de rango; se busca o se crea la entrada del target, se
   le suman los votos y se cuentan (teorema 34). `c` es ese conteo.

   - `vuelta_sin_supermayoria`: si `3 * c < 2 * vc`, la vuelta NO toca el
     estado. Quedan los votos sumados en el mapa y nada mas.
   - `vuelta_con_supermayoria`: si `3 * c >= 2 * vc`, el justificado pasa a
     ser `elegido` (el target, si su slot es mayor que el del justificado
     que habia), se prende el bit del target en la ventana, la
     raiz del target sale del mapa de votos, y sobre eso corre
     `try_finalize` (teorema 31). El justificado que queda al final de la
     vuelta es `elegido`.

   El umbral es `3 * c >= 2 * vc` con `c` y `vc` enteros: dos tercios
   exactos alcanzan. Con 3 validadores alcanzan 2; con 4 hacen falta 3.

   `elegido` usa `>`, estricto: ante un target en el mismo slot que el
   justificado, se queda el justificado que estaba. Hasta dic 2026 usaba
   `>=` y ganaba el target; era el punto donde el codigo se apartaba de la
   especificacion (teorema 7), y el parche de ethlambda lo corrigio.

   Desde ese parche `set_justified` devuelve un error en vez de entrar en
   panico. Si lo devuelve, la vuelta lo anota y no sigue (no corre
   `try_finalize`); `vuelta_que_cuenta` lo dice. Con un voto que paso
   `is_valid_vote` no pasa: el target esta dentro de la ventana.

   Como. `vuelta_que_cuenta` reduce el cuerpo del lazo, que es largo, a lo
   que queda despues de los pasos de `VotoQueCuenta`: un `if` sobre la
   comparacion. Sale desplegando el cuerpo y simplificando con las
   ecuaciones de cada paso. `mul_valor` dice que las dos multiplicaciones,
   cuando devuelven, dan el producto.
   =========================================================================== -/

/-- El justificado que queda al justificar `target`: el target si su slot es
    MAYOR que el del justificado que habia; si no, el que habia. Desde dic
    2026 la comparacion es estricta, como en la especificacion: ante un
    empate de slot se queda el justificado que estaba. -/
def elegido (state : tipos.State) (target : tipos.Checkpoint) : tipos.Checkpoint :=
  if target.slot > state.latest_justified.slot then target else state.latest_justified

/-- Los pasos de una vuelta del lazo en la que el voto cuenta, con nombre
    para cada resultado intermedio: el voto pasa las guardas de
    `is_valid_vote`, tiene al menos un participante y ningun bit fuera de
    rango; se busca o se crea la entrada del target (`p`, `j1`), se le suman
    los votos (`j2`) y se cuentan (`c`). `i` e `i1` son las dos cuentas que se
    comparan: `3 * c` y `2 * vc`. -/
def VotoQueCuenta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap ap1 : Std.U64) (j j1 j2 : mapa.MapaVotos)
    (datos : tipos.AttestationData) (p c i i1 : Std.Usize) : Prop :=
  ∃ (idx b1 : Std.Usize) (v : alloc.vec.Vec Bool),
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1) ∧
    stf.dato_en atts idx = ok datos ∧
    stf.bits_en_uno_en atts idx = ok b1 ∧ b1 ≠ 0#usize ∧
    stf.is_valid_vote state datos = ok (.Ok true) ∧
    stf.primer_bit_fuera_de_rango atts idx vc = ok none ∧
    ap + 1#u64 = ok ap1 ∧
    stf.votos_vacios vc = ok v ∧
    mapa.MapaVotos.poner_si_falta j datos.target.root v = ok (p, j1) ∧
    stf.marcar_votos j1 p atts idx = ok j2 ∧
    mapa.MapaVotos.cuenta_votos j2 p = ok c ∧
    3#usize * c = ok i ∧ 2#usize * vc = ok i1

theorem mul_valor (x y z : Std.Usize) (h : x * y = ok z) : z.val = x.val * y.val := by
  have t : ⦃ ⌜ True ⌝ ⦄ (x * y : RustM Std.Usize)
      ⦃ PostCond.mayThrow (fun r => ⌜ r.val = x.val * y.val ⌝) ⦄ := by
    hax_mvcgen
  exact of_triple_mayThrow t h

/-- La vuelta, reducida a su decision: con las cuentas de arriba, lo que
    queda por hacer depende solo de si `3 * c` alcanza a `2 * vc`. -/
theorem vuelta_que_cuenta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap ap1 : Std.U64) (j j1 j2 : mapa.MapaVotos)
    (datos : tipos.AttestationData) (p c i i1 : Std.Usize)
    (h : VotoQueCuenta atts vc iter iter1 state ap ap1 j j1 j2 datos p c i i1) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      if i1.val ≤ i.val then
        (do
          let (r1, sb) ← justified_slots_ops.set_justified state.justified_slots
                     state.latest_finalized.slot datos.target.slot
          match r1 with
          | .Ok _ => do
            let _ ← core.num.Usize.div_ceil i1 3#usize
            let j3 ← mapa.MapaVotos.sin j2 datos.target.root
            let (state1, j4) ←
              stf.try_finalize
                { state with latest_justified := elegido state datos.target,
                             justified_slots := sb }
                datos.source datos.target j3 rts
            ok (cont (iter1, state1, ap1, j4, none))
          | .Err e =>
            ok (cont (iter1,
              { state with latest_justified := elegido state datos.target,
                           justified_slots := sb }, ap1, j2, some e)))
      else ok (cont (iter1, state, ap1, j2, none)) := by
  obtain ⟨idx, b1, v, hnext, hdatos, hbits, hb1, hvalido, hfuera, hap, hvac, hpon, hmar,
    hcta, h3, h2⟩ := h
  obtain ⟨r1, sb, hsj⟩ := NP.set_justified_devuelve state.justified_slots
    state.latest_finalized.slot datos.target.slot
  unfold stf.process_attestations_loop.body
  simp [hnext, hdatos, hbits, hb1, hvalido, hfuera, hap, hvac, hpon, hmar, hcta, h3, h2,
    hsj, core.option.Option.is_none, core.option.Option.is_some]
  by_cases hu : i1.val ≤ i.val
  · rw [if_pos hu, if_pos hu]
    by_cases hs : state.latest_justified.slot.val < datos.target.slot.val
    · have he : elegido state datos.target = datos.target := by
        unfold elegido
        rw [if_pos (by scalar_tac)]
      cases r1 <;> simp [hs, he]
    · have he : elegido state datos.target = state.latest_justified := by
        unfold elegido
        rw [if_neg (by scalar_tac)]
      cases r1 <;> simp [hs, he]
  · rw [if_neg hu, if_neg hu]

/-- Por debajo de la supermayoria, la vuelta no toca el estado: quedan los
    votos sumados y nada mas. -/
theorem vuelta_sin_supermayoria
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap ap1 : Std.U64) (j j1 j2 : mapa.MapaVotos)
    (datos : tipos.AttestationData) (p c i i1 : Std.Usize)
    (h : VotoQueCuenta atts vc iter iter1 state ap ap1 j j1 j2 datos p c i i1)
    (hmenos : 3 * c.val < 2 * vc.val) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      ok (cont (iter1, state, ap1, j2, none)) := by
  rw [vuelta_que_cuenta atts vc rts iter iter1 state ap ap1 j j1 j2 datos p c i i1 h]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h3, h2⟩ := h
  have e3 := mul_valor _ _ _ h3
  have e2 := mul_valor _ _ _ h2
  rw [if_neg (by rw [e3, e2]; exact Nat.not_le.mpr hmenos)]

/-- Con la supermayoria, la vuelta justifica el target y prueba finalizar: el
    justificado pasa a ser `elegido`, se prende el bit del target en la
    ventana, la raiz del target sale del mapa de votos, y sobre eso corre
    `try_finalize`. -/
theorem vuelta_con_supermayoria
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap ap1 : Std.U64) (j j1 j2 : mapa.MapaVotos)
    (datos : tipos.AttestationData) (p c i i1 : Std.Usize)
    (h : VotoQueCuenta atts vc iter iter1 state ap ap1 j j1 j2 datos p c i i1)
    (hmas : 2 * vc.val ≤ 3 * c.val)
    (sb : ssz.SszBitlist 262144#usize) (d : Std.Usize) (j3 j4 : mapa.MapaVotos)
    (st4 : tipos.State)
    (hset : justified_slots_ops.set_justified state.justified_slots
              state.latest_finalized.slot datos.target.slot =
                ok (core.result.Result.Ok (), sb))
    (hdiv : core.num.Usize.div_ceil i1 3#usize = ok d)
    (hsin : mapa.MapaVotos.sin j2 datos.target.root = ok j3)
    (hfin : stf.try_finalize
              { state with latest_justified := elegido state datos.target,
                           justified_slots := sb }
              datos.source datos.target j3 rts = ok (st4, j4)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      ok (cont (iter1, st4, ap1, j4, none)) ∧
    st4.latest_justified = elegido state datos.target := by
  rw [vuelta_que_cuenta atts vc rts iter iter1 state ap ap1 j j1 j2 datos p c i i1 h]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h3, h2⟩ := h
  have e3 := mul_valor _ _ _ h3
  have e2 := mul_valor _ _ _ h2
  rw [if_pos (by rw [e3, e2]; exact hmas)]
  refine ⟨by simp [hset, hdiv, hsin, hfin], ?_⟩
  exact try_finalize_no_toca_justified _ _ _ _ _ _ _ hfin

end VOT

/- ===========================================================================
   Teorema 36 — Los atajos de costo no cambian lo que se calcula

   Dos reescrituras eran cuadraticas en la cantidad de raices pendientes.
   `construir_mapa_de_votos` buscaba cada raiz en el mapa antes de ponerla, y
   `serialize_justifications` buscaba cada raiz ordenada para volcar sus
   votos. Las dos tienen ahora un atajo:

   - `construir_mapa_de_votos` mira primero si las raices del estado vienen
     en orden estrictamente creciente (`raices_en_orden`). Si vienen asi, las
     agrega sin buscar (`construir_mapa_directo`). Si no, hacia lo de antes
     (`construir_mapa_buscando`, que es el codigo anterior sin tocar); desde
     el teorema 66 las ordena primero, y busca solo si ese orden falla.
   - `serialize_justifications` averigua de una vez donde esta cada raiz
     (`posiciones_de`), probando primero una posicion que avanza con cada
     acierto, y solo si falla busca de punta a punta.

   Los teoremas que habia sobre estas funciones estan vueltos a demostrar
   sobre el codigo nuevo, con los mismos enunciados. Aca esta lo que faltaba:
   que el atajo da lo mismo que el camino largo.

   Que se prueba:

   - `poner_es_agregar`: si la clave no esta en el mapa, `poner` y `agregar`
     son el mismo programa.
   - `construir_mapa_directo_es_buscando`: con las raices pendientes sin
     repetir, armar el mapa agregando es EL MISMO PROGRAMA que armarlo
     buscando. Igualdad entre programas: si uno aborta, el otro tambien.
     Habia ademas un `construir_mapa_es_buscando`, que decia lo mismo de
     `construir_mapa_de_votos` entera. Dejo de valer con el teorema 66, que
     le agrego un tercer camino, y esta sacado: lo reemplaza
     `SEG.construir_mapa_entradas`.
   - `posiciones_de_es_posicion`: con el mapa sin claves repetidas, lo que
     `posiciones_de` devuelve para cada clave es lo que devuelve `posicion`.

   Como. Los dos lazos de `construir_mapa` tienen el mismo estado y difieren
   en una llamada. `loop_igual_bajo_invariante` dice que dos lazos son el
   mismo programa si sus cuerpos coinciden sobre los estados que cumplen un
   invariante, el invariante se conserva y algo baja en cada vuelta. El
   invariante es que las claves del mapa son las raices ya recorridas; con
   las raices sin repetir, la que sigue no esta entre esas, y ahi `poner` es
   `agregar`. Que en orden estrictamente creciente no hay repetidas sale del
   orden lexicografico de los bytes (teorema 26, `raices_en_orden_nodup_spec`),
   y por lo tanto de la misma afirmacion de modelado que el ordenamiento.

   Lo que NO esta: nada sobre el costo. Que el camino corto es mas rapido
   esta medido, en `../mini-stf-diferencial`, no demostrado. Y la hipotesis
   de `posiciones_de_es_posicion`, que el mapa no repite claves, esta
   demostrada para el mapa de `process_attestations` (teorema 26) pero no
   esta compuesta aca con `serialize_justifications`: lo que escribe la
   serializacion esta en el teorema 33, que ya la pide.
   =========================================================================== -/

namespace ATA
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 NP5 NP6 VC VI HC MV

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Dos secuencias con el mismo primer paso son iguales si lo que sigue
    coincide en lo que ese paso devuelve. -/
theorem bind_congr_ok {α β : Type} {x : RustM α} {k1 k2 : α → RustM β}
    (h : ∀ a, x = ok a → k1 a = k2 a) : (x >>= k1) = (x >>= k2) := by
  cases x with
  | ok a => exact h a rfl
  | fail e => rfl
  | div => rfl

/-- Dos lazos son el mismo programa si sus cuerpos coinciden en los estados
    que cumplen un invariante, el invariante se conserva, y algo baja en
    cada vuelta. -/
theorem loop_igual_bajo_invariante {α β : Type} (f g : α → RustM (ControlFlow α β))
    (I : α → Prop) (μ : α → ℕ)
    (hfg : ∀ x, I x → f x = g x)
    (hpaso : ∀ x y, I x → g x = ok (ControlFlow.cont y) → I y ∧ μ y < μ x) :
    ∀ x, I x → loop f x = loop g x := by
  intro x
  induction hm : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hI
    rw [loop.eq_1 f, loop.eq_1 g, hfg x hI]
    cases hb : g x with
    | ok cf =>
      cases cf with
      | cont y =>
        obtain ⟨hIy, hlt⟩ := hpaso x y hI hb
        exact ih (μ y) (by omega) y rfl hIy
      | done r => rfl
    | fail e => rfl
    | div => rfl

/-- Lo que devuelve el `next` de un rango de `usize`. -/
theorem rango_next (i e : Std.Usize) (o : core.option.Option Std.Usize)
    (it1 : core.ops.range.Range Std.Usize)
    (h : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
           core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e } = ok (o, it1)) :
    (o = none ∧ e.val ≤ i.val) ∨
    (o = some i ∧ i.val < e.val ∧ it1.«end» = e ∧ it1.start.val = i.val + 1) := by
  have hs : ⦃ ⌜ True ⌝ ⦄
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e }
      ⦃ ⇓ r => ⌜ (r.1 = none ∧ e.val ≤ i.val) ∨
          (r.1 = some i ∧ i.val < e.val ∧ r.2.«end» = e ∧ r.2.start.val = i.val + 1) ⌝ ⦄ :=
    Hax.IteratorRange_next_spec_usize i e
      (fun hlt s hs => Or.inr ⟨rfl, hlt, rfl, hs⟩) (fun hge => Or.inl ⟨rfl, hge⟩)
  exact NP4.de_total hs h

/-- Si la clave no esta, `poner` es `agregar`: la busqueda no encuentra nada
    y se agrega al final. -/
theorem poner_es_agregar (m : mapa.MapaVotos) (k : tipos.H256) (v : alloc.vec.Vec Bool)
    (h : k ∉ m.claves.val) :
    mapa.MapaVotos.poner m k v = mapa.MapaVotos.agregar m k v := by
  obtain ⟨o, ho, -⟩ := of_triple_total
    (NP4.posicion_loop_total m k 0#usize core.option.Option.None)
  have hesta := of_triple_mayThrow (CAN.posicion_esta_spec m k) ho
  have hnone : o = none := by
    cases o with
    | none => rfl
    | some p => exact absurd (List.mem_of_getElem? (hesta p rfl)) h
  subst hnone
  unfold mapa.MapaVotos.poner mapa.MapaVotos.agregar
  show (mapa.MapaVotos.posicion_loop m k 0#usize core.option.Option.None >>= _) = _
  rw [bind_de_ok ho]

/-- En una lista sin repetidos, el elemento del lugar `d` no esta entre los
    `d` primeros. -/
theorem no_esta_antes (l : List tipos.H256) (hnd : l.Nodup) (d : ℕ) (r : tipos.H256)
    (hr : l[d]? = some r) : r ∉ l.take d := by
  intro hmem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hjl : j < d := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp at this
    omega
  rw [List.getElem?_take] at hj
  simp [hjl] at hj
  have := SER.unico_de_nodup l hnd r d j hr hj
  omega

/-- Con las raices pendientes sin repetir, armar el mapa agregando sin
    buscar es EL MISMO PROGRAMA que armarlo buscando. -/
theorem construir_mapa_directo_es_buscando (st : tipos.State) (vc : Std.Usize)
    (hnd : st.justifications_roots.items.val.Nodup) :
    stf.construir_mapa_directo st vc = stf.construir_mapa_buscando st vc := by
  unfold stf.construir_mapa_directo stf.construir_mapa_buscando
  apply bind_congr_ok
  intro m0 hm0
  apply bind_congr_ok
  intro n hn
  have e0 : m0.claves.val = [] := of_triple_mayThrow RZ.nuevo_claves_spec hm0
  have en : n.val = st.justifications_roots.items.val.length :=
    NP4.de_total (ssz_len_total st.justifications_roots) hn
  unfold stf.construir_mapa_directo_loop stf.construir_mapa_buscando_loop
  refine loop_igual_bajo_invariante _ _
    (fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
      x.1.«end».val ≤ st.justifications_roots.items.val.length ∧
      x.2.claves.val = st.justifications_roots.items.val.take x.1.start.val)
    (fun x => x.1.«end».val - x.1.start.val) ?_ ?_ _ ⟨by simp [en], by simp [e0]⟩
  · rintro ⟨⟨desde, hasta⟩, m⟩ ⟨hfin, hcl⟩
    simp only at hfin hcl
    dsimp only
    unfold stf.construir_mapa_directo_loop.body stf.construir_mapa_buscando_loop.body
    apply bind_congr_ok
    rintro ⟨o, it1⟩ hnext
    rcases rango_next desde hasta o it1 hnext with ⟨rfl, -⟩ | ⟨rfl, hlt, -, -⟩
    · rfl
    · try dsimp only
      apply bind_congr_ok
      intro r hr
      apply bind_congr_ok
      intro v hv
      have hroot : st.justifications_roots.items.val[desde.val]? = some r :=
        ORD.leido _ desde.val r (by omega)
          (NP4.de_total (RZ.raiz_just_contenido st.justifications_roots desde) hr)
      have hno : r ∉ m.claves.val := by
        rw [hcl]
        exact no_esta_antes _ hnd desde.val r hroot
      rw [poner_es_agregar m r v hno]
  · rintro ⟨⟨desde, hasta⟩, m⟩ ⟨it2, m2⟩ ⟨hfin, hcl⟩ hb
    simp only at hfin hcl
    dsimp only at hb
    unfold stf.construir_mapa_buscando_loop.body at hb
    obtain ⟨⟨o, it1⟩, hnext, hb⟩ := bind_da_ok hb
    rcases rango_next desde hasta o it1 hnext with ⟨rfl, -⟩ | ⟨rfl, hlt, hend, hst⟩
    · simp at hb
    · try dsimp only at hb
      obtain ⟨r, hr, hb⟩ := bind_da_ok hb
      obtain ⟨v, hv, hb⟩ := bind_da_ok hb
      obtain ⟨m1, hm1, hb⟩ := bind_da_ok hb
      simp only [RustM.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hroot : st.justifications_roots.items.val[desde.val]? = some r :=
        ORD.leido _ desde.val r (by omega)
          (NP4.de_total (RZ.raiz_just_contenido st.justifications_roots desde) hr)
      have hno : r ∉ m.claves.val := by
        rw [hcl]
        exact no_esta_antes _ hnd desde.val r hroot
      rw [poner_es_agregar m r v hno] at hm1
      have hcl2 := (MV.agregar_eq m r v m1 hm1).1
      refine ⟨⟨by rw [hend]; exact hfin, ?_⟩, by simp only; rw [hend, hst]; omega⟩
      simp only
      rw [hcl2, hcl, hst]
      simp [List.take_add_one, hroot]

/-- Con el mapa sin claves repetidas, `posiciones_de` devuelve, para cada
    clave buscada, exactamente lo que devuelve `posicion`. -/
theorem posiciones_de_es_posicion (m : mapa.MapaVotos) (bs : alloc.vec.Vec tipos.H256)
    (ps : alloc.vec.Vec (core.option.Option Std.Usize))
    (h : mapa.MapaVotos.posiciones_de m bs = ok ps) (hnd : m.claves.val.Nodup) :
    ps.val.length = bs.val.length ∧
    ∀ (i : ℕ) (k : tipos.H256), bs.val[i]? = some k →
      ∃ o, mapa.MapaVotos.posicion m k = ok o ∧ ps.val[i]? = some o := by
  obtain ⟨hlen, hbien⟩ := of_triple_mayThrow (CAN.posiciones_de_bien_spec m bs) h
  refine ⟨hlen, fun i k hk => ?_⟩
  obtain ⟨o', ho', -⟩ := of_triple_total
    (NP4.posicion_loop_total m k 0#usize core.option.Option.None)
  have hil : i < ps.val.length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hk).1
  have hpo : ps.val[i]? = some ps.val[i] := List.getElem?_eq_getElem hil
  obtain ⟨a1, b1⟩ := hbien i k _ hk hpo
  obtain ⟨a2, b2⟩ := of_triple_mayThrow (CAN.posicion_exacta_spec m k) ho'
  refine ⟨o', ho', ?_⟩
  rw [hpo]
  congr 1
  generalize ps.val[i] = o at a1 b1
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some p' => exact absurd (List.mem_of_getElem? (a2 p' rfl)) (b1 rfl)
  | some p =>
    cases o' with
    | none => exact absurd (List.mem_of_getElem? (a1 p rfl)) (b2 rfl)
    | some p' =>
      have e := SER.unico_de_nodup _ hnd k p.val p'.val (a1 p rfl) (a2 p' rfl)
      rw [UScalar.eq_of_val_eq e]

end ATA

/- ===========================================================================
   Teorema 37 — `poner_si_falta` y `sin`, exactas

   De las dos operaciones del mapa de votos que usa la vuelta del lazo habia
   cotas, ausencia de panico y que no repiten claves. Faltaba que hacen.

   Que se prueba:

   - `ne_h256_exacta`: la desigualdad traducida de `H256` es la desigualdad.
   - `poner_si_falta_exacta`: si la raiz ya estaba, el mapa no cambia y la
     posicion devuelta es una donde esta. Si no estaba, la raiz y la lista de
     votos van al final, y la posicion devuelta es la ultima.
   - `sin_exacta`: quedan las raices distintas de la que se saca, en el mismo
     orden, cada una con su lista de votos. Y la que se saco no queda.

   Como. `poner_si_falta` sale abriendo los binds, con lo que la busqueda
   dice en los dos sentidos (`CAN.posicion_exacta_spec`). `sin` es el mismo
   lazo que `filtrado` con otra condicion, y la prueba es la del teorema 31
   con `distintos` en lugar de `marcados`.

   Lo que NO esta: en `sin_exacta` las raices que quedan estan dichas por
   posicion (`distintos`), no como un `filter` de la lista.
   =========================================================================== -/

namespace MVX
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX FIN SER

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- La desigualdad traducida de `H256` es la desigualdad. -/
theorem ne_h256_exacta (a b : tipos.H256) (r : Bool)
    (h : core.cmp.PartialEq.ne.default tipos.H256.Insts.CoreCmpPartialEqH256 a b = ok r) :
    r = true ↔ a ≠ b := by
  unfold core.cmp.PartialEq.ne.default at h
  have h' : (do let e ← tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
                ok (decide (e = false))) = ok r := h
  obtain ⟨e, he, h2⟩ := bind_da_ok h'
  have hiff := RZ.h256_eq_iff a b e he
  simp only [RustM.ok.injEq] at h2
  subst h2
  constructor
  · intro hd hab
    have ht : e = true := hiff.mpr hab
    simp [ht] at hd
  · intro hne
    cases e with
    | false => simp
    | true => exact absurd (hiff.mp rfl) hne

theorem ne_exacta_spec (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialEq.ne.default tipos.H256.Insts.CoreCmpPartialEqH256 a b
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ a ≠ b ⌝) ⦄ :=
  triple_mayThrow_of (fun r h => ne_h256_exacta a b r h)

theorem sub_valor (x y z : Std.Usize) (h : x - y = ok z) : z.val = x.val - y.val := by
  have t : ⦃ ⌜ True ⌝ ⦄ (x - y : RustM Std.Usize)
      ⦃ PostCond.mayThrow (fun r => ⌜ r.val = x.val - y.val ⌝) ⦄ := by
    hax_mvcgen
  exact of_triple_mayThrow t h

/-- `poner_si_falta`, exacta. Si la raiz ya estaba, el mapa no cambia y la
    posicion que devuelve es una donde esta. Si no estaba, la raiz y la lista
    de votos van al final, y la posicion es la ultima. -/
theorem poner_si_falta_exacta (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) (p : Std.Usize) (m' : mapa.MapaVotos)
    (h : mapa.MapaVotos.poner_si_falta m k v = ok (p, m')) :
    (k ∈ m.claves.val → m' = m ∧ m.claves.val[p.val]? = some k) ∧
    (k ∉ m.claves.val → m'.claves.val = m.claves.val ++ [k] ∧
       m'.valores.val = m.valores.val ++ [v] ∧ p.val = m.claves.val.length) := by
  unfold mapa.MapaVotos.poner_si_falta at h
  obtain ⟨o, ho, h⟩ := bind_da_ok h
  obtain ⟨hesta, hfalta⟩ := of_triple_mayThrow (CAN.posicion_exacta_spec m k) ho
  cases o with
  | none =>
    have hno := hfalta rfl
    obtain ⟨v1, h1, h⟩ := bind_da_ok h
    obtain ⟨v2, h2, h⟩ := bind_da_ok h
    obtain ⟨i, hi, h⟩ := bind_da_ok h
    obtain ⟨q, hq, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e1 := of_triple_mayThrow (MV.push_largo_spec _ _) h1
    have e2 := of_triple_mayThrow (MV.push_largo_spec _ _) h2
    have ei : i.val = v1.val.length := NP4.de_total (vec_len_total v1) hi
    have eq := sub_valor i 1#usize q hq
    refine ⟨fun hin => absurd hin hno, fun _ => ⟨e1, e2, ?_⟩⟩
    rw [eq, ei, e1]
    simp
  | some p0 =>
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hp := hesta p0 rfl
    exact ⟨fun _ => ⟨rfl, hp⟩, fun hno => absurd (List.mem_of_getElem? hp) hno⟩

open Classical in
/-- Los indices por debajo de `n` cuya clave no es `k`. -/
noncomputable def distintos (cl : List tipos.H256) (k : tipos.H256) (n : ℕ) : List ℕ :=
  (List.range n).filter (fun i => decide (cl[i]? ≠ some k))

open Classical in
theorem distintos_succ (cl : List tipos.H256) (k : tipos.H256) (n : ℕ) :
    distintos cl k (n + 1) =
      distintos cl k n ++ (if cl[n]? ≠ some k then [n] else []) := by
  unfold distintos
  rw [List.range_succ, List.filter_append]
  by_cases h : cl[n]? = some k <;> simp [h]

section
attribute [local spec] ORD.clave_contenido ne_exacta_spec MV.push_largo_spec
  tomar_votos_total

theorem sin_loop_exacta (n : Std.Usize) (s : mapa.MapaVotos)
    (k : tipos.H256) (m0 : mapa.MapaVotos) (hn : n.val ≤ s.claves.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.sin_loop { start := 0#usize, «end» := n } s k m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves.val = m0.claves.val ++
            (distintos s.claves.val k n.val).filterMap (fun i => s.claves.val[i]?) ∧
          r.valores.val.map (·.val) = m0.valores.val.map (·.val) ++
            (distintos s.claves.val k n.val).map (votosDe s) ⌝) ⦄ := by
  unfold mapa.MapaVotos.sin_loop
  -- El mismo invariante que en `filtrado`: las claves del mapa viejo no
  -- cambian, y de `start` en adelante sus votos siguen siendo los de `s`.
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.1.claves = s.claves ∧
       (∀ j, x.1.start.val ≤ j → votosDe x.2.1 j = votosDe s j) ∧
       x.2.2.claves.val = m0.claves.val ++
         (distintos s.claves.val k x.1.start.val).filterMap (fun i => s.claves.val[i]?) ∧
       x.2.2.valores.val.map (·.val) = m0.valores.val.map (·.val) ++
         (distintos s.claves.val k x.1.start.val).map (votosDe s))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, rfl, fun _ _ => rfl, by simp [distintos], by simp [distintos]⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcl, hvd, hc, hv⟩ := hinv
    simp only at hend hle hcl hvd hc hv
    subst hend
    unfold mapa.MapaVotos.sin_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    -- 1. la clave no es `k`: se pasan la clave y sus votos
    · rename_i hlt j hj c hc' b hbt hb cl2 hcl2 tv htv vl2 hvl2
      rw [hcl] at hc'
      have e : s.claves.val[desde.val]? = some c :=
        ORD.leido s.claves.val desde.val c (by omega) hc'
      have hflag : s.claves.val[desde.val]? ≠ some k := by
        rw [e]
        intro h
        exact hb.mp hbt (Option.some.inj h)
      obtain ⟨htc, htw, htv'⟩ := htv
      have hw : tv.1.val = votosDe s desde.val := by
        rw [← hvd desde.val (Nat.le_refl _)]
        exact htw
      refine ⟨trivial, ?_, htc.trans hcl, ?_, ?_, ?_⟩
      · show j.val ≤ hasta.val
        omega
      · intro i hi
        show votosDe tv.2 i = votosDe s i
        rw [tomado_votosDe s1 tv.2 desde.val i htv' (by omega)]
        exact hvd i (by omega)
      · show cl2.val = _
        rw [hcl2, hc, hj, distintos_succ, if_pos hflag, List.filterMap_append]
        simp [e]
      · show vl2.val.map (·.val) = _
        rw [hvl2, List.map_append, hv, hj, distintos_succ, if_pos hflag, List.map_append]
        simp [hw]
    -- 2. es `k`: se saltea
    · rename_i hlt j hj c hc' b hbf hb
      rw [hcl] at hc'
      have e : s.claves.val[desde.val]? = some c :=
        ORD.leido s.claves.val desde.val c (by omega) hc'
      have hck : c = k := by
        by_contra hne
        exact hbf (hb.mpr hne)
      have hflag : ¬ s.claves.val[desde.val]? ≠ some k := by
        rw [e, hck]
        simp
      refine ⟨trivial, ?_, hcl, ?_, ?_, ?_⟩
      · show j.val ≤ hasta.val
        omega
      · intro i hi
        exact hvd i (by omega)
      · show m.claves.val = _
        rw [hj, distintos_succ, if_neg hflag]
        simpa using hc
      · show m.valores.val.map (·.val) = _
        rw [hj, distintos_succ, if_neg hflag]
        simpa using hv
    -- 3. se termino el rango
    · rename_i hge
      have he : hasta.val = desde.val := by omega
      show m.claves.val = m0.claves.val ++
          (distintos s.claves.val k hasta.val).filterMap (fun i => s.claves.val[i]?) ∧
        m.valores.val.map (·.val) = m0.valores.val.map (·.val) ++
          (distintos s.claves.val k hasta.val).map (votosDe s)
      rw [he]
      exact ⟨hc, hv⟩
end

section
attribute [local spec] nuevo_total vec_len_total sin_loop_exacta

theorem sin_exacta_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin m k
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves.val =
            (distintos m.claves.val k m.claves.val.length).filterMap
              (fun i => m.claves.val[i]?) ∧
          r.valores.val.map (·.val) =
            (distintos m.claves.val k m.claves.val.length).map (votosDe m) ⌝) ⦄ := by
  unfold mapa.MapaVotos.sin
  hax_mvcgen
  · rename_i m1 hm1 n hn r hc hv
    refine ⟨?_, ?_⟩
    · rw [hc, hn, List.length_eq_zero_iff.mp hm1.1]
      simp only [List.nil_append]
    · rw [hv, hn, List.length_eq_zero_iff.mp hm1.2]
      simp only [List.map_nil, List.nil_append]
  · omega
end

/-- `sin`, exacta: quedan las raices distintas de `k`, en el mismo orden,
    cada una con su lista de votos. Y `k` no queda. -/
theorem sin_exacta (m m' : mapa.MapaVotos) (k : tipos.H256)
    (h : mapa.MapaVotos.sin m k = ok m') :
    m'.claves.val =
      (distintos m.claves.val k m.claves.val.length).filterMap
        (fun i => m.claves.val[i]?) ∧
    m'.valores.val.map (·.val) =
      (distintos m.claves.val k m.claves.val.length).map (votosDe m) ∧
    k ∉ m'.claves.val := by
  obtain ⟨hc, hv⟩ := of_triple_mayThrow (sin_exacta_spec m k) h
  refine ⟨hc, hv, ?_⟩
  rw [hc]
  intro hmem
  obtain ⟨i, hi, hik⟩ := List.mem_filterMap.mp hmem
  unfold distintos at hi
  have hd := (List.mem_filter.mp hi).2
  simp at hd
  exact hd hik

end MVX

/- ===========================================================================
   Teorema 38 — `process_block_header`, exacta

   Del header habia que no retrocede, que conserva los invariantes y que no
   entra en panico. Faltaba decir exactamente cuando acepta, con que error
   rechaza y que estado deja en cada caso.

   Que se prueba:

   - `process_block_header_exacta`: lo que devuelve y el estado que deja son
     una de las siete ramas de `HeaderHizo`, en el orden en que la funcion
     chequea: el slot no coincide, el padre no es anterior, no hay
     validadores, el proponente no es el que toca, la raiz del padre no
     coincide, el hueco de slots no entra en el historial, o acepta.
   - `process_block_header_acepta_iff`: acepta EXACTAMENTE cuando el bloque
     cumple las seis condiciones de `HeaderAcepta`. En los dos sentidos.
   - `process_block_header_deja`: cuando acepta, el estado es el de
     `HeaderDeja`: el header nuevo con `state_root` en cero, los dos
     checkpoints anclados si el padre era el del genesis, el historial con la
     raiz del padre y un cero por cada slot salteado, la ventana extendida
     hasta el slot anterior al del bloque, y nada mas.
   - `process_block_header_rechaza`: cuando rechaza, el estado queda como
     estaba, salvo en un caso. Si el hueco de slots no entra en el historial
     y el padre era el del genesis, los dos checkpoints ya quedaron anclados.

   Ese ultimo caso no es un hallazgo nuestro: la revision de ethlambda ya
   decia que el anclaje del genesis ocurre antes del chequeo de
   `SlotGapTooLarge` y que un bloque rechazado puede cambiar las raices. Lo
   que agrega el teorema es que es el UNICO rechazo del header que deja el
   estado modificado, y exactamente que cambia.

   Hipotesis: ninguna. (Hasta el 16 dic 2026 pedia `usize` de 64 bits; si el
   hueco no entra en un `usize`, el codigo devuelve el mismo
   `SlotGapTooLarge`.) El hash entra como lo que devuelve: los enunciados nombran la
   raiz del header anterior y la del cuerpo, y no dicen nada de ellas.

   Como. `mvcgen` sobre la funcion entera con un lema exacto por paso
   (`current_proposer`, `ok_or`, el `?`, la desigualdad, el lazo de ceros).
   Deja nueve hojas: las siete ramas, con las dos ultimas duplicadas por el
   `if` del genesis.

   Lo que NO esta: la ventana que queda esta dicha como "lo que devuelve
   `extend_to_slot`", no bit por bit; eso esta en los teoremas de la ventana.
   =========================================================================== -/

namespace HDR
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX FIN SER

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Pasar un `usize` a `u64` no pierde nada: `usize` es de 32 o de 64 bits. -/
theorem cast_u64_de_usize (x : Std.Usize) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    have hb : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 :=
      System.Platform.numBits_eq
    rcases hb with hb | hb <;> rw [hb] <;> norm_num
  exact lt_of_lt_of_le hx h2

theorem current_proposer_exacta_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.current_proposer a b
    ⦃ PostCond.mayThrow (fun r => ⌜ (b.val = 0 → r = none) ∧
        (b.val ≠ 0 → ∃ x : Std.U64, r = some x ∧ x.val = a.val % b.val) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    obtain ⟨h0, h1⟩ := NP2.current_proposer_eq a b
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have e := h0 hb
      rw [e] at hr
      simp only [RustM.ok.injEq] at hr
      exact hr.symm
    · obtain ⟨x, hx, hv⟩ := h1 hb
      rw [hx] at hr
      simp only [RustM.ok.injEq] at hr
      exact ⟨x, hr.symm, hv⟩)

theorem ok_or_exacta_spec {T E : Type} (o : core.option.Option T) (e : E) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.ok_or o e
    ⦃ PostCond.mayThrow (fun r => ⌜ (o = none → r = core.result.Result.Err e) ∧
        (∀ v, o = some v → r = core.result.Result.Ok v) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    cases o with
    | none =>
      have e1 : core.option.Option.ok_or (none : core.option.Option T) e =
          ok (core.result.Result.Err e) := rfl
      rw [e1] at hr
      simp only [RustM.ok.injEq] at hr
      refine ⟨fun _ => hr.symm, ?_⟩
      intro v hv
      cases hv
    | some w =>
      have e1 : core.option.Option.ok_or (some w) e = ok (core.result.Result.Ok w) := rfl
      rw [e1] at hr
      simp only [RustM.ok.injEq] at hr
      refine ⟨?_, ?_⟩
      · intro h
        cases h
      · intro v hv
        cases hv
        exact hr.symm)

theorem branch_exacta_spec {T E : Type} (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    ⦃ PostCond.mayThrow (fun cf => ⌜
        (∀ v, r = core.result.Result.Ok v →
           cf = core.ops.control_flow.ControlFlow.Continue v) ∧
        (∀ e, r = core.result.Result.Err e →
           cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) ⌝) ⦄ :=
  triple_mayThrow_of (fun cf hcf => by
    cases r with
    | Ok x =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf
      refine ⟨?_, ?_⟩
      · intro v hv
        cases hv
        first | exact hcf | exact hcf.symm
      · intro e he
        cases he
    | Err e0 =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf
      refine ⟨?_, ?_⟩
      · intro v hv
        cases hv
      · intro e he
        cases he
        first | exact hcf | exact hcf.symm)

theorem from_residual_exacta_spec (T : Type) {E : Type}
    (r : core.result.Result core.convert.Infallible E) :
    ⦃ ⌜ True ⌝ ⦄
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual
      T (core.convert.From.Blanket E) r
    ⦃ PostCond.mayThrow (fun res =>
        ⌜ ∀ e, r = core.result.Result.Err e → res = core.result.Result.Err e ⌝) ⦄ :=
  triple_mayThrow_of (fun res hres e he => by
    subst he
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at hres
    first | exact hres | exact hres.symm)

theorem header_hash_refleja (h : tipos.BlockHeader) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root h
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root h = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem body_hash_refleja (b : tipos.BlockBody) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

section
attribute [local spec] HC.push_exacto_spec

/-- El lazo que rellena los slots vacios agrega `n` ceros al final. -/
theorem header_loop_exacta (n : Std.Usize) (v0 : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header_loop { start := 0#usize, «end» := n } v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = v0.val ++ List.replicate n.val tipos.H256.ZERO ⌝) ⦄ := by
  unfold stf.process_block_header_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = v0.val ++ List.replicate x.1.start.val tipos.H256.ZERO)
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
    · rename_i hlt s hs r hr
      refine ⟨by omega, ?_⟩
      rw [hr, hlen, hs, List.replicate_succ']
      simp
    · rename_i hge
      show v.val = v0.val ++ List.replicate hasta.val tipos.H256.ZERO
      rw [show hasta.val = desde.val by omega]
      exact hlen
end

/-- El estado con los dos checkpoints anclados al genesis, cuando el padre
    es el header del genesis: la raiz del padre y el slot 0. Si no, el estado
    como esta. Desde dic 2026 el anclaje fija tambien el slot (antes solo la
    raiz), como hace la especificacion. -/
def anclado (state : tipos.State) (pr : tipos.H256) : tipos.State :=
  if state.latest_block_header.slot = 0#u64 then
    { state with latest_justified := { root := pr, slot := 0#u64 },
                 latest_finalized := { root := pr, slot := 0#u64 } }
  else state

/-- La ventana entra: `extend_to_slot` hasta el slot anterior al bloque,
    contando desde el finalizado con que queda el estado, no devuelve error.
    Desde dic 2026 es una condicion mas para aceptar el bloque: antes, si no
    entraba, la funcion entraba en panico. -/
def VentanaEntra (state : tipos.State) (block : tipos.Block) : Prop :=
  ∃ (u : Std.U64) (sb : ssz.SszBitlist 262144#usize), u.val + 1 = block.slot.val ∧
    justified_slots_ops.extend_to_slot state.justified_slots
      (VC.FinTrasHeader state) u = ok (.Ok (), sb)

/-- La suma chequeada de `usize`, exacta: no devuelve nada solo si la suma
    desborda, y si devuelve algo es la suma. -/
theorem suma_usize_exacta_spec (x y : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ core.num.Usize.checked_add x y
    ⦃ PostCond.mayThrow (fun r => ⌜ (r = none → x.val + y.val > UScalar.max .Usize) ∧
        ∀ s, r = some s → s.val = x.val + y.val ⌝ ) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    refine ⟨?_, ?_⟩
    · intro hn
      rcases suma_chequeada_usize_da x y r hr with ⟨-, hgt⟩ | ⟨s', e, -⟩
      · exact hgt
      · rw [e] at hn; cases hn
    · intro s hs
      rcases suma_chequeada_usize_da x y r hr with ⟨e, -⟩ | ⟨s', e, hval⟩
      · rw [e] at hs; cases hs
      · rw [e] at hs; injection hs with hs; rw [← hs]; exact hval)

/-- Lo que deja `process_block_header` cuando acepta. -/
def HeaderDeja (state : tipos.State) (block : tipos.Block) (pr br : tipos.H256)
    (st' : tipos.State) : Prop :=
  st' = { anclado state pr with
            latest_block_header :=
              { slot := block.slot, proposer_index := block.proposer_index,
                parent_root := block.parent_root, state_root := tipos.H256.ZERO,
                body_root := br },
            historical_block_hashes := st'.historical_block_hashes,
            justified_slots := st'.justified_slots } ∧
  st'.historical_block_hashes.items.val =
    state.historical_block_hashes.items.val ++
      pr :: List.replicate
        (block.slot.val - state.latest_block_header.slot.val - 1) tipos.H256.ZERO ∧
  ∃ u : Std.U64, u.val + 1 = block.slot.val ∧
    justified_slots_ops.extend_to_slot state.justified_slots
      (VC.FinTrasHeader state) u = ok (.Ok (), st'.justified_slots)

/-- Todo lo que puede hacer `process_block_header`, rama por rama, en el
    orden en que chequea. -/
def HeaderHizo (state : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (st' : tipos.State) : Prop :=
  (block.slot ≠ state.slot ∧
     res = .Err (.SlotMismatch state.slot block.slot) ∧ st' = state) ∨
  (block.slot = state.slot ∧ block.slot.val ≤ state.latest_block_header.slot.val ∧
     res = .Err (.ParentSlotIsNewer state.latest_block_header.slot block.slot) ∧
     st' = state) ∨
  (block.slot = state.slot ∧ state.latest_block_header.slot.val < block.slot.val ∧
     state.validators.items.val.length = 0 ∧
     res = .Err .NoValidators ∧ st' = state) ∨
  (block.slot = state.slot ∧ state.latest_block_header.slot.val < block.slot.val ∧
     state.validators.items.val.length ≠ 0 ∧
     ∃ x : Std.U64, x.val = block.slot.val % state.validators.items.val.length ∧
       block.proposer_index ≠ x ∧
       res = .Err (.InvalidProposer x block.proposer_index) ∧ st' = state) ∨
  (∃ pr, tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
           state.latest_block_header = ok pr ∧
     block.slot = state.slot ∧ state.latest_block_header.slot.val < block.slot.val ∧
     state.validators.items.val.length ≠ 0 ∧
     block.proposer_index.val = block.slot.val % state.validators.items.val.length ∧
     ((block.parent_root ≠ pr ∧
         res = .Err (.InvalidParent pr block.parent_root) ∧ st' = state) ∨
      (block.parent_root = pr ∧
         262144 < state.historical_block_hashes.items.val.length +
           (block.slot.val - state.latest_block_header.slot.val) ∧
         (∃ (g : Std.U64) (l : Std.Usize),
            g.val = block.slot.val - state.latest_block_header.slot.val - 1 ∧
            l.val = state.historical_block_hashes.items.val.length ∧
            res = .Err (.SlotGapTooLarge g l tipos.HISTORICAL_ROOTS_LIMIT)) ∧
         st' = state) ∨
      (block.parent_root = pr ∧
         state.historical_block_hashes.items.val.length +
           (block.slot.val - state.latest_block_header.slot.val) ≤ 262144 ∧
         ∃ (u : Std.U64) (e : stf.Error), u.val + 1 = block.slot.val ∧
           justified_slots_ops.extend_to_slot state.justified_slots
             (VC.FinTrasHeader state) u = ok (.Err e, state.justified_slots) ∧
           res = .Err e ∧ st' = state) ∨
      (block.parent_root = pr ∧
         state.historical_block_hashes.items.val.length +
           (block.slot.val - state.latest_block_header.slot.val) ≤ 262144 ∧
         res = .Ok () ∧
         ∃ br, tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
                 block.body = ok br ∧ HeaderDeja state block pr br st')))

/-- Si el `?` de `current_proposer` sigue, hay validadores y el valor es el
    proponente del slot. -/
theorem sigue_es_proponente (slot nv : Std.U64) (o : core.option.Option Std.U64)
    (r : core.result.Result Std.U64 stf.Error) (val : Std.U64)
    (ho : (nv.val = 0 → o = none) ∧
          (nv.val ≠ 0 → ∃ x : Std.U64, o = some x ∧ x.val = slot.val % nv.val))
    (hr : (o = none → r = core.result.Result.Err stf.Error.NoValidators) ∧
          ∀ v, o = some v → r = core.result.Result.Ok v)
    (hbr : (∀ v, r = core.result.Result.Ok v →
              (core.ops.control_flow.ControlFlow.Continue val :
                core.ops.control_flow.ControlFlow
                  (core.result.Result core.convert.Infallible stf.Error) Std.U64) =
              core.ops.control_flow.ControlFlow.Continue v) ∧
           (∀ e, r = core.result.Result.Err e →
              (core.ops.control_flow.ControlFlow.Continue val :
                core.ops.control_flow.ControlFlow
                  (core.result.Result core.convert.Infallible stf.Error) Std.U64) =
              core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))) :
    nv.val ≠ 0 ∧ val.val = slot.val % nv.val := by
  by_cases hz : nv.val = 0
  · have hx := hbr.2 _ (hr.1 (ho.1 hz))
    cases hx
  · obtain ⟨x, hx, hv⟩ := ho.2 hz
    have hc := hbr.1 x (hr.2 x hx)
    cases hc
    exact ⟨hz, hv⟩

/-- Si corta, es porque no hay validadores. -/
theorem corta_es_sin_validadores (slot nv : Std.U64) (o : core.option.Option Std.U64)
    (r : core.result.Result Std.U64 stf.Error)
    (res0 : core.result.Result core.convert.Infallible stf.Error)
    (ho : (nv.val = 0 → o = none) ∧
          (nv.val ≠ 0 → ∃ x : Std.U64, o = some x ∧ x.val = slot.val % nv.val))
    (hr : (o = none → r = core.result.Result.Err stf.Error.NoValidators) ∧
          ∀ v, o = some v → r = core.result.Result.Ok v)
    (hbr : (∀ v, r = core.result.Result.Ok v →
              (core.ops.control_flow.ControlFlow.Break res0 :
                core.ops.control_flow.ControlFlow
                  (core.result.Result core.convert.Infallible stf.Error) Std.U64) =
              core.ops.control_flow.ControlFlow.Continue v) ∧
           (∀ e, r = core.result.Result.Err e →
              (core.ops.control_flow.ControlFlow.Break res0 :
                core.ops.control_flow.ControlFlow
                  (core.result.Result core.convert.Infallible stf.Error) Std.U64) =
              core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))) :
    nv.val = 0 ∧ res0 = core.result.Result.Err stf.Error.NoValidators := by
  by_cases hz : nv.val = 0
  · have hx := hbr.2 _ (hr.1 (ho.1 hz))
    cases hx
    exact ⟨hz, rfl⟩
  · obtain ⟨x, hx, hv⟩ := ho.2 hz
    have hc := hbr.1 x (hr.2 x hx)
    cases hc

section
attribute [local spec] HC.ssz_len_modelo_spec current_proposer_exacta_spec
  ok_or_exacta_spec branch_exacta_spec header_hash_refleja MVX.ne_exacta_spec
  ST7.take_modelo_spec ST7.into_inner_modelo_spec HC.push_exacto_spec
  header_loop_exacta ST7.try_from_modelo_spec ST7.expect_modelo_spec
  VC.extend_eco_spec body_hash_refleja from_residual_exacta_spec
  VI.a_usize_valor_spec suma_usize_exacta_spec

theorem header_exacta_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ HeaderHizo state block r.1 r.2 ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  -- 1. el slot del bloque no es el del estado
  · rename_i hne
    exact Or.inl ⟨by simpa using hne, rfl, rfl⟩
  -- 2. el padre no es anterior
  · rename_i hs hle
    exact Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac, rfl, rfl⟩)
  -- 3. el proponente no es el que toca
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac, by omega,
      val, by rw [hval, hnv'], by simpa using hpi, rfl, rfl⟩)))
  -- 4. la raiz del padre no coincide
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbt hb
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac,
      by omega, by rw [hpi', hval, hnv'], Or.inl ⟨hb.mp hbt, rfl, rfl⟩⟩)))
  -- 5. el hueco no entra en un `usize`: tampoco entra en el historial
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og hognone hog
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have e1 := NP3.uno_u64
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hgrande := hog.1
    clear hog
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inl ⟨hroot, by omega,
        ⟨g, l, by omega, hl, rfl⟩, rfl⟩)⟩)))
  -- 6. el largo del historial mas uno desborda: el hueco no entra
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 ho2none ho2
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.1
    have hum : (1073741824 : Nat) ≤ UScalar.max UScalarTy.Usize := by scalar_tac
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inl ⟨hroot, by omega,
        ⟨g, l, by omega, hl, rfl⟩, rfl⟩)⟩)))
  -- 7. el total desborda: el hueco no entra
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 t1 ho2s ho2 o3 ho3none ho3
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.2 t1 rfl
    have h3 := ho3.1
    have hum : (1073741824 : Nat) ≤ UScalar.max UScalarTy.Usize := by scalar_tac
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inl ⟨hroot, by omega,
        ⟨g, l, by omega, hl, rfl⟩, rfl⟩)⟩)))
  -- 8. el total pasa del limite del historial: el hueco no entra
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 t1 ho2s ho2 o3 tot ho3s hgt ho3
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.2 t1 rfl
    have h3 := ho3.2 tot rfl
    have hgt' : tipos.HISTORICAL_ROOTS_LIMIT.val < tot.val := by scalar_tac
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inl ⟨hroot, by omega,
        ⟨g, l, by omega, hl, rfl⟩, rfl⟩)⟩)))
  -- 9. acepta (padre del genesis): los dos checkpoints quedan anclados
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 t1 ho2s ho2 o3 tot ho3s hle ho3 hgen u hu hu2 rext hext
      cf1 a1 hcf1 tk htk v hv v1 hv1 v2 hv2 tf htf sl1 hsl1 br hbody hbr1 htriv
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.2 t1 rfl
    have h3 := ho3.2 tot rfl
    have hi := NP3.no_pasa_val _ _ hle
    have hitems : sl1.items = v2 := htf sl1 hsl1
    have hgval : g.val = block.slot.val - state.latest_block_header.slot.val - 1 := by
      omega
    rcases rext with ⟨r1, sb⟩
    cases r1 with
    | Err e =>
      have hx := hbr1.2 e rfl
      cases hx
    | Ok u' =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
        by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inr (Or.inr ⟨hroot, by omega, rfl,
          br, hbody, ?_⟩))⟩)))
      refine ⟨?_, ?_, ⟨u, by omega, ?_⟩⟩
      · unfold anclado
        rw [if_pos hgen]
      · show sl1.items.val = _
        rw [hitems, hv2, hv1, hv, htk, hdv, hgval]
        simp
      · unfold VC.FinTrasHeader
        rw [if_pos hgen]
        exact hext
  -- 10. la ventana no entra (padre del genesis): devuelve el error
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 t1 ho2s ho2 o3 tot ho3s hle ho3 hgen u hu hu2 rext hext
      cf1 residual hcf1 hbr1 res hres
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.2 t1 rfl
    have h3 := ho3.2 tot rfl
    have hi := NP3.no_pasa_val _ _ hle
    rcases rext with ⟨r1, sb⟩
    cases r1 with
    | Ok u' =>
      have hx := hbr1.1 u' rfl
      cases hx
    | Err e =>
      have hx := hbr1.2 e rfl
      injection hx with hx
      have hres' := hres e hx
      subst hres'
      have hsb : sb = state.justified_slots := VC.extend_to_slot_error _ _ _ _ _ hext
      subst hsb
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
        by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inr (Or.inl ⟨hroot, by omega,
          u, e, by omega, ?_, rfl, rfl⟩))⟩)))
      unfold VC.FinTrasHeader
      rw [if_pos hgen]
      exact hext
  -- 11. acepta (padre que no es el del genesis)
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 t1 ho2s ho2 o3 tot ho3s hle ho3 hgen u hu hu2 rext hext
      cf1 a1 hcf1 tk htk v hv v1 hv1 v2 hv2 tf htf sl1 hsl1 br hbody hbr1
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.2 t1 rfl
    have h3 := ho3.2 tot rfl
    have hi := NP3.no_pasa_val _ _ hle
    have hitems : sl1.items = v2 := htf sl1 hsl1
    have hgval : g.val = block.slot.val - state.latest_block_header.slot.val - 1 := by
      omega
    rcases rext with ⟨r1, sb⟩
    cases r1 with
    | Err e =>
      have hx := hbr1.2 e rfl
      cases hx
    | Ok u' =>
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
        by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inr (Or.inr ⟨hroot, by omega, rfl,
          br, hbody, ?_⟩))⟩)))
      refine ⟨?_, ?_, ⟨u, by omega, ?_⟩⟩
      · unfold anclado
        rw [if_neg hgen]
      · show sl1.items.val = _
        rw [hitems, hv2, hv1, hv, htk, hdv, hgval]
        simp
      · unfold VC.FinTrasHeader
        rw [if_neg hgen]
        exact hext
  -- 12. la ventana no entra (padre que no es el del genesis)
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb
      d hd hd2 g hg hg2 l hl
      og n2 hogs hog o2 t1 ho2s ho2 o3 tot ho3s hle ho3 hgen u hu hu2 rext hext
      cf1 residual hcf1 hbr1 res hres
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hlim := HC.limite_val
    have e1 := NP3.uno_u64
    have e1s := NP3.uno_usize
    have hmax := NP3.usize_max_grande
    have hps' := NP3.slot_mayor _ _ hps
    have hslot : block.slot = state.slot := UScalar.eq_of_val_eq (by simpa using hs)
    clear ho
    have hdv := hog.2 _ rfl
    clear hog
    have h2 := ho2.2 t1 rfl
    have h3 := ho3.2 tot rfl
    have hi := NP3.no_pasa_val _ _ hle
    rcases rext with ⟨r1, sb⟩
    cases r1 with
    | Ok u' =>
      have hx := hbr1.1 u' rfl
      cases hx
    | Err e =>
      have hx := hbr1.2 e rfl
      injection hx with hx
      have hres' := hres e hx
      subst hres'
      have hsb : sb = state.justified_slots := VC.extend_to_slot_error _ _ _ _ _ hext
      subst hsb
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, hslot, by omega,
        by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inr (Or.inl ⟨hroot, by omega,
          u, e, by omega, ?_, rfl, rfl⟩))⟩)))
      unfold VC.FinTrasHeader
      rw [if_neg hgen]
      exact hext
  -- 13. no hay validadores
  · rename_i hs hps n hn nv hnv o ho r hr cf res0 hcf hbr res hres
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize, hn]
    obtain ⟨hz, hres0⟩ := corta_es_sin_validadores block.slot nv o r res0 ho hr hbr
    have e := hres _ hres0
    subst e
    exact Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac, by omega, rfl, rfl⟩))
end

/-- `process_block_header`, exacta: lo que devuelve y el estado que deja son
    una de las siete ramas de `HeaderHizo`. -/
theorem process_block_header_exacta
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_block_header state block = ok (res, state')) :
    HeaderHizo state block res state' :=
  of_triple_mayThrow (header_exacta_spec state block) h

/-- Lo que `process_block_header` le pide al bloque, con `pr` la raiz del
    ultimo header del estado. -/
def HeaderAcepta (state : tipos.State) (block : tipos.Block) (pr : tipos.H256) : Prop :=
  block.slot = state.slot ∧
  state.latest_block_header.slot.val < block.slot.val ∧
  state.validators.items.val.length ≠ 0 ∧
  block.proposer_index.val = block.slot.val % state.validators.items.val.length ∧
  block.parent_root = pr ∧
  state.historical_block_hashes.items.val.length +
    (block.slot.val - state.latest_block_header.slot.val) ≤ 262144 ∧
  VentanaEntra state block

/-- `process_block_header` acepta EXACTAMENTE los bloques que cumplen las
    siete condiciones. La septima, que la ventana entre, es de dic 2026:
    antes, si no entraba, la funcion entraba en panico; ahora rechaza. -/
theorem process_block_header_acepta_iff
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (pr : tipos.H256)
    (hpr : tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
             state.latest_block_header = ok pr)
    (h : stf.process_block_header state block = ok (res, state')) :
    res = .Ok () ↔ HeaderAcepta state block pr := by
  have hh := process_block_header_exacta state state' block res h
  unfold HeaderHizo at hh
  unfold HeaderAcepta
  constructor
  · intro hok
    subst hok
    rcases hh with ⟨-, he, -⟩ | ⟨-, -, he, -⟩ | ⟨-, -, -, he, -⟩ |
      ⟨-, -, -, x, -, -, he, -⟩ | ⟨pr', hpr', h1, h2, h3, h4, hh⟩
    · cases he
    · cases he
    · cases he
    · cases he
    · have e : pr' = pr := by
        rw [hpr'] at hpr
        simpa using hpr
      subst e
      rcases hh with ⟨-, he, -⟩ | ⟨-, -, ⟨g, l, -, -, he⟩, -⟩ |
        ⟨-, -, u, e, -, -, he, -⟩ | ⟨h5, h6, -, br, hbr, hd⟩
      · cases he
      · cases he
      · cases he
      · obtain ⟨u, hu, hext⟩ := hd.2.2
        exact ⟨h1, h2, h3, h4, h5, h6, u, _, hu, hext⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, u', sb', hu', hext'⟩
    rcases hh with ⟨hne, -, -⟩ | ⟨-, hle, -, -⟩ | ⟨-, -, h0, -, -⟩ |
      ⟨-, -, -, x, hx, hpx, -, -⟩ | ⟨pr', hpr', -, -, -, -, hh⟩
    · exact absurd a1 hne
    · omega
    · exact absurd h0 a3
    · exact absurd (UScalar.eq_of_val_eq (by rw [a4, hx])) hpx
    · have e : pr' = pr := by
        rw [hpr'] at hpr
        simpa using hpr
      subst e
      rcases hh with ⟨hne, -, -⟩ | ⟨-, hgt, -, -⟩ | ⟨-, -, u, e, hu, hext, -, -⟩ |
        ⟨-, -, hok, -⟩
      · exact absurd a5 hne
      · omega
      · have huu : u = u' := UScalar.eq_of_val_eq (by omega)
        subst huu
        rw [hext] at hext'
        simp at hext'
      · exact hok

/-- Cuando acepta, el bloque cumple las siete condiciones y el estado que
    queda es el de `HeaderDeja`. -/
theorem process_block_header_deja
    (state state' : tipos.State) (block : tipos.Block)
    (h : stf.process_block_header state block = ok (.Ok (), state')) :
    ∃ pr br,
      tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
        state.latest_block_header = ok pr ∧
      tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root block.body = ok br ∧
      HeaderAcepta state block pr ∧ HeaderDeja state block pr br state' := by
  have hh := process_block_header_exacta state state' block _ h
  unfold HeaderHizo at hh
  rcases hh with ⟨-, he, -⟩ | ⟨-, -, he, -⟩ | ⟨-, -, -, he, -⟩ |
    ⟨-, -, -, x, -, -, he, -⟩ | ⟨pr, hpr, h1, h2, h3, h4, hh⟩
  · cases he
  · cases he
  · cases he
  · cases he
  · rcases hh with ⟨-, he, -⟩ | ⟨-, -, ⟨g, l, -, -, he⟩, -⟩ |
      ⟨-, -, u, e, -, -, he, -⟩ | ⟨h5, h6, -, br, hbr, hd⟩
    · cases he
    · cases he
    · cases he
    · obtain ⟨u, hu, hext⟩ := hd.2.2
      exact ⟨pr, br, hpr, hbr, ⟨h1, h2, h3, h4, h5, h6, u, _, hu, hext⟩, hd⟩

/-- Cuando rechaza, el estado queda como estaba, siempre. Hasta dic 2026
    habia una excepcion: si el hueco de slots no entraba en el historial, los
    dos checkpoints ya habian quedado anclados a la raiz del padre. Ahora el
    chequeo del hueco va antes del anclaje. -/
theorem process_block_header_rechaza
    (state state' : tipos.State) (block : tipos.Block) (e : stf.Error)
    (h : stf.process_block_header state block = ok (.Err e, state')) :
    state' = state := by
  have hh := process_block_header_exacta state state' block _ h
  unfold HeaderHizo at hh
  rcases hh with ⟨-, -, hs⟩ | ⟨-, -, -, hs⟩ | ⟨-, -, -, -, hs⟩ |
    ⟨-, -, -, x, -, -, -, hs⟩ | ⟨pr, hpr, -, -, -, -, hh⟩
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · rcases hh with ⟨-, -, hs⟩ | ⟨-, -, -, hs⟩ | ⟨-, -, u, e', -, -, -, hs⟩ |
      ⟨-, -, he, -⟩
    · exact hs
    · exact hs
    · exact hs
    · cases he

end HDR

/- ===========================================================================
   Teorema 39 — `process_attestations` entera: las vueltas que faltaban, el
   corte tras el primer error y las guardas

   El teorema 35 dice que hace una vuelta del lazo cuando el voto cuenta.
   Faltaban las demas vueltas, y un enunciado sobre la funcion entera.

   Que se prueba:

   - Las seis vueltas que faltaban, cada una como una igualdad sobre el
     cuerpo del lazo: `vuelta_fin` (no quedan attestations), `vuelta_ya_fallo`
     (ya habia un error: no hace nada), `vuelta_voto_descartado` (el voto no
     cuenta: no toca nada), `vuelta_voto_invalida` (`is_valid_vote` da un
     error: queda anotado), `vuelta_bits_vacios` y `vuelta_bit_fuera` (los
     otros dos errores). Con las dos del teorema 35, toda vuelta es una de
     ocho.
   - `lazo_tras_error`: una vez anotado un error, el resto del lazo no toca
     nada, cualquiera sea la cantidad de attestations que queden. Es lo que
     hace que el estado de un bloque rechazado sea el que dejaron las
     attestations anteriores a la que fallo.
   - `hay_raiz_cero_exacta`: responde `true` exactamente cuando la raiz cero
     esta entre las pendientes.
   - `process_attestations_exacta`: lo que devuelve la funcion entera y el
     estado que deja son una de las ramas de `AttHizo`. Cuatro rechazos antes
     de mirar un voto, cada uno con su condicion exacta y con el estado sin
     tocar: demasiados datos distintos, sin validadores, la lista plana de
     votos de otro largo, una raiz pendiente en cero. Y despues el lazo: si
     anoto un error, se devuelve ese error y el estado es el del lazo, sin
     serializar; si no, se serializa.

   Como. Las vueltas salen desplegando el cuerpo y con un `simp` con las
   ecuaciones de cada paso, igual que la del teorema 35. `lazo_tras_error`
   es por induccion fuerte sobre lo que queda del rango, con `loop.eq_1`.
   La funcion entera, con `mvcgen` y un lema por paso que repite lo que el
   paso devolvio.

   Lo que NO esta: el lazo entra como lo que devuelve: no hay una funcion de
   especificacion que diga el estado final a partir de la lista de
   attestations. Esa sigue siendo la meta de fondo. La cantidad de datos
   distintos y el mapa del que parte el lazo entran aca como lo que
   devuelven `contar_datos_distintos` y `construir_mapa_de_votos`; que son,
   esta en los teoremas 40 y 41.
   =========================================================================== -/

namespace CMP
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX FIN SER VOT

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- El `next` de un rango de `usize` devuelve siempre, y que devuelve. -/
theorem rango_next_devuelve (i e : Std.Usize) :
    ∃ o it1,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e } = ok (o, it1) ∧
      ((o = none ∧ e.val ≤ i.val) ∨
       (o = some i ∧ i.val < e.val ∧ it1.«end» = e ∧ it1.start.val = i.val + 1)) := by
  have hs : ⦃ ⌜ True ⌝ ⦄
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e }
      ⦃ ⇓ r => ⌜ (r.1 = none ∧ e.val ≤ i.val) ∨
          (r.1 = some i ∧ i.val < e.val ∧ r.2.«end» = e ∧ r.2.start.val = i.val + 1) ⌝ ⦄ :=
    Hax.IteratorRange_next_spec_usize i e
      (fun hlt s hs => Or.inr ⟨rfl, hlt, rfl, hs⟩) (fun hge => Or.inl ⟨rfl, hge⟩)
  obtain ⟨r, hr, hp⟩ := of_triple_total hs
  exact ⟨r.1, r.2, hr, hp⟩

/- ====================================================================
   Las vueltas del lazo de attestations que faltaban.
   ==================================================================== -/

/-- Se terminaron las attestations: el lazo devuelve lo que tenia. -/
theorem vuelta_fin
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap : Std.U64) (j : mapa.MapaVotos) (fallo : core.option.Option stf.Error)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (none, iter1)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j fallo =
      ok (done (state, ap, j, fallo)) := by
  unfold stf.process_attestations_loop.body
  simp [hnext]

/-- Ya hubo un error: la vuelta no hace nada. -/
theorem vuelta_ya_fallo
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap : Std.U64) (j : mapa.MapaVotos) (idx : Std.Usize) (e : stf.Error)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j (some e) =
      ok (cont (iter1, state, ap, j, some e)) := by
  unfold stf.process_attestations_loop.body
  simp [hnext, core.option.Option.is_none, core.option.Option.is_some]

/-- El voto no cuenta: la vuelta no toca nada. -/
theorem vuelta_voto_descartado
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap : Std.U64) (j : mapa.MapaVotos) (idx b1 : Std.Usize)
    (datos : tipos.AttestationData)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1))
    (hdatos : stf.dato_en atts idx = ok datos)
    (hbits : stf.bits_en_uno_en atts idx = ok b1)
    (hv : stf.is_valid_vote state datos = ok (.Ok false)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      ok (cont (iter1, state, ap, j, none)) := by
  unfold stf.process_attestations_loop.body
  simp [hnext, hdatos, hbits, hv, core.option.Option.is_none, core.option.Option.is_some]

/-- `is_valid_vote` devuelve un error: queda anotado, y nada mas cambia. -/
theorem vuelta_voto_invalida
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap : Std.U64) (j : mapa.MapaVotos) (idx b1 : Std.Usize)
    (datos : tipos.AttestationData) (e : stf.Error)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1))
    (hdatos : stf.dato_en atts idx = ok datos)
    (hbits : stf.bits_en_uno_en atts idx = ok b1)
    (hv : stf.is_valid_vote state datos = ok (.Err e)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      ok (cont (iter1, state, ap, j, some e)) := by
  unfold stf.process_attestations_loop.body
  simp [hnext, hdatos, hbits, hv, core.option.Option.is_none, core.option.Option.is_some]

/-- El voto cuenta pero no trae ningun participante: es un error. -/
theorem vuelta_bits_vacios
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap : Std.U64) (j : mapa.MapaVotos) (idx : Std.Usize)
    (datos : tipos.AttestationData)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1))
    (hdatos : stf.dato_en atts idx = ok datos)
    (hbits : stf.bits_en_uno_en atts idx = ok 0#usize)
    (hv : stf.is_valid_vote state datos = ok (.Ok true)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      ok (cont (iter1, state, ap, j, some .EmptyAggregationBits)) := by
  unfold stf.process_attestations_loop.body
  simp [hnext, hdatos, hbits, hv, core.option.Option.is_none, core.option.Option.is_some]

/-- El voto cuenta pero trae un bit mas alla de los validadores: es un error,
    y dice cual es el primero. -/
theorem vuelta_bit_fuera
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (iter iter1 : core.ops.range.Range Std.Usize) (state : tipos.State)
    (ap : Std.U64) (j : mapa.MapaVotos) (idx b1 index : Std.Usize)
    (datos : tipos.AttestationData)
    (hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
               core.Usize.Insts.CoreIterRangeStep iter = ok (some idx, iter1))
    (hdatos : stf.dato_en atts idx = ok datos)
    (hbits : stf.bits_en_uno_en atts idx = ok b1) (hb1 : b1 ≠ 0#usize)
    (hv : stf.is_valid_vote state datos = ok (.Ok true))
    (hfuera : stf.primer_bit_fuera_de_rango atts idx vc = ok (some index)) :
    stf.process_attestations_loop.body atts vc rts iter state ap j none =
      ok (cont (iter1, state, ap, j, some (.AggregationBitsOutOfBounds index vc))) := by
  unfold stf.process_attestations_loop.body
  simp [hnext, hdatos, hbits, hb1, hv, hfuera, core.option.Option.is_none,
    core.option.Option.is_some]

/- ====================================================================
   El primer error corta: de ahi en mas el lazo no toca nada.
   ==================================================================== -/

theorem lazo_tras_error
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (state : tipos.State) (ap : Std.U64) (j : mapa.MapaVotos) (e : stf.Error) :
    ∀ (n : ℕ) (a b : Std.Usize), b.val - a.val = n →
      stf.process_attestations_loop { start := a, «end» := b } state atts vc ap j rts
        (some e) = ok (state, ap, j, some e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn
    obtain ⟨o, it1, hnext, hcasos⟩ := rango_next_devuelve a b
    unfold stf.process_attestations_loop
    rw [loop.eq_1]
    rcases hcasos with ⟨rfl, hle⟩ | ⟨rfl, hlt, hend, hst⟩
    · have hb := vuelta_fin atts vc rts _ it1 state ap j (some e) hnext
      simp only [hb]
    · have hb := vuelta_ya_fallo atts vc rts _ it1 state ap j a e hnext
      simp only [hb]
      obtain ⟨a', b'⟩ := it1
      simp only at hend hst
      subst hend
      have hrec := ih (b'.val - a'.val) (by omega) a' b' rfl
      unfold stf.process_attestations_loop at hrec
      exact hrec

/- ====================================================================
   `hay_raiz_cero`, exacta.
   ==================================================================== -/

section
attribute [local spec] RZ.raiz_just_contenido EX.h256_eq_exacta_spec ssz_len_total

theorem hay_raiz_cero_loop_exacta (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_raiz_cero_loop roots false 0#usize
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r = true ↔ tipos.H256.ZERO ∈ roots.items.val ⌝) ⦄ := by
  unfold stf.hay_raiz_cero_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Bool × Std.Usize =>
       (x.1 = true → tipos.H256.ZERO ∈ roots.items.val) ∧
       (x.1 = false → ∀ p, p < x.2.val → roots.items.val[p]? ≠ some tipos.H256.ZERO))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨?_, ?_⟩
    · intro h
      cases h
    · intro _ p hp
      simp at hp
  · intro x hinv
    obtain ⟨hay, i⟩ := x
    obtain ⟨h1, h2⟩ := hinv
    simp only at h1 h2
    unfold stf.hay_raiz_cero_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. ya habia una: corta
    · rename_i hh
      show (true = true ↔ tipos.H256.ZERO ∈ roots.items.val)
      exact ⟨fun _ => h1 hh, fun _ => rfl⟩
    -- 2. la raiz del lugar `i` es cero
    · rename_i hhf n hlt hn r hr b hb hbt i2 hi2
      have e := ORD.leido roots.items.val i.val r (by scalar_tac) hr
      rw [hb.mp hbt] at e
      exact List.mem_of_getElem? e
    -- 3. no lo es: hasta `i` inclusive no hay ninguna
    · rename_i hhf n hlt hn r hr b hb hbf i2 hi2
      intro p hp
      by_cases hpi : p < i.val
      · exact h2 (by simpa using hhf) p hpi
      · have e : p = i.val := by scalar_tac
        subst e
        have el := ORD.leido roots.items.val i.val r (by scalar_tac) hr
        rw [el]
        intro h
        exact hbf (hb.mpr (Option.some.inj h))
    -- 4. se recorrieron todas sin encontrar ninguna
    · rename_i hhf n hge hn
      show (false = true ↔ tipos.H256.ZERO ∈ roots.items.val)
      constructor
      · intro h
        cases h
      · intro hmem
        exfalso
        obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hmem
        have hpl := (List.getElem?_eq_some_iff.mp hp).1
        exact h2 (by simpa using hhf) p (by scalar_tac) hp
end

/-- `hay_raiz_cero`, exacta: responde `true` exactamente cuando la raiz cero
    esta entre las pendientes. -/
theorem hay_raiz_cero_exacta (roots : ssz.SszList tipos.H256 262144#usize) (r : Bool)
    (h : stf.hay_raiz_cero roots = ok r) :
    r = true ↔ tipos.H256.ZERO ∈ roots.items.val := by
  unfold stf.hay_raiz_cero at h
  exact of_triple_mayThrow (hay_raiz_cero_loop_exacta roots) h

/- ====================================================================
   `process_attestations`, la funcion entera.
   ==================================================================== -/

theorem max_att_val : tipos.MAX_ATTESTATIONS_DATA.val = 8 := by
  first
    | (simp [tipos.MAX_ATTESTATIONS_DATA]; done)
    | (unfold tipos.MAX_ATTESTATIONS_DATA; rfl)
    | scalar_tac

theorem contar_refleja (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.contar_datos_distintos atts
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.contar_datos_distintos atts = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem construir_mapa_refleja (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.construir_mapa_de_votos st vc = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem construir_rts_refleja (st : tipos.State) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_root_to_slot st
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.construir_root_to_slot st = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem lazo_refleja (it : core.ops.range.Range Std.Usize) (st : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (ap : Std.U64) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (fl : core.option.Option stf.Error) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations_loop it st atts vc ap j rts fl
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ stf.process_attestations_loop it st atts vc ap j rts fl = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

theorem serialize_refleja (st : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow (fun r => ⌜ stf.serialize_justifications st j vc = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ h => h)

/-- Todo lo que puede hacer `process_attestations`, rama por rama, en el
    orden en que chequea: cuatro rechazos antes de mirar un solo voto, y
    despues el lazo, que o bien anota un error o bien termina y se
    serializa. -/
def AttHizo (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error) (st' : tipos.State) : Prop :=
  ∃ dist : Std.Usize, stf.contar_datos_distintos atts = ok dist ∧
  ((8 < dist.val ∧
      res = .Err (.TooManyAttestationData dist tipos.MAX_ATTESTATIONS_DATA) ∧
      st' = state) ∨
   (dist.val ≤ 8 ∧ state.validators.items.val.length = 0 ∧
      res = .Err .NoValidators ∧ st' = state) ∨
   (dist.val ≤ 8 ∧ state.validators.items.val.length ≠ 0 ∧
      state.justifications_validators.bits.val.length ≠
        state.justifications_roots.items.val.length *
          state.validators.items.val.length ∧
      (∃ ex ac : Std.Usize,
         ex.val = state.justifications_roots.items.val.length *
           state.validators.items.val.length ∧
         ac.val = state.justifications_validators.bits.val.length ∧
         res = .Err (.JustificationVotesLengthMismatch ex ac)) ∧
      st' = state) ∨
   (dist.val ≤ 8 ∧ state.validators.items.val.length ≠ 0 ∧
      state.justifications_validators.bits.val.length =
        state.justifications_roots.items.val.length *
          state.validators.items.val.length ∧
      tipos.H256.ZERO ∈ state.justifications_roots.items.val ∧
      res = .Err .ZeroHashInJustificationRoots ∧ st' = state) ∨
   (dist.val ≤ 8 ∧ state.validators.items.val.length ≠ 0 ∧
      state.justifications_validators.bits.val.length =
        state.justifications_roots.items.val.length *
          state.validators.items.val.length ∧
      tipos.H256.ZERO ∉ state.justifications_roots.items.val ∧
      ∃ (vc : Std.Usize) (j0 : mapa.MapaVotos)
        (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
                 std.hash.random.RandomState alloc.alloc.Global)
        (i1 : Std.Usize) (r : Acc),
        vc.val = state.validators.items.val.length ∧
        stf.construir_mapa_de_votos state vc = ok j0 ∧
        stf.construir_root_to_slot state = ok rts ∧
        i1.val = atts.items.val.length ∧
        stf.process_attestations_loop { start := 0#usize, «end» := i1 } state atts vc
          0#u64 j0 rts none = ok r ∧
        ((∃ e, r.2.2.2 = some e ∧ res = .Err e ∧ st' = r.1) ∨
         (r.2.2.2 = none ∧ res = .Ok () ∧
            stf.serialize_justifications r.1 r.2.2.1 vc = ok st'))))

section
attribute [local spec] timer_spec contar_refleja HC.ssz_len_modelo_spec JS.bl_len_spec
  hay_raiz_cero_loop_exacta construir_mapa_refleja construir_rts_refleja lazo_refleja
  serialize_refleja inc_procesadas_spec

theorem process_attestations_exacta_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ AttHizo state atts r.1 r.2 ⌝) ⦄ := by
  have hmax := max_att_val
  unfold stf.process_attestations
  hax_mvcgen
  -- 1. demasiados datos distintos
  · rename_i tg dist hgt hdist
    exact ⟨dist, hdist, Or.inl ⟨by scalar_tac, rfl, rfl⟩⟩
  -- 2. no hay validadores
  · rename_i tg dist hle hdist n hz hn
    have hz' : n.val = 0 := by
      rw [hz]
      simp
    exact ⟨dist, hdist, Or.inr (Or.inl ⟨by scalar_tac, by omega, rfl, rfl⟩)⟩
  -- 3. la lista plana de votos no mide lo que tiene que medir
  · rename_i tg dist hle hdist n hnz hn nr hnr ex hex ac hne hac
    have hnz' : n.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
    have hne' : ac ≠ ex := by simpa using hne
    have hval : ac.val ≠ ex.val := fun h => hne' (UScalar.eq_of_val_eq h)
    refine ⟨dist, hdist, Or.inr (Or.inr (Or.inl ⟨by scalar_tac, by omega, ?_,
      ⟨ex, ac, by rw [hex, hnr, hn], hac, rfl⟩, rfl⟩))⟩
    rw [← hac, ← hnr, ← hn, ← hex]
    exact hval
  -- 4. hay una raiz pendiente en cero
  · rename_i tg dist hle hdist n hnz hn nr hnr ex hex ac heq hac b hbt hb
    have hnz' : n.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
    have heq' : ac.val = ex.val := by simpa using heq
    exact ⟨dist, hdist, Or.inr (Or.inr (Or.inr (Or.inl ⟨by scalar_tac, by omega,
      by rw [← hac, heq', hex, hnr, hn], hb.mp hbt, rfl, rfl⟩)))⟩
  -- 5. el lazo termino sin error: se serializa
  · rename_i tg dist hle hdist n hnz hn nr hnr ex hex ac heq hac b hbf hb j0 hj0 rts hrts
      i1 hi1 r hfl hloop st2 hser u
    have hnz' : n.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
    have heq' : ac.val = ex.val := by simpa using heq
    exact ⟨dist, hdist, Or.inr (Or.inr (Or.inr (Or.inr ⟨by scalar_tac, by omega,
      by rw [← hac, heq', hex, hnr, hn], fun h => hbf (hb.mpr h),
      n, j0, rts, i1, r, hn, hj0, hrts, hi1, hloop, Or.inr ⟨hfl, rfl, hser⟩⟩)))⟩
  -- 6. el lazo anoto un error: se devuelve, sin serializar
  · rename_i tg dist hle hdist n hnz hn nr hnr ex hex ac heq hac b hbf hb j0 hj0 rts hrts
      i1 hi1 r e hfl hloop
    have hnz' : n.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
    have heq' : ac.val = ex.val := by simpa using heq
    exact ⟨dist, hdist, Or.inr (Or.inr (Or.inr (Or.inr ⟨by scalar_tac, by omega,
      by rw [← hac, heq', hex, hnr, hn], fun h => hbf (hb.mpr h),
      n, j0, rts, i1, r, hn, hj0, hrts, hi1, hloop, Or.inl ⟨e, hfl, rfl, rfl⟩⟩)))⟩
end

/-- `process_attestations`, exacta: lo que devuelve y el estado que deja son
    una de las ramas de `AttHizo`. -/
theorem process_attestations_exacta (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, state')) :
    AttHizo state atts res state' :=
  of_triple_mayThrow (process_attestations_exacta_spec state atts) h

end CMP

/- ===========================================================================
   Teorema 40 — cuantos datos distintos trae el bloque

   El teorema 39 dice que `process_attestations` rechaza con
   `TooManyAttestationData` cuando lo que devuelve `contar_datos_distintos`
   pasa de 8. Faltaba que es ese numero.

   Que se prueba:

   - `attdata_eq_iff`: la igualdad traducida de `AttestationData` es la
     igualdad. Compara el slot y los tres checkpoints, y cada checkpoint su
     slot y su raiz.
   - `dato_es_exacta` y `dato_visto_exacta`: la busqueda entre los datos ya
     vistos responde `true` exactamente cuando el dato esta.
   - `contar_datos_exacta`: hay una lista sin repetidos que tiene
     exactamente los datos de las attestations del bloque, y lo que la
     funcion devuelve es su largo.
   - `contar_datos_cualquiera`: y es el largo de CUALQUIER lista sin
     repetidos con exactamente esos datos. O sea: la cantidad de datos
     distintos, sin que importe como se la cuente.

   Como. El lazo lleva la lista de los datos ya vistos. El invariante dice
   que no tiene repetidos y que sus elementos son los de las primeras `i`
   attestations. El segundo enunciado sale del primero porque dos listas sin
   repetidos con los mismos elementos son permutacion una de la otra.

   Lo que NO esta: que la funcion siempre devuelve (eso es el teorema de
   ausencia de panico). Y el numero esta dicho como el largo de una lista
   sin repetidos, no con una funcion que cuente.
   =========================================================================== -/

namespace DAT
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- La igualdad traducida de `Checkpoint` es la igualdad. -/
theorem checkpoint_eq_iff (a b : tipos.Checkpoint) (r : Bool)
    (h : tipos.Checkpoint.Insts.CoreCmpPartialEqCheckpoint.eq a b = ok r) :
    r = true ↔ a = b := by
  unfold tipos.Checkpoint.Insts.CoreCmpPartialEqCheckpoint.eq at h
  by_cases hs : a.slot = b.slot
  · rw [if_pos hs] at h
    have e := RZ.h256_eq_iff a.root b.root r h
    rw [e]
    constructor
    · intro hr
      cases a
      cases b
      simp_all
    · intro hab
      rw [hab]
  · rw [if_neg hs] at h
    simp only [RustM.ok.injEq] at h
    subst h
    constructor
    · intro hf
      cases hf
    · intro hab
      exact absurd (by rw [hab]) hs

/-- La igualdad traducida de `AttestationData` es la igualdad. -/
theorem attdata_eq_iff (a b : tipos.AttestationData) (r : Bool)
    (h : tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq a b = ok r) :
    r = true ↔ a = b := by
  unfold tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq at h
  by_cases hs : a.slot = b.slot
  · rw [if_pos hs] at h
    obtain ⟨b1, hb1, h⟩ := bind_da_ok h
    have e1 := checkpoint_eq_iff a.head b.head b1 hb1
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, RustM.ok.injEq] at h
      subst h
      constructor
      · intro hf
        cases hf
      · intro hab
        have hx := e1.mpr (by rw [hab])
        cases hx
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b2, hb2, h⟩ := bind_da_ok h
      have e2 := checkpoint_eq_iff a.target b.target b2 hb2
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, RustM.ok.injEq] at h
        subst h
        constructor
        · intro hf
          cases hf
        · intro hab
          have hx := e2.mpr (by rw [hab])
          cases hx
      | true =>
        simp only [↓reduceIte] at h
        have e3 := checkpoint_eq_iff a.source b.source r h
        have h1 : a.head = b.head := e1.mp rfl
        have h2 : a.target = b.target := e2.mp rfl
        rw [e3]
        constructor
        · intro h3
          cases a
          cases b
          simp_all
        · intro hab
          rw [hab]
  · rw [if_neg hs] at h
    simp only [RustM.ok.injEq] at h
    subst h
    constructor
    · intro hf
      cases hf
    · intro hab
      exact absurd (by rw [hab]) hs

/-- `dato_es`, como funcion de lo que hay en la posicion. -/
theorem dato_es_eq (v : alloc.vec.Vec tipos.AttestationData) (j : Std.Usize)
    (d : tipos.AttestationData) :
    stf.dato_es v j d =
      (match v.val[j.val]? with
       | none => ok false
       | some b => tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq b d) := by
  obtain ⟨s, hs, hv⟩ := vec_deref_eq v
  unfold stf.dato_es
  rw [bind_de_ok hs, bind_de_ok (slice_get_eq s j), hv]
  cases v.val[j.val]? <;> rfl

theorem dato_es_exacta (v : alloc.vec.Vec tipos.AttestationData) (j : Std.Usize)
    (d : tipos.AttestationData) (r : Bool) (h : stf.dato_es v j d = ok r) :
    r = true ↔ v.val[j.val]? = some d := by
  rw [dato_es_eq] at h
  cases hc : v.val[j.val]? with
  | none =>
    rw [hc] at h
    have h' : (ok false : RustM Bool) = ok r := h
    simp only [RustM.ok.injEq] at h'
    subst h'
    simp
  | some b =>
    rw [hc] at h
    have h' : tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq b d = ok r := h
    rw [attdata_eq_iff b d r h']
    simp

theorem dato_es_exacta_spec (v : alloc.vec.Vec tipos.AttestationData) (j : Std.Usize)
    (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_es v j d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ v.val[j.val]? = some d ⌝) ⦄ :=
  triple_mayThrow_of (fun r h => dato_es_exacta v j d r h)

section
attribute [local spec] vec_len_total dato_es_exacta_spec

theorem dato_visto_loop_exacta (v : alloc.vec.Vec tipos.AttestationData)
    (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_visto_loop v d false 0#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ d ∈ v.val ⌝) ⦄ := by
  unfold stf.dato_visto_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Bool × Std.Usize =>
       (x.1 = true → d ∈ v.val) ∧
       (x.1 = false → ∀ p, p < x.2.val → v.val[p]? ≠ some d))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨?_, ?_⟩
    · intro h
      cases h
    · intro _ p hp
      simp at hp
  · intro x hinv
    obtain ⟨esta, j⟩ := x
    obtain ⟨h1, h2⟩ := hinv
    simp only at h1 h2
    unfold stf.dato_visto_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. ya lo habia encontrado: corta
    · rename_i hh
      show (true = true ↔ d ∈ v.val)
      exact ⟨fun _ => h1 hh, fun _ => rfl⟩
    -- 2. el dato del lugar `j` es el buscado
    · rename_i hhf n hlt hn b hb hbt j2 hj2
      exact List.mem_of_getElem? (hb.mp hbt)
    -- 3. no lo es
    · rename_i hhf n hlt hn b hb hbf j2 hj2
      intro p hp
      by_cases hpi : p < j.val
      · exact h2 (by simpa using hhf) p hpi
      · have e : p = j.val := by scalar_tac
        subst e
        exact fun h => hbf (hb.mpr h)
    -- 4. se recorrieron todos sin encontrarlo
    · rename_i hhf n hge hn
      show (false = true ↔ d ∈ v.val)
      constructor
      · intro h
        cases h
      · intro hmem
        exfalso
        obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hmem
        have hpl := (List.getElem?_eq_some_iff.mp hp).1
        exact h2 (by simpa using hhf) p (by scalar_tac) hp
end

/-- `dato_visto`, exacta: responde `true` exactamente cuando el dato esta
    en la lista. -/
theorem dato_visto_exacta (v : alloc.vec.Vec tipos.AttestationData)
    (d : tipos.AttestationData) (r : Bool) (h : stf.dato_visto v d = ok r) :
    r = true ↔ d ∈ v.val := by
  unfold stf.dato_visto at h
  exact of_triple_mayThrow (dato_visto_loop_exacta v d) h

/-- Los datos de las attestations del bloque, en orden. -/
def datosDe (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    List tipos.AttestationData :=
  atts.items.val.map (·.data)

section
attribute [local spec] ssz_get_total attdata_default_total

theorem dato_en_contenido (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_en atts i
    ⦃ ⇓ r => ⌜ ∀ a, atts.items.val[i.val]? = some a → r = a.data ⌝ ⦄ := by
  unfold stf.dato_en
  hax_mvcgen
  all_goals simp_all
end

section
attribute [local spec] dato_en_contenido dato_visto_loop_exacta MV.push_largo_spec

theorem contar_loop_exacta (n : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (v0 : alloc.vec.Vec tipos.AttestationData) (hv0 : v0.val = [])
    (hn : n.val ≤ atts.items.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    stf.contar_buscando_loop { start := 0#usize, «end» := n } atts v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.Nodup ∧ ∀ d, d ∈ r.val ↔ d ∈ (datosDe atts).take n.val ⌝) ⦄ := by
  unfold stf.contar_buscando_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) ×
              (alloc.vec.Vec tipos.AttestationData) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧ x.2.val.Nodup ∧
       ∀ d, d ∈ x.2.val ↔ d ∈ (datosDe atts).take x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, by simp [hv0], ?_⟩
    intro d
    simp [hv0]
  · intro x hinv
    obtain ⟨iter, vistos⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hnd, hmem⟩ := hinv
    simp only at hend hle hnd hmem
    subst hend
    unfold stf.contar_buscando_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. el dato ya estaba entre los vistos
    · rename_i hlt s hs dato hdato b hbt hb
      have hi : desde.val < atts.items.val.length := by omega
      have ha := List.getElem?_eq_getElem hi
      have ed := hdato _ ha
      have hget : (datosDe atts)[desde.val]? = some dato := by
        unfold datosDe
        rw [List.getElem?_map, ha, ed]
        rfl
      refine ⟨by omega, hnd, ?_⟩
      intro d'
      rw [hs, List.take_add_one, hget]
      constructor
      · intro h
        exact List.mem_append_left _ ((hmem d').mp h)
      · intro h
        rcases List.mem_append.mp h with h | h
        · exact (hmem d').mpr h
        · have e : d' = dato := by simpa using h
          rw [e]
          exact hb.mp hbt
    -- 2. es nuevo: se agrega
    · rename_i hlt s hs dato hdato b hbf hb v1 hv1
      have hi : desde.val < atts.items.val.length := by omega
      have ha := List.getElem?_eq_getElem hi
      have ed := hdato _ ha
      have hget : (datosDe atts)[desde.val]? = some dato := by
        unfold datosDe
        rw [List.getElem?_map, ha, ed]
        rfl
      have hno : dato ∉ vistos.val := fun h => hbf (hb.mpr h)
      refine ⟨by omega, ?_, ?_⟩
      · rw [hv1]
        refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        have e : y = dato := by simpa using hy
        rw [e]
        intro hxy
        exact hno (hxy ▸ hx)
      · intro d'
        rw [hv1, hs, List.take_add_one, hget]
        constructor
        · intro h
          rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ ((hmem d').mp h)
          · exact List.mem_append_right _ (by simpa using h)
        · intro h
          rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ ((hmem d').mpr h)
          · exact List.mem_append_right _ (by simpa using h)
    -- 3. se recorrieron todas las attestations
    · rename_i hge
      show vistos.val.Nodup ∧ ∀ d, d ∈ vistos.val ↔ d ∈ (datosDe atts).take hasta.val
      have he : hasta.val = desde.val := by omega
      rw [he]
      exact ⟨hnd, hmem⟩
end

/-- `contar_buscando`, exacta: devuelve la cantidad de datos distintos del
    bloque. Dicho sin contar: hay una lista sin repetidos con exactamente
    los datos del bloque, y lo que devuelve es su largo. -/
theorem contar_buscando_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (c : Std.Usize)
    (h : stf.contar_buscando atts = ok c) :
    ∃ vistos : List tipos.AttestationData,
      vistos.Nodup ∧ (∀ d, d ∈ vistos ↔ d ∈ datosDe atts) ∧ c.val = vistos.length := by
  unfold stf.contar_buscando at h
  obtain ⟨v0, hv0, h⟩ := bind_da_ok h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  obtain ⟨v1, hv1, h⟩ := bind_da_ok h
  have e0 : v0.val = [] :=
    List.eq_nil_of_length_eq_zero (NP4.de_total (vec_new_total _) hv0)
  have en : n.val = atts.items.val.length := NP4.de_total (ssz_len_total atts) hn
  obtain ⟨hnd, hmem⟩ := of_triple_mayThrow (contar_loop_exacta n atts v0 e0 (by omega)) hv1
  have ec : c.val = v1.val.length := NP4.de_total (vec_len_total v1) h
  refine ⟨v1.val, hnd, ?_, ec⟩
  intro d
  rw [hmem d, en]
  have hl : (datosDe atts).length = atts.items.val.length := by simp [datosDe]
  rw [List.take_of_length_le (by omega)]

/- ---------------------------------------------------------------------------
   Teorema 69, segunda parte: contar ordenando da el mismo numero

   `contar_datos_distintos` cuenta por dos caminos (ver la primera parte,
   junto al teorema 19). Aca se prueba que por los dos devuelve lo que dice
   el teorema 40: el largo de una lista sin repetidos con exactamente los
   datos del bloque. El enunciado de `contar_datos_exacta` es el de antes,
   palabra por palabra; lo que cambio es la funcion.

   Como. Si el chequeo del orden dijo que si, recorridos en ese orden cada
   dato va despues del anterior o es igual (`dato_antes_da` lleva la
   respuesta de `dato_antes` a un orden `DatoAntes` que es transitivo y en
   el que nada va antes que si mismo, `datoAntes_estricto`). Con eso dos
   datos iguales no pueden estar separados por uno distinto, y las corridas
   son los datos distintos (`corridas_nodup`). El orden `DatoAntes` no
   aparece en ningun enunciado final: es un paso de la prueba.
   --------------------------------------------------------------------------- -/

/-- La desigualdad traducida de `AttestationData` es la desigualdad. -/
theorem ne_attdata_exacta (a b : tipos.AttestationData) (r : Bool)
    (h : core.cmp.PartialEq.ne.default
           tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a b = ok r) :
    r = true ↔ a ≠ b := by
  unfold core.cmp.PartialEq.ne.default at h
  have h' : (do let e ← tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData.eq a b
                ok (decide (e = false))) = ok r := h
  obtain ⟨e, he, h2⟩ := bind_da_ok h'
  have hiff := attdata_eq_iff a b e he
  simp only [RustM.ok.injEq] at h2
  subst h2
  constructor
  · intro hd hab
    have ht : e = true := hiff.mpr hab
    simp [ht] at hd
  · intro hne
    cases e with
    | false => simp
    | true => exact absurd (hiff.mp rfl) hne

theorem ne_attdata_exacta_spec (a b : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialEq.ne.default
      tipos.AttestationData.Insts.CoreCmpPartialEqAttestationData a b
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ a ≠ b ⌝) ⦄ :=
  triple_mayThrow_of (fun r h => ne_attdata_exacta a b r h)

/- El orden con el que se ordenan los datos. No aparece en el enunciado de
   `contar_datos_exacta`: es un paso de la prueba. Lo unico que se usa de el
   es que es transitivo y que ningun dato va antes que si mismo. -/

/-- Comparar primero por `f` con `r`, y si empata por `T`. -/
def Lex {D α : Type} (f : D → α) (r : α → α → Prop) (T : D → D → Prop) (a b : D) :
    Prop :=
  r (f a) (f b) ∨ (f a = f b ∧ T a b)

/-- Transitiva y sin que nada vaya antes que si mismo. -/
def Estricto {D : Type} (T : D → D → Prop) : Prop :=
  (∀ a b c, T a b → T b c → T a c) ∧ ∀ a, ¬ T a a

theorem lex_estricto {D α : Type} (f : D → α) (r : α → α → Prop) (T : D → D → Prop)
    (hr : Estricto r) (hT : Estricto T) : Estricto (Lex f r T) := by
  refine ⟨?_, ?_⟩
  · intro a b c h1 h2
    rcases h1 with h1 | ⟨e1, t1⟩
    · rcases h2 with h2 | ⟨e2, t2⟩
      · exact Or.inl (hr.1 _ _ _ h1 h2)
      · exact Or.inl (e2 ▸ h1)
    · rcases h2 with h2 | ⟨e2, t2⟩
      · exact Or.inl (e1 ▸ h2)
      · exact Or.inr ⟨e1.trans e2, hT.1 _ _ _ t1 t2⟩
  · intro a h
    rcases h with h | ⟨-, t⟩
    · exact hr.2 _ h
    · exact hT.2 _ t

theorem nat_estricto : Estricto (fun a b : Nat => a < b) :=
  ⟨fun _ _ _ h1 h2 => Nat.lt_trans h1 h2, fun a => Nat.lt_irrefl a⟩

theorem menor_estricto : Estricto ORD.Menor :=
  ⟨fun _ _ _ h1 h2 => RZ.menor_trans h1 h2, fun a => RZ.menor_irrefl a⟩

/-- El orden de los datos: por slot, despues por los slots de `head`,
    `target` y `source`, y despues por sus raices. -/
def DatoAntes : tipos.AttestationData → tipos.AttestationData → Prop :=
  Lex (fun d => d.slot.val) (fun a b : Nat => a < b)
  (Lex (fun d => d.head.slot.val) (fun a b : Nat => a < b)
  (Lex (fun d => d.target.slot.val) (fun a b : Nat => a < b)
  (Lex (fun d => d.source.slot.val) (fun a b : Nat => a < b)
  (Lex (fun d => d.head.root) ORD.Menor
  (Lex (fun d => d.target.root) ORD.Menor
  (fun a b => ORD.Menor a.source.root b.source.root))))))

theorem datoAntes_estricto : Estricto DatoAntes :=
  lex_estricto _ _ _ nat_estricto
  (lex_estricto _ _ _ nat_estricto
  (lex_estricto _ _ _ nat_estricto
  (lex_estricto _ _ _ nat_estricto
  (lex_estricto _ _ _ menor_estricto
  (lex_estricto _ _ _ menor_estricto
  ⟨fun _ _ _ h1 h2 => RZ.menor_trans h1 h2, fun _ => RZ.menor_irrefl _⟩)))))

/-- Si `dato_antes` dice que si, el primero va antes en ese orden. -/
theorem dato_antes_da (a b : tipos.AttestationData)
    (h : stf.dato_antes a b = ok true) : DatoAntes a b := by
  unfold stf.dato_antes at h
  simp only [DatoAntes, Lex]
  by_cases c1 : a.slot = b.slot
  · rw [if_neg (by simp [c1])] at h
    refine Or.inr ⟨by rw [c1], ?_⟩
    by_cases c2 : a.head.slot = b.head.slot
    · rw [if_neg (by simp [c2])] at h
      refine Or.inr ⟨by rw [c2], ?_⟩
      by_cases c3 : a.target.slot = b.target.slot
      · rw [if_neg (by simp [c3])] at h
        refine Or.inr ⟨by rw [c3], ?_⟩
        by_cases c4 : a.source.slot = b.source.slot
        · rw [if_neg (by simp [c4])] at h
          refine Or.inr ⟨by rw [c4], ?_⟩
          obtain ⟨b1, hb1, h⟩ := bind_da_ok h
          have e1 := MVX.ne_h256_exacta _ _ b1 hb1
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            exact Or.inl ((ORD.comparacion_es_lexicografica _ _ true h).mp rfl)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have er1 : a.head.root = b.head.root := by
              by_contra hne
              exact Bool.false_ne_true (e1.mpr hne)
            refine Or.inr ⟨er1, ?_⟩
            obtain ⟨b2, hb2, h⟩ := bind_da_ok h
            have e2 := MVX.ne_h256_exacta _ _ b2 hb2
            cases b2 with
            | true =>
              simp only [↓reduceIte] at h
              exact Or.inl ((ORD.comparacion_es_lexicografica _ _ true h).mp rfl)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have er2 : a.target.root = b.target.root := by
                by_contra hne
                exact Bool.false_ne_true (e2.mpr hne)
              exact Or.inr ⟨er2, (ORD.comparacion_es_lexicografica _ _ true h).mp rfl⟩
        · rw [if_pos (by simpa using c4)] at h
          simp only [RustM.ok.injEq, decide_eq_true_eq] at h
          exact Or.inl (by scalar_tac)
      · rw [if_pos (by simpa using c3)] at h
        simp only [RustM.ok.injEq, decide_eq_true_eq] at h
        exact Or.inl (by scalar_tac)
    · rw [if_pos (by simpa using c2)] at h
      simp only [RustM.ok.injEq, decide_eq_true_eq] at h
      exact Or.inl (by scalar_tac)
  · rw [if_pos (by simpa using c1)] at h
    simp only [RustM.ok.injEq, decide_eq_true_eq] at h
    exact Or.inl (by scalar_tac)

/- Contar corridas. `corr D k` es cuantas posiciones `j < k` empiezan una
   corrida: la primera, y cada una cuyo dato difiere del anterior. -/

open Classical in
/-- Cuantas corridas empiezan antes de la posicion `k`. -/
noncomputable def corr {β : Type} (D : Nat → β) : Nat → Nat
  | 0 => 0
  | k + 1 => corr D k + (if k = 0 ∨ D (k - 1) ≠ D k then 1 else 0)

theorem corr_si {β : Type} (D : Nat → β) (k : Nat) (h : k = 0 ∨ D (k - 1) ≠ D k) :
    corr D (k + 1) = corr D k + 1 := by
  rw [corr, if_pos h]

theorem corr_no {β : Type} (D : Nat → β) (k : Nat) (h : ¬ (k = 0 ∨ D (k - 1) ≠ D k)) :
    corr D (k + 1) = corr D k := by
  rw [corr, if_neg h]
  rfl

/-- **Si cada elemento va despues del anterior o es igual, las corridas son
    los elementos distintos.** Hay una lista sin repetidos con exactamente los
    primeros `k` elementos, y su largo es la cantidad de corridas. -/
theorem corridas_nodup {β : Type} (D : Nat → β) (R : β → β → Prop)
    (hR : Estricto R) (n : Nat)
    (hch : ∀ j, 1 ≤ j → j < n → R (D (j - 1)) (D j) ∨ D (j - 1) = D j) :
    ∀ k, k ≤ n → ∃ l : List β, l.Nodup ∧ (∀ d, d ∈ l ↔ ∃ j, j < k ∧ D j = d) ∧
      l.length = corr D k ∧
      (∀ d, d ∈ l → 1 ≤ k → d = D (k - 1) ∨ R d (D (k - 1))) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], List.nodup_nil, by simp, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hnd, hmem, hlen, hult⟩ := ih (by omega)
    by_cases h0 : k = 0
    · subst h0
      refine ⟨[D 0], List.nodup_singleton _, ?_, ?_, ?_⟩
      · intro d
        rw [List.mem_singleton]
        constructor
        · intro h
          exact ⟨0, by omega, h.symm⟩
        · rintro ⟨j, hj, e⟩
          have hj0 : j = 0 := by omega
          rw [← e, hj0]
      · rw [corr_si D 0 (Or.inl rfl)]
        rfl
      · intro d hd _
        exact Or.inl (List.mem_singleton.mp hd)
    · have hk1 : 1 ≤ k := by omega
      rcases hch k hk1 (by omega) with hRk | hE
      · have hne : D (k - 1) ≠ D k := by
          intro e
          rw [e] at hRk
          exact hR.2 _ hRk
        have hno : D k ∉ l := by
          intro hin
          rcases hult (D k) hin hk1 with e | r
          · exact hne e.symm
          · exact hR.2 _ (hR.1 _ _ _ r hRk)
        refine ⟨l ++ [D k], ?_, ?_, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
          intro x hx y hy
          have e : y = D k := by simpa using hy
          rw [e]
          intro hxy
          exact hno (hxy ▸ hx)
        · intro d
          rw [List.mem_append, List.mem_singleton, hmem]
          constructor
          · rintro (⟨j, hj, e⟩ | e)
            · exact ⟨j, by omega, e⟩
            · exact ⟨k, by omega, e.symm⟩
          · rintro ⟨j, hj, e⟩
            by_cases hjk : j < k
            · exact Or.inl ⟨j, hjk, e⟩
            · have hjk' : j = k := by omega
              rw [hjk'] at e
              exact Or.inr e.symm
        · rw [List.length_append, hlen, corr_si D k (Or.inr hne)]
          rfl
        · intro d hd _
          rw [Nat.add_sub_cancel]
          rcases List.mem_append.mp hd with h | h
          · rcases hult d h hk1 with e | r
            · right
              rw [e]
              exact hRk
            · right
              exact hR.1 _ _ _ r hRk
          · left
            exact List.mem_singleton.mp h
      · refine ⟨l, hnd, ?_, ?_, ?_⟩
        · intro d
          rw [hmem]
          constructor
          · rintro ⟨j, hj, e⟩
            exact ⟨j, by omega, e⟩
          · rintro ⟨j, hj, e⟩
            by_cases hjk : j < k
            · exact ⟨j, hjk, e⟩
            · have hjk' : j = k := by omega
              rw [hjk'] at e
              exact ⟨k - 1, by omega, hE.trans e⟩
        · rw [hlen, corr_no D k]
          intro h
          rcases h with h | h
          · exact h0 h
          · exact h hE
        · intro d hd _
          rw [Nat.add_sub_cancel]
          rcases hult d hd hk1 with e | r
          · left
            rw [e]
            exact hE
          · right
            rw [← hE]
            exact r

/-- El dato que hay en la posicion `k` del orden, si el indice existe. -/
def datoOrd (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (o : List Std.Usize) (k : Nat) : Option tipos.AttestationData :=
  (datosDe atts)[NP6.indiceDe o k]?

theorem datoOrd_some (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (o : List Std.Usize) (k : Nat) (i : Std.Usize) (x : tipos.AttestationData)
    (hi : i.val = NP6.indiceDe o k)
    (hr : NP6.indiceDe o k < atts.items.val.length)
    (hx : ∀ a, atts.items.val[i.val]? = some a → x = a.data) :
    datoOrd atts o k = some x := by
  unfold datoOrd datosDe
  rw [← hi] at hr ⊢
  have ha := List.getElem?_eq_getElem hr
  rw [List.getElem?_map, ha, hx _ ha]
  rfl

section
attribute [local spec] NP6.indice_en_total dato_en_contenido ne_attdata_exacta_spec

theorem corridas_loop_exacta (n : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize)
    (hn : n.val = atts.items.val.length)
    (hran : ∀ k, k < n.val → NP6.indiceDe orden.val k < n.val) :
    ⦃ ⌜ True ⌝ ⦄
    stf.contar_corridas_loop { start := 0#usize, «end» := n } atts orden 0#usize
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val = corr (datoOrd atts orden.val) n.val ⌝) ⦄ := by
  unfold stf.contar_corridas_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Std.Usize =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = corr (datoOrd atts orden.val) x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [corr]⟩
  · intro x hinv
    obtain ⟨iter, c⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hc⟩ := hinv
    simp only at hend hle hc
    subst hend
    unfold stf.contar_corridas_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. la primera posicion: empieza una corrida
    · rename_i hlt s hs h0 r hr
      have hk0 : desde.val = 0 := by rw [h0]; rfl
      have ecs := corr_si (datoOrd atts orden.val) desde.val (Or.inl hk0)
      refine ⟨by scalar_tac, ?_⟩
      rw [hs, ecs, ← hc]
      scalar_tac
    -- 2. el dato difiere del anterior: empieza una corrida
    · rename_i hlt s hs hn0 p hp hp1 i0 hi0 x0 hx0 i1 hi1 y0 hy0 b hbt hb r hr
      have ep : p.val = desde.val - 1 := by scalar_tac
      have hd1 : 1 ≤ desde.val := by scalar_tac
      have d0 := datoOrd_some atts orden.val (desde.val - 1) i0 x0 (by rw [hi0, ep])
        (by rw [← hn]; exact hran _ (by omega)) hx0
      have d1 := datoOrd_some atts orden.val desde.val i1 y0 hi1
        (by rw [← hn]; exact hran _ (by omega)) hy0
      have hne : datoOrd atts orden.val (desde.val - 1) ≠ datoOrd atts orden.val desde.val := by
        rw [d0, d1]
        intro e
        exact (hb.mp hbt) (Option.some.inj e)
      have ecs := corr_si (datoOrd atts orden.val) desde.val (Or.inr hne)
      refine ⟨by scalar_tac, ?_⟩
      rw [hs, ecs, ← hc]
      scalar_tac
    -- 3. el dato es igual al anterior: sigue la misma corrida
    · rename_i hlt s hs hn0 p hp hp1 i0 hi0 x0 hx0 i1 hi1 y0 hy0 b hbf hb
      have ep : p.val = desde.val - 1 := by scalar_tac
      have hd1 : 1 ≤ desde.val := by scalar_tac
      have d0 := datoOrd_some atts orden.val (desde.val - 1) i0 x0 (by rw [hi0, ep])
        (by rw [← hn]; exact hran _ (by omega)) hx0
      have d1 := datoOrd_some atts orden.val desde.val i1 y0 hi1
        (by rw [← hn]; exact hran _ (by omega)) hy0
      have exy : x0 = y0 := by
        by_contra hne
        exact hbf (hb.mpr hne)
      have ecn := corr_no (datoOrd atts orden.val) desde.val (by
        intro h
        rcases h with h | h
        · omega
        · exact h (by rw [d0, d1, exy]))
      refine ⟨by scalar_tac, ?_⟩
      rw [hs, ecn]
      exact hc
    -- 4. se recorrieron todas las posiciones
    · rename_i hge
      show c.val = corr (datoOrd atts orden.val) hasta.val
      have e : desde.val = hasta.val := by scalar_tac
      rw [← e]
      exact hc
end

/-- Una lista de opciones que son todas `some` es la imagen de una lista. -/
theorem lista_de_some {α : Type} (l : List (Option α))
    (h : ∀ d, d ∈ l → ∃ x, d = some x) : ∃ m : List α, l = m.map some := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons d t ih =>
    obtain ⟨x, hx⟩ := h d (by simp)
    obtain ⟨m, hm⟩ := ih (fun e he => h e (by simp [he]))
    exact ⟨x :: m, by rw [hx, hm]; rfl⟩

/-- El orden de los datos, llevado a las opciones. -/
def AntesOpt (a b : Option tipos.AttestationData) : Prop :=
  ∃ x y, a = some x ∧ b = some y ∧ DatoAntes x y

theorem antesOpt_estricto : Estricto AntesOpt := by
  refine ⟨?_, ?_⟩
  · rintro a b c ⟨x, y, rfl, rfl, h1⟩ ⟨y', z, e, rfl, h2⟩
    cases e
    exact ⟨x, z, rfl, rfl, datoAntes_estricto.1 _ _ _ h1 h2⟩
  · rintro a ⟨x, y, rfl, e, h⟩
    cases e
    exact datoAntes_estricto.2 _ h

/-- **Con un orden que paso el chequeo, contar corridas es contar datos
    distintos.** -/
theorem contar_corridas_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (orden : alloc.vec.Vec Std.Usize) (c : Std.Usize)
    (hbien : NP6.OrdenDatosBien atts.items.val orden.val)
    (h : stf.contar_corridas atts orden = ok c) :
    ∃ vistos : List tipos.AttestationData,
      vistos.Nodup ∧ (∀ d, d ∈ vistos ↔ d ∈ datosDe atts) ∧ c.val = vistos.length := by
  obtain ⟨hran, hsobre, hcad⟩ := hbien
  unfold stf.contar_corridas at h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  have en : n.val = atts.items.val.length := NP4.de_total (ssz_len_total atts) hn
  have ec := of_triple_mayThrow
    (corridas_loop_exacta n atts orden en (by rw [en]; exact hran)) h
  have hsome : ∀ k, k < n.val → ∃ a,
      atts.items.val[NP6.indiceDe orden.val k]? = some a ∧
      datoOrd atts orden.val k = some a.data := by
    intro k hk
    have hr := hran k (by omega)
    refine ⟨_, List.getElem?_eq_getElem hr, ?_⟩
    unfold datoOrd datosDe
    rw [List.getElem?_map, List.getElem?_eq_getElem hr]
    rfl
  have hch : ∀ j, 1 ≤ j → j < n.val →
      AntesOpt (datoOrd atts orden.val (j - 1)) (datoOrd atts orden.val j) ∨
      datoOrd atts orden.val (j - 1) = datoOrd atts orden.val j := by
    intro j h1 hj
    obtain ⟨a, ha, hDa⟩ := hsome (j - 1) (by omega)
    obtain ⟨b, hb, hDb⟩ := hsome j hj
    rcases hcad j h1 (by omega) a b ha hb with hlt | heq
    · exact Or.inl ⟨_, _, hDa, hDb, dato_antes_da _ _ hlt⟩
    · right
      have hiff := ne_attdata_exacta _ _ false heq
      have e : a.data = b.data := by
        by_contra hne
        exact Bool.false_ne_true (hiff.mpr hne)
      rw [hDa, hDb, e]
  obtain ⟨l, hnd, hmem, hlen, -⟩ :=
    corridas_nodup (datoOrd atts orden.val) AntesOpt antesOpt_estricto n.val hch
      n.val (Nat.le_refl _)
  obtain ⟨m, hm⟩ := lista_de_some l (by
    intro d hd
    obtain ⟨j, hj, e⟩ := (hmem d).mp hd
    obtain ⟨a, -, hDa⟩ := hsome j hj
    exact ⟨a.data, by rw [← e, hDa]⟩)
  subst hm
  refine ⟨m, List.Nodup.of_map _ hnd, ?_, by rw [ec, ← hlen, List.length_map]⟩
  intro d
  have h1 : d ∈ m ↔ some d ∈ m.map some := by simp
  rw [h1, hmem]
  constructor
  · rintro ⟨j, hj, e⟩
    obtain ⟨a, ha, hDa⟩ := hsome j hj
    rw [hDa] at e
    have ead : a.data = d := Option.some.inj e
    rw [← ead]
    unfold datosDe
    exact List.mem_map.mpr ⟨a, List.mem_of_getElem? ha, rfl⟩
  · intro hd
    unfold datosDe at hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have hil : i < atts.items.val.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨k, hk, ek⟩ := hsobre i hil
    obtain ⟨a', ha', hDa'⟩ := hsome k (by omega)
    rw [ek, hi] at ha'
    cases ha'
    exact ⟨k, by omega, hDa'⟩

/-- `contar_datos_distintos`, exacta: devuelve la cantidad de datos distintos
    del bloque. Dicho sin contar: hay una lista sin repetidos con exactamente
    los datos del bloque, y lo que devuelve es su largo. Vale por los dos
    caminos: el que busca cada dato entre los ya vistos y el que los ordena y
    cuenta corridas. -/
theorem contar_datos_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c) :
    ∃ vistos : List tipos.AttestationData,
      vistos.Nodup ∧ (∀ d, d ∈ vistos ↔ d ∈ datosDe atts) ∧ c.val = vistos.length := by
  unfold stf.contar_datos_distintos at h
  obtain ⟨b, hb, h⟩ := bind_da_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact contar_buscando_exacta atts c h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨orden, ho, h⟩ := bind_da_ok h
    obtain ⟨b1, hb1, h⟩ := bind_da_ok h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact contar_buscando_exacta atts c h
    | true =>
      simp only [↓reduceIte] at h
      exact contar_corridas_exacta atts orden c
        (NP4.de_total (NP6.orden_de_datos_valido_total atts orden) hb1 rfl) h

/-- Y esa cantidad no depende de la lista que se elija: es el largo de
    CUALQUIER lista sin repetidos que tenga exactamente los datos del
    bloque. -/
theorem contar_datos_cualquiera
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c)
    (l : List tipos.AttestationData) (hl : l.Nodup)
    (hm : ∀ d, d ∈ l ↔ d ∈ datosDe atts) : c.val = l.length := by
  obtain ⟨vistos, hnd, hmem, ec⟩ := contar_datos_exacta atts c h
  rw [ec]
  exact ((List.perm_ext_iff_of_nodup hnd hl).mpr
    (fun d => by rw [hmem d, hm d])).length_eq

end DAT

/- --------------------------------------------------------------------
   Teorema 63, primera parte: `raices_en_orden`, exacta. Esta aca y no con
   el resto del teorema 63 porque el teorema 41 la usa.
   -------------------------------------------------------------------- -/

namespace RAP
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT RZ ATA

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

section
attribute [local spec] RZ.raiz_just_contenido ORD.lt_default_orden ssz_len_total

theorem raices_en_orden_loop_si (roots : ssz.SszList tipos.H256 262144#usize)
    (hcad : ∀ j a b, roots.items.val[j]? = some a → roots.items.val[j + 1]? = some b →
      ORD.Menor a b) :
    ⦃ ⌜ True ⌝ ⦄ stf.raices_en_orden_loop roots true 1#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ⌝) ⦄ := by
  unfold stf.raices_en_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Bool × Std.Usize => 1 ≤ x.2.val ∧ x.1 = true)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨by simp, rfl⟩
  · intro x hinv
    obtain ⟨eo, i⟩ := x
    obtain ⟨h1, heo'⟩ := hinv
    simp only at h1 heo'
    subst heo'
    unfold stf.raices_en_orden_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp
    -- 1. El par esta en orden: el indice avanza.
    · scalar_tac
    -- 2. El par no esta en orden: no puede pasar, por `hcad`.
    · rename_i n hlt hn i2 hi2 h1' ra hra rb hrb bb hb hbf i3 hi3 ht
      have hil : i.val < roots.items.val.length := by scalar_tac
      have hi2l : i2.val < roots.items.val.length := by scalar_tac
      have e : i2.val + 1 = i.val := by scalar_tac
      have ha : roots.items.val[i2.val]? = some (roots.items.val[i2.val]) :=
        List.getElem?_eq_getElem hi2l
      have hbx : roots.items.val[i.val]? = some (roots.items.val[i.val]) :=
        List.getElem?_eq_getElem hil
      have hm := hcad i2.val _ _ ha (by rw [e]; exact hbx)
      rw [← hra _ ha, ← hrb _ hbx] at hm
      exact hbf (hb.mpr hm)
end

/-- Una raiz que no es mayor que otra y es distinta, es menor. -/
theorem menor_de_menorIgual {a b : tipos.H256} (h : ORD.MenorIgual a b) (hne : a ≠ b) :
    ORD.Menor a b := by
  by_contra hno
  exact hne (ORD.menorIgual_antisimetrica h hno)

/-- Raices en orden y sin repetir: cada una es menor que la que le sigue. -/
theorem consecutivas_en_orden (l : List tipos.H256) (ho : l.Pairwise ORD.MenorIgual)
    (hnd : l.Nodup) :
    ∀ j a b, l[j]? = some a → l[j + 1]? = some b → ORD.Menor a b := by
  intro j a b ha hb
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj1, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have hle : ORD.MenorIgual l[j] l[j + 1] :=
    (List.pairwise_iff_getElem.mp ho) j (j + 1) hj hj1 (by omega)
  have hne : l[j] ≠ l[j + 1] := fun e => by
    have := (List.Nodup.getElem_inj_iff hnd).mp e
    omega
  exact menor_de_menorIgual hle hne

/-- **`raices_en_orden`, exacta.** Responde que si exactamente cuando cada
    raiz es menor que la que le sigue. -/
theorem raices_en_orden_exacta (roots : ssz.SszList tipos.H256 262144#usize) :
    stf.raices_en_orden roots = ok true ↔
      ∀ j a b, roots.items.val[j]? = some a → roots.items.val[j + 1]? = some b →
        ORD.Menor a b := by
  constructor
  · intro h
    exact of_triple_mayThrow (RZ.raices_en_orden_cadena_spec roots) h rfl
  · intro hcad
    obtain ⟨b, hb, -⟩ := of_triple_total (NP6.raices_en_orden_total roots)
    have hb' : stf.raices_en_orden_loop roots true 1#usize = ok b := hb
    have e : b = true := of_triple_mayThrow (raices_en_orden_loop_si roots hcad) hb'
    rw [hb, e]

end RAP
