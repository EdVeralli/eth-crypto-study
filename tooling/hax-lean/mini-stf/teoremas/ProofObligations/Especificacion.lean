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
   Teorema 62 — un bloque aceptado, especificado sin ninguna estructura de datos

   Responde al hallazgo 1 de la revision de ethlambda, en la parte que se
   puede responder desde aca: "definir una interfaz abstracta para ...
   mapas, y demostrar una relacion de refinamiento".

   El crate reemplaza el `HashMap` de votos de produccion por `MapaVotos`.
   Los teoremas 45 y 46 ya decian lo que hace un bloque aceptado sobre un
   diccionario matematico (`DIC.PasoD`, `EscribeD`), pero quedaba un testigo
   de tipo `HashMap` (el de raices a slots) y, sobre todo, no estaba probado
   que esa descripcion dejara UN solo estado posible.

   Que se prueba:

   - `PasoA`, `CorreA`, `DejaA`: la misma descripcion sin nombrar ninguna
     estructura de datos, ni del crate ni de la biblioteca estandar. El mapa
     de votos es una funcion de raices a votos; que raices sobreviven a una
     finalizacion se dice sobre el historial del estado.
   - `pasoD_a_abstracto`: lo que el teorema 45 decia con el `HashMap` de
     testigo cumple la version sin el.
   - `pasoA_unico`, `correA_unico`, `escribeD_unico`: cada parte determina
     lo que deja.
   - `dejaA_unico`: la especificacion determina el estado. A lo sumo un
     estado la cumple.
   - `acepta_dejaA`: el crate cumple la especificacion, y por lo anterior
     cualquier otra implementacion que la cumpla, con la estructura de datos
     que sea, deja exactamente el mismo estado.
   - `acepta_dejaA_alcanzable`: lo mismo en todo estado alcanzable.

   Que es y que no es. Es el refinamiento del crate adaptado hacia una
   especificacion abstracta, con la unicidad que hace que esa especificacion
   sirva de punto de comparacion. NO es un teorema sobre el Rust de
   produccion: que el `HashMap` de ethlambda cumple `DejaA` no se puede
   enunciar aca, porque ese codigo no esta en Lean. Para ese eslabon lo que
   hay es la comparacion ejecutada (`mini-stf-diferencial`).

   Lo que NO esta: lo mismo para el rechazo (aca solo el bloque aceptado), y
   nada sobre el hash, que sigue opaco.
   =========================================================================== -/

namespace ABS
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT ESP DIC RTS UNI

set_option maxHeartbeats 8000000

/- ====================================================================
   El paso, sin ninguna estructura de mapa.
   ==================================================================== -/

open Classical in
/-- Lo que hace UNA attestation, sin nombrar ninguna estructura de datos. El
    mapa de votos es una funcion de raices a votos; y que raices sobreviven a
    una finalizacion se dice sobre el historial del estado `st0` con que
    arranco el bloque. Son los ocho casos de `DIC.PasoD`. -/
inductive PasoA (st0 : tipos.State)
    (vc : Std.Usize) (d : tipos.AttestationData) (bits : List Bool) : EstD → EstD → Prop
  | ya_fallo (st : tipos.State) (D : Dic) (e : stf.Error) :
      PasoA st0 vc d bits (st, D, some e) (st, D, some e)
  | descartado (st : tipos.State) (D : Dic) :
      ¬ VotoCuenta st d → ¬ VotoInvalidaElBloque st d →
      PasoA st0 vc d bits (st, D, none) (st, D, none)
  | invalida (st : tipos.State) (D : Dic) (e : stf.Error) :
      ErrorDeVoto st d e →
      PasoA st0 vc d bits (st, D, none) (st, D, some e)
  | sin_participantes (st : tipos.State) (D : Dic) :
      VotoCuenta st d → true ∉ bits →
      PasoA st0 vc d bits (st, D, none) (st, D, some stf.Error.EmptyAggregationBits)
  | bit_fuera (st : tipos.State) (D : Dic) (ix : Std.Usize) :
      VotoCuenta st d → true ∈ bits →
      vc.val ≤ ix.val → bits[ix.val]? = some true →
      (∀ k, vc.val ≤ k → k < ix.val → bits[k]? ≠ some true) →
      PasoA st0 vc d bits (st, D, none)
        (st, D, some (stf.Error.AggregationBitsOutOfBounds ix vc))
  | suma (st : tipos.State) (D D' : Dic) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      (∀ r, D' r = if r = d.target.root then some (votosNuevos D vc d bits) else D r) →
      3 * (votosNuevos D vc d bits).count true < 2 * vc.val →
      PasoA st0 vc d bits (st, D, none) (st, D', none)
  | justifica (st : tipos.State) (D D' : Dic) (sb : ssz.SszBitlist 262144#usize) :
      VotoCuenta st d → true ∈ bits →
      (∀ k, vc.val ≤ k → bits[k]? ≠ some true) →
      2 * vc.val ≤ 3 * (votosNuevos D vc d bits).count true →
      sb.bits.val = st.justified_slots.bits.val.set
        (d.target.slot.val - st.latest_finalized.slot.val - 1) true →
      (∀ r, D' r = if r = d.target.root then none else D r) →
      ¬ Finaliza (conJustificado st d sb) d.source d.target →
      PasoA st0 vc d bits (st, D, none) (conJustificado st d sb, D', none)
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
                   else if QuedaPura st0 d.source.slot.val r then D r else none) →
      PasoA st0 vc d bits (st, D, none) (st4, D', none)

open Classical in
/-- Un `PasoD`, que nombra el `HashMap` de raices a slots, es un `PasoA`,
    que no lo nombra. -/
theorem pasoD_a_abstracto
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {st0 : tipos.State} {vc : Std.Usize} {d : tipos.AttestationData} {bits : List Bool}
    {s s' : EstD}
    (hq : ∀ fs root, quedaB rts fs root = true ↔ QuedaPura st0 fs.val root)
    (h : PasoD rts vc d bits s s') : PasoA st0 vc d bits s s' := by
  cases h with
  | ya_fallo st D e => exact PasoA.ya_fallo st D e
  | descartado st D h1 h2 => exact PasoA.descartado st D h1 h2
  | invalida st D e he => exact PasoA.invalida st D e he
  | sin_participantes st D hc hno => exact PasoA.sin_participantes st D hc hno
  | bit_fuera st D ix hc hsi g1 g2 g3 => exact PasoA.bit_fuera st D ix hc hsi g1 g2 g3
  | suma st D D' hc hsi hd hD hm => exact PasoA.suma st D D' hc hsi hd hD hm
  | justifica st D D' sb hc hsi hd hm hb hD hnf =>
    exact PasoA.justifica st D D' sb hc hsi hd hm hb hD hnf
  | finaliza st st4 D D' sb hc hsi hd hm hb hf h4 hdrop hD =>
    refine PasoA.finaliza st st4 D D' sb hc hsi hd hm hb hf h4 hdrop (fun r => ?_)
    rw [hD r]
    by_cases hr : r = d.target.root
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr]
      by_cases hk : QuedaPura st0 d.source.slot.val r
      · rw [if_pos hk, if_pos ((hq _ _).mpr hk)]
      · rw [if_neg hk, if_neg (fun hx => hk ((hq _ _).mp hx))]

open Classical in
/-- Lo que deja una attestation esta determinado, dicho sin estructuras de
    datos: dos `PasoA` desde lo mismo llegan a lo mismo. -/
theorem pasoA_unico {st0 : tipos.State} {vc : Std.Usize} {d : tipos.AttestationData}
    {bits : List Bool} {s s1 s2 : EstD}
    (h1 : PasoA st0 vc d bits s s1) (h2 : PasoA st0 vc d bits s s2) : s1 = s2 := by
  cases h1 with
  | ya_fallo st D e =>
    cases h2
    rfl
  | descartado st D hnc hni =>
    cases h2 with
    | descartado => rfl
    | _ => first
      | exact absurd ‹VotoCuenta _ _› hnc
      | exact absurd (error_invalida ‹ErrorDeVoto _ _ _›) hni
  | invalida st D e he =>
    cases h2 with
    | invalida _ _ e' he' => rw [error_unico he he']
    | _ => first
      | exact absurd (error_invalida he) ‹¬ VotoInvalidaElBloque _ _›
      | exact absurd ‹VotoCuenta _ _› (error_no_cuenta he)
  | sin_participantes st D hc hno =>
    cases h2 with
    | sin_participantes => rfl
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd ‹true ∈ bits› hno
  | bit_fuera st D ix hc hsi g1 g2 g3 =>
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
  | suma st D D' hc hsi hd hD hm =>
    cases h2 with
    | suma _ _ D'' _ _ _ hD' hm' =>
      have e : D' = D'' := funext (fun r => by rw [hD r, hD' r])
      rw [e]
    | justifica _ _ D'' sb' _ _ _ hm' _ _ _ => omega
    | finaliza _ st4' _ D'' sb' _ _ _ hm' _ _ _ _ _ => omega
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd ‹bits[_]? = some true› (hd _ ‹vc.val ≤ _›)
  | justifica st D D' sb hc hsi hd hm hb hD hnf =>
    cases h2 with
    | suma _ _ D'' _ _ _ hD' hm' => omega
    | justifica _ _ D'' sb' _ _ _ hm' hb' hD' hnf' =>
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      have e : D' = D'' := funext (fun r => by rw [hD r, hD' r])
      rw [e]
    | finaliza _ st4' _ D'' sb' _ _ _ hm' hb' hf' _ _ _ =>
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      exact absurd hf' hnf
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd ‹bits[_]? = some true› (hd _ ‹vc.val ≤ _›)
  | finaliza st st4 D D' sb hc hsi hd hm hb hf h4 hdrop hD =>
    cases h2 with
    | suma _ _ D'' _ _ _ hD' hm' => omega
    | justifica _ _ D'' sb' _ _ _ hm' hb' hD' hnf' =>
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      exact absurd hf hnf'
    | finaliza _ st4' _ D'' sb' _ _ _ hm' hb' hf' h4' hdrop' hD' =>
      have esb : sb = sb' := IDA.bitlist_ext _ _ (by rw [hb, hb'])
      subst esb
      have eb : st4.justified_slots = st4'.justified_slots :=
        IDA.bitlist_ext _ _ (by rw [hdrop, hdrop'])
      have est : st4 = st4' := by rw [h4, h4', eb]
      subst est
      have e : D' = D'' := funext (fun r => by rw [hD r, hD' r])
      rw [e]
    | _ => first
      | exact absurd hc ‹¬ VotoCuenta _ _›
      | exact absurd hc (error_no_cuenta ‹ErrorDeVoto _ _ _›)
      | exact absurd hsi ‹true ∉ bits›
      | exact absurd ‹bits[_]? = some true› (hd _ ‹vc.val ≤ _›)

/- ====================================================================
   El lazo.
   ==================================================================== -/

/-- Correr las primeras `i` attestations, sin estructuras de datos. -/
inductive CorreA (st0 : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (vc : Std.Usize)
    (s0 : EstD) : ℕ → EstD → Prop
  | cero : CorreA st0 atts vc s0 0 s0
  | mas (i : ℕ) (d : tipos.AttestationData) (s s' : EstD) :
      CorreA st0 atts vc s0 i s →
      (DAT.datosDe atts)[i]? = some d →
      PasoA st0 vc d (bitsDe atts i) s s' →
      CorreA st0 atts vc s0 (i + 1) s'

theorem correD_a_abstracto
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global}
    {st0 : tipos.State} {s0 s : EstD} {n : ℕ}
    (hq : ∀ fs root, quedaB rts fs root = true ↔ QuedaPura st0 fs.val root)
    (h : CorreD atts vc rts s0 n s) : CorreA st0 atts vc s0 n s := by
  induction h with
  | cero => exact CorreA.cero
  | mas i d s s' hc hd hp ih => exact CorreA.mas i d s s' ih hd (pasoD_a_abstracto hq hp)

theorem correA_unico {st0 : tipos.State}
    {atts : ssz.SszList tipos.AggregatedAttestation 4096#usize} {vc : Std.Usize}
    {s0 : EstD} {n : ℕ} {s1 s2 : EstD}
    (h1 : CorreA st0 atts vc s0 n s1) (h2 : CorreA st0 atts vc s0 n s2) : s1 = s2 := by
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
      exact pasoA_unico hp hp'

/- ====================================================================
   Lo que se escribe esta determinado.
   ==================================================================== -/

/-- Dado el estado y el diccionario con que se sale del lazo, lo que se
    escribe es uno solo. -/
theorem escribeD_unico {stL st1 st2 : tipos.State} {D : Dic} {vc : ℕ}
    (h1 : EscribeD stL D vc st1) (h2 : EscribeD stL D vc st2) : st1 = st2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  have er : st1.justifications_roots.items.val = st2.justifications_roots.items.val := by
    apply List.Perm.eq_of_pairwise (le := ORD.MenorIgual)
      (fun a b _ _ h h' => ORD.menorIgual_antisimetrica h h') a2 b2
    exact (List.perm_ext_iff_of_nodup a3 b3).mpr (fun r => (a4 r).trans (b4 r).symm)
  have eroots : st1.justifications_roots = st2.justifications_roots :=
    IDA.sszlist_ext _ _ er
  have eb : st1.justifications_validators.bits.val =
      st2.justifications_validators.bits.val := by
    apply List.ext_getElem?
    intro p
    by_cases hp : p < st1.justifications_roots.items.val.length * vc
    · have hvc : 0 < vc := by
        rcases Nat.eq_zero_or_pos vc with h0 | h0
        · rw [h0] at hp
          simp at hp
        · exact h0
      have hi : p / vc < st1.justifications_roots.items.val.length :=
        (Nat.div_lt_iff_lt_mul hvc).mpr hp
      have hk : p % vc < vc := Nat.mod_lt _ hvc
      have hpe : p = p / vc * vc + p % vc := by
        rw [Nat.mul_comm]
        exact (Nat.div_add_mod p vc).symm
      have hr1 : st1.justifications_roots.items.val[p / vc]? =
          some (st1.justifications_roots.items.val[p / vc]) := List.getElem?_eq_getElem hi
      have hmem : st1.justifications_roots.items.val[p / vc] ∈
          st1.justifications_roots.items.val := List.getElem_mem hi
      cases hD : D (st1.justifications_roots.items.val[p / vc]) with
      | none => exact absurd hD ((a4 _).mp hmem)
      | some v =>
        have e1 := a6 (p / vc) _ v hr1 hD (p % vc) hk
        have e2 := b6 (p / vc) _ v (by rw [← er]; exact hr1) hD (p % vc) hk
        rw [hpe, e1, e2]
    · rw [List.getElem?_eq_none (by rw [a5]; omega),
        List.getElem?_eq_none (by rw [b5, ← er]; omega)]
  have ebits : st1.justifications_validators = st2.justifications_validators :=
    IDA.bitlist_ext _ _ eb
  rw [a1, b1, eroots, ebits]

/- ====================================================================
   La especificacion de un bloque aceptado, y su unicidad.
   ==================================================================== -/

/-- **La especificacion abstracta de un bloque aceptado.** No nombra ninguna
    estructura de datos del crate ni de la biblioteca estandar: ni el mapa
    de votos, ni el `HashMap`. El mapa de votos es una funcion de raices a
    votos. Se parte del diccionario que tiene, para cada raiz pendiente, su
    tramo de la lista plana; se corren las attestations; y se escribe. -/
def DejaA (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (st' : tipos.State) : Prop :=
  ∃ (vc : Std.Usize) (D0 DL : Dic) (stL : tipos.State),
    vc.val = state.validators.items.val.length ∧
    (∀ i r, state.justifications_roots.items.val[i]? = some r →
       D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
    (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
    CorreA state atts vc (state, D0, none) atts.items.val.length (stL, DL, none) ∧
    EscribeD stL DL vc.val st'

/-- **La especificacion determina el estado.** A lo sumo un estado la
    cumple. -/
theorem dejaA_unico (state st1 st2 : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h1 : DejaA state atts st1) (h2 : DejaA state atts st2) : st1 = st2 := by
  obtain ⟨vc, D0, DL, stL, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨vc', D0', DL', stL', b1, b2, b3, b4, b5⟩ := h2
  have evc : vc = vc' := UScalar.eq_of_val_eq (by rw [a1, b1])
  subst evc
  have eD : D0 = D0' := by
    funext r
    by_cases hr : r ∈ state.justifications_roots.items.val
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      rw [a2 i r hi, b2 i r hi]
    · rw [a3 r hr, b3 r hr]
  subst eD
  have es := correA_unico a4 b4
  cases es
  exact escribeD_unico a5 b5

/-- **El crate cumple la especificacion, y la especificacion deja un unico
    estado.** Cualquier otra implementacion que la cumpla, con la estructura
    de datos que sea, deja exactamente el mismo estado. -/
theorem acepta_dejaA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    DejaA state atts st' ∧ ∀ st'', DejaA state atts st'' → st'' = st' := by
  obtain ⟨vc, rts, D0, DL, stL, h1, hq, h3, h4, h5, h6⟩ :=
    acepta_deja_puro h64 state st' atts h hnd
  have hd : DejaA state atts st' :=
    ⟨vc, D0, DL, stL, h1, h3, h4, correD_a_abstracto hq h5, h6⟩
  exact ⟨hd, fun st'' h2 => dejaA_unico state st'' st' atts h2 hd⟩

/-- Lo mismo en todo estado alcanzable desde el genesis. -/
theorem acepta_dejaA_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable state)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    DejaA state atts st' ∧ ∀ st'', DejaA state atts st'' → st'' = st' :=
  acepta_dejaA h64 state st' atts h (RZ.alcanzable_raices state halc).1

end ABS

/- ===========================================================================
   Teorema 63 — en todo estado alcanzable se toma el camino rapido

   Responde a lo que quedaba del hallazgo 2 de la revision de ethlambda (el
   costo), en la parte que se puede demostrar.

   Cuando se escribio este teorema `construir_mapa_de_votos` tenia dos
   caminos. Si las raices pendientes venian en orden estricto armaba el mapa
   de una pasada (`construir_mapa_directo`). Si no, buscaba cada raiz antes
   de ponerla (`construir_mapa_buscando`), que es cuadratico. Faltaba decir
   CUANDO corre cada uno. Desde el teorema 66 el camino que busca corre solo
   si ademas falla el chequeo del orden, y el teorema 67 demuestra que ese
   chequeo no falla; lo de aca sigue valiendo igual.

   Que se prueba:

   - `raices_en_orden_exacta`: la funcion que elige el camino responde que
     si exactamente cuando cada raiz es menor que la que le sigue. La mitad
     "si dice que si, estan en orden" ya estaba (teorema 26); aca esta la
     otra, con un invariante de lazo nuevo.
   - `camino_rapido`: con las raices pendientes en orden y sin repetir, armar
     el mapa es la version de una pasada.
   - `camino_rapido_alcanzable`: en todo estado alcanzable desde el genesis
     se toma el camino rapido.
   - `camino_lento_no_alcanzable`: y si no se toma, el estado no es
     alcanzable.

   Que es y que no es. Dice que camino corre, no cuanto tarda: el costo no
   esta modelado en Lean, y los tiempos siguen saliendo de las mediciones
   contra el crate de ethlambda. Lo que queda demostrado es que el camino
   cuadratico de esta funcion esta confinado a estados que la transicion
   nunca escribe, como un ancla de checkpoint-sync mal formada.

   Lo que NO esta: lo mismo para `claves_ordenadas` (el ordenamiento por
   insercion) y `posiciones_de`, que no tienen dos caminos sino un costo que
   depende de la entrada. El caso desordenado dejo de ser cuadratico con el
   teorema 66.

   La primera mitad (`raices_en_orden_exacta` y lo que usa) esta mas arriba,
   antes del teorema 41, que la necesita.
   =========================================================================== -/

namespace RAP
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT ESP DIC RZ ATA

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- **El camino rapido.** Con las raices pendientes en orden y sin repetir,
    armar el mapa de votos es la version de una pasada, la que no busca. -/
theorem camino_rapido (st : tipos.State) (vc : Std.Usize)
    (ho : IDA.RaicesOrdenadas st) (hnd : st.justifications_roots.items.val.Nodup) :
    stf.construir_mapa_de_votos st vc = stf.construir_mapa_directo st vc := by
  have hb := (raices_en_orden_exacta st.justifications_roots).mpr (consecutivas_en_orden _ ho hnd)
  unfold stf.construir_mapa_de_votos
  rw [bind_de_ok hb]
  simp only [↓reduceIte]

/-- **En todo estado alcanzable desde el genesis se toma el camino rapido.**
    Ni se ordena ni se busca. -/
theorem camino_rapido_alcanzable (st : tipos.State) (vc : Std.Usize)
    (halc : GEN.Alcanzable st) :
    stf.construir_mapa_de_votos st vc = stf.construir_mapa_directo st vc :=
  camino_rapido st vc (IDA.alcanzable_orden st halc) (RZ.alcanzable_raices st halc).1

/-- Y al reves: si no se toma el camino de una pasada, las raices
    pendientes no estaban en orden estricto. Ese estado no es alcanzable. -/
theorem camino_lento_no_alcanzable (st : tipos.State)
    (h : stf.raices_en_orden st.justifications_roots = ok false) :
    ¬ GEN.Alcanzable st := by
  intro halc
  have hb := (raices_en_orden_exacta st.justifications_roots).mpr
    (consecutivas_en_orden _ (IDA.alcanzable_orden st halc) (RZ.alcanzable_raices st halc).1)
  rw [hb] at h
  cases h

end RAP

/- ===========================================================================
   Teorema 65 — `process_attestations` entera, especificada sin estructuras
   de datos: tambien el rechazo

   Completa el teorema 62, que respondia al hallazgo 1 de la revision de
   ethlambda. Aquel especificaba el bloque ACEPTADO. Este suma el rechazado.

   Que se prueba:

   - `HaceA`: todo lo que `process_attestations` puede devolver y el estado
     que deja, sin nombrar el mapa de votos del crate ni el `HashMap`. Los
     cuatro rechazos previos, con su condicion exacta y su error, y el lazo:
     si una attestation anota un error se devuelve ese error con el estado
     como quedo en ese punto; si ninguna lo anota, se escribe. La cantidad
     de datos distintos del bloque esta dicha como el largo de cualquier
     lista sin repetidos con esos datos.
   - `cumple_haceA`: el crate cumple esa especificacion, acepte o rechace.
   - `haceA_unico`: la especificacion determina el resultado y el estado. A
     lo sumo un par la cumple.
   - `process_attestations_haceA`: las dos cosas juntas. Cualquier otra
     implementacion que la cumpla acepta y rechaza lo mismo, con el mismo
     error, y deja el mismo estado, tambien cuando rechaza a mitad de
     camino.
   - `process_attestations_haceA_alcanzable`: lo mismo en todo estado
     alcanzable.

   Sigue valiendo lo dicho en el teorema 62: no es un teorema sobre el Rust
   de produccion, que no esta en Lean.

   Lo que NO esta: lo mismo para `process_block_header` y para la transicion
   entera. El header ya tiene su especificacion exacta (teorema 38), que no
   nombra estructuras de datos pero si el hash.
   =========================================================================== -/

namespace ABS
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV EX FIN SER VOT ESP DIC RTS UNI

set_option maxHeartbeats 8000000

/-- **La especificacion abstracta de `process_attestations`, entera.** Todo
    lo que la funcion puede devolver y el estado que deja, acepte o rechace,
    sin nombrar ninguna estructura de datos. `l` es cualquier lista sin
    repetidos con los datos de attestation del bloque: su largo es la
    cantidad de datos distintos. Son los cuatro rechazos previos, en el
    orden en que se chequean, y despues el lazo: si una attestation anota un
    error se devuelve ese error con el estado como quedo en ese punto, y si
    ninguna lo anota se escribe. -/
def HaceA (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error) (st' : tipos.State) : Prop :=
  ∃ l : List tipos.AttestationData, l.Nodup ∧ (∀ d, d ∈ l ↔ d ∈ DAT.datosDe atts) ∧
  ((8 < l.length ∧
      (∃ dist : Std.Usize, dist.val = l.length ∧
         res = .Err (.TooManyAttestationData dist tipos.MAX_ATTESTATIONS_DATA)) ∧
      st' = state) ∨
   (l.length ≤ 8 ∧ state.validators.items.val.length = 0 ∧
      res = .Err .NoValidators ∧ st' = state) ∨
   (l.length ≤ 8 ∧ state.validators.items.val.length ≠ 0 ∧
      state.justifications_validators.bits.val.length ≠
        state.justifications_roots.items.val.length *
          state.validators.items.val.length ∧
      (∃ ex ac : Std.Usize,
         ex.val = state.justifications_roots.items.val.length *
           state.validators.items.val.length ∧
         ac.val = state.justifications_validators.bits.val.length ∧
         res = .Err (.JustificationVotesLengthMismatch ex ac)) ∧
      st' = state) ∨
   (l.length ≤ 8 ∧ state.validators.items.val.length ≠ 0 ∧
      state.justifications_validators.bits.val.length =
        state.justifications_roots.items.val.length *
          state.validators.items.val.length ∧
      tipos.H256.ZERO ∈ state.justifications_roots.items.val ∧
      res = .Err .ZeroHashInJustificationRoots ∧ st' = state) ∨
   (l.length ≤ 8 ∧ state.validators.items.val.length ≠ 0 ∧
      state.justifications_validators.bits.val.length =
        state.justifications_roots.items.val.length *
          state.validators.items.val.length ∧
      tipos.H256.ZERO ∉ state.justifications_roots.items.val ∧
      ∃ (vc : Std.Usize) (D0 DL : Dic) (stL : tipos.State)
        (f : core.option.Option stf.Error),
        vc.val = state.validators.items.val.length ∧
        (∀ i r, state.justifications_roots.items.val[i]? = some r →
           D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
        (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
        CorreA state atts vc (state, D0, none) atts.items.val.length (stL, DL, f) ∧
        ((∃ e, f = some e ∧ res = .Err e ∧ st' = stL) ∨
         (f = none ∧ res = .Ok () ∧ EscribeD stL DL vc.val st'))))

/-- El crate cumple la especificacion entera, acepte o rechace. -/
theorem cumple_haceA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    HaceA state atts res st' := by
  obtain ⟨dist, hdist, hcasos⟩ := CMP.process_attestations_exacta state st' atts res h
  obtain ⟨l, hl, hm, ec⟩ := DAT.contar_datos_exacta atts dist hdist
  refine ⟨l, hl, hm, ?_⟩
  rcases hcasos with ⟨hgt, hres, hst⟩ | ⟨hle, hv0, hres, hst⟩ |
    ⟨hle, hv0, hne, hx, hst⟩ | ⟨hle, hv0, hlen, hz, hres, hst⟩ |
    ⟨hle, hv0, hlen, hz, vc, j0, rts, i1, r, hvc, hj0, hrts, hi1, hloop, hfin⟩
  · exact Or.inl ⟨by omega, ⟨dist, ec, hres⟩, hst⟩
  · exact Or.inr (Or.inl ⟨by omega, hv0, hres, hst⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, hv0, hne, hx, hst⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv0, hlen, hz, hres, hst⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hv0, hlen, hz, ?_⟩)))
    rcases hfin with ⟨e, hfe, hres, hst⟩ | ⟨hnone, hres, hser⟩
    · have hcorre := lazo_corre h64 atts vc i1 rts state j0 r hi1 hloop
      obtain ⟨hb0, hd1, hd2⟩ := dic_inicial state vc j0 hj0 hnd
      obtain ⟨hbL, hcd⟩ := corre_a_dic hcorre hb0
      have hq : ∀ fs root, quedaB rts fs root = true ↔ QuedaPura state fs.val root :=
        fun fs root => quedaB_pura h64 state rts hrts fs root
      have hca := correD_a_abstracto hq hcd
      exact ⟨vc, dic j0, dic r.2.2.1, r.1, r.2.2.2, hvc, hd1, hd2, hca,
        Or.inl ⟨e, hfe, hres, hst⟩⟩
    · rw [hres] at h
      obtain ⟨hd, -⟩ := acepta_dejaA h64 state st' atts h hnd
      obtain ⟨vc', D0', DL', stL', a1, a2, a3, a4, a5⟩ := hd
      exact ⟨vc', D0', DL', stL', none, a1, a2, a3, a4, Or.inr ⟨rfl, hres, a5⟩⟩

/-- **La especificacion entera determina el resultado y el estado.** -/
theorem haceA_unico (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res1 res2 : core.result.Result Unit stf.Error) (st1 st2 : tipos.State)
    (h1 : HaceA state atts res1 st1) (h2 : HaceA state atts res2 st2) :
    res1 = res2 ∧ st1 = st2 := by
  obtain ⟨l, hl, hm, c1⟩ := h1
  obtain ⟨l', hl', hm', c2⟩ := h2
  have el : l.length = l'.length :=
    ((List.perm_ext_iff_of_nodup hl hl').mpr (fun d => by rw [hm d, hm' d])).length_eq
  rcases c1 with ⟨g1, ⟨d1, e1, r1⟩, s1⟩ | ⟨g1, v1, r1, s1⟩ |
    ⟨g1, v1, n1, ⟨ex1, ac1, x1, y1, r1⟩, s1⟩ | ⟨g1, v1, n1, z1, r1, s1⟩ |
    ⟨g1, v1, n1, z1, vc, D0, DL, stL, f, a1, a2, a3, a4, a5⟩ <;>
  rcases c2 with ⟨g2, ⟨d2, e2, r2⟩, s2⟩ | ⟨g2, v2, r2, s2⟩ |
    ⟨g2, v2, n2, ⟨ex2, ac2, x2, y2, r2⟩, s2⟩ | ⟨g2, v2, n2, z2, r2, s2⟩ |
    ⟨g2, v2, n2, z2, vc', D0', DL', stL', f', b1, b2, b3, b4, b5⟩
  all_goals try first
    | omega
    | exact absurd v1 v2
    | exact absurd v2 v1
    | exact absurd n1 n2
    | exact absurd n2 n1
    | exact absurd z1 z2
    | exact absurd z2 z1
  -- 1. los dos rechazan por demasiados datos distintos
  · have ed : d1 = d2 := UScalar.eq_of_val_eq (by rw [e1, e2, el])
    subst ed
    exact ⟨by rw [r1, r2], by rw [s1, s2]⟩
  -- 2. los dos, por no haber validadores
  · exact ⟨by rw [r1, r2], by rw [s1, s2]⟩
  -- 3. los dos, por el largo de la lista plana
  · have ee : ex1 = ex2 := UScalar.eq_of_val_eq (by rw [x1, x2])
    have ea : ac1 = ac2 := UScalar.eq_of_val_eq (by rw [y1, y2])
    subst ee
    subst ea
    exact ⟨by rw [r1, r2], by rw [s1, s2]⟩
  -- 4. los dos, por una raiz en cero
  · exact ⟨by rw [r1, r2], by rw [s1, s2]⟩
  -- 5. los dos llegan al lazo
  · have evc : vc = vc' := UScalar.eq_of_val_eq (by rw [a1, b1])
    subst evc
    have eD : D0 = D0' := by
      funext r
      by_cases hr : r ∈ state.justifications_roots.items.val
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
        rw [a2 i r hi, b2 i r hi]
      · rw [a3 r hr, b3 r hr]
    subst eD
    have es := correA_unico a4 b4
    cases es
    rcases a5 with ⟨e, fe, re, se⟩ | ⟨fn, ro, es1⟩ <;>
    rcases b5 with ⟨e', fe', re', se'⟩ | ⟨fn', ro', es2⟩
    · rw [fe] at fe'
      cases fe'
      exact ⟨by rw [re, re'], by rw [se, se']⟩
    · rw [fe] at fn'
      cases fn'
    · rw [fn] at fe'
      cases fe'
    · exact ⟨by rw [ro, ro'], escribeD_unico es1 es2⟩

/-- **El crate cumple la especificacion entera, y la especificacion deja un
    unico resultado y un unico estado.** Vale para el bloque aceptado y para
    el rechazado: cualquier otra implementacion que la cumpla acepta y
    rechaza lo mismo, con el mismo error, y deja el mismo estado. -/
theorem process_attestations_haceA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    HaceA state atts res st' ∧
    ∀ res'' st'', HaceA state atts res'' st'' → res'' = res ∧ st'' = st' := by
  have hd := cumple_haceA h64 state st' atts res h hnd
  exact ⟨hd, fun res'' st'' h2 => haceA_unico state atts res'' res st'' st' h2 hd⟩

/-- Lo mismo en todo estado alcanzable desde el genesis. -/
theorem process_attestations_haceA_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (halc : GEN.Alcanzable state)
    (h : stf.process_attestations state atts = ok (res, st')) :
    HaceA state atts res st' ∧
    ∀ res'' st'', HaceA state atts res'' st'' → res'' = res ∧ st'' = st' :=
  process_attestations_haceA h64 state st' atts res h (RZ.alcanzable_raices state halc).1

end ABS

/- ===========================================================================
   Teorema 68 — la transicion entera, especificada sin estructuras de datos

   Responde a lo que quedaba de nuestro lado del hallazgo 1 de la revision de
   ethlambda. El teorema 65 daba, para `process_attestations` sola, una
   descripcion de que tiene que hacer que no nombra ninguna estructura de
   datos. Aca esta para `state_transition` entera: `process_slots`, el
   header, las attestations y el chequeo de la raiz del estado, uno atras
   del otro, para el bloque aceptado y para el rechazado.

   Que se prueba:

   - `extiende_pura`: la ventana de slots justificados que deja
     `extend_to_slot` es la de entrada con ceros al final hasta el largo que
     hace falta (`ventanaTras`). Junta la forma (teorema 9) y el largo
     (teorema 11) en una sola ecuacion sobre listas.
   - `header_haceA`: `process_block_header` cumple `HeaderHaceA`, que es
     `HDR.HeaderHizo` con la ventana dicha como lista en vez de nombrar
     `extend_to_slot`.
   - `headerHaceA_unico`: `HeaderHaceA` determina el resultado y el estado.
   - `process_block_exacta` y `state_transition_exacta`: que devuelve cada
     una en terminos de las funciones que llama, en todas sus ramas. Lo que
     habia (`MOD.state_transition_acepta`) era solo la rama que acepta.
   - `cumple_transicionA`: `state_transition` cumple `TransicionA`.
   - `transicionA_unico`: `TransicionA` determina el resultado y el estado.
   - `state_transition_transicionA`: las dos cosas juntas.
   - `state_transition_transicionA_alcanzable`: lo mismo en todo estado
     alcanzable, sin hipotesis sobre las raices.

   `TransicionA` no nombra el mapa de votos, ni el `HashMap`, ni ninguna
   funcion del crate: habla de los campos del estado y del bloque como
   listas, y de las tres funciones de hash, de las que no se supone nada
   (estan declaradas sin definicion).

   Que es y que no es. Es la mitad del refinamiento que se puede hacer de
   nuestro lado: una especificacion, el teorema de que nuestro Rust
   traducido la cumple, y el de que ninguna otra cosa la cumple con otro
   resultado. Cualquier implementacion que la cumpla acepta y rechaza los
   mismos bloques, con el mismo error, y deja el mismo estado.

   Lo que NO esta:

   - Que el Rust de produccion la cumpla. Ese codigo no esta en Lean; lo que
     hay es la comparacion ejecutada de `mini-stf-diferencial`.
   - Habla de lo que la funcion devuelve cuando devuelve.
   - La especificacion sigue el orden de los chequeos del codigo, rama por
     rama. No esta comparada aca con el modelo de leanSpec: eso es
     `ContraLeanSpec.lean`, y solo para el bloque aceptado.

   Hipotesis: `usize` de 64 bits, y las raices pendientes sin repetir (vale
   en todo estado alcanzable). La unicidad no pide ninguna.
   =========================================================================== -/

namespace TRA
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 JS MV EX FIN SER

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   1. La ventana de slots justificados, como lista.
   ==================================================================== -/

/-- La ventana de slots justificados despues de extenderla hasta el slot
    `t`, con `f` el slot finalizado: si `t` no esta por encima de `f` queda
    como estaba; si esta, se completa con ceros hasta tener `t - f` bits. -/
def ventanaTras (w : List Bool) (f t : Nat) : List Bool :=
  if t ≤ f then w else w ++ List.replicate (max w.length (t - f) - w.length) false

/-- `extend_to_slot` deja exactamente `ventanaTras`, cuando no da error. -/
theorem extiende_pura (h64 : UScalarTy.Usize.numBits = 64)
    (slots slots' : ssz.SszBitlist 262144#usize) (f t : Std.U64)
    (h : justified_slots_ops.extend_to_slot slots f t =
           ok (core.result.Result.Ok (), slots')) :
    slots'.bits.val = ventanaTras slots.bits.val f.val t.val := by
  obtain ⟨o, ho, hnone, hsome⟩ := JS.relative_index_eq t f
  obtain ⟨l1, l2⟩ := VC.extend_to_slot_largo slots slots' f t h
  unfold ventanaTras
  cases o with
  | none =>
    have e := l1 ho
    rw [if_pos (hnone.mp rfl), e]
  | some idx =>
    have hgt : ¬ t.val ≤ f.val := fun hle => by
      have := hnone.mpr hle
      cases this
    have hi := hsome idx rfl
    have hlen := l2 idx ho
    rw [if_neg hgt, JS.extend_to_slot_eq slots slots' f t _ h, hlen]
    congr 2
    omega

/-- La ventana no cabe (dic 2026): para llegar al slot `t` contando desde el
    finalizado `f` harian falta mas bits de los que tiene y mas de los que
    admite. Es exactamente cuando `extend_to_slot` devuelve un error; antes
    de ese parche entraba en panico. -/
def NoCabe (len f t : Nat) : Prop :=
  f < t ∧ len < t - f ∧ 262144 < t - f

/-- Pedir un bitlist mas largo que su capacidad devuelve el error. -/
theorem with_length_no_entra (N l : Std.Usize) (h : N.val < l.val) :
    ssz.SszBitlist.with_length N l = ok (core.result.Result.Err ()) := by
  unfold ssz.SszBitlist.with_length
  simp [h]

/-- Si la ventana no cabe, `extend_to_slot` devuelve el error
    `JustifiedSlotOutOfRange` con el slot, el finalizado y el largo que
    tenia, y no toca la lista. -/
theorem extiende_no_cabe (h64 : UScalarTy.Usize.numBits = 64)
    (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64)
    (hno : NoCabe slots.bits.val.length f.val t.val) :
    ∃ n : Std.Usize, n.val = slots.bits.val.length ∧
      justified_slots_ops.extend_to_slot slots f t =
        ok (core.result.Result.Err (stf.Error.JustifiedSlotOutOfRange t f n), slots) := by
  obtain ⟨hft, hlen, hcap⟩ := hno
  obtain ⟨o, ho, hnone, hval⟩ := JS.relative_index_eq t f
  obtain ⟨n, hn, hoor⟩ := JS.out_of_range_eq slots f t
  refine ⟨n, hn, ?_⟩
  unfold justified_slots_ops.extend_to_slot
  rw [bind_de_ok ho]
  cases o with
  | none =>
    have := hnone.mp rfl
    omega
  | some k =>
    have hk := hval k rfl
    obtain ⟨c, hc, hcv⟩ := suma_chequeada_u64_eq k 1#u64 (by scalar_tac)
    have hcv' : c.val = k.val + 1 := by rw [hcv]; rfl
    obtain ⟨ha, hav⟩ := a_usize_entra c (by rw [h64]; scalar_tac)
    obtain ⟨m, hm, hmv⟩ := JS.len_eq slots
    try dsimp only
    rw [bind_de_ok hc]
    try dsimp only
    rw [bind_de_ok ha]
    try dsimp only
    rw [bind_de_ok hm]
    have hge : ¬ m ≥ UScalar.cast .Usize c := by scalar_tac
    simp only [hge, ↓reduceIte]
    have hw : ssz.SszBitlist.with_length 262144#usize (UScalar.cast .Usize c) =
        ok (core.result.Result.Err ()) :=
      with_length_no_entra _ _ (by rw [hav]; scalar_tac)
    rw [bind_de_ok hw]
    try dsimp only
    rw [bind_de_ok hoor]

/-- Y si cabe, no da error. -/
theorem extiende_cabe (h64 : UScalarTy.Usize.numBits = 64)
    (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64)
    (hsi : ¬ NoCabe slots.bits.val.length f.val t.val) :
    ∃ sb, justified_slots_ops.extend_to_slot slots f t =
      ok (core.result.Result.Ok (), sb) := by
  by_cases hcap : t.val - f.val ≤ 262144
  · obtain ⟨sb, h, -⟩ := NP.extend_to_slot_total_eq slots f t hcap
    exact ⟨sb, h⟩
  · -- ya tiene los bits que hacen falta: no la toca.
    have hft : f.val < t.val := by omega
    have hlen : t.val - f.val ≤ slots.bits.val.length := by
      by_contra h
      exact hsi ⟨hft, by omega, by omega⟩
    obtain ⟨o, ho, hnone, hval⟩ := JS.relative_index_eq t f
    refine ⟨slots, ?_⟩
    unfold justified_slots_ops.extend_to_slot
    rw [bind_de_ok ho]
    cases o with
    | none => rfl
    | some k =>
      have hk := hval k rfl
      obtain ⟨c, hc, hcv⟩ := suma_chequeada_u64_eq k 1#u64 (by scalar_tac)
      have hcv' : c.val = k.val + 1 := by rw [hcv]; rfl
      obtain ⟨ha, hav⟩ := a_usize_entra c (by rw [h64]; scalar_tac)
      obtain ⟨m, hm, hmv⟩ := JS.len_eq slots
      try dsimp only
      rw [bind_de_ok hc]
      try dsimp only
      rw [bind_de_ok ha]
      try dsimp only
      rw [bind_de_ok hm]
      have hge : m ≥ UScalar.cast .Usize c := by scalar_tac
      simp only [hge, ↓reduceIte]

/- ====================================================================
   2. El header, con la ventana dicha como lista.
   ==================================================================== -/

/-- Lo que deja `process_block_header` cuando acepta. Es `HDR.HeaderDeja`
    con la ventana dicha como lista, sin nombrar `extend_to_slot`. -/
def HeaderDejaA (state : tipos.State) (block : tipos.Block) (pr br : tipos.H256)
    (st' : tipos.State) : Prop :=
  st' = { HDR.anclado state pr with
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
  st'.justified_slots.bits.val =
    ventanaTras state.justified_slots.bits.val (VC.FinTrasHeader state).val
      (block.slot.val - 1)

/-- Todo lo que puede hacer `process_block_header`, rama por rama. Es
    `HDR.HeaderHizo` con `HeaderDejaA` en la rama que acepta. -/
def HeaderHaceA (state : tipos.State) (block : tipos.Block)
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
         NoCabe state.justified_slots.bits.val.length (VC.FinTrasHeader state).val
           (block.slot.val - 1) ∧
         (∃ (u : Std.U64) (n : Std.Usize), u.val + 1 = block.slot.val ∧
            n.val = state.justified_slots.bits.val.length ∧
            res = .Err (.JustifiedSlotOutOfRange u (VC.FinTrasHeader state) n)) ∧
         st' = state) ∨
      (block.parent_root = pr ∧
         state.historical_block_hashes.items.val.length +
           (block.slot.val - state.latest_block_header.slot.val) ≤ 262144 ∧
         ¬ NoCabe state.justified_slots.bits.val.length (VC.FinTrasHeader state).val
           (block.slot.val - 1) ∧
         res = .Ok () ∧
         ∃ br, tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
                 block.body = ok br ∧ HeaderDejaA state block pr br st')))

/-- El crate cumple `HeaderHaceA`. -/
theorem header_haceA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hh : HDR.HeaderHizo state block res st') : HeaderHaceA state block res st' := by
  unfold HDR.HeaderHizo at hh
  unfold HeaderHaceA
  rcases hh with h | h | h | h |
    ⟨pr, hpr, a, b, c, d, h | h | ⟨e1, e2, u, e, hu, hext, hres, hst⟩ |
      ⟨e1, e2, e3, br, hbr, hd1, hd2, u, hu, hext⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, a, b, c, d, Or.inl h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, a, b, c, d, Or.inr (Or.inl h)⟩)))
  · -- la ventana no entra: `extend_to_slot` dio error, asi que no cabe.
    have eu : u.val = block.slot.val - 1 := by omega
    by_cases hno : NoCabe state.justified_slots.bits.val.length
        (VC.FinTrasHeader state).val u.val
    · obtain ⟨n, hn, hx⟩ := extiende_no_cabe h64 _ _ u hno
      rw [hext] at hx
      simp only [RustM.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at hx
      rw [eu] at hno
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, a, b, c, d,
        Or.inr (Or.inr (Or.inl ⟨e1, e2, hno, ⟨u, n, hu, hn, by rw [hres, hx.1]⟩, hst⟩))⟩)))
    · obtain ⟨sb, hx⟩ := extiende_cabe h64 _ _ u hno
      rw [hext] at hx
      simp at hx
  · have eu : u.val = block.slot.val - 1 := by omega
    have hsi : ¬ NoCabe state.justified_slots.bits.val.length
        (VC.FinTrasHeader state).val (block.slot.val - 1) := by
      intro hno
      rw [← eu] at hno
      obtain ⟨n, -, hx⟩ := extiende_no_cabe h64 _ _ u hno
      rw [hext] at hx
      simp at hx
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, a, b, c, d,
      Or.inr (Or.inr (Or.inr ⟨e1, e2, hsi, e3, br, hbr, hd1, hd2, ?_⟩))⟩)))
    rw [extiende_pura h64 _ _ _ _ hext]
    rw [eu]

/-- El header no toca las raices pendientes. -/
theorem header_raices (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hh : HeaderHaceA state block res st') :
    st'.justifications_roots = state.justifications_roots := by
  unfold HeaderHaceA at hh
  rcases hh with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, x, -, -, -, h⟩ |
    ⟨pr, hpr, a, b, c, d, ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, -, h⟩ |
      ⟨e1, e2, e3, e4, br, hbr, hd1, -, -⟩⟩
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [hd1]
    unfold HDR.anclado
    split <;> rfl

theorem sszlist_ext {T : Type} {N : Std.Usize} (a b : ssz.SszList T N)
    (h : a.items.val = b.items.val) : a = b := by
  cases a
  cases b
  simp only [ssz.SszList.mk.injEq]
  exact Subtype.ext h

/-- `HeaderHaceA` determina el resultado y el estado. -/
theorem headerHaceA_unico (state : tipos.State) (block : tipos.Block)
    (res1 res2 : core.result.Result Unit stf.Error) (st1 st2 : tipos.State)
    (h1 : HeaderHaceA state block res1 st1) (h2 : HeaderHaceA state block res2 st2) :
    res1 = res2 ∧ st1 = st2 := by
  unfold HeaderHaceA at h1 h2
  rcases h1 with ⟨a1, r1, s1⟩ | ⟨a1, a2, r1, s1⟩ | ⟨a1, a2, a3, r1, s1⟩ |
    ⟨a1, a2, a3, x1, hx1, a4, r1, s1⟩ |
    ⟨pr1, hpr1, a1, a2, a3, a4, ⟨a5, r1, s1⟩ | ⟨a5, a6, ⟨g1, l1, hg1, hl1, r1⟩, s1⟩ |
      ⟨a5, a6, n1, ⟨u1, m1, hu1, hm1, r1⟩, s1⟩ |
      ⟨a5, a6, n1, r1, br1, hbr1, d1, d2, d3⟩⟩ <;>
  rcases h2 with ⟨b1, r2, s2⟩ | ⟨b1, b2, r2, s2⟩ | ⟨b1, b2, b3, r2, s2⟩ |
    ⟨b1, b2, b3, x2, hx2, b4, r2, s2⟩ |
    ⟨pr2, hpr2, b1, b2, b3, b4, ⟨b5, r2, s2⟩ | ⟨b5, b6, ⟨g2, l2, hg2, hl2, r2⟩, s2⟩ |
      ⟨b5, b6, n2, ⟨u2, m2, hu2, hm2, r2⟩, s2⟩ |
      ⟨b5, b6, n2, r2, br2, hbr2, f1, f2, f3⟩⟩
  all_goals try (have epr : pr1 = pr2 := by
                   rw [hpr1] at hpr2
                   cases hpr2
                   rfl
                 subst epr)
  all_goals try (have ex : x1 = x2 := UScalar.eq_of_val_eq (by rw [hx1, hx2])
                 subst ex)
  all_goals try (have eg : g1 = g2 := UScalar.eq_of_val_eq (by rw [hg1, hg2])
                 subst eg)
  all_goals try (have el : l1 = l2 := UScalar.eq_of_val_eq (by rw [hl1, hl2])
                 subst el)
  all_goals try (have eu : u1 = u2 := UScalar.eq_of_val_eq (by omega)
                 subst eu)
  all_goals try (have em : m1 = m2 := UScalar.eq_of_val_eq (by rw [hm1, hm2])
                 subst em)
  all_goals try first
    | exact absurd b1 a1
    | exact absurd a1 b1
    | omega
    | exact absurd a3 b3
    | exact absurd b3 a3
    | exact absurd (UScalar.eq_of_val_eq (by rw [hx1, b4])) a4
    | exact absurd (UScalar.eq_of_val_eq (by rw [hx2, a4])) b4
    | exact absurd b5 a5
    | exact absurd a5 b5
    | exact absurd n1 n2
    | exact absurd n2 n1
    | exact ⟨r1.trans r2.symm, s1.trans s2.symm⟩
  -- los dos aceptan
  have ebr : br1 = br2 := by
    rw [hbr1] at hbr2
    cases hbr2
    rfl
  subst ebr
  have eh : st1.historical_block_hashes = st2.historical_block_hashes :=
    sszlist_ext _ _ (by rw [d2, f2])
  have ej : st1.justified_slots = st2.justified_slots :=
    IDA.bitlist_ext _ _ (by rw [d3, f3])
  rw [eh, ej] at d1
  exact ⟨r1.trans r2.symm, d1.trans f1.symm⟩

/- ====================================================================
   3. `process_block` y `state_transition`, exactas sobre lo que llaman.
   ==================================================================== -/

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

/-- La comparacion por distinto de dos raices, exacta. -/
theorem ne_exacta_spec (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialEq.ne.default tipos.H256.Insts.CoreCmpPartialEqH256 a b
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ a ≠ b ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    obtain ⟨b', hb⟩ := NP5.h256_eq_devuelve a b
    have hiff := RZ.h256_eq_iff a b b' hb
    unfold core.cmp.PartialEq.ne.default at hr
    have hr' : (do let b ← tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
                   ok (decide (b = false))) = ok r := hr
    rw [hb] at hr'
    have e : decide (b' = false) = r := by
      simpa using hr'
    rw [← e]
    cases b' <;> simp_all)

/-- Lo que hace `process_block` en terminos de las dos funciones que llama. -/
def BloqueHizo (state : tipos.State) (block : tipos.Block)
    (r : (core.result.Result Unit stf.Error) × tipos.State) : Prop :=
  ∃ resH st1, stf.process_block_header state block = ok (resH, st1) ∧
    ((∃ e, resH = .Err e ∧ r = (.Err e, st1)) ∨
     (resH = .Ok () ∧ ∃ resA st2,
        stf.process_attestations st1 block.body.attestations = ok (resA, st2) ∧
        r = (resA, st2)))

section
attribute [local spec] HDR.branch_exacta_spec HDR.from_residual_exacta_spec
  ST3T.time_block_spec header_refleja atts_refleja

theorem process_block_exacta_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ BloqueHizo state block r ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  -- el header y las attestations siguieron
  · rename_i g p1 hh cf1 u1 x1 p2 ha cf2 u2 x2 b1 b2
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Err e => cases b2.2 e rfl
      | Ok v2 => exact ⟨.Ok (), st1, hh, Or.inr ⟨rfl, .Ok (), st2, ha, rfl⟩⟩
  -- las attestations cortaron
  · rename_i g p1 hh cf1 u1 x1 p2 ha cf2 res x2 b2 rr hr b1
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Ok v => cases b2.1 v rfl
      | Err e =>
        have e1 := b2.2 e rfl
        cases e1
        have e2 := hr e rfl
        subst e2
        exact ⟨.Ok (), st1, hh, Or.inr ⟨rfl, .Err e, st2, ha, rfl⟩⟩
  -- el header corto
  · rename_i g p1 hh cf1 res x1 b1 rr hr
    obtain ⟨res1, st1⟩ := p1
    cases res1 with
    | Ok v => cases b1.1 v rfl
    | Err e =>
      have e1 := b1.2 e rfl
      cases e1
      have e2 := hr e rfl
      subst e2
      exact ⟨.Err e, st1, hh, Or.inl ⟨e, rfl, rfl⟩⟩
end

/-- `process_block`, exacta sobre lo que llama. -/
theorem process_block_exacta (state : tipos.State) (block : tipos.Block)
    (r : (core.result.Result Unit stf.Error) × tipos.State)
    (h : stf.process_block state block = ok r) : BloqueHizo state block r :=
  of_triple_mayThrow (process_block_exacta_spec state block) h

/-- Lo que hace `state_transition` en terminos de lo que llama. -/
def TransicionHizo (state : tipos.State) (block : tipos.Block)
    (r : (core.result.Result Unit stf.Error) × tipos.State) : Prop :=
  ∃ resS st1, stf.process_slots state block.slot = ok (resS, st1) ∧
    ((∃ e, resS = .Err e ∧ r = (.Err e, st1)) ∨
     (resS = .Ok () ∧ ∃ resB st2, stf.process_block st1 block = ok (resB, st2) ∧
        ((∃ e, resB = .Err e ∧ r = (.Err e, st2)) ∨
         (resB = .Ok () ∧
            ∃ h, tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root st2 = ok h ∧
              ((block.state_root ≠ h ∧
                  r = (.Err (.StateRootMismatch block.state_root h), st2)) ∨
               (block.state_root = h ∧ r = (.Ok (), st2)))))))

section
attribute [local spec] HDR.branch_exacta_spec HDR.from_residual_exacta_spec
  ne_exacta_spec ST3T.time_transition_spec PS.state_hash_refleja
  slots_refleja block_refleja

theorem state_transition_exacta_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ TransicionHizo state block r ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  -- la raiz del estado no coincide
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 u2 x2 raiz hraiz bb hbt hiff b1 b2
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Err e => cases b2.2 e rfl
      | Ok v2 =>
        exact ⟨.Ok (), st1, hs, Or.inr ⟨rfl, .Ok (), st2, hb,
          Or.inr ⟨rfl, raiz, hraiz, Or.inl ⟨hiff.mp hbt, rfl⟩⟩⟩⟩
  -- coincide
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 u2 x2 raiz hraiz bb hbt hiff b1 b2
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Err e => cases b2.2 e rfl
      | Ok v2 =>
        exact ⟨.Ok (), st1, hs, Or.inr ⟨rfl, .Ok (), st2, hb,
          Or.inr ⟨rfl, raiz, hraiz,
            Or.inr ⟨Classical.byContradiction (fun hne => hbt (hiff.mpr hne)), rfl⟩⟩⟩⟩
  -- `process_block` corto
  · rename_i g p1 hs cf1 u1 x1 p2 hb cf2 res x2 b2 rr hr b1
    obtain ⟨res1, st1⟩ := p1
    obtain ⟨res2, st2⟩ := p2
    cases res1 with
    | Err e => cases b1.2 e rfl
    | Ok v1 =>
      cases res2 with
      | Ok v => cases b2.1 v rfl
      | Err e =>
        have e1 := b2.2 e rfl
        cases e1
        have e2 := hr e rfl
        subst e2
        exact ⟨.Ok (), st1, hs, Or.inr ⟨rfl, .Err e, st2, hb, Or.inl ⟨e, rfl, rfl⟩⟩⟩
  -- `process_slots` corto
  · rename_i g p1 hs cf1 res x1 b1 rr hr
    obtain ⟨res1, st1⟩ := p1
    cases res1 with
    | Ok v => cases b1.1 v rfl
    | Err e =>
      have e1 := b1.2 e rfl
      cases e1
      have e2 := hr e rfl
      subst e2
      exact ⟨.Err e, st1, hs, Or.inl ⟨e, rfl, rfl⟩⟩
end

/-- `state_transition`, exacta sobre lo que llama. -/
theorem state_transition_exacta (state : tipos.State) (block : tipos.Block)
    (r : (core.result.Result Unit stf.Error) × tipos.State)
    (h : stf.state_transition state block = ok r) : TransicionHizo state block r :=
  of_triple_mayThrow (state_transition_exacta_spec state block) h

/- ====================================================================
   4. La especificacion de la transicion entera.
   ==================================================================== -/

/-- **La especificacion abstracta de `state_transition`, entera.** Todo lo
    que la funcion puede devolver y el estado que deja, acepte o rechace,
    sin nombrar ninguna estructura de datos auxiliar: ni el mapa de votos,
    ni el `HashMap`, ni las funciones del crate que manejan la ventana. Son,
    en el orden en que se chequean: el slot del bloque contra el del estado;
    la raiz que se guarda en el ultimo header; el header (`HeaderHaceA`);
    las attestations (`ABS.HaceA`); y la raiz del estado que trae el bloque
    contra el hash del estado que quedo. El hash es una funcion de la que no
    se supone nada. -/
def TransicionA (state : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (st' : tipos.State) : Prop :=
  (block.slot.val ≤ state.slot.val ∧
     res = .Err (.StateSlotIsNewer block.slot state.slot) ∧ st' = state) ∨
  (state.slot.val < block.slot.val ∧
   ∃ (raiz : tipos.H256) (resH : core.result.Result Unit stf.Error) (st2 : tipos.State),
     (state.latest_block_header.state_root = tipos.H256.ZERO →
        tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root state = ok raiz) ∧
     (state.latest_block_header.state_root ≠ tipos.H256.ZERO →
        raiz = state.latest_block_header.state_root) ∧
     HeaderHaceA (PS.conRaiz state raiz block.slot) block resH st2 ∧
     ((∃ e, resH = .Err e ∧ res = .Err e ∧ st' = st2) ∨
      (resH = .Ok () ∧
       ∃ (resA : core.result.Result Unit stf.Error) (st3 : tipos.State),
         ABS.HaceA st2 block.body.attestations resA st3 ∧
         ((∃ e, resA = .Err e ∧ res = .Err e ∧ st' = st3) ∨
          (resA = .Ok () ∧
           ∃ h, tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root st3 = ok h ∧
             ((block.state_root ≠ h ∧
                 res = .Err (.StateRootMismatch block.state_root h) ∧ st' = st3) ∨
              (block.state_root = h ∧ res = .Ok () ∧ st' = st3)))))))

/-- El crate cumple la especificacion entera, acepte o rechace. -/
theorem cumple_transicionA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition state block = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    TransicionA state block res st' := by
  obtain ⟨resS, st1, hS, hc⟩ :=
    state_transition_exacta state block (res, st') h
  obtain ⟨hle, hlt⟩ := PS.process_slots_exacta state block.slot (resS, st1) hS
  by_cases hcmp : block.slot.val ≤ state.slot.val
  -- el slot del bloque no esta en el futuro
  · have e := hle hcmp
    cases e
    rcases hc with ⟨e, he, hr⟩ | ⟨hok, -⟩
    · cases he
      cases hr
      exact Or.inl ⟨hcmp, rfl, rfl⟩
    · cases hok
  · obtain ⟨raiz, hz, hnz, e⟩ := hlt (by omega)
    cases e
    rcases hc with ⟨e, he, -⟩ | ⟨-, resB, st2, hB, hc2⟩
    · cases he
    · obtain ⟨resH, sth, hH, hc3⟩ :=
        process_block_exacta _ block (resB, st2) hB
      have hhz := header_haceA h64 _ sth block resH
        (HDR.process_block_header_exacta h64 _ sth block resH hH)
      refine Or.inr ⟨by omega, raiz, resH, sth, hz, hnz, hhz, ?_⟩
      rcases hc3 with ⟨e, he, hr⟩ | ⟨hok, resA, st3, hA, hr⟩
      -- el header rechaza
      · cases he
        cases hr
        rcases hc2 with ⟨e', he', hr'⟩ | ⟨hok', -⟩
        · cases he'
          cases hr'
          exact Or.inl ⟨e, rfl, rfl, rfl⟩
        · cases hok'
      · cases hok
        cases hr
        have hnd' : sth.justifications_roots.items.val.Nodup := by
          rw [header_raices _ sth block _ hhz]
          exact hnd
        have hha := ABS.cumple_haceA h64 sth st2 block.body.attestations resB hA hnd'
        refine Or.inr ⟨rfl, resB, st2, hha, ?_⟩
        rcases hc2 with ⟨e', he', hr'⟩ | ⟨hok', hh, hhash, hfin⟩
        -- las attestations rechazan
        · cases he'
          cases hr'
          exact Or.inl ⟨e', rfl, rfl, rfl⟩
        -- se llega al chequeo de la raiz del estado
        · cases hok'
          refine Or.inr ⟨rfl, hh, hhash, ?_⟩
          rcases hfin with ⟨hne, hr'⟩ | ⟨heq, hr'⟩
          · cases hr'
            exact Or.inl ⟨hne, rfl, rfl⟩
          · cases hr'
            exact Or.inr ⟨heq, rfl, rfl⟩

/-- **La especificacion entera determina el resultado y el estado.** -/
theorem transicionA_unico (state : tipos.State) (block : tipos.Block)
    (res1 res2 : core.result.Result Unit stf.Error) (st1 st2 : tipos.State)
    (h1 : TransicionA state block res1 st1) (h2 : TransicionA state block res2 st2) :
    res1 = res2 ∧ st1 = st2 := by
  rcases h1 with ⟨a, r1, s1⟩ | ⟨a, raiz, resH, sh, z1, n1, hh1, c1⟩ <;>
  rcases h2 with ⟨b, r2, s2⟩ | ⟨b, raiz', resH', sh', z2, n2, hh2, c2⟩
  · exact ⟨r1.trans r2.symm, s1.trans s2.symm⟩
  · omega
  · omega
  · have er : raiz = raiz' := by
      by_cases hz : state.latest_block_header.state_root = tipos.H256.ZERO
      · have e := z1 hz
        rw [z2 hz] at e
        cases e
        rfl
      · rw [n1 hz, n2 hz]
    subst er
    obtain ⟨e1, e2⟩ := headerHaceA_unico _ block resH resH' sh sh' hh1 hh2
    subst e1
    subst e2
    rcases c1 with ⟨e, he, r1, s1⟩ | ⟨hok, resA, sa, ha1, d1⟩ <;>
    rcases c2 with ⟨e', he', r2, s2⟩ | ⟨hok', resA', sa', ha2, d2⟩
    · rw [he] at he'
      cases he'
      exact ⟨r1.trans r2.symm, s1.trans s2.symm⟩
    · rw [he] at hok'
      cases hok'
    · rw [hok] at he'
      cases he'
    · obtain ⟨e1, e2⟩ :=
        ABS.haceA_unico sh block.body.attestations resA resA' sa sa' ha1 ha2
      subst e1
      subst e2
      rcases d1 with ⟨e, he, r1, s1⟩ | ⟨hok1, h, hh, f1⟩ <;>
      rcases d2 with ⟨e', he', r2, s2⟩ | ⟨hok2, h', hh', f2⟩
      · rw [he] at he'
        cases he'
        exact ⟨r1.trans r2.symm, s1.trans s2.symm⟩
      · rw [he] at hok2
        cases hok2
      · rw [hok1] at he'
        cases he'
      · rw [hh] at hh'
        cases hh'
        rcases f1 with ⟨p, r1, s1⟩ | ⟨p, r1, s1⟩ <;>
        rcases f2 with ⟨q, r2, s2⟩ | ⟨q, r2, s2⟩
        · exact ⟨r1.trans r2.symm, s1.trans s2.symm⟩
        · exact absurd q p
        · exact absurd p q
        · exact ⟨r1.trans r2.symm, s1.trans s2.symm⟩

/-- **El crate cumple la especificacion de la transicion entera, y la
    especificacion deja un unico resultado y un unico estado.** Vale para el
    bloque aceptado y para el rechazado: cualquier otra implementacion que
    la cumpla acepta y rechaza lo mismo, con el mismo error, y deja el mismo
    estado. -/
theorem state_transition_transicionA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition state block = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    TransicionA state block res st' ∧
    ∀ res'' st'', TransicionA state block res'' st'' → res'' = res ∧ st'' = st' := by
  have hd := cumple_transicionA h64 state st' block res h hnd
  exact ⟨hd, fun res'' st'' h2 => transicionA_unico state block res'' res st'' st' h2 hd⟩

/-- Lo mismo en todo estado alcanzable desde el genesis. -/
theorem state_transition_transicionA_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (halc : GEN.Alcanzable state)
    (h : stf.state_transition state block = ok (res, st')) :
    TransicionA state block res st' ∧
    ∀ res'' st'', TransicionA state block res'' st'' → res'' = res ∧ st'' = st' :=
  state_transition_transicionA h64 state st' block res h (RZ.alcanzable_raices state halc).1

end TRA
