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
import MiniStf.Verification.ProofObligations.Terminacion

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 22 — la transicion no toca los validadores

   `state_transition_devuelve` (teorema 21) pide tres cosas del estado de
   entrada: los dos invariantes, `VentanaNoPasa` e `HistorialAcotado`, y que
   haya a lo sumo 4096 validadores. Los dos invariantes ya se sabia que se
   conservan (teoremas 12 y 13). Aca se prueba lo mismo para la tercera, por
   el camino mas corto: la transicion no cambia el campo `validators`.

   - `process_slots` y `process_block_header` no lo tocan (teorema 21).
   - `try_finalize` cambia `latest_finalized` y `justified_slots`, y nada
     mas.
   - `serialize_justifications` cambia `justifications_roots` y
     `justifications_validators`, y nada mas. OJO con el nombre:
     `justifications_validators` es la lista plana de votos, no el
     registro de validadores.
   - el loop de attestations lleva "los validadores son los del principio"
     como invariante.

   Con eso, `state_transition_conserva_hipotesis` junta las tres: si valen
   antes del bloque, valen despues, acepte el bloque o lo rechace. Es lo
   que hace falta para encadenar bloques sin volver a suponer nada sobre el
   estado: alcanza con suponerlo una vez, sobre el estado del que se parte.

   Lo que NO queda cubierto por este encadenamiento: la cota "raices
   pendientes mas attestations del bloque", que depende de cada bloque y no
   es un invariante (teorema 26); y que las hipotesis valgan en el genesis
   (teorema 23).

   Son resultados parciales ("si devuelve"), como los de los teoremas 6 a 8.

   Control negativo, en la bitacora: si el loop no sabe que `try_finalize`
   deja los validadores, quedan abiertas justo esas metas.
   =========================================================================== -/

namespace RV
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 NP5 NP6 NP7 NP8 MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- `serialize_justifications` no toca los validadores. -/
theorem serialize_no_toca_validadores
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.validators = state.validators := by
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

theorem serialize_validadores_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow (fun r => ⌜ r.validators = st.validators ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => serialize_no_toca_validadores st v j vc hv)

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_spec shift_trivial_spec
  MV.suma_u64_cualquiera_spec ST3H.a_usize_spec

theorem try_finalize_validadores_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1.validators = state.validators ⌝) ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  all_goals first
    | rfl
    | trivial
end

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  is_valid_vote_spec primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec
  try_finalize_validadores_spec

theorem process_attestations_loop_validadores_spec
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1.validators = s0.validators ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.validators = s0.validators)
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
  bitlist_len_spec serialize_validadores_spec
  process_attestations_loop_validadores_spec

theorem process_attestations_validadores_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.validators = state.validators ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
end

theorem header_validadores_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.validators = state.validators ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv =>
    (of_triple_mayThrow (header_registro_spec state block) hv).1)

theorem slots_validadores_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.validators = state.validators ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨res, st'⟩ := v
    exact (process_slots_no_toca_registro state st' t res hv).1)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3T.time_block_spec header_validadores_spec process_attestations_validadores_spec

theorem process_block_validadores_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.validators = state.validators ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | (simp_all; done)
    | grind
end

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_validadores_spec process_block_validadores_spec

theorem state_transition_validadores_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.validators = state.validators ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | (simp_all; done)
    | grind
end

/-- La transicion de un bloque no cambia los validadores, acepte el bloque o
    lo rechace. -/
theorem state_transition_no_toca_validadores
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition state block = ok (res, state')) :
    state'.validators = state.validators :=
  of_triple_mayThrow (state_transition_validadores_spec state block) h

/-- Las tres hipotesis sobre el estado que pide `state_transition_devuelve`
    se conservan: si valen antes del bloque, valen despues. -/
theorem state_transition_conserva_hipotesis
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hval : state.validators.items.val.length ≤ 4096)
    (h : stf.state_transition state block = ok (res, state')) :
    VentanaNoPasa state' ∧ HistorialAcotado state' ∧
    state'.validators.items.val.length ≤ 4096 := by
  obtain ⟨hv', hh'⟩ := state_transition_conserva_acotado state state' block res h64 hv hh h
  refine ⟨hv', hh', ?_⟩
  rw [state_transition_no_toca_validadores state state' block res h]
  exact hval

end RV

/- ===========================================================================
   Teorema 23 — el genesis, y los estados alcanzables

   Hasta aca casi todo decia "si valia antes del bloque, vale despues". Faltaba
   el punto de partida. `State::from_genesis` de ethlambda se agrego al crate
   (src/tipos.rs, copiada sin cambios) y se tradujo sin tocar nada.

   Que se prueba del genesis:

   - `genesis_devuelve`: devuelve si los validadores entran en el registro,
     y lo que devuelve es el estado inicial (`EsGenesis`): slot cero, sin
     historial, sin ventana, sin raices pendientes, los dos checkpoints
     iguales y en el slot cero. Pide ademas que el hash del cuerpo vacio
     devuelva, por la razon de siempre: el hash es un sustituto.
   - `genesis_exige_validadores`: al reves. Si devuelve, habia a lo sumo 4096
     validadores. Con mas, el `unwrap` del `try_from` aborta.
   - `genesis_cumple_hipotesis`: el estado inicial cumple los dos invariantes,
     la cota de validadores y el caso base de `ST-4`.

   Y con eso, `Alcanzable`: los estados a los que se llega desde el genesis
   aplicando `state_transition`. Cuenta tambien el estado que queda cuando un
   bloque se rechaza, que es lo conservador.

   - `alcanzable_cumple`: en todo estado alcanzable valen los dos invariantes,
     la cota de validadores y `ST-4`. Es induccion: el genesis da el caso
     base, y los teoremas 12, 13, 22 y 8 dan el paso.
   - `st4_alcanzable`: `ST-4`, que estaba solo en su paso inductivo, completa.
   - `state_transition_devuelve_alcanzable`: la transicion no entra en panico
     en ningun estado alcanzable. De las hipotesis sobre el ESTADO que pedia
     el teorema 21 no queda ninguna.

   Lo que el resultado final sigue pidiendo: `usize` de 64 bits; que el hash
   devuelva; y la cota "raices pendientes mas attestations del bloque", que
   depende de cada bloque y no es un invariante. (El teorema 26 la reemplaza
   por un invariante.)

   Lo que NO esta aca: que el checkpoint justificado esta en el historial. Es
   falso en el estado inicial, que no tiene historial; lo establece el primer
   bloque aceptado. Es el teorema 24.

   Control negativo, en la bitacora: sin la cota de validadores, lo que queda
   abierto en `from_genesis` es exactamente esa cota.
   =========================================================================== -/

namespace GEN
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 NP5 NP6 NP7 NP8 RV MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- Las piezas de `from_genesis`. -/

theorem ssz_default_total (T : Type) (N : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.Insts.CoreDefaultDefault.default T N
    ⦃ ⇓ r => ⌜ r.items.val = [] ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨{ items := Slice.new T }, ?_, rfl⟩
    simp [ssz.SszList.Insts.CoreDefaultDefault.default, ssz.SszList.new,
      alloc.vec.Vec.new, rust_primitives.sequence.seq_empty])

theorem body_default_total :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockBody.Insts.CoreDefaultDefault.default
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold tipos.BlockBody.Insts.CoreDefaultDefault.default
  hax_mvcgen [ssz_default_total]

theorem checkpoint_default_total :
    ⦃ ⌜ True ⌝ ⦄ tipos.Checkpoint.Insts.CoreDefaultDefault.default
    ⦃ ⇓ r => ⌜ r.slot = 0#u64 ⌝ ⦄ := by
  unfold tipos.Checkpoint.Insts.CoreDefaultDefault.default
    tipos.H256.Insts.CoreDefaultDefault.default
    core.U64.Insts.CoreDefaultDefault.default
  hax_mvcgen

/-- `try_from` de un `Vec`: si da `Ok`, lo que queda es ese vector y entraba
    en la capacidad. -/
theorem try_from_cota_spec {T : Type} (N : Std.Usize) (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄
    ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from N v
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ l, r = core.result.Result.Ok l →
        l.items = v ∧ v.val.length ≤ N.val ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr l hl => by
    subst hl
    by_cases h : N.val < v.val.length
    · simp [ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from,
        alloc.vec.Vec.len, rust_primitives.sequence.seq_len, h] at hr
    · simp [ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from,
        alloc.vec.Vec.len, rust_primitives.sequence.seq_len, h] at hr
      subst hr
      exact ⟨rfl, by omega⟩)

theorem unwrap_modelo_spec {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.unwrap inst r
    ⦃ PostCond.mayThrow (fun t => ⌜ r = core.result.Result.Ok t ⌝) ⦄ :=
  triple_mayThrow_of (fun t ht => by
    unfold core.result.Result.unwrap at ht
    cases r with
    | Ok x =>
      simp only [RustM.ok.injEq] at ht
      rw [ht]
    | Err e => simp [core.panicking.internal.panic] at ht)

theorem unwrap_total {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) :
    ⦃ ⌜ ∃ t, r = core.result.Result.Ok t ⌝ ⦄ core.result.Result.unwrap inst r
    ⦃ ⇓ v => ⌜ r = core.result.Result.Ok v ⌝ ⦄ := by
  cases r with
  | Ok x => simp [core.result.Result.unwrap, Triple, WP.wp, PredTrans.apply]
  | Err e => simp [Triple, WP.wp, PredTrans.apply]

theorem body_hash_trivial (b : tipos.BlockBody) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

/-- El estado inicial, tal como lo arma `from_genesis`. -/
def EsGenesis (vs : alloc.vec.Vec tipos.Validator) (st : tipos.State) : Prop :=
  st.slot = 0#u64 ∧
  st.latest_block_header.slot = 0#u64 ∧
  st.historical_block_hashes.items.val = [] ∧
  st.justified_slots.bits.val = [] ∧
  st.latest_justified.slot = 0#u64 ∧
  st.latest_finalized = st.latest_justified ∧
  st.validators.items = vs ∧
  st.justifications_roots.items.val = [] ∧
  st.justifications_validators.bits.val = [] ∧
  vs.val.length ≤ 4096

section
attribute [local spec] body_default_total body_hash_trivial try_from_cota_spec
  unwrap_modelo_spec bl_new_total checkpoint_default_total ssz_default_total

/-- Lo que devuelve `from_genesis`, cuando devuelve. -/
theorem from_genesis_spec (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.from_genesis t vs
    ⦃ PostCond.mayThrow (fun r => ⌜ EsGenesis vs r ⌝) ⦄ := by
  unfold tipos.State.from_genesis
  hax_mvcgen
  rename_i bb h r hr l hl js hjs jv hjv c hc sl hsl
  obtain ⟨hit, hcap⟩ := hr l hl
  exact ⟨rfl, rfl, hsl, hjs, hc, rfl, hit, hsl, hjv, by scalar_tac⟩
end

section
attribute [local spec] body_default_total body_hash_total try_from_total
  unwrap_total bl_new_total checkpoint_default_total ssz_default_total

theorem from_genesis_total_spec (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator)
    (hd : HashDevuelve) (hv : vs.val.length ≤ 4096) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.from_genesis t vs ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold tipos.State.from_genesis
  hax_mvcgen
  all_goals first
    | exact hd.cuerpo _
    | assumption
    | scalar_tac
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- `from_genesis` devuelve si los validadores entran en el registro (y el
    hash del cuerpo vacio devuelve), y lo que devuelve es el estado inicial. -/
theorem genesis_devuelve (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator)
    (hd : HashDevuelve) (hv : vs.val.length ≤ 4096) :
    ∃ st, tipos.State.from_genesis t vs = ok st ∧ EsGenesis vs st := by
  obtain ⟨st, hst, -⟩ := of_triple_total (from_genesis_total_spec t vs hd hv)
  exact ⟨st, hst, of_triple_mayThrow (from_genesis_spec t vs) hst⟩

/-- Y al reves: si devuelve, los validadores entraban. Con mas de 4096 el
    `unwrap` aborta. -/
theorem genesis_exige_validadores (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator)
    (st : tipos.State) (h : tipos.State.from_genesis t vs = ok st) :
    vs.val.length ≤ 4096 :=
  (of_triple_mayThrow (from_genesis_spec t vs) h).2.2.2.2.2.2.2.2.2

/-- El estado inicial cumple las tres hipotesis sobre el estado que pide
    `state_transition_devuelve`, y el caso base de `ST-4`. -/
theorem genesis_cumple_hipotesis (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator)
    (st : tipos.State) (h : tipos.State.from_genesis t vs = ok st) :
    VentanaNoPasa st ∧ HistorialAcotado st ∧
    st.validators.items.val.length ≤ 4096 ∧
    st.latest_finalized.slot ≤ st.latest_justified.slot := by
  obtain ⟨-, hhs, hhist, hjs, hlj, hlf, hval, -, -, hcap⟩ :=
    of_triple_mayThrow (from_genesis_spec t vs) h
  refine ⟨ventanaNoPasa_inicial st hjs ?_, historialAcotado_inicial st hhist ?_, ?_, ?_⟩
  · rw [hlf, hlj]
    rfl
  · rw [hhs]
    rfl
  · rw [hval]
    exact hcap
  · rw [hlf]

/-- Los estados a los que se llega desde el genesis aplicando la transicion.
    Cuenta TAMBIEN el estado que queda cuando un bloque se rechaza: la
    transicion modifica el estado en el lugar, y el enunciado no depende de
    que el que llama lo descarte. -/
inductive Alcanzable : tipos.State → Prop
  | genesis (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) (st : tipos.State) :
      tipos.State.from_genesis t vs = ok st → Alcanzable st
  | paso (st st' : tipos.State) (block : tipos.Block)
      (res : core.result.Result Unit stf.Error) :
      Alcanzable st → stf.state_transition st block = ok (res, st') → Alcanzable st'

/-- En todo estado alcanzable valen los dos invariantes, la cota de
    validadores y `ST-4`. -/
theorem alcanzable_cumple (st : tipos.State)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st) :
    VentanaNoPasa st ∧ HistorialAcotado st ∧
    st.validators.items.val.length ≤ 4096 ∧
    st.latest_finalized.slot ≤ st.latest_justified.slot := by
  induction ha with
  | genesis t vs st h => exact genesis_cumple_hipotesis t vs st h
  | paso st st' block res _ h ih =>
    obtain ⟨hv, hh, hval, h4⟩ := ih
    obtain ⟨hv', hh', hval'⟩ :=
      state_transition_conserva_hipotesis st st' block res h64 hv hh hval h
    exact ⟨hv', hh', hval',
      ST4.state_transition_justificado_ge_finalizado st st' block res h4 h⟩

/-- `ST-4`, completa: en todo estado alcanzable el slot finalizado no supera
    al justificado. -/
theorem st4_alcanzable (st : tipos.State)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st) :
    st.latest_finalized.slot ≤ st.latest_justified.slot :=
  (alcanzable_cumple st h64 ha).2.2.2

/-- La transicion no entra en panico en ningun estado alcanzable. De las
    hipotesis sobre el estado no queda ninguna: salen del genesis. -/
theorem state_transition_devuelve_alcanzable (st : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64) (hd : HashDevuelve)
    (ha : Alcanzable st)
    (hraices : st.justifications_roots.items.val.length +
                 block.body.attestations.items.val.length ≤ 262144) :
    ∃ r, stf.state_transition st block = ok r := by
  obtain ⟨hv, hh, hval, -⟩ := alcanzable_cumple st h64 ha
  exact state_transition_devuelve st block h64 hd hval hraices hv hh

end GEN

/- ===========================================================================
   Teorema 24 — `ST-7` desde el genesis

   El teorema 7 (`ST-7`: no hay cambio de raiz en el mismo slot) pedia dos
   cosas del estado: que el ultimo header no fuera el del genesis (`hnz`) y
   que el checkpoint justificado estuviera en el historial (`hhist`). La
   primera es del catalogo. La segunda era nuestra, se conservaba, y no
   estaba establecida: en el estado inicial es FALSA, porque no hay
   historial. Aca se establece.

   Desde el 15 dic 2026 el teorema 7 ya no pide `hhist`: con la comparacion
   estricta del parche de ethlambda no hace falta. Lo de aca queda como
   propiedad del estado: pasado el anclaje, el justificado esta en el
   historial.

   El invariante tiene dos casos (`Inv7`):

   - `Inicial`: todavia no se acepto ningun bloque. El ultimo header es el
     del genesis, el historial esta vacio y el justificado esta en el slot 0.
   - `Anclado`: el ultimo header ya no es el del genesis y el justificado
     esta en el historial.

   Se pasa de un caso al otro en un solo lugar: el primer
   `process_block_header` que acepta. Ahi ethlambda hace el anclaje -- le
   pone al justificado y al finalizado la raiz del header del genesis -- y
   agrega ESA MISMA raiz al historial, que estaba vacio. Queda en la
   posicion 0, que es el slot del justificado. Es `header_ancla_spec`, el
   unico lema nuevo sobre el codigo; el resto es composicion de los
   teoremas 6, 7, 8 y 13.

   Un detalle que hubo que mirar: `process_block_header` puede rechazar
   DESPUES de anclar (el error `SlotGapTooLarge`), y el estado queda con la
   raiz cambiada. No rompe nada: `Inicial` no dice nada de la raiz, solo del
   slot.

   Que se prueba:

   - `aceptar_saca_del_genesis`: si `process_block_header` acepta, el ultimo
     header deja de ser el del genesis.
   - `state_transition_conserva_inv7`: la transicion conserva el invariante,
     acepte o rechace.
   - `alcanzable_inv7`: vale en todo estado alcanzable.
   - `justificado_en_el_historial`: `hhist`, establecida. En todo estado
     alcanzable que ya paso el anclaje, el justificado esta en el historial.
   - `st7_alcanzable`: `ST-7` sobre los estados alcanzables, con `hnz` como
     unica hipotesis sobre el estado.

   `hnz` queda, y tiene que quedar: en el bloque que ancla, la raiz del
   justificado cambia en el slot 0 a proposito. `ST-7` es falsa para ese
   paso, y por eso el catalogo la enuncia fuera del genesis.

   Pide `usize` de 64 bits, por el teorema 13 (lo que el header le hace al
   historial).

   Controles negativos, en la bitacora: si la raiz que se compara es la del
   justificado de ANTES, o si se saca la hipotesis de estar en el genesis,
   `header_ancla_spec` deja de cerrar; y sin "si acepta",
   `header_sale_del_genesis_spec` queda abierta en las ramas que rechazan.
   =========================================================================== -/

namespace G7
open mini_stf
open Std.Tactic
open ST3 ST7 JS NP NP2 NP3 NP4 NP5 NP6 NP7 NP8 RV GEN MV VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- El estado todavia no acepto ningun bloque: el ultimo header es el del
    genesis, el historial esta vacio y el justificado esta en el slot 0. -/
def Inicial (s : tipos.State) : Prop :=
  s.latest_block_header.slot = 0#u64 ∧
  s.historical_block_hashes.items.val = [] ∧
  s.latest_justified.slot = 0#u64

/-- El estado ya paso el anclaje del genesis y su checkpoint justificado esta
    en el historial. -/
def Anclado (s : tipos.State) : Prop :=
  s.latest_block_header.slot ≠ 0#u64 ∧
  EnElHistorial s.historical_block_hashes s.latest_justified

/-- El invariante: una de las dos. -/
def Inv7 (s : tipos.State) : Prop := Inicial s ∨ Anclado s

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.extend_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec
  ST3H.body_hash_spec ST7.from_residual_err_spec
  take_modelo_spec into_inner_modelo_spec MV.push_largo_spec
  header_loop_prefijo_spec try_from_modelo_spec expect_modelo_spec

/-- El anclaje. Si el ultimo header es el del genesis y `process_block_header`
    acepta, la raiz que le pone al justificado es la misma que agrega al
    historial, justo despues de lo que ya habia. -/
theorem header_ancla_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot = 0#u64 →
            r.1 = core.result.Result.Ok () →
            (state.historical_block_hashes.items.val ++
               [r.2.latest_justified.root]) <+:
              r.2.historical_block_hashes.items.val ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  -- Las ramas que rechazan no devuelven `Ok`. En la que llega al final, el
  -- historial viejo sale con `mem::take`, `push` le agrega la raiz del padre
  -- -- la misma que el anclaje le puso al justificado -- y el lazo de los
  -- slots vacios solo agrega atras.
  all_goals first
    | rfl
    | assumption
    | trivial
    | simp_all
end

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.take_spec
  ST3H.into_inner_spec ST3H.push_spec ST3H.header_loop_spec ST3H.try_from_spec
  ST3H.expect_spec ST3H.extend_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec ST3H.body_hash_spec
  ST7.from_residual_err_spec

/-- Si `process_block_header` acepta, el ultimo header deja de ser el del
    genesis: el slot del bloque es mayor que el del header anterior. -/
theorem header_sale_del_genesis_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1 = core.result.Result.Ok () →
                    r.2.latest_block_header.slot ≠ 0#u64 ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  -- En la rama que acepta, el header nuevo lleva el slot del bloque, y la
  -- segunda validacion ya exigio que fuera mayor que el del header anterior.
  all_goals first
    | rfl
    | trivial
    | scalar_tac
    | simp_all
end

/- ====================================================================
   El invariante, pieza por pieza.
   ==================================================================== -/

/-- `process_block_header` conserva el invariante, y si acepta deja el
    estado anclado. Es el unico lugar donde se pasa de un caso al otro. -/
theorem header_inv7 (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64) (hi : Inv7 state)
    (h : stf.process_block_header state block = ok (res, state')) :
    Inv7 state' ∧ (res = core.result.Result.Ok () → Anclado state') := by
  have hslots := ST3H.process_block_header_no_mueve_slots state state' block res h
  have hpos := of_triple_mayThrow (header_sale_del_genesis_spec state block) h
  rcases hi with ⟨h0, hh, hj⟩ | ⟨hnz, hc⟩
  · -- todavia en el genesis. El justificado sigue en el slot 0: o el header
    -- no lo movio, o lo anclo al genesis (dic 2026), que tambien es el slot 0.
    have hj' : state'.latest_justified.slot = 0#u64 := by
      rcases hslots with ⟨a, -⟩ | ⟨-, a, -⟩
      · rw [a]; exact hj
      · exact a
    have hhist := of_triple_mayThrow (HC.header_historial_spec state block) h h64
      (by rw [hh, h0]; rfl)
    have hanc := of_triple_mayThrow (header_ancla_spec state block) h h0
    have hok : res = core.result.Result.Ok () → Anclado state' := fun e => by
      refine ⟨hpos e, ?_⟩
      obtain ⟨t, ht⟩ := hanc e
      rw [hh] at ht
      unfold EnElHistorial
      rw [← ht, hj']
      simp
    by_cases e : res = core.result.Result.Ok ()
    · exact ⟨Or.inr (hok e), hok⟩
    · obtain ⟨e1, e2⟩ := hhist.2 e
      refine ⟨Or.inl ⟨?_, ?_, ?_⟩, hok⟩
      · rw [e2]; exact h0
      · rw [e1]; exact hh
      · exact hj'
  · -- ya anclado: el header no toca los checkpoints y solo agrega al historial.
    have hnz' := ST2.process_block_header_conserva_no_genesis state state' block res hnz h
    obtain ⟨a1, -, a3⟩ :=
      ST7.process_block_header_no_toca_checkpoints state state' block res hnz h
    have han : Anclado state' := ⟨hnz', by rw [a1]; exact enElHistorial_prefijo hc a3⟩
    exact ⟨Or.inr han, fun _ => han⟩

/-- `process_attestations` conserva "anclado": no toca el ultimo header, y
    el justificado sigue en el historial. -/
theorem atts_anclado (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error) (ha : Anclado state)
    (h : stf.process_attestations state atts = ok (res, state')) :
    Anclado state' := by
  obtain ⟨hnz, hc⟩ := ha
  have hh := of_triple_mayThrow (ST2.process_attestations_header_spec state atts) h
  obtain ⟨-, -, a3⟩ := ST7.process_attestations_adelante state state' atts res h
  exact ⟨by rw [hh]; exact hnz, a3 hc⟩

/-- `process_slots` conserva el invariante: no toca nada de lo que nombra. -/
theorem slots_inv7 (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error) (hi : Inv7 state)
    (h : stf.process_slots state t = ok (res, state')) : Inv7 state' := by
  obtain ⟨h1, -, h3, h4⟩ := process_slots_no_toca state state' t res h
  unfold Inv7 Inicial Anclado at *
  rw [h1, h3, h4]
  exact hi

theorem header_inv7_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        Inv7 state →
        (Inv7 r.2 ∧ (r.1 = core.result.Result.Ok () → Anclado r.2)) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv h64 hi => by
    obtain ⟨res, st'⟩ := v
    exact header_inv7 state st' block res h64 hi hv)

theorem atts_anclado_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ Anclado state → Anclado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv ha => by
    obtain ⟨res, st'⟩ := v
    exact atts_anclado state st' atts res ha hv)

theorem slots_inv7_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ Inv7 state → Inv7 r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hi => by
    obtain ⟨res, st'⟩ := v
    exact slots_inv7 state st' t res hi hv)

section
attribute [local spec] branch_modelo_spec ST7.from_residual_err_spec
  ST3T.time_block_spec header_inv7_spec atts_anclado_spec

theorem process_block_inv7_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        Inv7 state → Inv7 r.2 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals (
    have h64 := (by assumption : UScalarTy.Usize.numBits = 64)
    have hp := (by assumption : Inv7 state)
    obtain ⟨hnp, hju⟩ :=
      (by assumption : _ = 64 → Inv7 state → _) h64 hp
    first
      -- el header acepto: quedo anclado y attestations lo conserva.
      | (have hj1 := hju ((by assumption :
           ∀ v : Unit, _ = core.result.Result.Ok v) ())
         exact Or.inr ((by assumption : Anclado _ → Anclado _) hj1))
      -- el header rechazo: vale lo que dejo.
      | exact hnp)
end

section
attribute [local spec] branch_modelo_spec ST7.from_residual_err_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_inv7_spec process_block_inv7_spec

theorem state_transition_inv7_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        Inv7 state → Inv7 r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals (
    have hp := (by assumption : Inv7 state)
    have hs := (by assumption : Inv7 state → Inv7 _) hp
    first
      | exact (by assumption : _ = 64 → Inv7 _ → Inv7 _) (by assumption) hs
      | exact hs)
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- La transicion de un bloque conserva el invariante, acepte o rechace. -/
theorem state_transition_conserva_inv7
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64) (hi : Inv7 state)
    (h : stf.state_transition state block = ok (res, state')) : Inv7 state' :=
  of_triple_mayThrow (state_transition_inv7_spec state block) h h64 hi

/-- En todo estado alcanzable vale el invariante. -/
theorem alcanzable_inv7 (st : tipos.State)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st) : Inv7 st := by
  induction ha with
  | genesis t vs st h =>
    obtain ⟨-, hhs, hhist, -, hlj, -⟩ := of_triple_mayThrow (from_genesis_spec t vs) h
    exact Or.inl ⟨hhs, hhist, hlj⟩
  | paso st st' block res _ h ih =>
    exact state_transition_conserva_inv7 st st' block res h64 ih h

/-- La coherencia con el historial, establecida: en todo estado
    alcanzable que ya paso el anclaje del genesis, el checkpoint justificado
    esta en el historial. -/
theorem justificado_en_el_historial (st : tipos.State)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st)
    (hnz : st.latest_block_header.slot ≠ 0#u64) :
    EnElHistorial st.historical_block_hashes st.latest_justified := by
  rcases alcanzable_inv7 st h64 ha with ⟨h0, -, -⟩ | ⟨-, hc⟩
  · exact absurd h0 hnz
  · exact hc

/-- `ST-7` sobre los estados alcanzables. La hipotesis que queda, `hnz`, es la
    del catalogo: el anclaje del genesis cambia la raiz en el slot 0 a
    proposito. Desde el 15 dic 2026 es un caso particular del teorema 7, que
    ya no pide nada que haya que sacar del genesis. -/
theorem st7_alcanzable (st st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (_ha : Alcanzable st)
    (hnz : st.latest_block_header.slot ≠ 0#u64)
    (h : stf.state_transition st block = ok (res, st')) :
    (st'.latest_justified = st.latest_justified ∨
      st.latest_justified.slot < st'.latest_justified.slot) ∧
    (st'.latest_finalized = st.latest_finalized ∨
      st.latest_finalized.slot < st'.latest_finalized.slot) := by
  obtain ⟨a1, a2, -⟩ := ST7.state_transition_adelante st st' block res hnz h
  exact ⟨a1, a2⟩

/-- Y el primer bloque que se acepta deja el estado fuera del genesis: de
    ahi en mas `hnz` vale siempre. -/
theorem aceptar_saca_del_genesis (st st' : tipos.State) (block : tipos.Block)
    (h : stf.process_block_header st block =
           ok (core.result.Result.Ok (), st')) :
    st'.latest_block_header.slot ≠ 0#u64 :=
  of_triple_mayThrow (header_sale_del_genesis_spec st block) h rfl

end G7

/- ===========================================================================
   Teorema 64 — en el genesis, los checkpoints tienen la raiz cero

   Cierra la hipotesis que le habia quedado al puente contra el modelo de la
   especificacion (teorema 61 de `ContraLeanSpec.lean`), y con eso lo ultimo
   que faltaba del hallazgo 4 de la revision de ethlambda de nuestro lado.

   La descripcion del estado de genesis (`GEN.EsGenesis`, teorema 23) decia el
   slot de los checkpoints y no su raiz. La raiz sale de
   `Checkpoint::default()`, que pide `H256::default()`, que es el arreglo por
   defecto de 32 bytes. En la traduccion ese arreglo lo arma la biblioteca de
   hax llamando 32 veces a una clausura.

   Que se prueba:

   - `h256_default_cero`: lo que da `H256::default()`, traducido, es
     `H256::ZERO`.
   - `checkpoint_default_cero`: el checkpoint por defecto tiene la raiz cero y
     el slot 0.
   - `genesis_raiz`: en el estado que arma `from_genesis`, el justificado y
     el finalizado tienen la raiz cero.

   Como. No se evalua el arreglo de 32 elementos, que es lo que no terminaba,
   ni se usa la especificacion que trae la biblioteca para `array_from_fn`,
   que tampoco termina de aplicarse. Se prueba por induccion sobre la
   cantidad de elementos que la funcion auxiliar de la biblioteca, con esa
   clausura, da `n` ceros (`go_cero`), y se la usa con `n` igual a 32 sin
   desplegarla.
   =========================================================================== -/

namespace GZ
open mini_stf
open Std.Tactic
open ST3 NP NP2 NP3 NP4 NP5 NP6 JS MV GEN

set_option mvcgen.warning false
set_option maxHeartbeats 400000

/-- La clausura con que la biblioteca arma el arreglo por defecto: devuelve
    el byte por defecto, que es 0, y queda como estaba. -/
theorem clausura_u8 {N : Std.Usize} (c : core.array.DefaultArray.default.closure Std.U8 N)
    (k : Std.Usize) :
    (core.array.DefaultArray.default.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      N core.U8.Insts.CoreDefaultDefault).call_mut c k = ok (0#u8, c) := by
  rfl

/-- Armar `n` elementos con esa clausura da `n` ceros. -/
theorem go_cero {N : Std.Usize} (c : core.array.DefaultArray.default.closure Std.U8 N) :
    ∀ n : Nat,
      rust_primitives.slice.array_from_fn_go
        (core.array.DefaultArray.default.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
          N core.U8.Insts.CoreDefaultDefault) c n = ok (List.replicate n 0#u8, c)
  | 0 => rfl
  | n + 1 => by
    rw [rust_primitives.slice.array_from_fn_go, bind_de_ok (go_cero c n)]
    show (do
      let q ← (core.array.DefaultArray.default.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
        N core.U8.Insts.CoreDefaultDefault).call_mut c ⟨BitVec.ofNat _ n⟩
      ok (List.replicate n 0#u8 ++ [q.1], q.2)) = _
    rw [bind_de_ok (clausura_u8 c _)]
    show ok (List.replicate n 0#u8 ++ [0#u8], c) = _
    rw [List.replicate_succ']

/-- El arreglo por defecto de 32 bytes es el arreglo de 32 ceros. -/
theorem arreglo_default_cero :
    rust_primitives.slice.array_from_fn 32#usize
      (core.array.DefaultArray.default.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
        32#usize core.U8.Insts.CoreDefaultDefault) () = ok tipos.H256.ZERO := by
  have hgo := go_cero (N := 32#usize) () (32#usize).val
  simp only [rust_primitives.slice.array_from_fn]
  rw [bind_de_ok hgo]
  have hl : (List.replicate (32#usize).val (0#u8 : Std.U8), ()).1.length = (32#usize).val :=
    List.length_replicate
  rw [dif_pos hl]
  have e : (⟨(List.replicate (32#usize).val (0#u8 : Std.U8), ()).1, hl⟩ :
      Array Std.U8 32#usize) = tipos.H256.ZERO := by
    apply Subtype.ext
    simp [tipos.H256.ZERO]
  exact congrArg _ e

/-- **La raiz por defecto es la raiz cero.** Lo que da `H256::default()`,
    traducido, es `H256::ZERO`: treinta y dos bytes en cero. -/
theorem h256_default_cero :
    tipos.H256.Insts.CoreDefaultDefault.default = ok tipos.H256.ZERO := by
  unfold tipos.H256.Insts.CoreDefaultDefault.default
    core.Array.Insts.CoreDefaultDefault.default
  rw [bind_de_ok arreglo_default_cero]

/-- El checkpoint por defecto: la raiz cero y el slot 0. -/
theorem checkpoint_default_cero :
    tipos.Checkpoint.Insts.CoreDefaultDefault.default =
      ok { root := tipos.H256.ZERO, slot := 0#u64 } := by
  unfold tipos.Checkpoint.Insts.CoreDefaultDefault.default
  rw [bind_de_ok h256_default_cero]
  rfl

theorem checkpoint_default_exacta :
    ⦃ ⌜ True ⌝ ⦄ tipos.Checkpoint.Insts.CoreDefaultDefault.default
    ⦃ ⇓ r => ⌜ r = { root := tipos.H256.ZERO, slot := 0#u64 } ⌝ ⦄ :=
  triple_total_of ⟨_, checkpoint_default_cero, rfl⟩

section
attribute [local spec] GEN.body_default_total GEN.body_hash_trivial GEN.try_from_cota_spec
  JS.unwrap_modelo_spec NP.bl_new_total checkpoint_default_exacta GEN.ssz_default_total

theorem from_genesis_raiz_spec (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.from_genesis t vs
    ⦃ PostCond.mayThrow (fun r => ⌜ r.latest_justified.root = tipos.H256.ZERO ∧
        r.latest_finalized.root = tipos.H256.ZERO ⌝) ⦄ := by
  unfold tipos.State.from_genesis
  hax_mvcgen
  all_goals simp_all
end

/-- **En el estado de genesis, los dos checkpoints tienen la raiz cero.** -/
theorem genesis_raiz (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) (st : tipos.State)
    (h : tipos.State.from_genesis t vs = ok st) :
    st.latest_justified.root = tipos.H256.ZERO ∧
    st.latest_finalized.root = tipos.H256.ZERO :=
  of_triple_mayThrow (from_genesis_raiz_spec t vs) h

end GZ
