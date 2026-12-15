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
import MiniStf.Verification.ProofObligations.Base

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 2: la mitad de ST-3 que vive en `try_finalize`

   `ST-3` es una de las 35 proposiciones de NyxFoundation/formal-leanSpec:

       latest_justified.slot y latest_finalized.slot nunca retroceden

   Lo que la hace la vara correcta es que NO la inventamos nosotros, y que la
   suite de ethlambda ya la afirma por ejemplo, en el test
   `latest_justified_does_not_regress_within_block`.

   Tiene dos mitades. Esta es la de la finalidad, que vive en `try_finalize` y
   que el codigo casi regala:

       if source.slot <= state.latest_finalized.slot { return; }
       ...
       state.latest_finalized = source;

   La guarda de arriba ES la propiedad: si el source no avanza, no se toca
   nada; y si se llega a la asignacion, es porque avanza.
   =========================================================================== -/

open mini_stf in
theorem try_finalize_no_retrocede
    (state state' : tipos.State) (source target : tipos.Checkpoint)
    (j j' : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h : stf.try_finalize state source target j rts = ok (state', j')) :
    state.latest_finalized.slot ≤ state'.latest_finalized.slot := by
  unfold stf.try_finalize at h
  split at h
  · -- Rama 1: el source no avanza, se devuelve el estado sin tocar.
    simp_all
  · -- Ramas 2 y 3. Antes del `if` hay dos binds que hay que abrir: la suma
    -- chequeada `source.slot + 1` y la busqueda del slot justificable.
    obtain ⟨i, hadd, h⟩ := bind_da_ok h
    split at h
    · -- La suma desborda: no se toca nada.
      simp [stubs.metrics.inc_finalizations] at h
      simp_all
    obtain ⟨b, hb, h⟩ := bind_da_ok h
    split at h
    · -- Rama 2: hay un slot justificable en el medio, tampoco se toca.
      simp [stubs.metrics.inc_finalizations] at h
      simp_all
    · -- Rama 3: se asigna `latest_finalized := source`. Quedan nueve binds
      -- entre el `if` y el `ok` final; ninguno toca `latest_finalized`, pero
      -- hay que atravesarlos para llegar a la igualdad.
      simp [stubs.metrics.inc_finalizations] at h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      -- Ahora `h` es `ok (<estado nuevo>, _) = ok (state', _)`. Se abre el
      -- constructor y el par para quedarse con la igualdad de estados.
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst, -⟩ := h
      subst hst
      -- El estado devuelto tiene `latest_finalized := source`, y la guarda de
      -- la rama 1 dice que `source.slot` es mayor. Listo.
      simp_all
      omega

/- ===========================================================================
   Teorema 3: `try_finalize` no toca `latest_justified`

   Companero del anterior, y la pieza que necesita la segunda mitad de ST-3.
   `try_finalize` se llama adentro del loop de `process_attestations`, que es
   donde se mueve `latest_justified`. Para demostrar que ese campo no retrocede
   en el loop hay que saber que `try_finalize` no lo toca.

   El cuerpo generado arma el estado nuevo con
   `latest_justified := state.latest_justified`, asi que sale con la misma
   estructura que el teorema 2.
   =========================================================================== -/

open mini_stf in
theorem try_finalize_no_toca_justified
    (state state' : tipos.State) (source target : tipos.Checkpoint)
    (j j' : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h : stf.try_finalize state source target j rts = ok (state', j')) :
    state'.latest_justified = state.latest_justified := by
  unfold stf.try_finalize at h
  split at h
  · simp_all
  · obtain ⟨_, _, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    obtain ⟨_, _, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    · simp [stubs.metrics.inc_finalizations] at h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst, -⟩ := h
      subst hst
      simp_all

/- ===========================================================================
   ST-3 mitad 2: nota historica del 4 nov

   Esto es como estaba el 4 nov, ANTES de cerrar la otra mitad. Se deja porque
   explica por que el teorema 4, mas abajo, no usa
   `Hax.loop_range_spec_unsigned`. Lo que aca figura como faltante -- que
   `latest_justified.slot` tampoco retroceda en el loop de
   `process_attestations` -- esta demostrado en los teoremas 4 y 5. El archivo
   de trabajo de ese dia, `teoremas/ST3-en-progreso.lean`, ya no existe.

   Lo que ya esta medido:

   - `Hax.loop_range_spec_unsigned` UNIFICA con el loop generado tal como sale
     de Aeneas. Eso recien quedo posible hoy: hasta el arreglo del `match
     fallo`, el loop descartaba la bandera, el acumulador era una tupla de
     cuatro y el resultado de tres, y el lema exige el mismo tipo en los dos
     lados.
   - Sus tres obligaciones: `h_le` sale con `scalar_tac`, `h_init` con `simp`,
     y `h_step` es la que queda.
   - `hax_mvcgen` sobre `h_step` cierra todo menos un objetivo, `vc1.h_lt`, que
     es la rama donde el loop sigue. Y se planta ahi: deja el cuerpo entero
     envuelto en un `wp`. El motivo es la forma del objetivo, no la dificultad
     -- `goalNeedsMvcgen` reconoce una terna, un `entails` con `wp`, o un
     `.down` con `PredTrans.apply`; lo que queda es un `.down` con `WP.wp` y
     sin `PredTrans.apply`, asi que la tactica cree que ya termino.
   - Insistir con `mvcgen` a mano avanza un paso y vuelve a plantarse en
     `core.option.Option.is_none`, que no se puede decidir mientras la bandera
     sea una variable. Son cuatro `is_none` encadenados.

   Y lo que hay que cambiar, que aparecio al mirarlo con la lente de ternas:

   **El invariante es demasiado debil.** Habla solo del slot justificado, y no
   alcanza, porque el cuerpo hace

       let attestations_processed1 <- acc.2.1 + 1#u64

   y `loop_range_spec_unsigned` exige que el cuerpo NO FALLE NUNCA. Ese `+1`
   puede desbordar. La cota existe -- el contador arranca en 0 y sube como
   maximo uno por vuelta, asi que `attestations_processed <= i`, y con `i < n`
   de la rama `h_lt` queda estrictamente menor que el maximo -- pero hay que
   meterla EN el invariante:

       inv i acc = (s0.latest_justified.slot <= acc.1.latest_justified.slot
                    /\ acc.2.1.val <= i.val)

   Es el segundo desborde que aparece en el dia, y los dos por la misma razon:
   la terna de Hoare exige que el programa no falle y la forma ecuacional no.
   El otro es `source.slot + 1` en `try_finalize`.
   =========================================================================== -/


/- ===========================================================================
   Teorema 4: ST-3 mitad 2 -- `latest_justified` no retrocede en el loop

   Con esto quedan demostradas las dos mitades de `ST-3`, cada una sobre el
   componente donde se mueve su campo. La proposicion del catalogo esta
   enunciada sobre `State.transition` entera: eso es el teorema 6, mas
   abajo.

   El enunciado es condicional a que la llamada devuelva `ok`, igual que el
   teorema 2:

       si `process_attestations_loop` devuelve `ok`, el slot justificado del
       resultado no es menor que el que habia al entrar.

   Ojo con que `ok` es ese. Es el de `RustM`: la corrida no entro en panico
   (`fail`) ni dejo de terminar (`div`). NO es el `Ok` de Rust. Un bloque
   rechazado es `ok (Err e, estado)` y esta cubierto por el teorema. Lo que
   queda afuera son los panicos -- un desborde, un indice fuera de rango -- y
   eso es un limite real: un panico no rechaza el bloque, tira el nodo.
   Demostrar que no los hay es otro teorema, mucho mas grande: son los
   teoremas 10 y 14 a 21, y sobre los estados alcanzables el 23 y el 26.

   Dos decisiones que costaron el dia y vale dejar escritas.

   1. Se usa `Aeneas.Std.loop_spec`, NO `Hax.loop_range_spec_unsigned`.

      El de hax enuncia la obligacion del paso con `⇓`, que exige que el
      cuerpo no falle NUNCA. Eso convierte este teorema en uno mucho mas
      grande: hay que demostrar ausencia de panico en las doce funciones que
      el cuerpo llama, y seis tienen loops propios. El de Aeneas toma una
      postcondicion completa, con ramas de falla y divergencia; eligiendo
      `PostCond.mayThrow`, esas obligaciones se descargan solas, el desborde
      de `attestations_processed + 1` deja de importar, y tolerando la
      divergencia no hace falta medida de terminacion.

   2. El puente `triple_mayThrow_of` es el dual de `bind_da_ok`.

      `bind_da_ok` abre un bind; este convierte cualquier teorema que ya
      tengamos COMO ECUACION en el lema `@[spec]` que `mvcgen` sabe usar. De
      ahi que `try_finalize_spec` salga en una linea del teorema 3, sin
      rehacer la demostracion.

   Once de los trece lemas `@[spec]` de este bloque no dicen nada: el
   invariante habla solo de `latest_justified` y esas funciones no reciben ni
   devuelven el estado, asi que alcanza con que la tactica pueda atravesar la
   llamada. Los dos con contenido son `is_none_spec` y `try_finalize_spec`.

   Y donde esta la propiedad, al final: `mvcgen` genera mas de 250
   condiciones de verificacion y deja dieciocho. Se cierran de dos formas --
   por transitividad (`hinv` da `s0 <= st`, la guarda del `if` da
   `st <= target`, y `try_finalize_spec` da que no movio el campo) o por
   absurdo, porque varias ramas son inalcanzables.
   =========================================================================== -/

namespace ST3
open mini_stf
open Std.Tactic

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

abbrev Acc :=
  tipos.State × Std.U64 × mapa.MapaVotos × (core.option.Option stf.Error)

/- ====================================================================
   El puente: de ecuacion a terna tolerante.

   Es el dual de `bind_da_ok`. Ese abre un bind; este convierte cualquier
   teorema de la forma "si devolvio ok, entonces P" en la terna que `mvcgen`
   sabe usar. Con el, cada teorema que ya tenemos demostrado como ecuacion se
   vuelve un lema `@[spec]` en una linea.
   ==================================================================== -/

theorem triple_mayThrow_of {α : Type} {x : RustM α} {P : α → Prop}
    (h : ∀ v, x = ok v → P v) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ PostCond.mayThrow (fun r => ⌜ P r ⌝) ⦄ := by
  cases x with
  | ok v => simp [Triple, WP.wp, PredTrans.apply, h v rfl]
  | fail e => simp [Triple, WP.wp, PredTrans.apply]
  | div => simp [Triple, WP.wp, PredTrans.apply]

/- ====================================================================
   Lemas de las funciones del cuerpo.

   Once de los trece no tienen que decir NADA: el invariante habla solo de
   `latest_justified`, y estas funciones no reciben ni devuelven el estado.
   Alcanza con que `mvcgen` pueda atravesar la llamada. Los otros dos son
   `is_none_spec` y `try_finalize_spec`.
   ==================================================================== -/

@[local spec]
theorem is_none_spec {T : Type} (o : core.option.Option T) :
    ⦃ ⌜ True ⌝ ⦄
    core.option.Option.is_none o
    ⦃ ⇓ r => ⌜ r = true ↔ o = core.option.Option.None ⌝ ⦄ := by
  unfold core.option.Option.is_none core.option.Option.is_some
  cases o <;> simp [Triple, WP.wp, PredTrans.apply]

@[local spec]
theorem dato_en_spec (a : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.dato_en a i ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem bits_en_uno_en_spec
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.bits_en_uno_en a i
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem is_valid_vote_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem primer_bit_spec
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (idx desde : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.primer_bit_fuera_de_rango a idx desde
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem votos_vacios_spec (k : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.votos_vacios k
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem poner_si_falta_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ m.poner_si_falta k v
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem marcar_votos_spec (m : mapa.MapaVotos) (p : Std.Usize)
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos m p a idx
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem cuenta_votos_spec (m : mapa.MapaVotos) (p : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ m.cuenta_votos p
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem sin_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ m.sin k ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem div_ceil_spec (a b : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ core.num.Usize.div_ceil a b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem set_justified_spec (slots : ssz.SszBitlist 262144#usize)
    (fin tgt : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.set_justified slots fin tgt
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

/-- El unico que SI tiene que decir algo. Sale del teorema 3, que ya esta
    demostrado como ecuacion, pasado por el puente. -/
@[local spec]
theorem try_finalize_spec (state : tipos.State) (source target : tipos.Checkpoint)
    (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.latest_justified = state.latest_justified ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact try_finalize_no_toca_justified state st' source target j j' rts hv)

/- ====================================================================
   ST-3 mitad 2
   ==================================================================== -/

theorem process_attestations_loop_no_retrocede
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
        (fun r => ⌜ s0.latest_justified.slot ≤ r.1.latest_justified.slot ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              s0.latest_justified.slot ≤ x.2.1.latest_justified.slot)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · first
      | exact Nat.lt_wfRel.wf
      | exact wellFounded_lt
      | exact (inferInstance : WellFoundedLT Nat).wf
  · simp
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    -- Dos pasadas, no una. Las obligaciones de la rama `cont` tienen la forma
    --     inv r ∧ (rel ... ∨ PostCond.div P)
    -- y hacerlo en una sola tactica con `<;>` exige exito en los dos miembros
    -- a la vez: si falla en uno se cae todo. Separado, el lado de la
    -- divergencia se descarga solo y queda a la vista lo que importa.
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
      | (simp_all; done)
      | (simp_all; omega)
      | (simp_all; scalar_tac)
      | omega
      | scalar_tac

    -- Tercera pasada: lo que queda es `inv r` con todo a la vista. Dos formas:
    --
    --   * transitividad -- `hinv` da `s0 <= st`, la guarda del `if` da
    --     `st <= target`, y `try_finalize_spec` da que try_finalize no movio
    --     el campo. El objetivo esta sobre los valores con la coercion y las
    --     hipotesis sobre los u64, asi que `omega` no cruza solo: `scalar_tac`
    --     si.
    --   * absurdo -- varias ramas son inalcanzables, con un
    --     `r = true` junto a un `r = true <-> Some _ = None`.
    --
    -- `grind` sirve para las dos, y aca ya no explota: los objetivos son
    -- chicos y de primer orden, no un `wp` entero.
    all_goals try first
      | scalar_tac
      | grind
      | (simp_all; scalar_tac)
      | (simp_all; grind)
      | (simp_all; omega)

end ST3


/- ===========================================================================
   Teorema 5: ST-3 mitad 2 sobre `process_attestations` ENTERA

   El teorema 4 habla del loop. Este habla de la funcion que ethlambda llama:

       si `process_attestations` termina bien, el slot justificado del estado
       resultante no es menor que el que habia al entrar.

   Con esto la mitad de la justificacion queda demostrada sobre la funcion
   entera, no solo sobre el loop.

   Dos notas de metodo.

   El primer intento fue demostrarla como ecuacion, peleando con los binds
   como en los teoremas 2 y 3. No se puede asi: el `let` que desarma la tupla
   que devuelve el loop es un `match` sobre el par, `split` no lo atraviesa, y
   ni `simp only []` ni `dsimp only` lo reducen. Con `mvcgen` sale, porque
   maneja sola los cuatro `if` del preambulo y el `match` de la bandera.

   Y quedan los DOS puentes, que juntos valen mas que cada uno:

       triple_mayThrow_of  : ecuacion -> terna
       of_triple_mayThrow  : terna   -> ecuacion

   Con los dos se demuestra del lado que conviene y se enuncia del lado que se
   lee. `serialize_spec` sale del lema ecuacional por el primero; el enunciado
   final de este teorema sale de la terna por el segundo.
   =========================================================================== -/

namespace ST3
open mini_stf
open Std.Tactic

/- ====================================================================
   1. serialize_justifications no toca latest_justified

   Sale por construccion: devuelve `{state with ...}` tocando otros dos campos.
   ==================================================================== -/

theorem serialize_no_toca_justified
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.latest_justified = state.latest_justified := by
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

/- ====================================================================
   2. El puente al reves: de terna tolerante a ecuacion.

   `triple_mayThrow_of` va de ecuacion a terna; este vuelve. Con los dos
   se puede demostrar donde convenga y enunciar donde se lea mejor.
   ==================================================================== -/

theorem of_triple_mayThrow {α : Type} {x : RustM α} {P : α → Prop}
    (h : ⦃ ⌜ True ⌝ ⦄ x ⦃ PostCond.mayThrow (fun r => ⌜ P r ⌝) ⦄)
    {v : α} (hv : x = ok v) : P v := by
  subst hv
  simpa [Triple, WP.wp, PredTrans.apply] using h

/- ====================================================================
   3. Lemas del preambulo. Ninguno dice nada: el invariante habla solo de
      `latest_justified` y estas funciones no lo tocan.
   ==================================================================== -/

@[local spec]
theorem timer_spec :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_attestations_processing
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem inc_procesadas_spec (c : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.inc_attestations_processed c
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem contar_datos_spec
    (a : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.contar_datos_distintos a
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem hay_raiz_cero_spec (r : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_raiz_cero r
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem construir_mapa_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem construir_rts_spec (st : tipos.State) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_root_to_slot st
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem ssz_len_spec {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.len l
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec]
theorem bitlist_len_spec {N : Std.Usize} (b : ssz.SszBitlist N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.len b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

/-- El unico del preambulo con contenido: no mueve `latest_justified`. -/
@[local spec]
theorem serialize_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.latest_justified = st.latest_justified ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => serialize_no_toca_justified st v j vc hv)

/- Y el teorema 4, el del loop, como lema. -/
attribute [local spec] process_attestations_loop_no_retrocede

/- ====================================================================
   4. ST-3 sobre `process_attestations`
   ==================================================================== -/

theorem process_attestations_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_justified.slot ≤ r.2.latest_justified.slot ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try (refine ⟨?_, Or.inr ?_⟩)
  all_goals try first
    | rfl
    | assumption
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all; done)
    | scalar_tac
    | omega
  all_goals try first
    | scalar_tac
    | grind
    | (simp_all; scalar_tac)
    | (simp_all; grind)
    | (simp_all; omega)

/-- La misma cosa como ecuacion, que es como se lee. -/
theorem process_attestations_no_retrocede
    (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, state')) :
    state.latest_justified.slot ≤ state'.latest_justified.slot :=
  of_triple_mayThrow (process_attestations_spec state atts) h

end ST3


/- ===========================================================================
   Teorema 6: ST-3 sobre `state_transition` ENTERA (15 nov 2026)

   Hasta aca habia dos mitades, cada una sobre el componente donde se mueve
   su campo: la justificacion sobre `process_attestations` y la finalidad
   sobre `try_finalize`. Faltaban tres lemas para subirlas a la transicion de
   un bloque:

     1. `process_slots` no toca los checkpoints;
     2. `process_block_header` no los baja;
     3. la finalidad llevada a traves del loop de attestations.

   Estan los tres, y la composicion. El resultado final es
   `ST3.state_transition_no_retrocede`, al fondo de este bloque.
   =========================================================================== -/

namespace ST3
open mini_stf
open Std.Tactic

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   Lema 1: `process_slots` no toca los checkpoints.

   Avanza `slot` y completa el `state_root` del header; el resto del estado
   sale igual. Se demuestra como ecuacion, abriendo los binds.
   ==================================================================== -/

theorem process_slots_no_toca_checkpoints
    (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, state')) :
    state'.latest_justified = state.latest_justified ∧
    state'.latest_finalized = state.latest_finalized := by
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

/-- Tampoco toca el slot del ultimo header: solo le completa la raiz del
    estado. Hace falta desde dic 2026, para llevar la condicion del genesis
    a traves de `process_slots`. -/
theorem process_slots_no_toca_slot_del_header
    (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, state')) :
    state'.latest_block_header.slot = state.latest_block_header.slot := by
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

/- ====================================================================
   `serialize_justifications` tampoco toca `latest_finalized`.
   Gemelo de `serialize_no_toca_justified`.
   ==================================================================== -/

theorem serialize_no_toca_finalized
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.latest_finalized = state.latest_finalized := by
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

end ST3

/- ====================================================================
   Lema 3: la finalidad a traves del loop de attestations.

   El teorema 2 dice que `try_finalize` suelta no baja `latest_finalized`.
   Aca se lleva a `process_attestations`, que es quien la llama. Es la misma
   maquinaria del teorema 4 con otro invariante: el unico lugar del cuerpo
   donde el estado cambia es la llamada a `try_finalize`, y el
   `{ state with latest_justified := .., justified_slots := .. }` que se le
   pasa no toca `latest_finalized`.

   Los lemas `@[local spec]` del teorema 4 dejaron de valer al cerrar su
   `namespace`, asi que se vuelven a activar. El de `try_finalize` es otro:
   `try_finalize_spec` hablaba de `latest_justified`; este habla de
   `latest_finalized`. Si los dos estuvieran activos a la vez, `mvcgen`
   elegiria uno solo.
   ==================================================================== -/

namespace ST3F
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  is_valid_vote_spec primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec

@[local spec]
theorem try_finalize_fin_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_finalized.slot ≤ r.1.latest_finalized.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact try_finalize_no_retrocede state st' source target j j' rts hv)

theorem process_attestations_loop_fin_no_retrocede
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
        (fun r => ⌜ s0.latest_finalized.slot ≤ r.1.latest_finalized.slot ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              s0.latest_finalized.slot ≤ x.2.1.latest_finalized.slot)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · first
      | exact Nat.lt_wfRel.wf
      | exact wellFounded_lt
      | exact (inferInstance : WellFoundedLT Nat).wf
  · simp
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
      | (simp_all; done)
      | (simp_all; omega)
      | (simp_all; scalar_tac)
      | omega
      | scalar_tac
    all_goals try first
      | scalar_tac
      | grind
      | (simp_all; scalar_tac)
      | (simp_all; grind)
      | (simp_all; omega)


/- ====================================================================
   La finalidad sobre `process_attestations` entera.
   ==================================================================== -/

attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec

@[local spec]
theorem serialize_fin_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.latest_finalized = st.latest_finalized ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => serialize_no_toca_finalized st v j vc hv)

attribute [local spec] process_attestations_loop_fin_no_retrocede

theorem process_attestations_fin_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_finalized.slot ≤ r.2.latest_finalized.slot ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try (refine ⟨?_, Or.inr ?_⟩)
  all_goals try first
    | rfl
    | assumption
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all; done)
    | scalar_tac
    | omega
  all_goals try first
    | scalar_tac
    | grind
    | (simp_all; scalar_tac)
    | (simp_all; grind)
    | (simp_all; omega)

theorem process_attestations_fin_no_retrocede
    (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, state')) :
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  of_triple_mayThrow (process_attestations_fin_spec state atts) h

end ST3F

/- ====================================================================
   Lema 2: `process_block_header` no mueve el slot de ningun checkpoint.

   Aca estaba la trampa anunciada: el anclaje del genesis. En el primer
   bloque despues del genesis el codigo de ethlambda hace

       state.latest_justified.root = parent_root;
       state.latest_finalized.root = parent_root;

   Escribe la RAIZ, no el slot. Por eso el enunciado sobre los slots vale
   para cualquier estado, sin hipotesis extra de estado bien formado. Lo que
   NO vale es la igualdad del checkpoint entero: la raiz si cambia.

   Catorce lemas triviales para que `mvcgen` atraviese las llamadas. Ninguna
   recibe el estado ni lo devuelve, asi que no tienen nada que decir. Con
   ellos `hax_mvcgen` cierra solo todas las condiciones.
   ==================================================================== -/

namespace ST3H
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

attribute [local spec] ssz_len_spec

@[local spec] theorem current_proposer_spec (a b : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.current_proposer a b ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem ok_or_spec {T E : Type} (o : core.option.Option T) (e : E) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.ok_or o e ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem branch_spec {T E : Type} (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem header_hash_spec (h : tipos.BlockHeader) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root h
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem ne_default_spec {S R : Type} (inst : core.cmp.PartialEq S R)
    (a : S) (b : R) :
    ⦃ ⌜ True ⌝ ⦄ core.cmp.PartialEq.ne.default inst a b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem take_spec {T : Type} (inst : core.default.Default T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ core.mem.take inst x ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem into_inner_spec {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.into_inner l ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem push_spec {T : Type} (v : alloc.vec.Vec T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem header_loop_spec (it : core.ops.range.Range Std.Usize)
    (v : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header_loop it v
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem try_from_spec {T : Type} (N : Std.Usize) (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄
    ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from N v
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem expect_spec {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) (s : Str) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.expect inst r s
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem extend_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.extend_to_slot b x y
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem body_hash_spec (b : tipos.BlockBody) :
    ⦃ ⌜ True ⌝ ⦄ tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

/- Dic 2026: el header pasa las cuentas del hueco por conversiones y sumas
   chequeadas. Para estas propiedades alcanza con saber que no tocan el
   estado. -/
@[local spec] theorem a_usize_spec (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.a_usize x
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem suma_chequeada_usize_spec (a b : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ core.num.Usize.checked_add a b
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem from_residual_spec (T : Type) {E F : Type}
    (inst : core.convert.From F E)
    (r : core.result.Result core.convert.Infallible E) :
    ⦃ ⌜ True ⌝ ⦄
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual T inst r
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

/-- `process_block_header` deja los slots de los dos checkpoints como
    estaban, salvo en el primer bloque (el header anterior esta en el slot
    0), donde los pone en 0. Hasta dic 2026 el original solo les cambiaba la
    raiz; desde entonces, igual que la especificacion, los ancla en el slot
    0. Por eso "no retrocede" pide, de aca en mas, que un estado con el
    header en el slot 0 tenga los dos checkpoints en el slot 0. -/
theorem process_block_header_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ (r.2.latest_justified.slot = state.latest_justified.slot ∧
                     r.2.latest_finalized.slot = state.latest_finalized.slot) ∨
                    (state.latest_block_header.slot = 0#u64 ∧
                     r.2.latest_justified.slot = 0#u64 ∧
                     r.2.latest_finalized.slot = 0#u64) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all; done)
    | scalar_tac
    | grind

theorem process_block_header_no_mueve_slots
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_block_header state block = ok (res, state')) :
    (state'.latest_justified.slot = state.latest_justified.slot ∧
     state'.latest_finalized.slot = state.latest_finalized.slot) ∨
    (state.latest_block_header.slot = 0#u64 ∧
     state'.latest_justified.slot = 0#u64 ∧
     state'.latest_finalized.slot = 0#u64) :=
  of_triple_mayThrow (process_block_header_spec state block) h

end ST3H

/- ====================================================================
   Composicion: `process_block` y `state_transition`.

   `process_block` = header (los slots quedan igual) y despues attestations
   (ninguno de los dos retrocede). `state_transition` = `process_slots` (no
   toca los checkpoints), `process_block`, y la comparacion de la raiz del
   estado, que no modifica nada.
   ==================================================================== -/

namespace ST3T
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec

@[local spec] theorem time_block_spec :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_block_processing
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem time_transition_spec :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.time_state_transition
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

@[local spec] theorem state_hash_spec (s : tipos.State) :
    ⦃ ⌜ True ⌝ ⦄ tipos.State.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root s
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

attribute [local spec] ST3H.process_block_header_spec

/-- Las dos mitades de ST-3 sobre `process_attestations`, juntas. -/
@[local spec] theorem process_attestations_ambas_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_justified.slot ≤ r.2.latest_justified.slot ∧
                    state.latest_finalized.slot ≤ r.2.latest_finalized.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨res, st'⟩ := v
    exact ⟨process_attestations_no_retrocede state st' atts res hv,
           ST3F.process_attestations_fin_no_retrocede state st' atts res hv⟩)

/-- La condicion que pide "no retrocede" desde dic 2026: un estado cuyo
    ultimo header esta en el slot 0 tiene los dos checkpoints en el slot 0.
    Vale en el genesis y, pasado el primer bloque, vale porque el header ya
    no esta en el slot 0. Sin ella la propiedad es falsa: el primer bloque
    ancla los dos checkpoints en el slot 0, esten donde esten. -/
def EnGenesisEnCero (state : tipos.State) : Prop :=
  state.latest_block_header.slot = 0#u64 →
    state.latest_justified.slot = 0#u64 ∧ state.latest_finalized.slot = 0#u64

/-- Paso del header: con la condicion del genesis, ninguno de los dos slots
    baja. O quedaron igual, o estaban en 0 y siguen en 0. -/
theorem pasa_header {s m : tipos.State} (hg : EnGenesisEnCero s)
    (h : (m.latest_justified.slot = s.latest_justified.slot ∧
          m.latest_finalized.slot = s.latest_finalized.slot) ∨
         (s.latest_block_header.slot = 0#u64 ∧
          m.latest_justified.slot = 0#u64 ∧
          m.latest_finalized.slot = 0#u64)) :
    s.latest_justified.slot ≤ m.latest_justified.slot ∧
    s.latest_finalized.slot ≤ m.latest_finalized.slot := by
  rcases h with ⟨a, b⟩ | ⟨z, a, b⟩
  · rw [a, b]; exact ⟨le_refl _, le_refl _⟩
  · obtain ⟨c, d⟩ := hg z
    rw [a, b, c, d]; exact ⟨le_refl _, le_refl _⟩

/-- El header y despues las attestations. -/
theorem pasa_header_y_votos {s m r : tipos.State} (hg : EnGenesisEnCero s)
    (h : (m.latest_justified.slot = s.latest_justified.slot ∧
          m.latest_finalized.slot = s.latest_finalized.slot) ∨
         (s.latest_block_header.slot = 0#u64 ∧
          m.latest_justified.slot = 0#u64 ∧
          m.latest_finalized.slot = 0#u64))
    (hq : m.latest_justified.slot ≤ r.latest_justified.slot ∧
          m.latest_finalized.slot ≤ r.latest_finalized.slot) :
    s.latest_justified.slot ≤ r.latest_justified.slot ∧
    s.latest_finalized.slot ≤ r.latest_finalized.slot :=
  ⟨le_trans (pasa_header hg h).1 hq.1, le_trans (pasa_header hg h).2 hq.2⟩

/-- `process_slots` conserva la condicion del genesis, y con ella lo que
    diga `process_block`. -/
theorem pasa_slots {s m r : tipos.State} (hg : EnGenesisEnCero s)
    (he : m.latest_justified = s.latest_justified ∧
          m.latest_finalized = s.latest_finalized ∧
          m.latest_block_header.slot = s.latest_block_header.slot)
    (hq : EnGenesisEnCero m →
          (m.latest_justified.slot ≤ r.latest_justified.slot ∧
           m.latest_finalized.slot ≤ r.latest_finalized.slot)) :
    s.latest_justified.slot ≤ r.latest_justified.slot ∧
    s.latest_finalized.slot ≤ r.latest_finalized.slot := by
  obtain ⟨e1, e2, e3⟩ := he
  have hm : EnGenesisEnCero m := by
    unfold EnGenesisEnCero at *
    rw [e1, e2, e3]; exact hg
  have h := hq hm
  rw [e1, e2] at h
  exact h

theorem process_block_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ EnGenesisEnCero state →
                    (state.latest_justified.slot ≤ r.2.latest_justified.slot ∧
                     state.latest_finalized.slot ≤ r.2.latest_finalized.slot) ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all; done)
    | scalar_tac
    | grind
    | (apply pasa_header <;> assumption)
    | (apply pasa_header_y_votos <;> assumption)
    | (simp_all; scalar_tac)
    | (simp_all; grind)

theorem process_block_no_retrocede
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hgen : EnGenesisEnCero state)
    (h : stf.process_block state block = ok (res, state')) :
    state.latest_justified.slot ≤ state'.latest_justified.slot ∧
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  of_triple_mayThrow (process_block_spec state block) h hgen

@[local spec] theorem process_slots_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_slots state t
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_justified = state.latest_justified ∧
                    r.2.latest_finalized = state.latest_finalized ∧
                    r.2.latest_block_header.slot = state.latest_block_header.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨res, st'⟩ := v
    exact ⟨(process_slots_no_toca_checkpoints state st' t res hv).1,
           (process_slots_no_toca_checkpoints state st' t res hv).2,
           process_slots_no_toca_slot_del_header state st' t res hv⟩)

attribute [local spec] process_block_spec

theorem state_transition_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.state_transition state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ EnGenesisEnCero state →
                    (state.latest_justified.slot ≤ r.2.latest_justified.slot ∧
                     state.latest_finalized.slot ≤ r.2.latest_finalized.slot) ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all; done)
    | scalar_tac
    | grind
    | (apply pasa_slots <;> assumption)
    | (simp_all; scalar_tac)
    | (simp_all; grind)

end ST3T

/-- Teorema 6: `ST-3` sobre la transicion entera de un bloque.

    Si `state_transition` devuelve `ok` -- acepte el bloque o lo rechace --,
    ni el slot justificado ni el finalizado del estado resultante son menores
    que los de entrada. Es el `ok` de `RustM`: quedan afuera los panicos y la
    no terminacion, igual que en los teoremas 2 a 5.

    Desde dic 2026 lleva la hipotesis `EnGenesisEnCero`: el primer bloque
    ancla los dos checkpoints en el slot 0, como la especificacion, asi que
    en un estado con el header en el slot 0 y un checkpoint mas adelante la
    propiedad no vale. -/
theorem ST3.state_transition_no_retrocede
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (hgen : ST3T.EnGenesisEnCero state)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    state.latest_justified.slot ≤ state'.latest_justified.slot ∧
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  ST3.of_triple_mayThrow (ST3T.state_transition_spec state block) h hgen

/- ===========================================================================
   Teorema 7: ST-7 sobre `state_transition` ENTERA (15 nov 2026)

   ST-3 acota solo los SLOTS de los checkpoints. Deja pasar una transicion que
   le cambie la raiz a un checkpoint sin moverlo de slot. ST-7 cierra eso:
   cada checkpoint queda igual ENTERO, raiz incluida, o pasa a un slot
   estrictamente mayor.

   En el modelo del catalogo vale para cualquier estado posterior al genesis,
   porque la especificacion compara con `>` estricto
   (`Checkpoint.advance_to`). En ethlambda NO vale asi: usa

       std::cmp::max_by_key(state.latest_justified, target, |c| c.slot)

   que ante un empate de slots devuelve el SEGUNDO argumento, el target. Con
   un estado en que la raiz justificada no es la que el historial guarda en
   ese slot, la raiz cambia sin que el slot se mueva. Lo mostraba el test
   `same_slot_root_swap_needs_a_justified_root_off_the_chain` de src/stf.rs.

   Nota de dic 2026: eso describe el codigo hasta el parche de ethlambda
   portado ese mes. Desde entonces la comparacion es estricta
   (`target.slot > latest_justified.slot`), como en la especificacion, y el
   test paso a ser `a_same_slot_tie_keeps_the_current_justified_root`, que
   comprueba lo contrario: en empate la raiz queda. El teorema de abajo no
   se cambio: sigue pidiendo `EnElHistorial`, que con la comparacion
   estricta ya no haria falta para la mitad del justificado. Sacarla es
   trabajo pendiente.

   Lo que si vale, y es lo que se demuestra aca: si el checkpoint justificado
   esta en el historial (`EnElHistorial`), no hay cambio de raiz en el mismo
   slot, y `EnElHistorial` se conserva. La razon NO es la de la
   especificacion: un voto solo cuenta si su target coincide con el historial
   (`attestation_data_matches_chain`), asi que un target que empata en slot
   con el justificado tiene la misma raiz, y entonces es el mismo checkpoint.

   La mitad de la finalidad no necesita esa hipotesis: `try_finalize` asigna
   solo cuando `source.slot` es estrictamente mayor.

   Piezas:
     1. la igualdad traducida de `H256` es la igualdad (un loop de 32 bytes);
     2. voto valido => target en el historial;
     3. el loop de attestations, con un invariante de cuatro partes;
     4. `process_block_header` fuera del anclaje del genesis: los checkpoints
        quedan enteros y el historial viejo es prefijo del nuevo. Para esto
        hizo falta que `core.mem.take` dejara de ser un axioma (ver
        supuestos/FunsExternal.lean);
     5. la composicion por `process_block` hasta `state_transition`.

   Lo que NO se demuestra aca: que el primer bloque despues del genesis deje
   el estado cumpliendo `EnElHistorial`. Es lo que hace falta para decir
   "vale en todo estado alcanzable desde el genesis", y esta en el teorema
   24. La otra hipotesis, que
   `latest_block_header.slot` sea distinto de cero, si se conserva: esta en
   el teorema 8 (`ST2.state_transition_conserva_no_genesis`).
   =========================================================================== -/

namespace ST7
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

theorem array_eq_loop_spec (a b : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreCmpPartialEqArray.eq_loop
      core.U8.Insts.CoreCmpPartialEqU8 a b 0#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true → a = b ⌝) ⦄ := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  apply Aeneas.Std.loop_spec
    (inv := fun i : Std.Usize => ∀ k : Nat, k < i.val → a.val[k]? = b.val[k]?)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · simp
  · intro i hinv
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    simp only [core.U8.Insts.CoreCmpPartialEqU8]
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
    -- Rama `cont`: el invariante para i+1.
    · rename_i hlt ra hra rb hrb heq r hr
      obtain ⟨hia, rfl⟩ := hra
      obtain ⟨hib, rfl⟩ := hrb
      intro k hk
      by_cases hki : k < i.val
      · exact hinv k hki
      · have hk' : k = i.val := by scalar_tac
        subst hk'
        have e1 : (a.to_slice).val = a.val := rfl
        have e2 : (b.to_slice).val = b.val := rfl
        have la : i.val < a.val.length := by scalar_tac
        have lb : i.val < b.val.length := by scalar_tac
        rw [List.getElem?_eq_getElem la, List.getElem?_eq_getElem lb]
        simp only [beq_iff_eq] at heq
        simpa [e1, e2] using heq
    -- Rama `done false`: nada que probar.
    · simp [PostCond.okAssertion]
    -- Rama `done true`: i >= 32 y todo el prefijo coincide.
    · simp only [PostCond.okAssertion]
      intro _
      have ha : a.val.length = 32 := by scalar_tac
      have hb : b.val.length = 32 := by scalar_tac
      apply Subtype.ext
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 32
      · exact hinv k (by scalar_tac)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- La igualdad traducida de `H256` es la igualdad. -/
theorem h256_eq_true (a b : tipos.H256)
    (h : tipos.H256.Insts.CoreCmpPartialEqH256.eq a b = ok true) : a = b := by
  unfold tipos.H256.Insts.CoreCmpPartialEqH256.eq at h
  exact of_triple_mayThrow (array_eq_loop_spec a b) h rfl

/-- `try_finalize`: la finalidad queda igual ENTERA o avanza estrictamente;
    el historial de hashes no se toca. -/
theorem try_finalize_adelante
    (state state' : tipos.State) (source target : tipos.Checkpoint)
    (j j' : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h : stf.try_finalize state source target j rts = ok (state', j')) :
    (state'.latest_finalized = state.latest_finalized ∨
      state.latest_finalized.slot < state'.latest_finalized.slot) ∧
    state'.historical_block_hashes = state.historical_block_hashes := by
  unfold stf.try_finalize at h
  split at h
  · simp_all
  · obtain ⟨i, hadd, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    obtain ⟨b, hb, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    · simp [stubs.metrics.inc_finalizations] at h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst, -⟩ := h
      subst hst
      refine ⟨Or.inr ?_, rfl⟩
      simp_all

/-- `process_slots`: no toca checkpoints, ni el historial, ni el slot del
    ultimo header. -/
theorem process_slots_no_toca
    (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, state')) :
    state'.latest_justified = state.latest_justified ∧
    state'.latest_finalized = state.latest_finalized ∧
    state'.historical_block_hashes = state.historical_block_hashes ∧
    state'.latest_block_header.slot = state.latest_block_header.slot := by
  unfold stf.process_slots at h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  split at h
  · simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem serialize_no_toca_historial
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.historical_block_hashes = state.historical_block_hashes := by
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


/- ====================================================================
   Voto valido => la raiz del target es la del historial en ese slot.
   ==================================================================== -/

/-- El checkpoint `c` esta en el historial: en la posicion de su slot,
    `historical_block_hashes` guarda su raiz. Se enuncia con el mismo `cast` que
    usa el codigo traducido, para no razonar sobre el ancho de `usize`. -/
def EnElHistorial (hist : ssz.SszList tipos.H256 262144#usize)
    (c : tipos.Checkpoint) : Prop :=
  hist.items.val[(UScalar.cast .Usize c.slot).val]? = some c.root

theorem h256_eq_spec (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true → a = b ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    intro hvt; subst hvt; exact h256_eq_true a b hv)

theorem slice_len_spec {T : Type} (s : Slice T) :
    ⦃ ⌜ True ⌝ ⦄ core.slice.Slice.len s ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

/-- `a_usize`: si devuelve un indice, es la conversion de siempre. -/
theorem a_usize_exacta_spec (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.a_usize x
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ i, r = some i → i = UScalar.cast .Usize x ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    rcases a_usize_da x v hv with ⟨e, -⟩ | ⟨e, -⟩
    · intro i hi; rw [e] at hi; cases hi
    · intro i hi; rw [e] at hi; cases hi; rfl)

section
attribute [local spec] h256_eq_spec slice_len_spec a_usize_exacta_spec

theorem matches_chain_spec (s : Slice tipos.H256) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.attestation_data_matches_chain s d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true →
        s.val[(UScalar.cast .Usize d.target.slot).val]? = some d.target.root ⌝) ⦄ := by
  unfold stf.attestation_data_matches_chain
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all; done)
    | grind
end

theorem ssz_deref_spec {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref l
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = l.items.val ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    simp [ssz.SszList.Insts.CoreOpsDerefDerefSlice.deref,
      alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
      rust_primitives.sequence.seq_to_slice] at hv
    subst hv; rfl)

theorem is_slot_justified_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.is_slot_justified b x y
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

theorem justifiable_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.slot_is_justifiable_after x y
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

/-- `from_residual` nunca devuelve `Ok`: o entra en panico o devuelve `Err`. -/
theorem from_residual_err_spec (T : Type) {E F : Type}
    (inst : core.convert.From F E)
    (r : core.result.Result core.convert.Infallible E) :
    ⦃ ⌜ True ⌝ ⦄
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual T inst r
    ⦃ PostCond.mayThrow (fun res => ⌜ ∀ v, res ≠ core.result.Result.Ok v ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual at hv
    cases r with
    | Ok x => simp [core.panicking.internal.panic] at hv
    | Err e =>
      obtain ⟨t, _, hv⟩ := bind_da_ok hv
      simp only [RustM.ok.injEq] at hv
      subst hv
      intro v h
      cases h)

section
attribute [local spec] ssz_deref_spec is_slot_justified_spec justifiable_spec
  from_residual_err_spec matches_chain_spec ST3H.branch_spec

/-- Un voto que `is_valid_vote` acepta tiene su target en el historial. -/
theorem is_valid_vote_historial_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        EnElHistorial st.historical_block_hashes d.target ⌝) ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (simp_all [EnElHistorial]; done)
end

/- ====================================================================
   El loop de attestations.
   ==================================================================== -/

/-- "Igual entero, o estrictamente hacia adelante": la forma de ST-7. -/
def Adelante (viejo nuevo : tipos.Checkpoint) : Prop :=
  nuevo = viejo ∨ viejo.slot < nuevo.slot

/-- El paso de justificacion. Si el target empata en slot con el justificado
    actual, los dos estan en el historial en el MISMO slot, asi que tienen la
    misma raiz y son el mismo checkpoint: no hay cambio. Si no empata, el
    slot sube. -/
theorem adelante_al_target (hist : ssz.SszList tipos.H256 262144#usize)
    (lj0 lj tgt : tipos.Checkpoint)
    (h0 : Adelante lj0 lj) (hlj : EnElHistorial hist lj) (htg : EnElHistorial hist tgt)
    (hge : tgt.slot ≥ lj.slot) : Adelante lj0 tgt := by
  by_cases heq : tgt.slot = lj.slot
  · have hig : tgt = lj := by
      unfold EnElHistorial at hlj htg
      rw [heq] at htg
      rw [hlj] at htg
      have hr : lj.root = tgt.root := Option.some.inj htg
      cases tgt; cases lj; simp_all
    rw [hig]; exact h0
  · right
    rcases h0 with h0 | h0
    · subst h0; scalar_tac
    · scalar_tac

theorem adelante_trans {a b c : tipos.Checkpoint}
    (h1 : Adelante a b) (h2 : Adelante b c) : Adelante a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; rw [h2, h1]
  · right; rw [← h1]; exact h2
  · right; rw [h2]; exact h1
  · right; scalar_tac

/-- Cierre de la rama en que el target supera al justificado. Desde dic
    2026 el empate ya no entra aca: el codigo deja el checkpoint como esta. -/
theorem cierre_si (s0 st r : tipos.State) (tgt : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error)
    (hj : Adelante s0.latest_justified st.latest_justified)
    (hf : Adelante s0.latest_finalized st.latest_finalized)
    (hh : st.historical_block_hashes = s0.historical_block_hashes)
    (hc : EnElHistorial st.historical_block_hashes st.latest_justified)
    (hvoto : res = core.result.Result.Ok true →
               EnElHistorial st.historical_block_hashes tgt)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hge : tgt.slot > st.latest_justified.slot)
    (hfin : r.latest_justified = { root := tgt.root, slot := tgt.slot } ∧
            Adelante st.latest_finalized r.latest_finalized ∧
            r.historical_block_hashes = st.historical_block_hashes) :
    Adelante s0.latest_justified r.latest_justified ∧
    Adelante s0.latest_finalized r.latest_finalized ∧
    r.historical_block_hashes = s0.historical_block_hashes ∧
    EnElHistorial r.historical_block_hashes r.latest_justified := by
  obtain ⟨e1, e2, e3⟩ := hfin
  have htg := hvoto (by rw [hres, hv])
  have etgt : ({ root := tgt.root, slot := tgt.slot } : tipos.Checkpoint) = tgt := by
    cases tgt; rfl
  rw [etgt] at e1
  refine ⟨?_, adelante_trans hf e2, e3.trans hh, ?_⟩
  · rw [e1]; exact adelante_al_target _ _ _ _ hj hc htg (by scalar_tac)
  · rw [e1, e3]; exact htg

/-- Cierre de la rama en que el target queda atras: no cambia nada. -/
theorem cierre_no (s0 st r : tipos.State)
    (hj : Adelante s0.latest_justified st.latest_justified)
    (hf : Adelante s0.latest_finalized st.latest_finalized)
    (hh : st.historical_block_hashes = s0.historical_block_hashes)
    (hc : EnElHistorial st.historical_block_hashes st.latest_justified)
    (hfin : r.latest_justified =
              { root := st.latest_justified.root, slot := st.latest_justified.slot } ∧
            Adelante st.latest_finalized r.latest_finalized ∧
            r.historical_block_hashes = st.historical_block_hashes) :
    Adelante s0.latest_justified r.latest_justified ∧
    Adelante s0.latest_finalized r.latest_finalized ∧
    r.historical_block_hashes = s0.historical_block_hashes ∧
    EnElHistorial r.historical_block_hashes r.latest_justified := by
  obtain ⟨e1, e2, e3⟩ := hfin
  have elj : ({ root := st.latest_justified.root, slot := st.latest_justified.slot }
                : tipos.Checkpoint) = st.latest_justified := by
    cases st.latest_justified; rfl
  rw [elj] at e1
  refine ⟨?_, adelante_trans hf e2, e3.trans hh, ?_⟩
  · rw [e1]; exact hj
  · rw [e1, e3]; exact hc

/-- La misma rama cuando `set_justified` devuelve error (dic 2026): el
    checkpoint justificado ya paso al target, pero no se llega a
    `try_finalize`, asi que la finalidad y el historial quedan como estaban. -/
theorem cierre_si_sin_finalizar (s0 st : tipos.State) (tgt : tipos.Checkpoint)
    (v : Bool) (res : core.result.Result Bool stf.Error)
    (hj : Adelante s0.latest_justified st.latest_justified)
    (hf : Adelante s0.latest_finalized st.latest_finalized)
    (hh : st.historical_block_hashes = s0.historical_block_hashes)
    (hc : EnElHistorial st.historical_block_hashes st.latest_justified)
    (hvoto : res = core.result.Result.Ok true →
               EnElHistorial st.historical_block_hashes tgt)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hge : tgt.slot > st.latest_justified.slot) :
    Adelante s0.latest_justified { root := tgt.root, slot := tgt.slot } ∧
    Adelante s0.latest_finalized st.latest_finalized ∧
    st.historical_block_hashes = s0.historical_block_hashes ∧
    EnElHistorial st.historical_block_hashes { root := tgt.root, slot := tgt.slot } :=
  cierre_si s0 st
    { st with latest_justified := { root := tgt.root, slot := tgt.slot } }
    tgt v res hj hf hh hc hvoto hres hv hge ⟨rfl, Or.inl rfl, rfl⟩

theorem try_finalize_st7_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.latest_justified = state.latest_justified ∧
                    Adelante state.latest_finalized r.1.latest_finalized ∧
                    r.1.historical_block_hashes = state.historical_block_hashes ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    have h1 := try_finalize_no_toca_justified state st' source target j j' rts hv
    have h2 := try_finalize_adelante state st' source target j j' rts hv
    exact ⟨h1, h2.1, h2.2⟩)

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec
  is_valid_vote_historial_spec try_finalize_st7_spec

theorem process_attestations_loop_st7
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h0 : EnElHistorial s0.historical_block_hashes s0.latest_justified) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow
        (fun r => ⌜ Adelante s0.latest_justified r.1.latest_justified ∧
                    Adelante s0.latest_finalized r.1.latest_finalized ∧
                    r.1.historical_block_hashes = s0.historical_block_hashes ∧
                    EnElHistorial r.1.historical_block_hashes r.1.latest_justified ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              Adelante s0.latest_justified x.2.1.latest_justified ∧
              Adelante s0.latest_finalized x.2.1.latest_finalized ∧
              x.2.1.historical_block_hashes = s0.historical_block_hashes ∧
              EnElHistorial x.2.1.historical_block_hashes x.2.1.latest_justified)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨Or.inl rfl, Or.inl rfl, rfl, h0⟩
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hj, hf, hh, hc⟩ := hinv
    simp only at hj hf hh hc
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | exact ⟨hj, hf, hh, hc⟩
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    all_goals first
      | exact cierre_si _ _ _ _ _ _ hj hf hh hc (by assumption) (by assumption)
          (by assumption) (by assumption)
          (by first | assumption | exact ⟨rfl, Or.inl rfl, rfl⟩)
      | exact cierre_no _ _ _ hj hf hh hc
          (by first | assumption | exact ⟨rfl, Or.inl rfl, rfl⟩)
      | exact cierre_si_sin_finalizar _ _ _ _ _ hj hf hh hc (by assumption)
          (by assumption) (by assumption) (by assumption)
end

/-- El mismo resultado sin hipotesis afuera: la precondicion pasa a ser el
    antecedente de la postcondicion, que es la forma que `mvcgen` compone. -/
theorem process_attestations_loop_st7_spec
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
        (fun r => ⌜ EnElHistorial s0.historical_block_hashes s0.latest_justified →
                    (Adelante s0.latest_justified r.1.latest_justified ∧
                     Adelante s0.latest_finalized r.1.latest_finalized ∧
                     r.1.historical_block_hashes = s0.historical_block_hashes ∧
                     EnElHistorial r.1.historical_block_hashes r.1.latest_justified) ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h0 =>
    of_triple_mayThrow
      (process_attestations_loop_st7 s0 attestations validator_count n j0 rts h0) hv)

theorem serialize_st7_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.latest_justified = st.latest_justified ∧
                    r.latest_finalized = st.latest_finalized ∧
                    r.historical_block_hashes = st.historical_block_hashes ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv =>
    ⟨serialize_no_toca_justified st v j vc hv,
     serialize_no_toca_finalized st v j vc hv,
     serialize_no_toca_historial st v j vc hv⟩)

section
attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec serialize_st7_spec process_attestations_loop_st7_spec

theorem process_attestations_st7 (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h0 : EnElHistorial state.historical_block_hashes state.latest_justified) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ Adelante state.latest_justified r.2.latest_justified ∧
                    Adelante state.latest_finalized r.2.latest_finalized ∧
                    r.2.historical_block_hashes = state.historical_block_hashes ∧
                    EnElHistorial r.2.historical_block_hashes r.2.latest_justified ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | exact ⟨Or.inl rfl, Or.inl rfl, rfl, h0⟩
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  all_goals first
    | exact ⟨Or.inl rfl, Or.inl rfl, h0⟩
    | exact (by assumption : EnElHistorial _ _ → _) h0
    | (obtain ⟨a1, a2, a3, a4⟩ := (by assumption : EnElHistorial _ _ → _) h0
       obtain ⟨b1, b2, b3⟩ := (by assumption : _ = _ ∧ _ = _ ∧ _ = _)
       exact ⟨by rw [b1]; exact a1, by rw [b2]; exact a2, b3.trans a3,
              by rw [b1, b3]; exact a4⟩)
end

theorem process_attestations_st7_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ EnElHistorial state.historical_block_hashes state.latest_justified →
                    (Adelante state.latest_justified r.2.latest_justified ∧
                     Adelante state.latest_finalized r.2.latest_finalized ∧
                     r.2.historical_block_hashes = state.historical_block_hashes ∧
                     EnElHistorial r.2.historical_block_hashes r.2.latest_justified) ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h0 =>
    of_triple_mayThrow (process_attestations_st7 state atts h0) hv)

/- ====================================================================
   `process_block_header` fuera del anclaje del genesis.
   ==================================================================== -/

theorem take_modelo_spec {T : Type} (inst : core.default.Default T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ core.mem.take inst x
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1 = x ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    unfold core.mem.take at hv
    obtain ⟨d, _, hv⟩ := bind_da_ok hv
    simp only [RustM.ok.injEq] at hv
    subst hv; rfl)

theorem into_inner_modelo_spec {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.into_inner l
    ⦃ PostCond.mayThrow (fun r => ⌜ r = l.items ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    unfold ssz.SszList.into_inner at hv
    simp only [RustM.ok.injEq] at hv
    exact hv.symm)

theorem push_modelo_spec {T : Type} (v : alloc.vec.Vec T) (x : T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ PostCond.mayThrow (fun r => ⌜ v.val <+: r.val ⌝) ⦄ :=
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
      exact ⟨[x], rfl⟩
    · simp at hs)

theorem try_from_modelo_spec {T : Type} (N : Std.Usize) (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄
    ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from N v
    ⦃ PostCond.mayThrow
        (fun r => ⌜ ∀ l, r = core.result.Result.Ok l → l.items = v ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr l hl => by
    unfold ssz.SszList.Insts.CoreConvertTryFromVecFueraDeCapacidad.try_from at hr
    obtain ⟨i, _, hr⟩ := bind_da_ok hr
    split at hr
    · simp only [RustM.ok.injEq] at hr
      subst hr
      cases hl
    · simp only [RustM.ok.injEq] at hr
      subst hr
      injection hl with hl
      subst hl
      rfl)

theorem expect_modelo_spec {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) (s : Str) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.expect inst r s
    ⦃ PostCond.mayThrow (fun t => ⌜ r = core.result.Result.Ok t ⌝) ⦄ :=
  triple_mayThrow_of (fun t ht => by
    unfold core.result.Result.expect at ht
    cases r with
    | Ok x =>
      simp only [RustM.ok.injEq] at ht
      subst ht; rfl
    | Err e => simp [core.panicking.internal.panic] at ht)

section
attribute [local spec] push_modelo_spec

/-- El loop que rellena los slots vacios solo AGREGA al final. -/
theorem header_loop_prefijo_spec (it : core.ops.range.Range Std.Usize)
    (v0 : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header_loop it v0
    ⦃ PostCond.mayThrow (fun r => ⌜ v0.val <+: r.val ⌝) ⦄ := by
  unfold stf.process_block_header_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
              v0.val <+: x.2.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact List.prefix_rfl
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold stf.process_block_header_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
      | exact List.IsPrefix.trans hinv (by assumption)
end

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.extend_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec
  ST3H.body_hash_spec ST3H.from_residual_spec
  take_modelo_spec into_inner_modelo_spec push_modelo_spec
  header_loop_prefijo_spec try_from_modelo_spec expect_modelo_spec

/-- Si el ultimo header no es el del genesis, `process_block_header` deja los
    dos checkpoints ENTEROS como estaban, y el historial viejo queda como
    prefijo del nuevo. -/
theorem process_block_header_st7_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot ≠ 0#u64 →
            (r.2.latest_justified = state.latest_justified ∧
             r.2.latest_finalized = state.latest_finalized ∧
             state.historical_block_hashes.items.val <+:
               r.2.historical_block_hashes.items.val) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | exact fun _ => ⟨rfl, rfl, List.prefix_rfl⟩
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Queda la rama que llega al final. El historial nuevo se arma sacando el
  -- viejo con `mem::take`, agregandole la raiz del padre y los slots vacios,
  -- y volviendolo a guardar: cada paso solo agrega al final, y `grind`
  -- encadena los prefijos. Las ramas del anclaje del genesis ya se cerraron
  -- arriba, porque chocan con la hipotesis.
  all_goals grind [List.IsPrefix.trans]
end

/- ====================================================================
   Composicion.
   ==================================================================== -/

theorem enElHistorial_prefijo {h h' : ssz.SszList tipos.H256 262144#usize}
    {c : tipos.Checkpoint}
    (hc : EnElHistorial h c) (hp : h.items.val <+: h'.items.val) :
    EnElHistorial h' c := by
  unfold EnElHistorial at *
  obtain ⟨t, ht⟩ := hp
  rw [← ht]
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hc
  rw [List.getElem?_append_left hlt]
  exact hc

theorem process_slots_st7_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_slots state t
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_justified = state.latest_justified ∧
                    r.2.latest_finalized = state.latest_finalized ∧
                    r.2.historical_block_hashes = state.historical_block_hashes ∧
                    r.2.latest_block_header.slot = state.latest_block_header.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨res, st'⟩ := v
    exact process_slots_no_toca state st' t res hv)

/-- Lo que ST-7 pide de un paso, mas la hipotesis de coherencia conservada. -/
def Paso7 (s s' : tipos.State) : Prop :=
  Adelante s.latest_justified s'.latest_justified ∧
  Adelante s.latest_finalized s'.latest_finalized ∧
  EnElHistorial s'.historical_block_hashes s'.latest_justified

/-- Encadenar header y attestations. -/
theorem paso7_header_atts (s s1 s2 : tipos.State)
    (hc : EnElHistorial s.historical_block_hashes s.latest_justified)
    (hh : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized ∧
          s.historical_block_hashes.items.val <+: s1.historical_block_hashes.items.val)
    (ha : EnElHistorial s1.historical_block_hashes s1.latest_justified →
          (Adelante s1.latest_justified s2.latest_justified ∧
           Adelante s1.latest_finalized s2.latest_finalized ∧
           s2.historical_block_hashes = s1.historical_block_hashes ∧
           EnElHistorial s2.historical_block_hashes s2.latest_justified)) :
    Paso7 s s2 := by
  obtain ⟨h1, h2, h3⟩ := hh
  have hc1 : EnElHistorial s1.historical_block_hashes s1.latest_justified := by
    rw [h1]; exact enElHistorial_prefijo hc h3
  obtain ⟨a1, a2, -, a4⟩ := ha hc1
  rw [h1] at a1
  rw [h2] at a2
  exact ⟨a1, a2, a4⟩

/-- Si el header rechaza el bloque, el estado que devuelve igual cumple. -/
theorem paso7_header (s s1 : tipos.State)
    (hc : EnElHistorial s.historical_block_hashes s.latest_justified)
    (hh : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized ∧
          s.historical_block_hashes.items.val <+: s1.historical_block_hashes.items.val) :
    Paso7 s s1 := by
  obtain ⟨h1, h2, h3⟩ := hh
  refine ⟨Or.inl h1, Or.inl h2, ?_⟩
  rw [h1]; exact enElHistorial_prefijo hc h3

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_block_spec ST3T.time_transition_spec
  ST3T.state_hash_spec process_block_header_st7_spec
  process_attestations_st7_spec

theorem process_block_st7_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot ≠ 0#u64 →
                    EnElHistorial state.historical_block_hashes state.latest_justified →
                    Paso7 state r.2 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | exact paso7_header_atts _ _ _ (by assumption)
        ((by assumption : _ ≠ _ → _) (by assumption)) (by assumption)
    | exact paso7_header _ _ (by assumption)
        ((by assumption : _ ≠ _ → _) (by assumption))
end

theorem paso7_slots_block (s s1 s2 : tipos.State)
    (hnz : s.latest_block_header.slot ≠ 0#u64)
    (hc : EnElHistorial s.historical_block_hashes s.latest_justified)
    (hs : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized ∧
          s1.historical_block_hashes = s.historical_block_hashes ∧
          s1.latest_block_header.slot = s.latest_block_header.slot)
    (hb : s1.latest_block_header.slot ≠ 0#u64 →
          EnElHistorial s1.historical_block_hashes s1.latest_justified →
          Paso7 s1 s2) :
    Paso7 s s2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hp := hb (by rw [h4]; exact hnz) (by rw [h3, h1]; exact hc)
  unfold Paso7 at *
  rw [h1, h2] at hp
  exact hp

theorem paso7_slots (s s1 : tipos.State)
    (hc : EnElHistorial s.historical_block_hashes s.latest_justified)
    (hs : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized ∧
          s1.historical_block_hashes = s.historical_block_hashes ∧
          s1.latest_block_header.slot = s.latest_block_header.slot) :
    Paso7 s s1 := by
  obtain ⟨h1, h2, h3, -⟩ := hs
  exact ⟨Or.inl h1, Or.inl h2, by rw [h3, h1]; exact hc⟩

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  process_slots_st7_spec process_block_st7_spec

theorem state_transition_st7_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.state_transition state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot ≠ 0#u64 →
                    EnElHistorial state.historical_block_hashes state.latest_justified →
                    Paso7 state r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | exact paso7_slots_block _ _ _ (by assumption) (by assumption)
        (by assumption) (by assumption)
    | exact paso7_slots _ _ (by assumption) (by assumption)
end

/-- `ST-7` sobre `process_attestations`, como ecuacion. -/
theorem process_attestations_adelante
    (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hhist : EnElHistorial state.historical_block_hashes state.latest_justified)
    (h : stf.process_attestations state atts = ok (res, state')) :
    Adelante state.latest_justified state'.latest_justified ∧
    Adelante state.latest_finalized state'.latest_finalized ∧
    EnElHistorial state'.historical_block_hashes state'.latest_justified := by
  obtain ⟨a1, a2, -, a4⟩ :=
    of_triple_mayThrow (process_attestations_st7 state atts hhist) h
  exact ⟨a1, a2, a4⟩

/-- Fuera del anclaje del genesis, `process_block_header` no toca ninguno de
    los dos checkpoints -- enteros, raiz incluida -- y solo agrega al final
    del historial. -/
theorem process_block_header_no_toca_checkpoints
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hnz : state.latest_block_header.slot ≠ 0#u64)
    (h : stf.process_block_header state block = ok (res, state')) :
    state'.latest_justified = state.latest_justified ∧
    state'.latest_finalized = state.latest_finalized ∧
    state.historical_block_hashes.items.val <+:
      state'.historical_block_hashes.items.val :=
  of_triple_mayThrow (process_block_header_st7_spec state block) h hnz

end ST7

/-- Teorema 7: `ST-7` sobre la transicion entera de un bloque.

    Sobre un estado que ya paso el anclaje del genesis (`hnz`) y cuyo
    checkpoint justificado esta en el historial (`hhist`), si `state_transition`
    devuelve `ok` -- acepte el bloque o lo rechace --, cada checkpoint queda
    igual ENTERO, raiz incluida, o pasa a un slot estrictamente mayor. No hay
    cambio de raiz en el mismo slot. Ademas `hhist` se conserva. -/
theorem ST7.state_transition_adelante
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (hnz : state.latest_block_header.slot ≠ 0#u64)
    (hhist : ST7.EnElHistorial state.historical_block_hashes state.latest_justified)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    (state'.latest_justified = state.latest_justified ∨
      state.latest_justified.slot < state'.latest_justified.slot) ∧
    (state'.latest_finalized = state.latest_finalized ∨
      state.latest_finalized.slot < state'.latest_finalized.slot) ∧
    ST7.EnElHistorial state'.historical_block_hashes state'.latest_justified :=
  ST3.of_triple_mayThrow (ST7.state_transition_st7_spec state block) h hnz hhist

/- ===========================================================================
   Teorema 8: ST-1, ST-2, ST-4 y ST-6 (15 nov 2026)

   Las otras propiedades de transicion de estado del catalogo. Con ST-3 y
   ST-7 quedan cubiertas las siete, contando que ST-5 ("la transicion es
   pura") es `rfl` para cualquier funcion de Lean y no se enuncia.

   ST-1. `process_slots` deja el estado en el slot pedido. El catalogo la
         enuncia con `slot <= target` porque su modelo devuelve un estado y
         no rechaza. La especificacion en Python y ethlambda rechazan los dos
         cuando `slot >= target`, asi que aca son dos enunciados: si acepta,
         queda en el slot pedido; y si el slot pedido no esta en el futuro,
         rechaza sin tocar el estado.

   ST-2. Si `process_block_header` acepta, el ultimo header queda en el slot
         del bloque. De paso sale lo que le faltaba a ST-7: si el ultimo
         header no era el del genesis, sigue sin serlo, acepte o rechace. Y
         eso se sube a `state_transition` entera, para lo que hace falta que
         el resto de la transicion no toque `latest_block_header`.

   ST-4. El slot justificado es siempre >= el finalizado. En el catalogo es
         un invariante de los estados alcanzables; aca se demuestra el paso
         inductivo, para cualquier estado: si vale antes de la transicion,
         vale despues. La razon: `try_finalize` solo corre justo despues de
         justificar un target, lo que finaliza es el source de ese voto, y un
         voto valido tiene `source.slot < target.slot`. No hace falta razonar
         sobre la lista de bits `justified_slots`, y tampoco hace falta
         ninguna hipotesis sobre el anclaje del genesis, porque ethlambda ahi
         escribe solo las raices.

   ST-6. La finalizacion es irreversible: es la mitad `latest_finalized` de
         ST-3, con nombre propio como en el catalogo.

   Lo que NO esta aca: el caso base de ST-4 (que el estado del genesis cumple
   el invariante). Esta en el teorema 23, que agrega el genesis al crate.
   =========================================================================== -/

namespace ST1
open mini_stf

/-- `ST-1`: si `process_slots` acepta, el estado queda en el slot pedido. -/
theorem process_slots_avanza
    (state state' : tipos.State) (t : Std.U64)
    (h : stf.process_slots state t = ok (core.result.Result.Ok (), state')) :
    state'.slot = t := by
  unfold stf.process_slots at h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  split at h
  · simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hres, -⟩ := h
    cases hres
  · obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    obtain ⟨_, _, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hst⟩ := h
    subst hst
    rfl

/-- El otro lado: si el slot pedido no esta en el futuro, rechaza y devuelve
    el estado sin tocar. -/
theorem process_slots_rechaza
    (state : tipos.State) (t : Std.U64) (h : state.slot ≥ t) :
    stf.process_slots state t =
      ok (core.result.Result.Err (stf.Error.StateSlotIsNewer t state.slot), state) := by
  unfold stf.process_slots
  simp [stubs.metrics.time_slots_processing, h]

end ST1

namespace ST2
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.take_spec
  ST3H.into_inner_spec ST3H.push_spec ST3H.header_loop_spec ST3H.try_from_spec
  ST3H.expect_spec ST3H.extend_spec ST3H.a_usize_spec ST3H.suma_chequeada_usize_spec ST3H.body_hash_spec
  ST7.from_residual_err_spec

theorem process_block_header_slot_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ (r.1 = core.result.Result.Ok () →
                       r.2.latest_block_header.slot = block.slot) ∧
                    (state.latest_block_header.slot ≠ 0#u64 →
                       r.2.latest_block_header.slot ≠ 0#u64) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | (refine ⟨?_, ?_⟩ <;> first | (simp_all; done) | (intros; scalar_tac) | grind)
end

/-- `ST-2`: si `process_block_header` acepta, el ultimo header queda en el
    slot del bloque. -/
theorem process_block_header_slot
    (state state' : tipos.State) (block : tipos.Block)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state')) :
    state'.latest_block_header.slot = block.slot :=
  (of_triple_mayThrow (process_block_header_slot_spec state block) h).1 rfl

/-- Acepte o rechace, si el ultimo header no era el del genesis sigue sin
    serlo. -/
theorem process_block_header_conserva_no_genesis
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (hnz : state.latest_block_header.slot ≠ 0#u64)
    (h : stf.process_block_header state block = ok (res, state')) :
    state'.latest_block_header.slot ≠ 0#u64 :=
  (of_triple_mayThrow (process_block_header_slot_spec state block) h).2 hnz

/- El resto de la transicion no toca `latest_block_header`. -/

theorem try_finalize_no_toca_header
    (state state' : tipos.State) (source target : tipos.Checkpoint)
    (j j' : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h : stf.try_finalize state source target j rts = ok (state', j')) :
    state'.latest_block_header = state.latest_block_header := by
  unfold stf.try_finalize at h
  split at h
  · simp_all
  · obtain ⟨i, hadd, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    obtain ⟨b, hb, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    · simp [stubs.metrics.inc_finalizations] at h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst, -⟩ := h
      subst hst
      rfl

theorem serialize_no_toca_header
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.latest_block_header = state.latest_block_header := by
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

theorem try_finalize_header_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.latest_block_header = state.latest_block_header ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact try_finalize_no_toca_header state st' source target j j' rts hv)

theorem serialize_header_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.latest_block_header = st.latest_block_header ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => serialize_no_toca_header st v j vc hv)

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  is_valid_vote_spec primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec
  try_finalize_header_spec

theorem process_attestations_loop_header_spec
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
        (fun r => ⌜ r.1.latest_block_header = s0.latest_block_header ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.latest_block_header = s0.latest_block_header)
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
  bitlist_len_spec serialize_header_spec process_attestations_loop_header_spec

theorem process_attestations_header_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_block_header = state.latest_block_header ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
end

theorem process_slots_header_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_slots state t
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_block_header.slot = state.latest_block_header.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨res, st'⟩ := v
    exact (ST7.process_slots_no_toca state st' t res hv).2.2.2)

theorem process_block_header_no_genesis_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot ≠ 0#u64 →
                    r.2.latest_block_header.slot ≠ 0#u64 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hnz => by
    obtain ⟨res, st'⟩ := v
    exact process_block_header_conserva_no_genesis state st' block res hnz hv)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_block_spec ST3T.time_transition_spec
  ST3T.state_hash_spec process_block_header_no_genesis_spec
  process_attestations_header_spec

theorem process_block_no_genesis_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot ≠ 0#u64 →
                    r.2.latest_block_header.slot ≠ 0#u64 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | grind
end

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  process_slots_header_spec process_block_no_genesis_spec

theorem state_transition_no_genesis_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.state_transition state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_block_header.slot ≠ 0#u64 →
                    r.2.latest_block_header.slot ≠ 0#u64 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | grind
end

end ST2

namespace ST4
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- Cuando `try_finalize` mueve la finalidad, la mueve al `source`. -/
theorem try_finalize_fin_es_source
    (state state' : tipos.State) (source target : tipos.Checkpoint)
    (j j' : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h : stf.try_finalize state source target j rts = ok (state', j')) :
    state'.latest_finalized = state.latest_finalized ∨
    state'.latest_finalized = source := by
  unfold stf.try_finalize at h
  split at h
  · simp_all
  · obtain ⟨i, hadd, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    obtain ⟨b, hb, h⟩ := bind_da_ok h
    split at h
    · simp [stubs.metrics.inc_finalizations] at h
      simp_all
    · simp [stubs.metrics.inc_finalizations] at h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      obtain ⟨_, _, h⟩ := bind_da_ok h
      simp only [RustM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hst, -⟩ := h
      subst hst
      exact Or.inr rfl

theorem try_finalize_st4_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.latest_justified = state.latest_justified ∧
                    (r.1.latest_finalized = state.latest_finalized ∨
                     r.1.latest_finalized = source) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact ⟨try_finalize_no_toca_justified state st' source target j j' rts hv,
           try_finalize_fin_es_source state st' source target j j' rts hv⟩)

section
attribute [local spec] ST7.ssz_deref_spec ST7.is_slot_justified_spec
  ST7.justifiable_spec ST7.from_residual_err_spec ST7.matches_chain_spec
  ST3H.branch_spec

/-- Un voto que `is_valid_vote` acepta va hacia adelante: el source esta
    estrictamente antes que el target. -/
theorem is_valid_vote_orden_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        d.source.slot < d.target.slot ⌝) ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | scalar_tac
    | (simp_all; scalar_tac)
    | grind
end

/-- Cierre de la rama en que el target supera al justificado. Desde dic
    2026 el empate ya no entra aca: el codigo deja el checkpoint como esta. -/
theorem cierre4_si (st r : tipos.State) (src tgt : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error)
    (hinv : st.latest_finalized.slot ≤ st.latest_justified.slot)
    (hvoto : res = core.result.Result.Ok true → src.slot < tgt.slot)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hge : tgt.slot > st.latest_justified.slot)
    (hfin : r.latest_justified = { root := tgt.root, slot := tgt.slot } ∧
            (r.latest_finalized = st.latest_finalized ∨
             r.latest_finalized = src)) :
    r.latest_finalized.slot ≤ r.latest_justified.slot := by
  obtain ⟨e1, e2⟩ := hfin
  have hlt := hvoto (by rw [hres, hv])
  rw [e1]
  show r.latest_finalized.slot ≤ tgt.slot
  rcases e2 with e2 | e2 <;> rw [e2] <;> scalar_tac

/-- Cierre de la rama en que el target empata o queda atras del
    justificado. -/
theorem cierre4_no (st r : tipos.State) (src tgt : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error)
    (hinv : st.latest_finalized.slot ≤ st.latest_justified.slot)
    (hvoto : res = core.result.Result.Ok true → src.slot < tgt.slot)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hlt : ¬ tgt.slot > st.latest_justified.slot)
    (hfin : r.latest_justified =
              { root := st.latest_justified.root, slot := st.latest_justified.slot } ∧
            (r.latest_finalized = st.latest_finalized ∨
             r.latest_finalized = src)) :
    r.latest_finalized.slot ≤ r.latest_justified.slot := by
  obtain ⟨e1, e2⟩ := hfin
  have hst := hvoto (by rw [hres, hv])
  rw [e1]
  show r.latest_finalized.slot ≤ st.latest_justified.slot
  rcases e2 with e2 | e2 <;> rw [e2] <;> scalar_tac

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec
  is_valid_vote_orden_spec try_finalize_st4_spec

theorem process_attestations_loop_st4
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (h0 : s0.latest_finalized.slot ≤ s0.latest_justified.slot) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.latest_finalized.slot ≤ r.1.latest_justified.slot ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.latest_finalized.slot ≤ x.2.1.latest_justified.slot)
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
      | exact cierre4_si _ _ _ _ _ _ hinv (by assumption) (by assumption)
          (by assumption) (by assumption)
          (by first | assumption | exact ⟨rfl, Or.inl rfl⟩)
      | exact cierre4_no _ _ _ _ _ _ hinv (by assumption) (by assumption)
          (by assumption) (by assumption)
          (by first | assumption | exact ⟨rfl, Or.inl rfl⟩)
      -- Dic 2026: `set_justified` devolvio error con el target adelante. El
      -- justificado ya es el target y la finalidad no se movio.
      | scalar_tac
      | (simp only []; scalar_tac)
end

theorem process_attestations_loop_st4_spec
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
        (fun r => ⌜ s0.latest_finalized.slot ≤ s0.latest_justified.slot →
                    r.1.latest_finalized.slot ≤ r.1.latest_justified.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h0 =>
    of_triple_mayThrow
      (process_attestations_loop_st4 s0 attestations validator_count n j0 rts h0) hv)

section
attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec ST7.serialize_st7_spec process_attestations_loop_st4_spec

theorem process_attestations_st4 (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h0 : state.latest_finalized.slot ≤ state.latest_justified.slot) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_finalized.slot ≤ r.2.latest_justified.slot ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | exact h0
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  all_goals first
    | exact (by assumption : _ ≤ _ → _) h0
    | (have a := (by assumption : _ ≤ _ → _) h0
       obtain ⟨b1, b2, -⟩ := (by assumption : _ = _ ∧ _ = _ ∧ _ = _)
       rw [b1, b2]; exact a)
end

theorem process_attestations_st4_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_finalized.slot ≤ state.latest_justified.slot →
                    r.2.latest_finalized.slot ≤ r.2.latest_justified.slot ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h0 =>
    of_triple_mayThrow (process_attestations_st4 state atts h0) hv)

theorem paso4_header_atts (s s1 s2 : tipos.State)
    (h : s.latest_finalized.slot ≤ s.latest_justified.slot)
    (hh : (s1.latest_justified.slot = s.latest_justified.slot ∧
           s1.latest_finalized.slot = s.latest_finalized.slot) ∨
          (s.latest_block_header.slot = 0#u64 ∧
           s1.latest_justified.slot = 0#u64 ∧
           s1.latest_finalized.slot = 0#u64))
    (ha : s1.latest_finalized.slot ≤ s1.latest_justified.slot →
          s2.latest_finalized.slot ≤ s2.latest_justified.slot) :
    s2.latest_finalized.slot ≤ s2.latest_justified.slot :=
  ha (by
    rcases hh with ⟨a, b⟩ | ⟨-, a, b⟩
    · rw [a, b]; exact h
    · rw [a, b])

theorem paso4_header (s s1 : tipos.State)
    (h : s.latest_finalized.slot ≤ s.latest_justified.slot)
    (hh : (s1.latest_justified.slot = s.latest_justified.slot ∧
           s1.latest_finalized.slot = s.latest_finalized.slot) ∨
          (s.latest_block_header.slot = 0#u64 ∧
           s1.latest_justified.slot = 0#u64 ∧
           s1.latest_finalized.slot = 0#u64)) :
    s1.latest_finalized.slot ≤ s1.latest_justified.slot := by
  rcases hh with ⟨a, b⟩ | ⟨-, a, b⟩
  · rw [a, b]; exact h
  · rw [a, b]

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_block_spec ST3H.process_block_header_spec
  process_attestations_st4_spec

theorem process_block_st4_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_finalized.slot ≤ state.latest_justified.slot →
                    r.2.latest_finalized.slot ≤ r.2.latest_justified.slot ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | exact paso4_header_atts state _ _ (by assumption) (by assumption) (by assumption)
    | exact paso4_header state _ (by assumption) (by assumption)
end

theorem paso4_slots_block (s s1 s2 : tipos.State)
    (h : s.latest_finalized.slot ≤ s.latest_justified.slot)
    (hs : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized ∧
          s1.latest_block_header.slot = s.latest_block_header.slot)
    (hb : s1.latest_finalized.slot ≤ s1.latest_justified.slot →
          s2.latest_finalized.slot ≤ s2.latest_justified.slot) :
    s2.latest_finalized.slot ≤ s2.latest_justified.slot :=
  hb (by rw [hs.1, hs.2.1]; exact h)

theorem paso4_slots (s s1 : tipos.State)
    (h : s.latest_finalized.slot ≤ s.latest_justified.slot)
    (hs : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized ∧
          s1.latest_block_header.slot = s.latest_block_header.slot) :
    s1.latest_finalized.slot ≤ s1.latest_justified.slot := by
  rw [hs.1, hs.2.1]; exact h

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  ST3T.process_slots_spec process_block_st4_spec

theorem state_transition_st4_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.state_transition state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_finalized.slot ≤ state.latest_justified.slot →
                    r.2.latest_finalized.slot ≤ r.2.latest_justified.slot ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | exact paso4_slots_block state _ _ (by assumption) (by assumption) (by assumption)
    | exact paso4_slots state _ (by assumption) (by assumption)
end

end ST4

/-- `ST-4`, el paso inductivo: si el slot finalizado no supera al justificado
    antes de la transicion, tampoco lo supera despues. Vale para cualquier
    estado, acepte o rechace el bloque. -/
theorem ST4.state_transition_justificado_ge_finalizado
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (hinv : state.latest_finalized.slot ≤ state.latest_justified.slot)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    state'.latest_finalized.slot ≤ state'.latest_justified.slot :=
  ST3.of_triple_mayThrow (ST4.state_transition_st4_spec state block) h hinv

/-- La hipotesis `hnz` de `ST-7` se conserva: si el ultimo header no era el
    del genesis antes de la transicion, tampoco lo es despues. -/
theorem ST2.state_transition_conserva_no_genesis
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (hnz : state.latest_block_header.slot ≠ 0#u64)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    state'.latest_block_header.slot ≠ 0#u64 :=
  ST3.of_triple_mayThrow (ST2.state_transition_no_genesis_spec state block) h hnz

/-- `ST-6`: la finalizacion es irreversible. Es la mitad `latest_finalized`
    de `ST-3`, con nombre propio como en el catalogo, y con su misma
    hipotesis sobre el genesis. -/
theorem ST6.finalizacion_irreversible
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (hgen : ST3T.EnGenesisEnCero state)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  (ST3.state_transition_no_retrocede state state' block res hgen h).2
