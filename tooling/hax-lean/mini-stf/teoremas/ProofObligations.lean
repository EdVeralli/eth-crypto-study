/- Teoremas escritos a mano sobre las definiciones extraidas.

   hax crea este archivo una vez y despues no lo toca. Es donde van los
   enunciados: la traduccion da las definiciones, los teoremas los pone
   una persona.

   Copia de trabajo: este archivo vive en `teoremas/` del crate (que si se
   commitea) y se copia a `proofs/lean/MiniStf/Verification/` (que no).
-/
-- Importa la extraccion, NO el modulo raiz `MiniStf`: ese importa a
-- `Verification`, asi que `import MiniStf` aca es un ciclo
-- ("bad import 'MiniStf'").
import MiniStf.Extraction
-- `Hax` trae `loop_spec` via Aeneas, `mvcgen` y `PostCond.mayThrow`.
import Hax

-- Los mismos `open` que traen los archivos generados. Sin ellos no resuelven
-- `ok`, `Std.U64` ni `alloc.alloc.Global`.
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do

/- ===========================================================================
   Teorema 1: la regla de los numeros pronic

   `slot_is_justifiable_after` decide si un slot se puede justificar con tres
   reglas. La tercera, segun el comentario del codigo de ethlambda:

       // Pronic numbers have the form n(n+1): 2, 6, 12, 20, 30, 42, 56, ...
       // Mathematical insight: For pronic delta = n(n+1), we have:
       //   4*delta + 1 = 4n(n+1) + 1 = (2n+1)^2
       // Check: 4*delta+1 is an odd perfect square

   O sea que el codigo detecta pronics preguntando si `4·delta + 1` es un
   cuadrado perfecto impar, en vez de factorizar. Eso es una afirmacion
   matematica que el comentario enuncia y nadie demostro. Aca se demuestra.
   =========================================================================== -/

theorem pronic_iff_cuadrado (n : ℕ) :
    (∃ m, m * m = 4 * n + 1) ↔ (∃ k, n = k * (k + 1)) := by
  constructor
  · rintro ⟨m, hm⟩
    -- `m` tiene que ser impar, porque `m * m = 4n + 1` es impar
    have hodd : Odd m := by
      have h : Odd (m * m) := by rw [hm]; exact ⟨2 * n, by ring⟩
      exact (Nat.odd_mul.mp h).1
    obtain ⟨k, hk⟩ := hodd
    subst hk
    exact ⟨k, by nlinarith [hm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨2 * k + 1, by subst hk; ring⟩

/- ===========================================================================
   Corolario: el chequeo de paridad del codigo es redundante

   El codigo pregunta DOS cosas sobre `m = 4·delta + 1`: que sea cuadrado
   perfecto Y que sea impar (`m % 2 == 1`). La segunda nunca puede fallar si
   la primera pasa: `4·delta + 1` es impar siempre, asi que su raiz tambien.

   No es un bug -- el resultado es correcto -- pero es una condicion que
   siempre se cumple, y aparecio al escribir el enunciado.
   =========================================================================== -/

theorem chequeo_de_paridad_redundante (n m : ℕ) (h : m * m = 4 * n + 1) :
    m % 2 = 1 := by
  have hodd : Odd m := by
    have h2 : Odd (m * m) := by rw [h]; exact ⟨2 * n, by ring⟩
    exact (Nat.odd_mul.mp h2).1
  exact Nat.odd_iff.mp hodd

/- Control: los primeros pronics son los que dice el comentario. -/
example : (∃ k, 2 = k * (k + 1)) := ⟨1, by norm_num⟩
example : (∃ k, 6 = k * (k + 1)) := ⟨2, by norm_num⟩
example : (∃ k, 12 = k * (k + 1)) := ⟨3, by norm_num⟩
example : (∃ k, 56 = k * (k + 1)) := ⟨7, by norm_num⟩

/- Y la identidad del comentario, instanciada: 4·56 + 1 = 225 = 15². -/
example : 4 * 56 + 1 = 15 * 15 := by norm_num

/- ===========================================================================
   De que dependen los teoremas. Si sale solo los tres estandar de Lean,
   estan limpios: nada de native axioms, nada de agujeros nuestros.
   =========================================================================== -/

#print axioms pronic_iff_cuadrado
#print axioms chequeo_de_paridad_redundante

/- ===========================================================================
   Herramienta: abrir un bind

   El codigo que genera Aeneas es una secuencia de binds de `RustM`, que es un
   inductivo con `ok`, `fail` y `div`. Para razonar sobre el hay que ir
   abriendolos: si la secuencia entera termino en `ok`, el primer paso tambien.
   Los casos `fail` y `div` se descartan solos, porque no son `ok`.

   Esto se usa en todos los teoremas sobre funciones generadas, asi que vale
   tenerlo una vez.
   =========================================================================== -/

theorem bind_da_ok {α β : Type} {x : RustM α} {k : α → RustM β} {y : β}
    (h : (x >>= k) = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | fail e => simp at h
  | div => simp at h

/-- Al reves: si el primer paso devolvio `a`, la secuencia es lo que sigue
    con `a`. -/
theorem bind_de_ok {α β : Type} {x : RustM α} {a : α} (h : x = ok a)
    (k : α → RustM β) : (x >>= k) = k a := by
  subst h
  rfl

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
  · -- Ramas 2 y 3. Antes del `if` hay dos binds que hay que abrir.
    obtain ⟨i, hadd, h⟩ := bind_da_ok h
    obtain ⟨b, hb, h⟩ := bind_da_ok h
    split at h
    · -- Rama 2: hay un slot justificable en el medio, tampoco se toca.
      simp [stubs.metrics.inc_finalizations] at h
      simp_all
    · -- Rama 3: se asigna `latest_finalized := source`. Quedan ocho binds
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

@[local spec] theorem from_residual_spec (T : Type) {E F : Type}
    (inst : core.convert.From F E)
    (r : core.result.Result core.convert.Infallible E) :
    ⦃ ⌜ True ⌝ ⦄
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual T inst r
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

theorem process_block_header_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_justified.slot = state.latest_justified.slot ∧
                    r.2.latest_finalized.slot = state.latest_finalized.slot ⌝) ⦄ := by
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
    state'.latest_justified.slot = state.latest_justified.slot ∧
    state'.latest_finalized.slot = state.latest_finalized.slot :=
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

theorem process_block_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_justified.slot ≤ r.2.latest_justified.slot ∧
                    state.latest_finalized.slot ≤ r.2.latest_finalized.slot ⌝) ⦄ := by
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
    | (simp_all; scalar_tac)
    | (simp_all; grind)

theorem process_block_no_retrocede
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_block state block = ok (res, state')) :
    state.latest_justified.slot ≤ state'.latest_justified.slot ∧
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  of_triple_mayThrow (process_block_spec state block) h

@[local spec] theorem process_slots_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_slots state t
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.latest_justified = state.latest_justified ∧
                    r.2.latest_finalized = state.latest_finalized ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨res, st'⟩ := v
    exact process_slots_no_toca_checkpoints state st' t res hv)

attribute [local spec] process_block_spec

theorem state_transition_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.state_transition state block
    ⦃ PostCond.mayThrow
        (fun r => ⌜ state.latest_justified.slot ≤ r.2.latest_justified.slot ∧
                    state.latest_finalized.slot ≤ r.2.latest_finalized.slot ⌝) ⦄ := by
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
    | (simp_all; scalar_tac)
    | (simp_all; grind)

end ST3T

/-- Teorema 6: `ST-3` sobre la transicion entera de un bloque.

    Si `state_transition` devuelve `ok` -- acepte el bloque o lo rechace --,
    ni el slot justificado ni el finalizado del estado resultante son menores
    que los de entrada. Es el `ok` de `RustM`: quedan afuera los panicos y la
    no terminacion, igual que en los teoremas 2 a 5. -/
theorem ST3.state_transition_no_retrocede
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    state.latest_justified.slot ≤ state'.latest_justified.slot ∧
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  ST3.of_triple_mayThrow (ST3T.state_transition_spec state block) h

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
   ese slot, la raiz cambia sin que el slot se mueva. Lo muestra el test
   `same_slot_root_swap_needs_a_justified_root_off_the_chain` de src/stf.rs.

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

section
attribute [local spec] h256_eq_spec slice_len_spec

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

/-- Cierre de la rama en que el target empata o supera al justificado. -/
theorem cierre_si (s0 st r : tipos.State) (tgt : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error)
    (hj : Adelante s0.latest_justified st.latest_justified)
    (hf : Adelante s0.latest_finalized st.latest_finalized)
    (hh : st.historical_block_hashes = s0.historical_block_hashes)
    (hc : EnElHistorial st.historical_block_hashes st.latest_justified)
    (hvoto : res = core.result.Result.Ok true →
               EnElHistorial st.historical_block_hashes tgt)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hge : tgt.slot ≥ st.latest_justified.slot)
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
  · rw [e1]; exact adelante_al_target _ _ _ _ hj hc htg hge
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
          (by assumption) (by assumption) (by assumption)
      | exact cierre_no _ _ _ hj hf hh hc (by assumption)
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
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.extend_spec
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
  ST3H.expect_spec ST3H.extend_spec ST3H.body_hash_spec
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

/-- Cierre de la rama en que el target empata o supera al justificado. -/
theorem cierre4_si (st r : tipos.State) (src tgt : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error)
    (hinv : st.latest_finalized.slot ≤ st.latest_justified.slot)
    (hvoto : res = core.result.Result.Ok true → src.slot < tgt.slot)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hge : tgt.slot ≥ st.latest_justified.slot)
    (hfin : r.latest_justified = { root := tgt.root, slot := tgt.slot } ∧
            (r.latest_finalized = st.latest_finalized ∨
             r.latest_finalized = src)) :
    r.latest_finalized.slot ≤ r.latest_justified.slot := by
  obtain ⟨e1, e2⟩ := hfin
  have hlt := hvoto (by rw [hres, hv])
  rw [e1]
  show r.latest_finalized.slot ≤ tgt.slot
  rcases e2 with e2 | e2 <;> rw [e2] <;> scalar_tac

/-- Cierre de la rama en que el target queda atras del justificado. -/
theorem cierre4_no (st r : tipos.State) (src tgt : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error)
    (hinv : st.latest_finalized.slot ≤ st.latest_justified.slot)
    (hvoto : res = core.result.Result.Ok true → src.slot < tgt.slot)
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hlt : ¬ tgt.slot ≥ st.latest_justified.slot)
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
          (by assumption) (by assumption) (by assumption)
      | exact cierre4_no _ _ _ _ _ _ hinv (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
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
    (hh : s1.latest_justified.slot = s.latest_justified.slot ∧
          s1.latest_finalized.slot = s.latest_finalized.slot)
    (ha : s1.latest_finalized.slot ≤ s1.latest_justified.slot →
          s2.latest_finalized.slot ≤ s2.latest_justified.slot) :
    s2.latest_finalized.slot ≤ s2.latest_justified.slot :=
  ha (by rw [hh.1, hh.2]; exact h)

theorem paso4_header (s s1 : tipos.State)
    (h : s.latest_finalized.slot ≤ s.latest_justified.slot)
    (hh : s1.latest_justified.slot = s.latest_justified.slot ∧
          s1.latest_finalized.slot = s.latest_finalized.slot) :
    s1.latest_finalized.slot ≤ s1.latest_justified.slot := by
  rw [hh.1, hh.2]; exact h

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
          s1.latest_finalized = s.latest_finalized)
    (hb : s1.latest_finalized.slot ≤ s1.latest_justified.slot →
          s2.latest_finalized.slot ≤ s2.latest_justified.slot) :
    s2.latest_finalized.slot ≤ s2.latest_justified.slot :=
  hb (by rw [hs.1, hs.2]; exact h)

theorem paso4_slots (s s1 : tipos.State)
    (h : s.latest_finalized.slot ≤ s.latest_justified.slot)
    (hs : s1.latest_justified = s.latest_justified ∧
          s1.latest_finalized = s.latest_finalized) :
    s1.latest_finalized.slot ≤ s1.latest_justified.slot := by
  rw [hs.1, hs.2]; exact h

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
    de `ST-3`, con nombre propio como en el catalogo. -/
theorem ST6.finalizacion_irreversible
    (state state' : mini_stf.tipos.State) (block : mini_stf.tipos.Block)
    (res : core.result.Result Unit mini_stf.stf.Error)
    (h : mini_stf.stf.state_transition state block = ok (res, state')) :
    state.latest_finalized.slot ≤ state'.latest_finalized.slot :=
  (ST3.state_transition_no_retrocede state state' block res h).2

/- ===========================================================================
   Teorema 9: la ventana de slots justificados (17 nov 2026)

   Los cuatro teoremas con los que empezo el analisis, sobre
   `justified_slots_ops`: la lista de bits que guarda que slots estan
   justificados, con indices relativos al slot finalizado. Todo lo anterior
   de este archivo la esquivo a proposito; aca se entra.

     1. `extend_to_slot` no pierde bits. Forma exacta: solo agrega ceros al
        final.
     2. Ida y vuelta: despues de `set_justified(s)`, `is_slot_justified(s)`
        devuelve `Ok(true)`.
     3. `shift_window` corre sin deformar. Forma exacta: la lista nueva es la
        vieja sin sus primeros `delta` bits.
     4. El compuesto: cuando la finalidad avanza y la ventana se corre, todo
        slot que sigue por encima del limite nuevo se reporta igual que antes.

   Como esta armado:

     - Una capa base con lo que hacen `get`, `set`, `len`, `with_length` y
       `relative_index`, como ECUACIONES: `get s i = ok (s.bits[i]?)`. Para
       eso hubo que desarmar los modelos de `core` hasta el fondo (indices de
       slice, `vec![false; n]`, la resta con desborde). A diferencia de los
       teoremas anteriores, estas ecuaciones dicen que la operacion DEVUELVE,
       no "si devuelve".
     - Dos invariantes sobre listas, `Copiado` y `Desplazado`, con sus lemas
       de paso demostrados en Lean puro, sin nada de Rust.
     - Los dos loops de copia, con el mismo `loop_spec` de siempre: tres
       objetivos cada uno (bit en uno, bit en cero, fin del rango), cerrados
       con los lemas de paso.

   Dos cosas a tener presentes al leer los enunciados:

     - Los puntos 2 y 4 concluyen que `is_slot_justified` DEVUELVE `Ok`: no
       son condicionales en esa segunda llamada. Si lo son en la primera
       (`set_justified`, `shift_window`), como todo lo demas.
     - El punto 4 pide que la distancia entre el slot y el finalizado entre
       en un `usize` (`hfit`). El codigo hace `idx as usize`, y el modelo no
       fija el ancho de `usize`: en 32 bits ese cast trunca y dos slots a
       distancia 2^32 compartirian bit. En 64 bits la hipotesis vale siempre.
   =========================================================================== -/

namespace JS
open mini_stf
open Std.Tactic
open ST3

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

theorem get_eq {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) :
    ssz.SszBitlist.get s i = ok (s.bits.val[i.val]?) := by
  unfold ssz.SszBitlist.get
  simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]
  by_cases h : i.val < s.bits.val.length
  · simp [h, core.Slice.Insts.CoreOpsIndexIndex.index,
      core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
      Slice.index_usize]
  · simp [h]

theorem len_eq {N : Std.Usize} (s : ssz.SszBitlist N) :
    ∃ n : Std.Usize, ssz.SszBitlist.len s = ok n ∧ n.val = s.bits.val.length := by
  unfold ssz.SszBitlist.len
  simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len]

theorem set_eq {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ∃ r, ssz.SszBitlist.set s i v = ok r ∧
      r.2.bits.val = s.bits.val.set i.val v ∧
      (r.1 = core.result.Result.Ok () ↔ i.val < s.bits.val.length) := by
  unfold ssz.SszBitlist.set
  simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut,
    core.slice.Slice.get_mut, alloc.vec.Vec.as_mut_slice,
    rust_primitives.sequence.seq_to_slice_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.bits.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize]
  · simp [h]
    first
      | exact (List.set_eq_of_length_le (by omega)).symm
      | (apply List.ext_getElem?; intro k; simp [List.getElem?_set]; intro hk; omega)

theorem mapM_ok {α : Type} (l : List α) :
    List.mapM (fun x : α => (ok x : RustM α)) l = ok l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.mapM_cons, ih]; rfl

theorem with_length_eq (N l : Std.Usize) (b : ssz.SszBitlist N)
    (h : ssz.SszBitlist.with_length N l = ok (core.result.Result.Ok b)) :
    b.bits.val = List.replicate l.val false := by
  have hclone : (core.Bool.Insts.CoreCloneClone.clone) = fun x : Bool => (ok x : RustM Bool) := by
    funext x; rfl
  unfold ssz.SszBitlist.with_length at h
  simp [alloc.vec.from_elem, rust_primitives.sequence.seq_create, hclone, mapM_ok] at h
  by_cases hN : N.val < l.val
  · simp [hN] at h
  · by_cases h0 : l.val = 0
    · simp [hN, h0] at h
      rw [← h]
      simp [Slice.new, h0]
    · have hlt : l.val - 1 < Usize.max := by scalar_tac
      simp [hN, h0, hlt] at h
      rw [← h]
      show List.replicate (l.val - 1) false ++ [false] = List.replicate l.val false
      have e : l.val = (l.val - 1) + 1 := by omega
      rw [e, List.replicate_succ']
      simp

theorem sub_val (x y : Std.U64) (h : y.val ≤ x.val) :
    ((⟨x.bv - y.bv⟩ : Std.U64)).val = x.val - y.val := by
  show (x.bv - y.bv).toNat = x.bv.toNat - y.bv.toNat
  exact BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h)

theorem checked_sub_eq (x y : Std.U64) :
    core.num.U64.checked_sub x y =
      ok (if x.val < y.val then none else some (⟨x.bv - y.bv⟩ : Std.U64)) := by
  simp [core.num.U64.checked_sub, core.num.U64.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_u64, uoverflowing_sub]
  split <;> simp_all

/-- `relative_index`: nunca entra en panico; da `none` exactamente cuando el
    slot no esta por encima del finalizado, y si no el indice es la distancia
    menos uno, pasada por el `as usize`. -/
theorem relative_index_eq (t f : Std.U64) :
    ∃ o, justified_slots_ops.relative_index t f = ok o ∧
      (o = none ↔ t.val ≤ f.val) ∧
      (∀ i : Std.Usize, o = some i →
         i.val = (t.val - f.val - 1) % 2 ^ UScalarTy.Usize.numBits) := by
  unfold justified_slots_ops.relative_index
  rw [checked_sub_eq]
  by_cases h1 : t.val < f.val
  · refine ⟨none, ?_, ?_, ?_⟩
    · simp [h1, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · simp; omega
    · intro i hi; cases hi
  · have hv := sub_val t f (by omega)
    by_cases h2 : t.val = f.val
    · refine ⟨none, ?_, ?_, ?_⟩
      · simp [h1, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          checked_sub_eq, hv, h2, core.option.Option.map]
      · simp; omega
      · intro i hi; cases hi
    · have h3 : ¬ ((⟨t.bv - f.bv⟩ : Std.U64)).val < (1#u64).val := by
        rw [hv]; simp; omega
      have hv2 := sub_val (⟨t.bv - f.bv⟩ : Std.U64) 1#u64 (by rw [hv]; simp; omega)
      have h4 : ¬ ((⟨t.bv - f.bv⟩ : Std.U64)).val = 0 := by rw [hv]; omega
      refine ⟨some (UScalar.cast .Usize
                (⟨(⟨t.bv - f.bv⟩ : Std.U64).bv - (1#u64).bv⟩ : Std.U64)), ?_, ?_, ?_⟩
      · simp [h1, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          checked_sub_eq, h3, h4, core.option.Option.map,
          justified_slots_ops.relative_index.closure.Insts.CoreOpsFunctionFnOnceTupleU64Usize.call_once]
      · simp; omega
      · intro i hi
        injection hi with hi
        rw [← hi, UScalar.cast_val_eq, hv2, hv]
        simp

/- ====================================================================
   Punto 2: ida y vuelta. Despues de `set_justified(s)`,
   `is_slot_justified(s)` devuelve `Ok(true)`.
   ==================================================================== -/

/-- Lo que hace `set_justified` con la lista: o no la toca (el slot ya esta
    finalizado), o prende el bit del indice relativo, que estaba en rango. -/
theorem set_justified_eq (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64)
    (h : justified_slots_ops.set_justified slots f t = ok slots') :
    (justified_slots_ops.relative_index t f = ok none ∧ slots' = slots) ∨
    (∃ idx : Std.Usize, justified_slots_ops.relative_index t f = ok (some idx) ∧
       idx.val < slots.bits.val.length ∧
       slots'.bits.val = slots.bits.val.set idx.val true) := by
  unfold justified_slots_ops.set_justified at h
  obtain ⟨o, ho, h⟩ := bind_da_ok h
  cases o with
  | none =>
    left
    simp only [RustM.ok.injEq] at h
    exact ⟨ho, h.symm⟩
  | some idx =>
    right
    obtain ⟨⟨r, s1⟩, hset, h⟩ := bind_da_ok h
    obtain ⟨u, hexp, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq] at h
    subst h
    obtain ⟨r', hr', hbits, hok⟩ := set_eq slots idx true
    rw [hset] at hr'
    simp only [RustM.ok.injEq] at hr'
    subst hr'
    have hr : r = core.result.Result.Ok () := by
      unfold core.result.Result.expect at hexp
      cases r with
      | Ok x => rfl
      | Err e => simp [core.panicking.internal.panic] at hexp
    exact ⟨idx, ho, hok.mp hr, hbits⟩

theorem set_luego_is_justified (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64)
    (h : justified_slots_ops.set_justified slots f t = ok slots') :
    justified_slots_ops.is_slot_justified slots' f t =
      ok (core.result.Result.Ok true) := by
  rcases set_justified_eq slots slots' f t h with ⟨ho, -⟩ | ⟨idx, ho, hlt, hbits⟩
  · unfold justified_slots_ops.is_slot_justified
    rw [ho]
    rfl
  · unfold justified_slots_ops.is_slot_justified
    rw [ho]
    obtain ⟨n, hn, -⟩ := len_eq slots'
    simp [get_eq, hn, hbits, hlt, core.option.Option.ok_or]

/-- Invariante del loop de `extend_to_slot`: los primeros `k` bits de la lista
    nueva ya son los de la original, y de `k` en adelante siguen en `false`. -/
def Copiado (orig ext : List Bool) (k : Nat) : Prop :=
  orig.length ≤ ext.length ∧
  (∀ j, j < k → ext[j]? = orig[j]?) ∧
  (∀ j, k ≤ j → j < ext.length → ext[j]? = some false)

theorem copiado_ini (orig : List Bool) (c : Nat) (h : orig.length ≤ c) :
    Copiado orig (List.replicate c false) 0 := by
  refine ⟨by simpa using h, ?_, ?_⟩
  · intro j hj; omega
  · intro j _ hj
    simp at hj
    simp [List.getElem?_replicate, hj]

theorem copiado_true {orig ext : List Bool} {k : Nat}
    (h : Copiado orig ext k) (hk : k < orig.length) (ht : orig[k]? = some true) :
    Copiado orig (ext.set k true) (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [ht]
      simp [List.getElem?_set]
      omega
    · rw [List.getElem?_set]
      simp [Ne.symm hjk]
      exact h2 j (by omega)
  · intro j hj hlen
    simp at hlen
    rw [List.getElem?_set]
    have : ¬ k = j := by omega
    simp [this]
    exact h3 j (by omega) hlen

theorem copiado_false {orig ext : List Bool} {k : Nat}
    (h : Copiado orig ext k) (hk : k < orig.length) (hf : ¬ orig[k]? = some true) :
    Copiado orig ext (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [h3 j (Nat.le_refl _) (by omega)]
      have hget : orig[j]? = some orig[j] := List.getElem?_eq_getElem hk
      rw [hget] at hf ⊢
      cases hb : orig[j] <;> simp_all
    · exact h2 j (by omega)
  · intro j hj hlen
    exact h3 j (by omega) hlen

theorem copiado_fin {orig ext : List Bool}
    (h : Copiado orig ext orig.length) :
    ext = orig ++ List.replicate (ext.length - orig.length) false := by
  obtain ⟨h1, h2, h3⟩ := h
  apply List.ext_getElem?
  intro j
  by_cases hj : j < orig.length
  · rw [h2 j hj, List.getElem?_append_left hj]
  · by_cases hj2 : j < ext.length
    · rw [h3 j (by omega) hj2, List.getElem?_append_right (by omega),
        List.getElem?_replicate]
      simp
      omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- Invariante del loop de `shift_window`: los primeros `k` bits de la lista
    nueva son los de la original corridos `d` lugares. -/
def Desplazado (orig nuevo : List Bool) (d k : Nat) : Prop :=
  (∀ j, j < k → nuevo[j]? = orig[j + d]?) ∧
  (∀ j, k ≤ j → j < nuevo.length → nuevo[j]? = some false)

theorem desplazado_ini (orig : List Bool) (d c : Nat) :
    Desplazado orig (List.replicate c false) d 0 := by
  refine ⟨?_, ?_⟩
  · intro j hj; omega
  · intro j _ hj
    simp at hj
    simp [List.getElem?_replicate, hj]

theorem desplazado_true {orig nuevo : List Bool} {d k : Nat}
    (h : Desplazado orig nuevo d k) (hk : k < nuevo.length)
    (ht : orig[k + d]? = some true) :
    Desplazado orig (nuevo.set k true) d (k + 1) := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [ht]
      simp [List.getElem?_set]
      omega
    · rw [List.getElem?_set]
      simp [Ne.symm hjk]
      exact h2 j (by omega)
  · intro j hj hlen
    simp at hlen
    rw [List.getElem?_set]
    have : ¬ k = j := by omega
    simp [this]
    exact h3 j (by omega) hlen

theorem desplazado_false {orig nuevo : List Bool} {d k : Nat}
    (h : Desplazado orig nuevo d k) (hk : k < nuevo.length)
    (hkd : k + d < orig.length) (hf : orig[k + d]?.getD false = false) :
    Desplazado orig nuevo d (k + 1) := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [h3 j (Nat.le_refl _) hk]
      have hget : orig[j + d]? = some orig[j + d] := List.getElem?_eq_getElem hkd
      rw [hget] at hf ⊢
      simp at hf
      simp [hf]
    · exact h2 j (by omega)
  · intro j hj hlen
    exact h3 j (by omega) hlen

theorem desplazado_fin {orig nuevo : List Bool} {d : Nat}
    (hlen : nuevo.length = orig.length - d)
    (h : Desplazado orig nuevo d nuevo.length) :
    nuevo = orig.drop d := by
  obtain ⟨h2, -⟩ := h
  apply List.ext_getElem?
  intro j
  by_cases hj : j < nuevo.length
  · rw [h2 j hj, List.getElem?_drop, Nat.add_comm]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/- ====================================================================
   Lemas `@[spec]` con contenido para la lista de bits.
   ==================================================================== -/

theorem bl_get_spec {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.get s i
    ⦃ PostCond.mayThrow (fun r => ⌜ r = s.bits.val[i.val]? ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    rw [get_eq] at hv
    simp only [RustM.ok.injEq] at hv
    exact hv.symm)

theorem bl_set_spec {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.set s i v
    ⦃ PostCond.mayThrow (fun r => ⌜ r.2.bits.val = s.bits.val.set i.val v ∧
        (r.1 = core.result.Result.Ok () ↔ i.val < s.bits.val.length) ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    obtain ⟨r', hr', h1, h2⟩ := set_eq s i v
    rw [hr] at hr'
    simp only [RustM.ok.injEq] at hr'
    subst hr'
    exact ⟨h1, h2⟩)

theorem opt_eq_true_spec (o : core.option.Option Bool) :
    ⦃ ⌜ True ⌝ ⦄
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.Bool.Insts.CoreCmpPartialEqBool o (core.option.Option.Some true)
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ o = some true ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hr
    cases o with
    | none =>
      simp at hr
      subst hr
      simp
    | some a =>
      simp [core.Bool.Insts.CoreCmpPartialEqBool] at hr
      subst hr
      cases a <;> simp)

section
attribute [local spec] bl_get_spec bl_set_spec opt_eq_true_spec
  ST7.expect_modelo_spec

theorem extend_loop_spec (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) (hn : n.val = slots.bits.val.length)
    (h0 : Copiado slots.bits.val ext0.bits.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ Copiado slots.bits.val r.bits.val slots.bits.val.length ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       Copiado slots.bits.val x.2.bits.val x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, h0⟩
  · intro x hinv
    obtain ⟨iter, ext⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcop⟩ := hinv
    simp only at hend hle hcop
    subst hend
    unfold justified_slots_ops.extend_to_slot_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
    -- Rama 1: el bit original esta en uno y se copia.
    · rename_i hlt s hs o ho b hb hbo r hr u hu
      refine ⟨by omega, ?_⟩
      rw [hs, hr.1]
      exact copiado_true hcop (by omega) (by rw [← ho]; exact hbo.mp hb)
    -- Rama 2: el bit original esta en cero y no se toca nada.
    · rename_i hlt s hs o ho b hb hbo
      refine ⟨by omega, ?_⟩
      rw [hs]
      exact copiado_false hcop (by omega) (by rw [← ho]; exact fun h => hb (hbo.mpr h))
    -- Rama 3: se termino el rango.
    · rename_i hge
      simp only [PostCond.okAssertion]
      have hfin : desde.val = slots.bits.val.length := by omega
      rw [← hfin]
      exact hcop
end

theorem extend_loop_spec' (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ n.val = slots.bits.val.length →
                    Copiado slots.bits.val ext0.bits.val 0 →
                    Copiado slots.bits.val r.bits.val slots.bits.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv hn h0 =>
    of_triple_mayThrow (extend_loop_spec slots ext0 n hn h0) hv)

theorem bl_len_spec {N : Std.Usize} (s : ssz.SszBitlist N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.len s
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = s.bits.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨n, hn, hval⟩ := len_eq s
    rw [hv] at hn
    simp only [RustM.ok.injEq] at hn
    subst hn
    exact hval)

theorem bl_with_length_spec (N l : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.with_length N l
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ b, r = core.result.Result.Ok b →
        b.bits.val = List.replicate l.val false ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr b hb => by
    subst hb
    exact with_length_eq N l b hr)

theorem relative_index_trivial_spec (t f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.relative_index t f
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

section
attribute [local spec] relative_index_trivial_spec bl_len_spec
  bl_with_length_spec ST7.expect_modelo_spec extend_loop_spec'

theorem extend_to_slot_spec (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot slots f t
    ⦃ PostCond.mayThrow (fun r => ⌜ r.bits.val = slots.bits.val ++
        List.replicate (r.bits.val.length - slots.bits.val.length) false ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp; done)
  -- Queda la rama que arma la lista nueva y corre el loop de copia.
  · rename_i o idx ho rc hrc n hnge hn r hwl ext hext res hloop
    have hbits := hwl ext hext
    have h0 : Copiado slots.bits.val ext.bits.val 0 := by
      rw [hbits]
      exact copiado_ini _ _ (by scalar_tac)
    exact copiado_fin (hloop hn h0)
end

/- ====================================================================
   El loop de `shift_window`.
   ==================================================================== -/

theorem unwrap_or_spec {T : Type} (o : core.option.Option T) (d : T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.unwrap_or o d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = o.getD d ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold core.option.Option.unwrap_or at hr
    cases o with
    | none => simp only [RustM.ok.injEq] at hr; subst hr; rfl
    | some a => simp only [RustM.ok.injEq] at hr; subst hr; rfl)

theorem unwrap_modelo_spec {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.unwrap inst r
    ⦃ PostCond.mayThrow (fun t => ⌜ r = core.result.Result.Ok t ⌝) ⦄ :=
  triple_mayThrow_of (fun t ht => by
    unfold core.result.Result.unwrap at ht
    cases r with
    | Ok x =>
      simp only [RustM.ok.injEq] at ht
      subst ht; rfl
    | Err e => simp [core.panicking.internal.panic] at ht)

section
attribute [local spec] bl_get_spec bl_set_spec unwrap_or_spec unwrap_modelo_spec

theorem shift_loop_spec (slots nb0 : ssz.SszBitlist 262144#usize)
    (delta rem : Std.Usize)
    (hlen0 : nb0.bits.val.length = rem.val)
    (hsum : rem.val + delta.val = slots.bits.val.length)
    (h0 : Desplazado slots.bits.val nb0.bits.val delta.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window_loop { start := 0#usize, «end» := rem } slots delta nb0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.bits.val.length = rem.val ∧
                    Desplazado slots.bits.val r.bits.val delta.val rem.val ⌝) ⦄ := by
  unfold justified_slots_ops.shift_window_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = rem ∧ x.1.start.val ≤ rem.val ∧
       x.2.bits.val.length = rem.val ∧
       Desplazado slots.bits.val x.2.bits.val delta.val x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, hlen0, h0⟩
  · intro x hinv
    obtain ⟨iter, nb⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen, hdes⟩ := hinv
    simp only at hend hle hlen hdes
    subst hend
    unfold justified_slots_ops.shift_window_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.div, PostCond.mayThrow]
    -- Rama 1: el bit corrido esta en uno y se copia.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo r hr u hu
      refine ⟨by omega, ?_, ?_⟩
      · rw [hr.1]; simpa using hlen
      · rw [hs, hr.1]
        refine desplazado_true hdes (by omega) ?_
        have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
        rw [ho']
        subst hbo
        cases o with
        | none => simp at hb
        | some a => simp at hb; rw [hb]
    -- Rama 2: el bit corrido esta en cero.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo
      refine ⟨by omega, hlen, ?_⟩
      rw [hs]
      refine desplazado_false hdes (by omega) (by omega) ?_
      have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
      rw [ho', ← hbo]
      simpa using hb
    -- Rama 3: se termino el rango.
    · rename_i hge
      simp only [PostCond.okAssertion]
      have hfin : desde.val = hasta.val := by omega
      rw [← hfin]
      exact ⟨by omega, hdes⟩
end

theorem shift_loop_spec' (slots nb0 : ssz.SszBitlist 262144#usize)
    (delta rem : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window_loop { start := 0#usize, «end» := rem } slots delta nb0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ nb0.bits.val.length = rem.val →
                    rem.val + delta.val = slots.bits.val.length →
                    Desplazado slots.bits.val nb0.bits.val delta.val 0 →
                    (r.bits.val.length = rem.val ∧
                     Desplazado slots.bits.val r.bits.val delta.val rem.val) ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h1 h2 h3 =>
    of_triple_mayThrow (shift_loop_spec slots nb0 delta rem h1 h2 h3) hv)

theorem bl_new_spec (N : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.new N
    ⦃ PostCond.mayThrow (fun r => ⌜ r.bits.val = [] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    simp [ssz.SszBitlist.new, alloc.vec.Vec.new,
      rust_primitives.sequence.seq_empty] at hr
    rw [← hr]
    rfl)

section
attribute [local spec] bl_len_spec bl_with_length_spec bl_new_spec
  ST7.expect_modelo_spec shift_loop_spec'

theorem shift_window_spec (slots : ssz.SszBitlist 262144#usize) (delta : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window slots delta
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.bits.val = slots.bits.val.drop delta.val ⌝) ⦄ := by
  unfold justified_slots_ops.shift_window
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all; done)
  -- Queda la rama que arma la lista nueva y corre el loop de copia.
  · rename_i hne n hnge hn rem hrem hle r hwl nb hnb res hloop
    have hbits := hwl nb hnb
    have h1 : nb.bits.val.length = rem.val := by rw [hbits]; simp
    have h2 : rem.val + delta.val = slots.bits.val.length := by omega
    have h3 : Desplazado slots.bits.val nb.bits.val delta.val 0 := by
      rw [hbits]; exact desplazado_ini _ _ _
    obtain ⟨hl, hd⟩ := hloop h1 h2 h3
    refine desplazado_fin (by omega) ?_
    rw [hl]; exact hd
end

/- ====================================================================
   Los enunciados, como ecuaciones.
   ==================================================================== -/

/-- Punto 1, forma exacta: `extend_to_slot` solo agrega bits en cero al
    final. -/
theorem extend_to_slot_eq (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64)
    (h : justified_slots_ops.extend_to_slot slots f t = ok slots') :
    slots'.bits.val = slots.bits.val ++
      List.replicate (slots'.bits.val.length - slots.bits.val.length) false :=
  of_triple_mayThrow (extend_to_slot_spec slots f t) h

/-- Punto 1: `extend_to_slot` no pierde bits. Todo bit que estaba en uno
    sigue en uno, en la misma posicion. -/
theorem extend_to_slot_no_pierde_bits (slots slots' : ssz.SszBitlist 262144#usize)
    (f t : Std.U64)
    (h : justified_slots_ops.extend_to_slot slots f t = ok slots')
    (j : Nat) (b : Bool) (hj : slots.bits.val[j]? = some b) :
    slots'.bits.val[j]? = some b := by
  rw [extend_to_slot_eq slots slots' f t h]
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem?_append_left hlt]
  exact hj

/-- Punto 3: `shift_window` corre sin deformar. La lista nueva es la vieja
    sin sus primeros `delta` bits. -/
theorem shift_window_eq (slots slots' : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize)
    (h : justified_slots_ops.shift_window slots delta = ok slots') :
    slots'.bits.val = slots.bits.val.drop delta.val :=
  of_triple_mayThrow (shift_window_spec slots delta) h

/-- Punto 3, bit a bit: el bit en `i + delta` antes es el bit en `i`
    despues. -/
theorem shift_window_corre (slots slots' : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize)
    (h : justified_slots_ops.shift_window slots delta = ok slots') (i : Nat) :
    slots'.bits.val[i]? = slots.bits.val[i + delta.val]? := by
  rw [shift_window_eq slots slots' delta h, List.getElem?_drop, Nat.add_comm]

/-- Lo que `is_slot_justified` lee: si el slot esta por encima del finalizado
    y responde `Ok b`, es porque el bit de su indice relativo vale `b`. -/
theorem is_slot_justified_lee (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize) (b : Bool)
    (ho : justified_slots_ops.relative_index s f = ok (some idx))
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    slots.bits.val[idx.val]? = some b := by
  unfold justified_slots_ops.is_slot_justified at hj
  rw [ho] at hj
  obtain ⟨n, hn, -⟩ := len_eq slots
  cases hg : slots.bits.val[idx.val]? with
  | none => simp [get_eq, hn, hg, core.option.Option.ok_or] at hj
  | some v =>
    simp [get_eq, hn, hg, core.option.Option.ok_or] at hj
    rw [hj]

/-- Y al reves: si el bit del indice relativo vale `b`, responde `Ok b`. -/
theorem is_slot_justified_de_bit (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize) (b : Bool)
    (ho : justified_slots_ops.relative_index s f = ok (some idx))
    (hbit : slots.bits.val[idx.val]? = some b) :
    justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Ok b) := by
  unfold justified_slots_ops.is_slot_justified
  rw [ho]
  obtain ⟨n, hn, -⟩ := len_eq slots
  simp [get_eq, hn, hbit, core.option.Option.ok_or]

/-- Por encima del finalizado, `relative_index` da el indice, y si la
    distancia entra en un `usize` el indice es la distancia menos uno. -/
theorem relative_index_arriba (s f : Std.U64) (hfs : f.val < s.val)
    (hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ idx : Std.Usize, justified_slots_ops.relative_index s f = ok (some idx) ∧
      idx.val = s.val - f.val - 1 := by
  obtain ⟨o, ho, hnone, hval⟩ := relative_index_eq s f
  cases o with
  | none => have := hnone.mp rfl; omega
  | some idx =>
    exact ⟨idx, ho, by rw [hval idx rfl]; exact Nat.mod_eq_of_lt hfit⟩

/-- `extend_to_slot` no cambia ninguna respuesta que ya se podia leer. -/
theorem extend_to_slot_conserva_respuestas
    (slots slots' : ssz.SszBitlist 262144#usize) (f t s : Std.U64) (b : Bool)
    (hext : justified_slots_ops.extend_to_slot slots f t = ok slots')
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    justified_slots_ops.is_slot_justified slots' f s =
      ok (core.result.Result.Ok b) := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq s f
  cases o with
  | none =>
    unfold justified_slots_ops.is_slot_justified at hj ⊢
    rw [ho] at hj ⊢
    exact hj
  | some idx =>
    have hbit := is_slot_justified_lee slots f s idx b ho hj
    exact is_slot_justified_de_bit slots' f s idx b ho
      (extend_to_slot_no_pierde_bits slots slots' f t hext idx.val b hbit)

/-- Punto 4, el compuesto. Cuando la finalidad avanza de `f` a `f'` y la
    ventana se corre esa distancia, todo slot que sigue por encima del limite
    nuevo se reporta igual que antes: justificado si lo estaba, no justificado
    si no. Involucra `relative_index`, `is_slot_justified` y `shift_window`, y
    los dos sistemas de indices (relativo a `f` y relativo a `f'`). -/
theorem finalizar_conserva_justificados
    (slots slots' : ssz.SszBitlist 262144#usize) (f f' s : Std.U64)
    (delta : Std.Usize) (b : Bool)
    (hff : f.val ≤ f'.val) (hfs : f'.val < s.val)
    (hdelta : delta.val = f'.val - f.val)
    (hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits)
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b))
    (hsh : justified_slots_ops.shift_window slots delta = ok slots') :
    justified_slots_ops.is_slot_justified slots' f' s =
      ok (core.result.Result.Ok b) := by
  obtain ⟨idx, ho, hidx⟩ := relative_index_arriba s f (by omega) hfit
  obtain ⟨idx', ho', hidx'⟩ := relative_index_arriba s f' hfs (by omega)
  have hbit := is_slot_justified_lee slots f s idx b ho hj
  refine is_slot_justified_de_bit slots' f' s idx' b ho' ?_
  rw [shift_window_corre slots slots' delta hsh]
  have e : idx'.val + delta.val = idx.val := by omega
  rw [e]
  exact hbit

end JS

/- ===========================================================================
   Teorema 10: la ventana de slots no entra en panico (17 nov 2026)

   Todo lo anterior dice "si la funcion devuelve, entonces...". Esto es lo
   otro: que DEVUELVE. Para las cuatro funciones de `justified_slots_ops`:

     - `is_slot_justified` nunca entra en panico, sin condiciones.
     - `set_justified` entra en panico EXACTAMENTE cuando `is_slot_justified`
       rechaza el slot (`Err`: esta fuera de la ventana). Son dos lemas: si
       responde `Ok`, `set_justified` devuelve; si responde `Err`,
       `set_justified = fail panic`. Es el `expect("index out of bounds")`.
     - `extend_to_slot` devuelve si el slot pedido esta a lo sumo 262144 por
       encima del finalizado. Cubre el `expect("capacity limit exceeded")`,
       el `expect("index within capacity")` del loop y el desborde de
       `required_idx + 1`.
     - `shift_window` devuelve si la lista no pasa de 262144. Cubre el
       `expect`, el `unwrap` del loop y el desborde de `i + delta`.

   Y en el punto de uso: despues de un voto que `is_valid_vote` acepta,
   `set_justified` sobre su target no entra en panico. Es la llamada que hace
   el loop de `process_attestations`, con el mismo estado entre las dos, asi
   que ese `expect` no se puede disparar ahi.

   Como esta armado. Las ternas de antes usaban `PostCond.mayThrow`, que
   tolera el panico y la divergencia. Estas usan `⇓`, que no tolera ninguna
   de las dos, asi que cada punto donde el codigo podria abortar aparece como
   un objetivo a demostrar: que el indice esta en rango, que la suma no
   desborda, que lo pedido entra en la capacidad. Y `loop_spec` recibe una
   medida de terminacion de verdad (`end - start`) en vez de la constante de
   antes. Dos puentes nuevos, `triple_total_of` y `of_triple_total`, van y
   vienen entre "devuelve `v` y vale `P v`" y la terna total.

   Con esto el punto 4 del teorema 9 queda sin condicional de panico
   (`finalizar_conserva_justificados_total`), y se despeja la duda de si los
   enunciados del teorema 9 eran vacios: `shift_window` y `extend_to_slot`
   devuelven.

   Lo que NO esta aca: que las hipotesis de capacidad valgan en todo estado
   alcanzable (que la ventana nunca pase de 262144, que el slot nunca este
   mas lejos que eso del finalizado). Son invariantes del estado, no de este
   modulo: estan en los teoremas 12 y 13, y desde el genesis en el 23.
   =========================================================================== -/

namespace NP
open mini_stf
open Std.Tactic
open ST3 JS

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- De "devuelve `v` y vale `P v`" a terna de correccion TOTAL. -/
theorem triple_total_of {α : Type} {x : RustM α} {P : α → Prop}
    (h : ∃ v, x = ok v ∧ P v) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ⌝ ⦄ := by
  obtain ⟨v, rfl, hv⟩ := h
  simp [Triple, WP.wp, PredTrans.apply, hv]

/-- Y de vuelta: una terna total dice que la funcion DEVUELVE. -/
theorem of_triple_total {α : Type} {x : RustM α} {P : α → Prop}
    (h : ⦃ ⌜ True ⌝ ⦄ x ⦃ ⇓ r => ⌜ P r ⌝ ⦄) : ∃ v, x = ok v ∧ P v := by
  cases x with
  | ok v => exact ⟨v, rfl, by simpa [Triple, WP.wp, PredTrans.apply] using h⟩
  | fail e => simp [Triple, WP.wp, PredTrans.apply] at h
  | div => simp [Triple, WP.wp, PredTrans.apply] at h

theorem bl_get_total {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.get s i ⦃ ⇓ r => ⌜ r = s.bits.val[i.val]? ⌝ ⦄ :=
  triple_total_of ⟨_, get_eq s i, rfl⟩

theorem bl_set_total {N : Std.Usize} (s : ssz.SszBitlist N) (i : Std.Usize) (v : Bool) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.set s i v
    ⦃ ⇓ r => ⌜ r.2.bits.val = s.bits.val.set i.val v ∧
        (r.1 = core.result.Result.Ok () ↔ i.val < s.bits.val.length) ⌝ ⦄ :=
  triple_total_of (set_eq s i v)

theorem unwrap_or_total {T : Type} (o : core.option.Option T) (d : T) :
    ⦃ ⌜ True ⌝ ⦄ core.option.Option.unwrap_or o d ⦃ ⇓ r => ⌜ r = o.getD d ⌝ ⦄ :=
  triple_total_of ⟨o.getD d, by cases o <;> rfl, rfl⟩

theorem unwrap_total {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) :
    ⦃ ⌜ ∃ t, r = core.result.Result.Ok t ⌝ ⦄ core.result.Result.unwrap inst r
    ⦃ ⇓ v => ⌜ r = core.result.Result.Ok v ⌝ ⦄ := by
  cases r with
  | Ok x => simp [core.result.Result.unwrap, Triple, WP.wp, PredTrans.apply]
  | Err e => simp [Triple, WP.wp, PredTrans.apply]

theorem expect_total {T E : Type} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) (msg : Str) :
    ⦃ ⌜ ∃ t, r = core.result.Result.Ok t ⌝ ⦄ core.result.Result.expect inst r msg
    ⦃ ⇓ v => ⌜ r = core.result.Result.Ok v ⌝ ⦄ := by
  cases r with
  | Ok x => simp [core.result.Result.expect, Triple, WP.wp, PredTrans.apply]
  | Err e => simp [Triple, WP.wp, PredTrans.apply]

theorem opt_eq_true_total (o : core.option.Option Bool) :
    ⦃ ⌜ True ⌝ ⦄
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.Bool.Insts.CoreCmpPartialEqBool o (core.option.Option.Some true)
    ⦃ ⇓ r => ⌜ r = true ↔ o = some true ⌝ ⦄ :=
  triple_total_of (by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq
    cases o with
    | none => exact ⟨false, rfl, by simp⟩
    | some a => exact ⟨a == true, rfl, by cases a <;> simp⟩)

theorem bl_len_total {N : Std.Usize} (s : ssz.SszBitlist N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.len s ⦃ ⇓ r => ⌜ r.val = s.bits.val.length ⌝ ⦄ :=
  triple_total_of (len_eq s)

/-- `with_length` nunca entra en panico: devuelve `Err` si no entra en la
    capacidad, y si entra devuelve la lista de ceros. -/
theorem with_length_total_eq (N l : Std.Usize) :
    ∃ r, ssz.SszBitlist.with_length N l = ok r ∧
      (l.val ≤ N.val → ∃ b, r = core.result.Result.Ok b ∧
         b.bits.val = List.replicate l.val false) := by
  have hclone : (core.Bool.Insts.CoreCloneClone.clone) =
      fun x : Bool => (ok x : RustM Bool) := by
    funext x; rfl
  by_cases hN : N.val < l.val
  · refine ⟨core.result.Result.Err (), ?_, fun h => by omega⟩
    unfold ssz.SszBitlist.with_length
    simp [hN]
  · have hex : ∃ b : ssz.SszBitlist N,
        ssz.SszBitlist.with_length N l = ok (core.result.Result.Ok b) := by
      unfold ssz.SszBitlist.with_length
      simp [alloc.vec.from_elem, rust_primitives.sequence.seq_create, hclone, mapM_ok]
      by_cases h0 : l.val = 0
      · simp [hN, h0]
      · have hlt : l.val - 1 < Usize.max := by scalar_tac
        simp [hN, h0, hlt]
    obtain ⟨b, hb⟩ := hex
    exact ⟨_, hb, fun _ => ⟨b, rfl, with_length_eq N l b hb⟩⟩

theorem bl_with_length_total (N l : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.with_length N l
    ⦃ ⇓ r => ⌜ l.val ≤ N.val → ∃ b, r = core.result.Result.Ok b ∧
        b.bits.val = List.replicate l.val false ⌝ ⦄ :=
  triple_total_of (with_length_total_eq N l)

section
attribute [local spec] bl_get_total bl_set_total unwrap_or_total unwrap_total

/-- El loop de `shift_window` TERMINA y no entra en panico, y deja lo que
    dice el teorema 3. -/
theorem shift_loop_total (slots nb0 : ssz.SszBitlist 262144#usize)
    (delta rem : Std.Usize)
    (hlen0 : nb0.bits.val.length = rem.val)
    (hsum : rem.val + delta.val = slots.bits.val.length)
    (h0 : Desplazado slots.bits.val nb0.bits.val delta.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window_loop { start := 0#usize, «end» := rem } slots delta nb0
    ⦃ ⇓ r => ⌜ r.bits.val.length = rem.val ∧
               Desplazado slots.bits.val r.bits.val delta.val rem.val ⌝ ⦄ := by
  unfold justified_slots_ops.shift_window_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = rem ∧ x.1.start.val ≤ rem.val ∧
       x.2.bits.val.length = rem.val ∧
       Desplazado slots.bits.val x.2.bits.val delta.val x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, hlen0, h0⟩
  · intro x hinv
    obtain ⟨iter, nb⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hlen, hdes⟩ := hinv
    simp only at hend hle hlen hdes
    subst hend
    unfold justified_slots_ops.shift_window_loop.body
    hax_mvcgen
    -- 1. El `unwrap` del `set` no entra en panico: el indice esta en rango.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo r hr
      exact ⟨(), hr.2.mpr (by omega)⟩
    -- 2. Bit en uno: se copia, y el contador baja.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo r hr u hu
      refine ⟨⟨trivial, by omega, ?_, ?_⟩, Or.inl (by omega)⟩
      · rw [hr.1]; simpa using hlen
      · rw [hs, hr.1]
        refine desplazado_true hdes (by omega) ?_
        have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
        rw [ho']
        subst hbo
        cases o with
        | none => simp at hb
        | some a => simp at hb; rw [hb]
    -- 3. Bit en cero: no se toca nada, y el contador baja.
    · rename_i hlt s hs i1 hi1 o ho b hb hbo
      refine ⟨⟨trivial, by omega, hlen, ?_⟩, Or.inl (by omega)⟩
      rw [hs]
      refine desplazado_false hdes (by omega) (by omega) ?_
      have ho' : slots.bits.val[desde.val + delta.val]? = o := by rw [ho, hi1]
      rw [ho', ← hbo]
      simpa using hb
    -- 4. `i + delta` no desborda: queda adentro de la lista original.
    · rename_i hlt s hs hov
      exfalso
      have := slots.bits.property
      scalar_tac
    -- 5. Se termino el rango.
    · rename_i hge
      have hfin : desde.val = hasta.val := by omega
      show nb.bits.val.length = hasta.val ∧
        Desplazado slots.bits.val nb.bits.val delta.val hasta.val
      rw [← hfin]
      exact ⟨by omega, hdes⟩
end

section
attribute [local spec] bl_get_total bl_set_total opt_eq_true_total expect_total

/-- El loop de `extend_to_slot` TERMINA y no entra en panico, y deja lo que
    dice el teorema 1. -/
theorem extend_loop_total (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) (hn : n.val = slots.bits.val.length)
    (h0 : Copiado slots.bits.val ext0.bits.val 0) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ ⇓ r => ⌜ Copiado slots.bits.val r.bits.val slots.bits.val.length ⌝ ⦄ := by
  unfold justified_slots_ops.extend_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       Copiado slots.bits.val x.2.bits.val x.1.start.val)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, h0⟩
  · intro x hinv
    obtain ⟨iter, ext⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcop⟩ := hinv
    simp only at hend hle hcop
    subst hend
    unfold justified_slots_ops.extend_to_slot_loop.body
    hax_mvcgen
    -- 1. El `expect` del `set` no entra en panico: el indice esta en rango.
    · rename_i hlt s hs o ho b hb hbo r hr
      have := hcop.1
      exact ⟨(), hr.2.mpr (by omega)⟩
    -- 2. Bit en uno: se copia, y el contador baja.
    · rename_i hlt s hs o ho b hb hbo r hr u hu
      refine ⟨⟨trivial, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hs, hr.1]
      exact copiado_true hcop (by omega) (by rw [← ho]; exact hbo.mp hb)
    -- 3. Bit en cero: no se toca nada, y el contador baja.
    · rename_i hlt s hs o ho b hb hbo
      refine ⟨⟨trivial, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hs]
      exact copiado_false hcop (by omega) (by rw [← ho]; exact fun h => hb (hbo.mpr h))
    -- 4. Se termino el rango.
    · rename_i hge
      have hfin : desde.val = slots.bits.val.length := by omega
      show Copiado slots.bits.val ext.bits.val slots.bits.val.length
      rw [← hfin]
      exact hcop
end

theorem bl_new_total (N : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszBitlist.new N ⦃ ⇓ r => ⌜ r.bits.val = [] ⌝ ⦄ :=
  triple_total_of (by
    refine ⟨{ bits := Slice.new Bool }, ?_, rfl⟩
    simp [ssz.SszBitlist.new, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty])

theorem relative_index_total (t f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.relative_index t f
    ⦃ ⇓ o => ⌜ justified_slots_ops.relative_index t f = ok o ∧
        ∀ i : Std.Usize, o = some i → i.val ≤ t.val - f.val - 1 ⌝ ⦄ :=
  triple_total_of (by
    obtain ⟨o, ho, -, hval⟩ := relative_index_eq t f
    exact ⟨o, ho, ho, fun i hi => by rw [hval i hi]; exact Nat.mod_le _ _⟩)

section
attribute [local spec] bl_len_total bl_with_length_total bl_new_total
  expect_total shift_loop_total

/-- `shift_window` no entra en panico ni se cuelga, si la lista no pasa de
    su capacidad. Y devuelve lo que dice el teorema 3. -/
theorem shift_window_total_spec (slots : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize) (hcap : slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.shift_window slots delta
    ⦃ ⇓ r => ⌜ r.bits.val = slots.bits.val.drop delta.val ⌝ ⦄ := by
  unfold justified_slots_ops.shift_window
  hax_mvcgen
  -- delta = 0: no se toca nada.
  · rename_i h
    subst h
    simp
  -- delta >= largo: queda vacia.
  · rename_i hne n hge hn hnew
    rw [hnew]
    exact (List.drop_eq_nil_of_le (by scalar_tac)).symm
  -- el `expect` de `with_length`: lo que queda entra en la capacidad.
  · rename_i hne n hnge hn rem hrem hle r hwl
    obtain ⟨b, hb, -⟩ := hwl (by scalar_tac)
    exact ⟨b, hb⟩
  -- lo que deja el loop es `drop delta`.
  · rename_i hne n hnge hn rem hrem hle r hwl nb hnb res hl hd
    refine desplazado_fin (by omega) ?_
    rw [hl]; exact hd
  -- las tres hipotesis del loop.
  all_goals try (
    rename_i hne n hnge hn rem hrem hle r hwl nb hnb
    have hbits : nb.bits.val = List.replicate rem.val false := by
      obtain ⟨b, hb, hbb⟩ := hwl (by scalar_tac)
      rw [hnb] at hb
      injection hb with hb
      subst hb
      exact hbb
    first
      | (rw [hbits]; simp; done)
      | omega
      | (rw [hbits]; exact desplazado_ini _ _ _))
  -- `largo - delta` no desborda por abajo.
  all_goals (exfalso; scalar_tac)
end

section
attribute [local spec] relative_index_total bl_len_total bl_with_length_total
  expect_total extend_loop_total

/-- `extend_to_slot` no entra en panico ni se cuelga, si el slot pedido esta
    a lo sumo 262144 por encima del finalizado. Y devuelve lo que dice el
    teorema 1. -/
theorem extend_to_slot_total_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (hcap : t.val - f.val ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot slots f t
    ⦃ ⇓ r => ⌜ r.bits.val = slots.bits.val ++
        List.replicate (r.bits.val.length - slots.bits.val.length) false ⌝ ⦄ := by
  unfold justified_slots_ops.extend_to_slot
  hax_mvcgen
  -- el slot ya esta finalizado: no se toca nada.
  · simp
  -- la lista ya alcanza: no se toca nada.
  · simp
  -- el `expect` de `with_length`: la capacidad pedida entra.
  · rename_i o idx ho hri rc hrc n hnge hn r hwl
    have h1 := hri.2 idx rfl
    obtain ⟨b, hb, -⟩ := hwl (by scalar_tac)
    exact ⟨b, hb⟩
  -- lo que deja el loop es la lista vieja mas ceros.
  · rename_i o idx ho hri rc hrc n hnge hn r hwl ext hext res hcop
    exact copiado_fin hcop
  -- las dos hipotesis del loop.
  · rename_i o idx ho hri rc hrc n hnge hn r hwl ext hext
    exact hn
  · rename_i o idx ho hri rc hrc n hnge hn r hwl ext hext
    have h1 := hri.2 idx rfl
    have hbits : ext.bits.val = List.replicate rc.val false := by
      obtain ⟨b, hb, hbb⟩ := hwl (by scalar_tac)
      rw [hext] at hb
      injection hb with hb
      subst hb
      exact hbb
    rw [hbits]
    exact copiado_ini _ _ (by scalar_tac)
  -- `required_idx + 1` no desborda.
  · rename_i o idx ho hri hov
    have h1 := hri.2 idx rfl
    exfalso
    scalar_tac
end

/-- `is_slot_justified` nunca entra en panico. -/
theorem is_slot_justified_total (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) :
    ∃ r, justified_slots_ops.is_slot_justified slots f s = ok r := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq s f
  unfold justified_slots_ops.is_slot_justified
  rw [ho]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some idx =>
    obtain ⟨n, hn, -⟩ := len_eq slots
    cases hg : slots.bits.val[idx.val]? <;>
      simp [get_eq, hn, hg, core.option.Option.ok_or]

/-- Si `is_slot_justified` responde (`Ok`), `set_justified` no entra en
    panico. -/
theorem set_justified_total (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (b : Bool)
    (h : justified_slots_ops.is_slot_justified slots f t =
           ok (core.result.Result.Ok b)) :
    ∃ slots', justified_slots_ops.set_justified slots f t = ok slots' := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq t f
  cases o with
  | none =>
    unfold justified_slots_ops.set_justified
    rw [ho]
    exact ⟨slots, rfl⟩
  | some idx =>
    have hbit := is_slot_justified_lee slots f t idx b ho h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hbit
    obtain ⟨⟨r1, s1⟩, hset, -, hok⟩ := set_eq slots idx true
    have hr1 : r1 = core.result.Result.Ok () := hok.mpr hlt
    subst hr1
    unfold justified_slots_ops.set_justified
    rw [ho]
    simp [hset, core.result.Result.expect]

/-- Y si `is_slot_justified` rechaza (`Err`: el slot esta fuera de la
    ventana), `set_justified` ENTRA en panico. Los dos lemas juntos dicen
    exactamente cuando se dispara el `expect("index out of bounds")`. -/
theorem set_justified_panico (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (e : stf.Error)
    (h : justified_slots_ops.is_slot_justified slots f t =
           ok (core.result.Result.Err e)) :
    justified_slots_ops.set_justified slots f t = fail Error.panic := by
  obtain ⟨o, ho, -, -⟩ := relative_index_eq t f
  cases o with
  | none =>
    unfold justified_slots_ops.is_slot_justified at h
    rw [ho] at h
    simp at h
  | some idx =>
    obtain ⟨n, hn, -⟩ := len_eq slots
    have hnone : ¬ idx.val < slots.bits.val.length := by
      intro hlt
      unfold justified_slots_ops.is_slot_justified at h
      rw [ho] at h
      simp [get_eq, hn, List.getElem?_eq_getElem hlt, core.option.Option.ok_or] at h
    obtain ⟨⟨r1, s1⟩, hset, -, hok⟩ := set_eq slots idx true
    have hr1 : r1 = core.result.Result.Err () := by
      cases r1 with
      | Ok u => exact absurd (hok.mp rfl) hnone
      | Err u => rfl
    subst hr1
    unfold justified_slots_ops.set_justified
    rw [ho]
    simp [hset, core.result.Result.expect, core.panicking.internal.panic]

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- `shift_window` DEVUELVE, y devuelve la lista sin sus primeros `delta`
    bits. Sin condicional de panico. -/
theorem shift_window_devuelve (slots : ssz.SszBitlist 262144#usize)
    (delta : Std.Usize) (hcap : slots.bits.val.length ≤ 262144) :
    ∃ slots', justified_slots_ops.shift_window slots delta = ok slots' ∧
      slots'.bits.val = slots.bits.val.drop delta.val :=
  of_triple_total (shift_window_total_spec slots delta hcap)

/-- `extend_to_slot` DEVUELVE, y devuelve la lista vieja mas ceros al final.
    Sin condicional de panico. -/
theorem extend_to_slot_devuelve (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) (hcap : t.val - f.val ≤ 262144) :
    ∃ slots', justified_slots_ops.extend_to_slot slots f t = ok slots' ∧
      slots'.bits.val = slots.bits.val ++
        List.replicate (slots'.bits.val.length - slots.bits.val.length) false :=
  of_triple_total (extend_to_slot_total_spec slots f t hcap)

/-- El compuesto (punto 4 del teorema 9), ahora sin condicional: `shift_window` devuelve
    y la respuesta se conserva. -/
theorem finalizar_conserva_justificados_total
    (slots : ssz.SszBitlist 262144#usize) (f f' s : Std.U64)
    (delta : Std.Usize) (b : Bool)
    (hff : f.val ≤ f'.val) (hfs : f'.val < s.val)
    (hdelta : delta.val = f'.val - f.val)
    (hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits)
    (hcap : slots.bits.val.length ≤ 262144)
    (hj : justified_slots_ops.is_slot_justified slots f s =
            ok (core.result.Result.Ok b)) :
    ∃ slots', justified_slots_ops.shift_window slots delta = ok slots' ∧
      justified_slots_ops.is_slot_justified slots' f' s =
        ok (core.result.Result.Ok b) := by
  obtain ⟨slots', hsh, -⟩ := shift_window_devuelve slots delta hcap
  exact ⟨slots', hsh,
    finalizar_conserva_justificados slots slots' f f' s delta b hff hfs hdelta hfit hj hsh⟩

/- ====================================================================
   En el punto de uso: el `expect` de `set_justified` no se dispara en
   `process_attestations`.
   ==================================================================== -/

theorem is_slot_justified_eco_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.is_slot_justified b x y
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.is_slot_justified b x y = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

/-- `branch` sobre un `Result`: si sigue (`Continue v`), el resultado era
    `Ok v`. -/
theorem branch_modelo_spec {T E : Type} (r : core.result.Result T E) :
    ⦃ ⌜ True ⌝ ⦄ core.result.Result.Insts.CoreOpsTry_traitTry.branch r
    ⦃ PostCond.mayThrow (fun cf => ⌜ ∀ v,
        cf = core.ops.control_flow.ControlFlow.Continue v →
        r = core.result.Result.Ok v ⌝) ⦄ :=
  triple_mayThrow_of (fun cf hcf v hv => by
    subst hv
    cases r with
    | Ok x =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf
      rw [hcf]
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hcf)

section
attribute [local spec] ST7.ssz_deref_spec is_slot_justified_eco_spec
  ST7.justifiable_spec ST7.from_residual_err_spec ST7.matches_chain_spec
  branch_modelo_spec

/-- Un voto que `is_valid_vote` acepta tiene su target DENTRO de la ventana:
    `is_slot_justified` respondio `Ok(false)` sobre el. -/
theorem is_valid_vote_ventana_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        justified_slots_ops.is_slot_justified st.justified_slots
          st.latest_finalized.slot d.target.slot =
          ok (core.result.Result.Ok false) ⌝) ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | grind
end

/-- Despues de un voto valido, `set_justified` sobre su target no entra en
    panico. Es la llamada que hace el loop de `process_attestations`, con el
    mismo estado entre las dos. -/
theorem set_justified_tras_voto_valido (st : tipos.State) (d : tipos.AttestationData)
    (h : stf.is_valid_vote st d = ok (core.result.Result.Ok true)) :
    ∃ slots', justified_slots_ops.set_justified st.justified_slots
        st.latest_finalized.slot d.target.slot = ok slots' :=
  set_justified_total _ _ _ false
    (of_triple_mayThrow (is_valid_vote_ventana_spec st d) h rfl)

end NP

/- ===========================================================================
   Teorema 11: que cubre la ventana despues del header (17 nov 2026)

   El comentario de `is_valid_vote` en el codigo de ethlambda dice:

       After `process_block_header` the window covers up to
       `block.slot - 1`, so this is exactly a vote whose source or target
       slot is at or beyond the importing block's own slot.

   Es una afirmacion sobre el codigo que nadie habia verificado. Aca esta,
   en dos mitades:

     - `tras_header_cubre`: si `process_block_header` acepta, sobre todo
       slot anterior al del bloque `is_slot_justified` responde `Ok`. Vale
       para cualquier estado de entrada.
     - `tras_header_rechaza`: y del slot del bloque en adelante responde
       `Err` (es el `JustifiedSlotOutOfRange`). Esta es la mitad del
       "exactly", y NO vale para cualquier estado: pide que la ventana de
       entrada no llegara ya mas alla del slot anterior al bloque. Con una
       ventana mas larga de lo debido, un voto con slot posterior al bloque
       no se rechazaria.

   Lo que hizo falta: el largo EXACTO que deja `extend_to_slot` (el maximo
   entre el que tenia y el pedido), que no estaba en el teorema 9, y que
   ventana deja `process_block_header`: la de entrada pasada por
   `extend_to_slot` hasta `block.slot - 1`, con el mismo slot finalizado.

   Las dos piden que las distancias entren en un `usize`, por el mismo
   `as usize` del teorema 9.

   Lo que NO esta aca: que la hipotesis de `tras_header_rechaza` se conserve
   a lo largo de la transicion. Es el invariante "la ventana llega
   exactamente hasta el ultimo slot materializado", y hay que seguirlo a
   traves de `process_attestations`, donde `shift_window` la acorta. Es el
   teorema 12.
   =========================================================================== -/

namespace VC
open mini_stf
open Std.Tactic
open ST3 JS NP

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

section
attribute [local spec] bl_get_spec bl_set_spec opt_eq_true_spec
  ST7.expect_modelo_spec

/-- El loop de copia de `extend_to_slot` no cambia el largo de la lista
    nueva. -/
theorem extend_loop_largo_spec (slots ext0 : ssz.SszBitlist 262144#usize)
    (n : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot_loop { start := 0#usize, «end» := n } slots ext0
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.bits.val.length = ext0.bits.val.length ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (ssz.SszBitlist 262144#usize) =>
       x.2.bits.val.length = ext0.bits.val.length)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · rfl
  · intro x hinv
    obtain ⟨iter, ext⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    simp only at hinv
    unfold justified_slots_ops.extend_to_slot_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
      | simp [PostCond.div, PostCond.mayThrow]
      | (simp_all [PostCond.okAssertion]; done)
end

theorem relative_index_eco_spec (t f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.relative_index t f
    ⦃ PostCond.mayThrow (fun o =>
        ⌜ justified_slots_ops.relative_index t f = ok o ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

section
attribute [local spec] relative_index_eco_spec bl_len_spec bl_with_length_spec
  ST7.expect_modelo_spec extend_loop_largo_spec

/-- El largo exacto que deja `extend_to_slot`. -/
theorem extend_to_slot_largo_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    justified_slots_ops.extend_to_slot slots f t
    ⦃ PostCond.mayThrow (fun r => ⌜
        (justified_slots_ops.relative_index t f = ok none → r = slots) ∧
        (∀ idx : Std.Usize,
           justified_slots_ops.relative_index t f = ok (some idx) →
           r.bits.val.length = max slots.bits.val.length (idx.val + 1)) ⌝) ⦄ := by
  unfold justified_slots_ops.extend_to_slot
  hax_mvcgen
  -- el slot ya esta finalizado: no se toca nada.
  · rename_i o ho hri
    exact ⟨fun _ => trivial, fun idx h => by rw [hri] at h; simp at h⟩
  -- la lista ya alcanza: no se toca nada, y ya era mas larga.
  · rename_i o idx ho hri rc hrc n hge hn
    refine ⟨fun _ => trivial, fun idx' h => ?_⟩
    rw [hri] at h
    simp at h
    subst h
    have hle : idx.val + 1 ≤ slots.bits.val.length := by scalar_tac
    omega
  -- se arma la lista nueva: queda del largo pedido.
  · rename_i o idx ho hri rc hrc n hnge hn r hwl ext hext res hlen
    refine ⟨fun h => by rw [hri] at h; simp at h, fun idx' h => ?_⟩
    rw [hri] at h
    simp at h
    subst h
    have hbits := hwl ext hext
    have hext_len : ext.bits.val.length = rc.val := by rw [hbits]; simp
    have hlt : slots.bits.val.length < idx.val + 1 := by scalar_tac
    rw [hlen, hext_len]
    scalar_tac
end

theorem extend_eco_spec (b : ssz.SszBitlist 262144#usize) (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.extend_to_slot b x y
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.extend_to_slot b x y = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.take_spec
  ST3H.into_inner_spec ST3H.push_spec ST3H.header_loop_spec ST3H.try_from_spec
  ST3H.expect_spec ST3H.body_hash_spec ST7.from_residual_err_spec
  extend_eco_spec

/-- Que ventana deja `process_block_header` cuando acepta: la que tenia,
    pasada por `extend_to_slot` hasta `block.slot - 1`, con el mismo slot
    finalizado. -/
theorem header_ventana_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ r.1 = core.result.Result.Ok () →
        ∃ ultimo : Std.U64, ultimo.val + 1 = block.slot.val ∧
          justified_slots_ops.extend_to_slot state.justified_slots
            state.latest_finalized.slot ultimo = ok r.2.justified_slots ∧
          r.2.latest_finalized.slot = state.latest_finalized.slot ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Las dos ramas que llegan al final (con y sin anclaje del genesis):
  -- el testigo es `block.slot - 1`.
  all_goals (
    refine ⟨_, ?_, by assumption⟩
    scalar_tac)
end

/-- Indice dentro de la lista: `is_slot_justified` responde. -/
theorem is_slot_justified_dentro (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize)
    (ho : justified_slots_ops.relative_index s f = ok (some idx))
    (hlt : idx.val < slots.bits.val.length) :
    ∃ b, justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Ok b) :=
  ⟨_, is_slot_justified_de_bit slots f s idx _ ho (List.getElem?_eq_getElem hlt)⟩

/-- Indice fuera de la lista: `is_slot_justified` rechaza. -/
theorem is_slot_justified_fuera (slots : ssz.SszBitlist 262144#usize)
    (f s : Std.U64) (idx : Std.Usize)
    (ho : justified_slots_ops.relative_index s f = ok (some idx))
    (hge : slots.bits.val.length ≤ idx.val) :
    ∃ e, justified_slots_ops.is_slot_justified slots f s =
      ok (core.result.Result.Err e) := by
  unfold justified_slots_ops.is_slot_justified
  rw [ho]
  obtain ⟨n, hn, -⟩ := len_eq slots
  simp [get_eq, hn, List.getElem?_eq_none hge, core.option.Option.ok_or]

/-- Despues de `process_block_header`, la ventana cubre todos los slots
    anteriores al del bloque: `is_slot_justified` responde `Ok` sobre cada
    uno. Es la primera mitad del comentario de `is_valid_vote`. -/
theorem tras_header_cubre (state state' : tipos.State) (block : tipos.Block)
    (s : Std.U64)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state'))
    (hs : s.val < block.slot.val)
    (hfit : block.slot.val - state.latest_finalized.slot.val <
              2 ^ UScalarTy.Usize.numBits) :
    ∃ b, justified_slots_ops.is_slot_justified state'.justified_slots
        state'.latest_finalized.slot s = ok (core.result.Result.Ok b) := by
  obtain ⟨ult, hult, hext, hfin⟩ :=
    of_triple_mayThrow (header_ventana_spec state block) h rfl
  rw [hfin]
  obtain ⟨-, hsome⟩ := of_triple_mayThrow
    (extend_to_slot_largo_spec state.justified_slots state.latest_finalized.slot ult) hext
  obtain ⟨os, hos, hosnone, hosval⟩ :=
    relative_index_eq s state.latest_finalized.slot
  cases os with
  | none =>
    refine ⟨true, ?_⟩
    unfold justified_slots_ops.is_slot_justified
    rw [hos]
    rfl
  | some idx =>
    have hsf : state.latest_finalized.slot.val < s.val := by
      by_contra hle
      have := hosnone.mpr (by omega)
      simp at this
    have hidx : idx.val ≤ s.val - state.latest_finalized.slot.val - 1 := by
      rw [hosval idx rfl]; exact Nat.mod_le _ _
    obtain ⟨ou, hou, hounone, houval⟩ :=
      relative_index_eq ult state.latest_finalized.slot
    cases ou with
    | none => have := hounone.mp rfl; omega
    | some iu =>
      have hiu : iu.val = ult.val - state.latest_finalized.slot.val - 1 := by
        rw [houval iu rfl]; exact Nat.mod_eq_of_lt (by omega)
      have hlen := hsome iu hou
      have hge : iu.val + 1 ≤ state'.justified_slots.bits.val.length := by
        rw [hlen]; exact Nat.le_max_right _ _
      exact is_slot_justified_dentro _ _ _ idx hos (by omega)

/-- Y si la ventana de entrada no llegaba mas alla del slot anterior al
    bloque, del slot del bloque en adelante `is_slot_justified` rechaza. Es
    la segunda mitad: "exactamente". -/
theorem tras_header_rechaza (state state' : tipos.State) (block : tipos.Block)
    (s : Std.U64)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state'))
    (hlen : state.justified_slots.bits.val.length +
              state.latest_finalized.slot.val + 1 ≤ block.slot.val)
    (hs : block.slot.val ≤ s.val)
    (hfit : s.val - state.latest_finalized.slot.val - 1 <
              2 ^ UScalarTy.Usize.numBits) :
    ∃ e, justified_slots_ops.is_slot_justified state'.justified_slots
        state'.latest_finalized.slot s = ok (core.result.Result.Err e) := by
  obtain ⟨ult, hult, hext, hfin⟩ :=
    of_triple_mayThrow (header_ventana_spec state block) h rfl
  rw [hfin]
  obtain ⟨hnone, hsome⟩ := of_triple_mayThrow
    (extend_to_slot_largo_spec state.justified_slots state.latest_finalized.slot ult) hext
  obtain ⟨idx, hos, hidx⟩ :=
    relative_index_arriba s state.latest_finalized.slot (by omega) hfit
  obtain ⟨ou, hou, hounone, houval⟩ :=
    relative_index_eq ult state.latest_finalized.slot
  cases ou with
  | none =>
    have hule := hounone.mp rfl
    rw [hnone hou]
    exact is_slot_justified_fuera _ _ _ idx hos (by omega)
  | some iu =>
    have hfu : state.latest_finalized.slot.val < ult.val := by
      by_contra hle
      have := hounone.mpr (by omega)
      simp at this
    have hiu : iu.val = ult.val - state.latest_finalized.slot.val - 1 := by
      rw [houval iu rfl]; exact Nat.mod_eq_of_lt (by omega)
    have hle : state.justified_slots.bits.val.length ≤ iu.val + 1 := by omega
    have hl' : state'.justified_slots.bits.val.length = iu.val + 1 := by
      rw [hsome iu hou]; exact Nat.max_eq_right hle
    exact is_slot_justified_fuera _ _ _ idx hos (by omega)

end VC

/- ===========================================================================
   Teorema 12: donde termina la ventana, a lo largo de la transicion
   (17 nov 2026)

   El teorema 11 dejo una hipotesis suelta: que la ventana de entrada no
   llegara mas alla del slot anterior al bloque. Aca esta como invariante de
   la transicion entera.

     - `VentanaNoPasa st`: largo de la ventana + slot finalizado <= slot del
       ultimo header. Vale en el genesis (ventana vacia, finalizado en cero).
     - `VentanaJusta st`: largo + finalizado + 1 = slot del ultimo header. Es
       decir, la ventana cubre exactamente del finalizado + 1 al slot del
       header - 1.

   Lo demostrado:

     - `state_transition_conserva_ventana`: si `VentanaNoPasa` vale antes de
       un bloque, vale despues, lo acepte o lo rechace.
     - `state_transition_ventana_justa`: y si lo acepta, queda `VentanaJusta`.
     - `tras_header_rechaza_inv`: el "exactly" del comentario de
       `is_valid_vote`, con el invariante en lugar de la hipotesis suelta.

   Por que vale. `process_block_header` extiende la ventana hasta
   `block.slot - 1`, y con eso la deja justa. Despues, en el loop de
   attestations, `set_justified` no cambia el largo, y `try_finalize` mueve
   las dos cosas a la vez: la finalidad avanza `source.slot - finalizado` y
   `shift_window` acorta la ventana esa misma cantidad. La suma no cambia.
   Para que la cuenta cierre hace falta que el source este dentro de la
   ventana, y eso lo da `is_valid_vote`: solo acepta el voto si
   `is_slot_justified` respondio `Ok(true)` sobre el source.

   Todo el teorema lleva la hipotesis `h64`: que `usize` es de 64 bits. Es el
   mismo `as usize` de los teoremas 9 y 11, que aca aparece tres veces (el
   indice del source, el `delta` de `shift_window`, el indice del ultimo slot
   en el header). En 32 bits esos casts truncan y la cuenta no cierra.

   Lo que NO esta aca: que la ventana no pase de 262144 bits. De
   `VentanaNoPasa` sale que no pasa del slot del header; falta acotar ese
   slot, y eso depende del tope de `historical_block_hashes`. Es el teorema
   13.
   =========================================================================== -/

namespace VI
open mini_stf
open Std.Tactic
open ST3 JS NP VC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/-- En 64 bits, pasar un `u64` a `usize` no cambia el valor. -/
theorem cast_usize_64 (h64 : UScalarTy.Usize.numBits = 64) (x : Std.U64) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, h64]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem serialize_no_toca_ventana
    (state state' : tipos.State) (j : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state j vc = ok state') :
    state'.justified_slots = state.justified_slots := by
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

theorem process_slots_no_toca_ventana
    (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_slots state t = ok (res, state')) :
    state'.justified_slots = state.justified_slots := by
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

theorem set_justified_largo_spec (slots : ssz.SszBitlist 262144#usize)
    (f t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.set_justified slots f t
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.bits.val.length = slots.bits.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    rcases set_justified_eq slots r f t hr with ⟨-, h⟩ | ⟨idx, -, -, hbits⟩
    · rw [h]
    · rw [hbits]; simp)

theorem shift_eco_spec (b : ssz.SszBitlist 262144#usize) (d : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.shift_window b d
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ justified_slots_ops.shift_window b d = ok r ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv => hv)

theorem trivial_spec {α : Type} (x : RustM α) :
    ⦃ ⌜ True ⌝ ⦄ x ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ :=
  triple_mayThrow_of (fun _ _ => trivial)

theorem hay_slot_spec (a b c : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_slot_justificable a b c
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem inc_fin_spec (s : Str) :
    ⦃ ⌜ True ⌝ ⦄ stubs.metrics.inc_finalizations s
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem vec_new_spec (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.new T
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem largo_spec (m : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.largo m
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem tf_loop_spec (it : core.ops.range.Range Std.Usize) (s : Std.U64)
    (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (c : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize_loop it s j rts c
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem vec_deref_spec {T : Type} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

theorem filtrado_spec (m : mapa.MapaVotos) (s : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m s
    ⦃ PostCond.mayThrow (fun _ => ⌜ True ⌝) ⦄ := trivial_spec _

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_spec shift_eco_spec

/-- Que le hace `try_finalize` a la ventana: o no toca nada, o pone la
    finalidad en el `source` y corre la ventana esa distancia. -/
theorem try_finalize_ventana_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r => ⌜
        (r.1.justified_slots = state.justified_slots ∧
         r.1.latest_finalized = state.latest_finalized) ∨
        (r.1.latest_finalized = source ∧
         state.latest_finalized.slot.val < source.slot.val ∧
         ∃ i1 : Std.U64, i1.val = source.slot.val - state.latest_finalized.slot.val ∧
           justified_slots_ops.shift_window state.justified_slots
             (UScalar.cast .Usize i1) = ok r.1.justified_slots) ⌝) ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  -- el source no avanza: no se toca nada.
  · exact Or.inl trivial
  -- hay un slot justificable en el medio: tampoco.
  · exact Or.inl trivial
  -- se finaliza: la ventana se corre `source.slot - finalizado`.
  · subst_vars
    refine Or.inr ⟨trivial, ?_, _, ?_, by assumption⟩
    · scalar_tac
    · assumption
end

section
attribute [local spec] ST7.ssz_deref_spec is_slot_justified_eco_spec
  ST7.justifiable_spec ST7.from_residual_err_spec ST7.matches_chain_spec
  branch_modelo_spec

/-- Un voto que `is_valid_vote` acepta tiene su SOURCE justificado segun la
    ventana: `is_slot_justified` respondio `Ok(true)` sobre el. -/
theorem is_valid_vote_fuente_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        justified_slots_ops.is_slot_justified st.justified_slots
          st.latest_finalized.slot d.source.slot =
          ok (core.result.Result.Ok true) ⌝) ⦄ := by
  unfold stf.is_valid_vote
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
    | grind
end

/-- La cuenta. Si la ventana `js` (del mismo largo que `js0`) llegaba justo
    hasta `L`, el source estaba justificado en `js0`, y la ventana se corre
    `src - f`, la ventana nueva sigue llegando justo hasta `L` medida desde
    `src`. -/
theorem ventana_tras_finalizar (js0 js js' : ssz.SszBitlist 262144#usize)
    (f src i1 : Std.U64) (L : Nat)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hlen : js.bits.val.length = js0.bits.val.length)
    (hq : js0.bits.val.length + f.val + 1 = L)
    (hlt : f.val < src.val)
    (hsrc : justified_slots_ops.is_slot_justified js0 f src =
              ok (core.result.Result.Ok true))
    (hi1 : i1.val = src.val - f.val)
    (hsh : justified_slots_ops.shift_window js (UScalar.cast .Usize i1) = ok js') :
    js'.bits.val.length + src.val + 1 = L := by
  have hs : src.val < 2 ^ 64 := by scalar_tac
  obtain ⟨idx, ho, hidx⟩ := relative_index_arriba src f hlt (by rw [h64]; omega)
  have hbit := is_slot_justified_lee js0 f src idx true ho hsrc
  obtain ⟨hin, -⟩ := List.getElem?_eq_some_iff.mp hbit
  have hdelta : (UScalar.cast .Usize i1).val = src.val - f.val := by
    rw [cast_usize_64 h64, hi1]
  rw [shift_window_eq js js' _ hsh, List.length_drop, hdelta, hlen]
  omega

/-- Cierre de las dos ramas de la justificacion: `set_justified` no cambia
    el largo, y `try_finalize` o no toca nada o corre la ventana justo lo que
    avanza la finalidad. -/
theorem cierre_ventana (st r : tipos.State) (sb : ssz.SszBitlist 262144#usize)
    (src : tipos.Checkpoint) (v : Bool)
    (res : core.result.Result Bool stf.Error) (L : Nat)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hinv : st.justified_slots.bits.val.length +
              st.latest_finalized.slot.val + 1 = L)
    (hvoto : res = core.result.Result.Ok true →
       justified_slots_ops.is_slot_justified st.justified_slots
         st.latest_finalized.slot src.slot = ok (core.result.Result.Ok true))
    (hres : res = core.result.Result.Ok v) (hv : v = true)
    (hset : sb.bits.val.length = st.justified_slots.bits.val.length)
    (hfin : (r.justified_slots = sb ∧
             r.latest_finalized = st.latest_finalized) ∨
            (r.latest_finalized = src ∧
             st.latest_finalized.slot.val < src.slot.val ∧
             ∃ i1 : Std.U64, i1.val = src.slot.val - st.latest_finalized.slot.val ∧
               justified_slots_ops.shift_window sb (UScalar.cast .Usize i1) =
                 ok r.justified_slots)) :
    r.justified_slots.bits.val.length + r.latest_finalized.slot.val + 1 = L := by
  rcases hfin with ⟨e1, e2⟩ | ⟨e1, hlt, i1, hi1, hsh⟩
  · rw [e1, e2, hset]; exact hinv
  · rw [e1]
    exact ventana_tras_finalizar st.justified_slots sb r.justified_slots
      st.latest_finalized.slot src.slot i1 L h64 hset hinv hlt
      (hvoto (by rw [hres, hv])) hi1 hsh

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec
  set_justified_largo_spec is_valid_vote_fuente_spec try_finalize_ventana_spec

/-- El loop de attestations conserva "la ventana llega justo hasta `L`". -/
theorem process_attestations_loop_ventana
    (s0 : tipos.State)
    (attestations : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (validator_count n : Std.Usize)
    (j0 : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (L : Nat) (h64 : UScalarTy.Usize.numBits = 64)
    (h0 : s0.justified_slots.bits.val.length +
            s0.latest_finalized.slot.val + 1 = L) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations_loop { start := 0#usize, «end» := n } s0
      attestations validator_count 0#u64 j0 rts core.option.Option.None
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.1.justified_slots.bits.val.length +
                      r.1.latest_finalized.slot.val + 1 = L ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.justified_slots.bits.val.length +
                x.2.1.latest_finalized.slot.val + 1 = L)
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
      | exact cierre_ventana _ _ _ _ _ _ _ h64 hinv (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption)
end

/-- Lo mismo sin `L`: el loop conserva la suma "largo de la ventana + slot
    finalizado". Es la forma que `mvcgen` puede componer. -/
theorem process_attestations_loop_ventana_spec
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
        (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
            r.1.justified_slots.bits.val.length + r.1.latest_finalized.slot.val =
            s0.justified_slots.bits.val.length + s0.latest_finalized.slot.val ⌝) ⦄ :=
  triple_mayThrow_of (fun _ hv h64 => by
    have := of_triple_mayThrow
      (process_attestations_loop_ventana s0 attestations validator_count n j0 rts
        _ h64 rfl) hv
    omega)

theorem serialize_ventana_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.justified_slots = st.justified_slots ∧
                    r.latest_finalized = st.latest_finalized ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv =>
    ⟨serialize_no_toca_ventana st v j vc hv,
     serialize_no_toca_finalized st v j vc hv⟩)

section
attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec serialize_ventana_spec process_attestations_loop_ventana_spec

/-- `process_attestations` conserva "largo de la ventana + slot finalizado". -/
theorem process_attestations_ventana (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h64 : UScalarTy.Usize.numBits = 64) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow
        (fun r => ⌜ r.2.justified_slots.bits.val.length +
                      r.2.latest_finalized.slot.val =
                    state.justified_slots.bits.val.length +
                      state.latest_finalized.slot.val ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | exact (by assumption : _ = 64 → _) h64
    | (have a := (by assumption : _ = 64 → _) h64
       obtain ⟨b1, b2⟩ := (by assumption : _ = _ ∧ _ = _)
       rw [b1, b2]; exact a)
end

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.take_spec
  ST3H.into_inner_spec ST3H.push_spec ST3H.header_loop_spec ST3H.try_from_spec
  ST3H.expect_spec ST3H.body_hash_spec ST7.from_residual_err_spec
  extend_eco_spec

/-- Todo lo que `process_block_header` le hace a la ventana, al slot
    finalizado y al slot del header, acepte o rechace. -/
theorem header_todo_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜
        (r.1 = core.result.Result.Ok () →
          ∃ ultimo : Std.U64, ultimo.val + 1 = block.slot.val ∧
            justified_slots_ops.extend_to_slot state.justified_slots
              state.latest_finalized.slot ultimo = ok r.2.justified_slots ∧
            r.2.latest_finalized.slot = state.latest_finalized.slot ∧
            r.2.latest_block_header.slot = block.slot ∧
            state.latest_block_header.slot.val < block.slot.val) ∧
        (r.1 ≠ core.result.Result.Ok () →
          r.2.justified_slots = state.justified_slots ∧
          r.2.latest_finalized.slot = state.latest_finalized.slot ∧
          r.2.latest_block_header.slot = state.latest_block_header.slot) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Las dos ramas que llegan al final, con y sin anclaje del genesis.
  all_goals (
    refine ⟨⟨_, ?_, by assumption, trivial, trivial, ?_⟩, fun h => absurd rfl h⟩
    · scalar_tac
    · scalar_tac)
end

/-- La ventana no pasa del ultimo slot materializado. Vale en el genesis. -/
def VentanaNoPasa (st : tipos.State) : Prop :=
  st.justified_slots.bits.val.length + st.latest_finalized.slot.val ≤
    st.latest_block_header.slot.val

/-- La ventana termina JUSTO en el ultimo slot materializado: cubre del
    finalizado + 1 al slot del header - 1. -/
def VentanaJusta (st : tipos.State) : Prop :=
  st.justified_slots.bits.val.length + st.latest_finalized.slot.val + 1 =
    st.latest_block_header.slot.val

theorem ventanaJusta_noPasa {st : tipos.State} (h : VentanaJusta st) :
    VentanaNoPasa st := by
  unfold VentanaJusta at h
  unfold VentanaNoPasa
  omega

/-- `process_block_header`: si la ventana no pasaba, sigue sin pasar; y si
    acepta el bloque, queda justa. -/
theorem header_ventana (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hp : VentanaNoPasa state)
    (h : stf.process_block_header state block = ok (res, state')) :
    VentanaNoPasa state' ∧
    (res = core.result.Result.Ok () → VentanaJusta state') := by
  unfold VentanaNoPasa at hp
  obtain ⟨hok, hfail⟩ := of_triple_mayThrow (header_todo_spec state block) h
  by_cases hres : res = core.result.Result.Ok ()
  · obtain ⟨ult, hult, hext, hf, hhs, hlt⟩ := hok hres
    obtain ⟨hnone, hsome⟩ := of_triple_mayThrow
      (extend_to_slot_largo_spec state.justified_slots
        state.latest_finalized.slot ult) hext
    have hjusta : VentanaJusta state' := by
      unfold VentanaJusta
      rw [hf, hhs]
      obtain ⟨ou, hou, hounone, houval⟩ :=
        relative_index_eq ult state.latest_finalized.slot
      cases ou with
      | none =>
        have hule := hounone.mp rfl
        rw [hnone hou]
        omega
      | some iu =>
        have hfu : state.latest_finalized.slot.val < ult.val := by
          by_contra hle
          have := hounone.mpr (by omega)
          simp at this
        have hub : ult.val < 2 ^ 64 := by scalar_tac
        have hiu : iu.val = ult.val - state.latest_finalized.slot.val - 1 := by
          rw [houval iu rfl, h64]; exact Nat.mod_eq_of_lt (by omega)
        have hle : state.justified_slots.bits.val.length ≤ iu.val + 1 := by omega
        have hl' : state'.justified_slots.bits.val.length = iu.val + 1 := by
          rw [hsome iu hou]; exact Nat.max_eq_right hle
        omega
    exact ⟨ventanaJusta_noPasa hjusta, fun _ => hjusta⟩
  · obtain ⟨e1, e2, e3⟩ := hfail hres
    refine ⟨?_, fun h => absurd h hres⟩
    unfold VentanaNoPasa
    rw [e1, e2, e3]
    exact hp

/-- `process_attestations` conserva "la ventana es justa". -/
theorem atts_ventana (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hj : VentanaJusta state)
    (h : stf.process_attestations state atts = ok (res, state')) :
    VentanaJusta state' := by
  unfold VentanaJusta at hj ⊢
  have hs := of_triple_mayThrow (process_attestations_ventana state atts h64) h
  have hh := of_triple_mayThrow (ST2.process_attestations_header_spec state atts) h
  simp only at hs hh
  rw [hh]
  omega

/-- `process_slots` no toca nada de lo que mira el invariante. -/
theorem slots_ventana (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (hp : VentanaNoPasa state)
    (h : stf.process_slots state t = ok (res, state')) :
    VentanaNoPasa state' := by
  unfold VentanaNoPasa at hp ⊢
  obtain ⟨-, e2, -, e4⟩ := ST7.process_slots_no_toca state state' t res h
  rw [process_slots_no_toca_ventana state state' t res h, e2, e4]
  exact hp

theorem header_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        VentanaNoPasa state →
        (VentanaNoPasa r.2 ∧
         (r.1 = core.result.Result.Ok () → VentanaJusta r.2)) ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv h64 hp => by
    obtain ⟨res, st'⟩ := v
    exact header_ventana state st' block res h64 hp hv)

theorem atts_inv_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        VentanaJusta state → VentanaJusta r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv h64 hj => by
    obtain ⟨res, st'⟩ := v
    exact atts_ventana state st' atts res h64 hj hv)

theorem slots_inv_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ VentanaNoPasa state → VentanaNoPasa r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hp => by
    obtain ⟨res, st'⟩ := v
    exact slots_ventana state st' t res hp hv)

section
attribute [local spec] branch_modelo_spec ST7.from_residual_err_spec
  ST3T.time_block_spec header_inv_spec atts_inv_spec

theorem process_block_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        VentanaNoPasa state →
        (VentanaNoPasa r.2 ∧
         (r.1 = core.result.Result.Ok () → VentanaJusta r.2)) ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals (
    have h64 := (by assumption : UScalarTy.Usize.numBits = 64)
    have hp := (by assumption : VentanaNoPasa state)
    obtain ⟨hnp, hju⟩ :=
      (by assumption : _ = 64 → VentanaNoPasa state → _) h64 hp
    first
      -- el header acepto: la ventana quedo justa y attestations la conserva.
      | (have hj1 := hju ((by assumption :
           ∀ v : Unit, _ = core.result.Result.Ok v) ())
         have hj2 := (by assumption :
           _ = 64 → VentanaJusta _ → VentanaJusta _) h64 hj1
         first
           | exact ⟨ventanaJusta_noPasa hj2, hj2⟩
           | exact ⟨ventanaJusta_noPasa hj2, fun _ => hj2⟩)
      -- el header rechazo: no pasa, y el resultado no es `Ok`.
      | exact ⟨hnp, fun h => absurd h ((by assumption :
          ∀ v : Unit, _ ≠ core.result.Result.Ok v) ())⟩)
end

section
attribute [local spec] branch_modelo_spec ST7.from_residual_err_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_inv_spec process_block_inv_spec

theorem state_transition_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        VentanaNoPasa state →
        (VentanaNoPasa r.2 ∧
         (r.1 = core.result.Result.Ok () → VentanaJusta r.2)) ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  -- 1. `process_block` acepto y la raiz del estado no coincide: se devuelve
  --    `Err`, con la ventana como la dejo `process_block`.
  · have h64 := (by assumption : UScalarTy.Usize.numBits = 64)
    have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    have hb := (by assumption : _ = 64 → VentanaNoPasa _ → _ ∧ _) h64 hs
    refine ⟨hb.1, fun h => ?_⟩
    cases h
  -- 2. `process_block` acepto y la raiz coincide: se devuelve `Ok`.
  · have h64 := (by assumption : UScalarTy.Usize.numBits = 64)
    have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    have hb := (by assumption : _ = 64 → VentanaNoPasa _ → _ ∧ _) h64 hs
    exact ⟨hb.1, hb.2 ((by assumption :
      ∀ v : Unit, _ = core.result.Result.Ok v) ())⟩
  -- 3. `process_block` rechazo.
  · have h64 := (by assumption : UScalarTy.Usize.numBits = 64)
    have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    have hb := (by assumption : _ = 64 → VentanaNoPasa _ → _ ∧ _) h64 hs
    exact ⟨hb.1, fun h => absurd h ((by assumption :
      ∀ v : Unit, _ ≠ core.result.Result.Ok v) ())⟩
  -- 4. `process_slots` rechazo.
  · have hp := (by assumption : VentanaNoPasa state)
    have hs := (by assumption : VentanaNoPasa state → VentanaNoPasa _) hp
    exact ⟨hs, fun h => absurd h ((by assumption :
      ∀ v : Unit, _ ≠ core.result.Result.Ok v) ())⟩
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- El caso inicial: con la ventana vacia y el finalizado en cero, la
    ventana no pasa. Es como arranca el estado del genesis. -/
theorem ventanaNoPasa_inicial (st : tipos.State)
    (hv : st.justified_slots.bits.val = [])
    (hf : st.latest_finalized.slot.val = 0) : VentanaNoPasa st := by
  unfold VentanaNoPasa
  rw [hv, hf]
  simp

/-- La transicion de un bloque conserva "la ventana no pasa del ultimo slot
    materializado", acepte el bloque o lo rechace. -/
theorem state_transition_conserva_ventana
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hp : VentanaNoPasa state)
    (h : stf.state_transition state block = ok (res, state')) :
    VentanaNoPasa state' :=
  (of_triple_mayThrow (state_transition_inv_spec state block) h h64 hp).1

/-- Y si acepta el bloque, la ventana queda JUSTA: termina exactamente en el
    slot anterior al del bloque. -/
theorem state_transition_ventana_justa
    (state state' : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hp : VentanaNoPasa state)
    (h : stf.state_transition state block =
           ok (core.result.Result.Ok (), state')) :
    VentanaJusta state' :=
  (of_triple_mayThrow (state_transition_inv_spec state block) h h64 hp).2 rfl

/-- El "exactly" del comentario de `is_valid_vote`, ahora con el invariante
    en lugar de la hipotesis suelta sobre el largo: si la ventana no pasaba,
    despues del header se rechaza todo slot del bloque en adelante. -/
theorem tras_header_rechaza_inv (state state' : tipos.State) (block : tipos.Block)
    (s : Std.U64)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state'))
    (hp : VentanaNoPasa state)
    (hs : block.slot.val ≤ s.val)
    (hfit : s.val - state.latest_finalized.slot.val - 1 <
              2 ^ UScalarTy.Usize.numBits) :
    ∃ e, justified_slots_ops.is_slot_justified state'.justified_slots
        state'.latest_finalized.slot s = ok (core.result.Result.Err e) := by
  obtain ⟨-, -, -, -, -, hlt⟩ :=
    (of_triple_mayThrow (header_todo_spec state block) h).1 rfl
  unfold VentanaNoPasa at hp
  exact tras_header_rechaza state state' block s h (by omega) hs hfit

end VI

/- ===========================================================================
   Teorema 13: la ventana no pasa de su capacidad (17 nov 2026)

   El teorema 12 dejo la ventana acotada por el slot del ultimo header. Aca
   se acota ese slot, y con eso la ventana.

   El invariante nuevo, `HistorialAcotado`:

     - `historical_block_hashes` tiene exactamente un hash por slot: su largo
       es el slot del ultimo header;
     - y ese slot no pasa de 262144, que es `HISTORICAL_ROOTS_LIMIT`.

   Vale en el genesis (historial vacio, header en el slot cero) y se conserva
   por `state_transition`, acepte el bloque o lo rechace.

   Por que vale. `process_block_header` le agrega al historial la raiz del
   padre y un cero por cada slot vacio entre el padre y el bloque: en total
   `block.slot - parent.slot` elementos, asi que si antes tenia uno por slot,
   despues tambien. Y antes de agregarlos chequea que el total no pase de
   `HISTORICAL_ROOTS_LIMIT`; si pasa, rechaza con `SlotGapTooLarge`. Ese total
   ES el slot del bloque. El resto de la transicion no toca el historial.

   De ahi salen dos cosas:

     - `header_acepta_slot_acotado`: `process_block_header` no acepta ningun
       bloque con slot mayor que 262144. No es una diferencia con la
       especificacion: el tope es el mismo en leanSpec (`2**18`) y en el
       codigo de ethlambda. Es una consecuencia del tope que conviene tener
       escrita: con un hash por slot desde el genesis, la cadena de bloques no
       pasa del slot 262144.
     - `ventana_en_capacidad` y `shift_window_no_falla`: con los dos
       invariantes (este y el del teorema 12), la ventana no pasa de 262144
       bits, y `shift_window` sobre ella devuelve. Es la hipotesis de
       capacidad del teorema 10, descargada.

   Hizo falta: el largo EXACTO que deja el loop que rellena los slots vacios
   (hasta ahora solo estaba que agrega al final), y que `process_attestations`
   no toca el historial sin ninguna hipotesis (el teorema 7 lo tenia bajo
   `EnElHistorial`).

   Lleva la misma hipotesis `h64` del teorema 12: la cantidad de slots vacios
   pasa por un `as usize`.
   =========================================================================== -/

namespace HC
open mini_stf
open Std.Tactic
open ST3 JS NP VC VI

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

theorem limite_val : tipos.HISTORICAL_ROOTS_LIMIT.val = 262144 := by
  first
    | (simp [tipos.HISTORICAL_ROOTS_LIMIT]; done)
    | (unfold tipos.HISTORICAL_ROOTS_LIMIT; rfl)
    | scalar_tac

theorem ssz_len_eq {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ∃ n : Std.Usize, ssz.SszList.len l = ok n ∧ n.val = l.items.val.length := by
  unfold ssz.SszList.len
  simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len]

theorem ssz_len_modelo_spec {T : Type} {N : Std.Usize} (l : ssz.SszList T N) :
    ⦃ ⌜ True ⌝ ⦄ ssz.SszList.len l
    ⦃ PostCond.mayThrow (fun r => ⌜ r.val = l.items.val.length ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨n, hn, hval⟩ := ssz_len_eq l
    rw [hv] at hn
    simp only [RustM.ok.injEq] at hn
    subst hn
    exact hval)

/-- `Vec::push` agrega exactamente un elemento al final. -/
theorem push_exacto_spec {T : Type} (v : alloc.vec.Vec T) (x : T) :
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
    · simp at hs)

section
attribute [local spec] push_exacto_spec

/-- El loop que rellena los slots vacios agrega exactamente `n` elementos. -/
theorem header_loop_largo_spec (n : Std.Usize) (v0 : alloc.vec.Vec tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header_loop { start := 0#usize, «end» := n } v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.length = v0.val.length + n.val ⌝) ⦄ := by
  unfold stf.process_block_header_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val.length = v0.val.length + x.1.start.val)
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
    -- se agrega un cero y el contador avanza uno.
    · rename_i hlt s hs r hr
      refine ⟨by omega, ?_⟩
      rw [hr]
      simp
      omega
    -- se termino el rango.
    · rename_i hge
      show v.val.length = v0.val.length + hasta.val
      omega
end

section
attribute [local spec] ssz_len_modelo_spec ST3H.current_proposer_spec
  ST3H.ok_or_spec ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec
  ST7.take_modelo_spec ST7.into_inner_modelo_spec push_exacto_spec
  header_loop_largo_spec ST7.try_from_modelo_spec ST7.expect_modelo_spec
  ST3H.extend_spec ST3H.body_hash_spec ST7.from_residual_err_spec

/-- Lo que `process_block_header` le hace al historial y al slot del header. -/
theorem header_historial_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        state.historical_block_hashes.items.val.length =
          state.latest_block_header.slot.val →
        (r.1 = core.result.Result.Ok () →
           r.2.historical_block_hashes.items.val.length = block.slot.val ∧
           r.2.latest_block_header.slot = block.slot ∧
           block.slot.val ≤ 262144) ∧
        (r.1 ≠ core.result.Result.Ok () →
           r.2.historical_block_hashes = state.historical_block_hashes ∧
           r.2.latest_block_header.slot = state.latest_block_header.slot) ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals try first
    | rfl
    | trivial
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
  -- Las dos ramas que llegan al final, con y sin anclaje del genesis.
  -- El historial nuevo es el viejo, mas la raiz del padre, mas un cero por
  -- cada slot vacio: en total queda del largo `block.slot`.
  all_goals (
    have h64 := (by assumption : UScalarTy.Usize.numBits = 64)
    have e1 := (by assumption :
      ∀ l : ssz.SszList tipos.H256 262144#usize,
        _ = core.result.Result.Ok l → l.items = _) _ (by assumption)
    have e2 := congrArg List.length (by assumption : _ = _ ++ [_])
    have e3 := congrArg (fun v : alloc.vec.Vec tipos.H256 => v.val.length)
      (by assumption : (_ : alloc.vec.Vec tipos.H256) =
        ssz.SszList.items (Prod.fst (_ :
          ssz.SszList tipos.H256 262144#usize ×
          ssz.SszList tipos.H256 262144#usize)))
    have e4 := (by assumption : Prod.fst _ = state.historical_block_hashes)
    have hlim := limite_val
    simp only [cast_usize_64 h64] at *
    rw [e4] at e3
    simp at e2 e3
    refine ⟨⟨?_, trivial, ?_⟩, fun h => absurd rfl h⟩
    · rw [e1]; scalar_tac
    · scalar_tac)
end

/- ====================================================================
   `process_attestations` no toca el historial.
   ==================================================================== -/

theorem try_finalize_historial_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄
    stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.1.historical_block_hashes = state.historical_block_hashes ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact (ST7.try_finalize_adelante state st' source target j j' rts hv).2)

theorem serialize_historial_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.historical_block_hashes = st.historical_block_hashes ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => ST7.serialize_no_toca_historial st v j vc hv)

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  is_valid_vote_spec primer_bit_spec votos_vacios_spec poner_si_falta_spec
  marcar_votos_spec cuenta_votos_spec sin_spec div_ceil_spec set_justified_spec
  try_finalize_historial_spec

theorem process_attestations_loop_historial_spec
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
        ⌜ r.1.historical_block_hashes = s0.historical_block_hashes ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
              x.2.1.historical_block_hashes = s0.historical_block_hashes)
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
  bitlist_len_spec serialize_historial_spec
  process_attestations_loop_historial_spec

theorem process_attestations_historial_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄
    stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.2.historical_block_hashes = state.historical_block_hashes ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | simp [PostCond.div, PostCond.mayThrow]
    | (simp_all [PostCond.okAssertion, PostCond.mayThrow]; done)
end

/- ====================================================================
   El invariante y su conservacion.
   ==================================================================== -/

/-- El historial tiene exactamente un hash por slot, y el slot del ultimo
    header no pasa del tope del historial. Vale en el genesis. -/
def HistorialAcotado (st : tipos.State) : Prop :=
  st.historical_block_hashes.items.val.length =
    st.latest_block_header.slot.val ∧
  st.latest_block_header.slot.val ≤ 262144

theorem header_historial (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hh : HistorialAcotado state)
    (h : stf.process_block_header state block = ok (res, state')) :
    HistorialAcotado state' := by
  obtain ⟨hok, hfail⟩ :=
    of_triple_mayThrow (header_historial_spec state block) h h64 hh.1
  by_cases hres : res = core.result.Result.Ok ()
  · obtain ⟨e1, e2, e3⟩ := hok hres
    exact ⟨by rw [e1, e2], by rw [e2]; exact e3⟩
  · obtain ⟨e1, e2⟩ := hfail hres
    exact ⟨by rw [e1, e2]; exact hh.1, by rw [e2]; exact hh.2⟩

theorem atts_historial (state state' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hh : HistorialAcotado state)
    (h : stf.process_attestations state atts = ok (res, state')) :
    HistorialAcotado state' := by
  have e1 := of_triple_mayThrow (process_attestations_historial_spec state atts) h
  have e2 := of_triple_mayThrow (ST2.process_attestations_header_spec state atts) h
  simp only at e1 e2
  exact ⟨by rw [e1, e2]; exact hh.1, by rw [e2]; exact hh.2⟩

theorem slots_historial (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error)
    (hh : HistorialAcotado state)
    (h : stf.process_slots state t = ok (res, state')) :
    HistorialAcotado state' := by
  obtain ⟨-, -, e3, e4⟩ := ST7.process_slots_no_toca state state' t res h
  exact ⟨by rw [e3, e4]; exact hh.1, by rw [e4]; exact hh.2⟩

theorem header_hist_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv h64 hh => by
    obtain ⟨res, st'⟩ := v
    exact header_historial state st' block res h64 hh hv)

theorem atts_hist_inv_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hh => by
    obtain ⟨res, st'⟩ := v
    exact atts_historial state st' atts res hh hv)

theorem slots_hist_inv_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hh => by
    obtain ⟨res, st'⟩ := v
    exact slots_historial state st' t res hh hv)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3T.time_block_spec header_hist_inv_spec atts_hist_inv_spec

theorem process_block_hist_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals solve_by_elim
end

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3H.ne_default_spec ST3T.time_transition_spec ST3T.state_hash_spec
  slots_hist_inv_spec process_block_hist_inv_spec

theorem state_transition_hist_inv_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        HistorialAcotado state → HistorialAcotado r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals solve_by_elim
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- El caso inicial: historial vacio y header en el slot cero. -/
theorem historialAcotado_inicial (st : tipos.State)
    (hh : st.historical_block_hashes.items.val = [])
    (hs : st.latest_block_header.slot.val = 0) : HistorialAcotado st := by
  unfold HistorialAcotado
  rw [hh, hs]
  simp

/-- La transicion de un bloque conserva "un hash por slot, y el slot no pasa
    del tope", acepte el bloque o lo rechace. -/
theorem state_transition_conserva_historial
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hh : HistorialAcotado state)
    (h : stf.state_transition state block = ok (res, state')) :
    HistorialAcotado state' :=
  of_triple_mayThrow (state_transition_hist_inv_spec state block) h h64 hh

/-- Si el historial tiene un hash por slot, `process_block_header` no acepta
    ningun bloque con slot mayor que 262144. -/
theorem header_acepta_slot_acotado
    (state state' : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hlen : state.historical_block_hashes.items.val.length =
              state.latest_block_header.slot.val)
    (h : stf.process_block_header state block =
           ok (core.result.Result.Ok (), state')) :
    block.slot.val ≤ 262144 :=
  ((of_triple_mayThrow (header_historial_spec state block) h h64 hlen).1 rfl).2.2

/-- Con los dos invariantes, la ventana no pasa de su capacidad. -/
theorem ventana_en_capacidad (st : tipos.State)
    (hv : VentanaNoPasa st) (hh : HistorialAcotado st) :
    st.justified_slots.bits.val.length ≤ 262144 := by
  unfold VentanaNoPasa at hv
  have := hh.2
  omega

/-- Y entonces `shift_window` sobre la ventana de un estado asi no entra en
    panico: devuelve, y devuelve la ventana corrida. Es la hipotesis de
    capacidad del teorema 10, descargada. -/
theorem shift_window_no_falla (st : tipos.State) (delta : Std.Usize)
    (hv : VentanaNoPasa st) (hh : HistorialAcotado st) :
    ∃ slots', justified_slots_ops.shift_window st.justified_slots delta = ok slots' ∧
      slots'.bits.val = st.justified_slots.bits.val.drop delta.val :=
  shift_window_devuelve st.justified_slots delta (ventana_en_capacidad st hv hh)

/-- Los dos invariantes juntos se conservan a lo largo de la transicion. -/
theorem state_transition_conserva_acotado
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (h : stf.state_transition state block = ok (res, state')) :
    VentanaNoPasa state' ∧ HistorialAcotado state' :=
  ⟨state_transition_conserva_ventana state state' block res h64 hv h,
   state_transition_conserva_historial state state' block res h64 hh h⟩

end HC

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

section
attribute [local spec] h256_eq_total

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

section
attribute [local spec] ssz_len_total current_proposer_total_spec ok_or_total
  branch_total header_hash_total ne_default_total take_ssz_total
  into_inner_total push_total header_loop_total try_from_total expect_total
  extend_to_slot_total_spec body_hash_total from_residual_total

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
  -- Lo que queda es aritmetica: ninguna resta baja de cero, ninguna suma
  -- desborda, y lo que se arma entra en la capacidad. La ultima meta es el
  -- error de `ok_or`, que se propaga tal cual.
  all_goals first
    | scalar_tac
    | (exfalso; scalar_tac)
    | simp_all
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

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_acotados_spec shift_trivial_spec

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
  all_goals assumption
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
  all_goals scalar_tac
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
    stf.contar_datos_distintos_loop { start := 0#usize, «end» := n } atts v0
    ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_datos_distintos_loop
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
    unfold stf.contar_datos_distintos_loop.body
    hax_mvcgen
    all_goals first
      | trivial
      | omega
      | scalar_tac
      | (refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;> scalar_tac)
      | (exfalso; scalar_tac)

/-- Contar los datos distintos de un bloque no entra en panico. -/
theorem contar_datos_total
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.contar_datos_distintos atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.contar_datos_distintos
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

   El orden no se demuestra correcto: se chequea al correr. Lo que se
   demuestra es que si el chequeo dice que si, el orden sirve. Asi lo
   demostrado no depende de que el ordenamiento por mezcla este bien escrito;
   de eso depende solo que camino corre, que es una cuestion de costo.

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

   Lo que NO esta: que el chequeo siempre diga que si, es decir que el
   ordenamiento por mezcla ordena. Lo cubren los tests. Y el caso con raices
   repetidas sigue sin enunciado exacto, como antes: gana la ultima
   aparicion, hay un test que lo compara con el camino que busca.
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
  hax_mvcgen [construir_rts_loop_total]
  all_goals first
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
                st.latest_finalized.slot d.target.slot = ok sb ∧
              sb.bits.val.length = st.justified_slots.bits.val.length ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := is_valid_vote_total st d
  refine triple_total_of ⟨r, hr, fun h => ?_⟩
  subst h
  have horden := of_triple_mayThrow (ST4.is_valid_vote_orden_spec st d) hr rfl
  obtain ⟨sb, hsb⟩ := set_justified_tras_voto_valido st d hr
  exact ⟨by scalar_tac, sb, hsb,
    of_triple_mayThrow (set_justified_largo_spec _ _ _) hsb⟩

theorem set_justified_dado (slots : ssz.SszBitlist 262144#usize) (f t : Std.U64)
    (h : ∃ sb, justified_slots_ops.set_justified slots f t = ok sb ∧
           sb.bits.val.length = slots.bits.val.length) :
    ⦃ ⌜ True ⌝ ⦄ justified_slots_ops.set_justified slots f t
    ⦃ ⇓ r => ⌜ r.bits.val.length = slots.bits.val.length ⌝ ⦄ :=
  triple_total_of h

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
  ST3H.extend_spec ST3H.body_hash_spec ST7.from_residual_err_spec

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

   Lo que NO esta aca: `ST-7` desde el genesis. Su hipotesis (el checkpoint
   justificado esta en el historial) es falsa en el estado inicial, que no
   tiene historial; la establece el primer bloque aceptado. Es el teorema 24.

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

   El invariante tiene dos casos (`Inv7`):

   - `Inicial`: todavia no se acepto ningun bloque. El ultimo header es el
     del genesis, el historial esta vacio y el justificado esta en el slot 0.
   - `Anclado`: el ultimo header ya no es el del genesis y el justificado
     esta en el historial. Son las dos hipotesis del teorema 7.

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
    en el historial: las dos hipotesis de `ST-7`. -/
def Anclado (s : tipos.State) : Prop :=
  s.latest_block_header.slot ≠ 0#u64 ∧
  EnElHistorial s.historical_block_hashes s.latest_justified

/-- El invariante: una de las dos. -/
def Inv7 (s : tipos.State) : Prop := Inicial s ∨ Anclado s

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.extend_spec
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
  ST3H.expect_spec ST3H.extend_spec ST3H.body_hash_spec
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
  · -- todavia en el genesis.
    have hhist := of_triple_mayThrow (HC.header_historial_spec state block) h h64
      (by rw [hh, h0]; rfl)
    have hanc := of_triple_mayThrow (header_ancla_spec state block) h h0
    have hok : res = core.result.Result.Ok () → Anclado state' := fun e => by
      refine ⟨hpos e, ?_⟩
      obtain ⟨t, ht⟩ := hanc e
      rw [hh] at ht
      unfold EnElHistorial
      rw [← ht, hslots.1, hj]
      simp
    by_cases e : res = core.result.Result.Ok ()
    · exact ⟨Or.inr (hok e), hok⟩
    · obtain ⟨e1, e2⟩ := hhist.2 e
      refine ⟨Or.inl ⟨?_, ?_, ?_⟩, hok⟩
      · rw [e2]; exact h0
      · rw [e1]; exact hh
      · rw [hslots.1]; exact hj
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
  obtain ⟨-, -, a3⟩ := ST7.process_attestations_adelante state state' atts res hc h
  exact ⟨by rw [hh]; exact hnz, a3⟩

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

/-- La hipotesis de coherencia de `ST-7`, establecida: en todo estado
    alcanzable que ya paso el anclaje del genesis, el checkpoint justificado
    esta en el historial. -/
theorem justificado_en_el_historial (st : tipos.State)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st)
    (hnz : st.latest_block_header.slot ≠ 0#u64) :
    EnElHistorial st.historical_block_hashes st.latest_justified := by
  rcases alcanzable_inv7 st h64 ha with ⟨h0, -, -⟩ | ⟨-, hc⟩
  · exact absurd h0 hnz
  · exact hc

/-- `ST-7` sobre los estados alcanzables. De las dos hipotesis del teorema 7
    queda una sola, `hnz`, que es la del catalogo: el anclaje del genesis
    cambia la raiz en el slot 0 a proposito. La otra sale del genesis. -/
theorem st7_alcanzable (st st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st)
    (hnz : st.latest_block_header.slot ≠ 0#u64)
    (h : stf.state_transition st block = ok (res, st')) :
    (st'.latest_justified = st.latest_justified ∨
      st.latest_justified.slot < st'.latest_justified.slot) ∧
    (st'.latest_finalized = st.latest_finalized ∨
      st.latest_finalized.slot < st'.latest_finalized.slot) := by
  obtain ⟨a1, a2, -⟩ := ST7.state_transition_adelante st st' block res hnz
    (justificado_en_el_historial st h64 ha hnz) h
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
   Teorema 25 — el ordenamiento de raices ordena

   `claves_ordenadas` es el ordenamiento por insercion escrito a mano que
   reemplazo al `.sort()` del original. El teorema 16 probo que termina y no
   entra en panico. Faltaba lo que su nombre promete.

   Que se prueba:

   - `comparacion_es_lexicografica`: el `<` traducido entre dos `H256` da
     `true` exactamente cuando el primero es menor en el orden lexicografico
     de sus bytes. Ese orden es el `<` de Lean sobre `List Nat`, no una
     definicion nuestra.
   - `claves_ordenadas_ordena`: lo que devuelve esta en orden, y es una
     permutacion de las claves del mapa: las mismas raices, con sus
     repeticiones si las hubiera.
   - `claves_ordenadas_canonica`: dos mapas con las mismas raices, en
     cualquier orden, dan la misma lista.
   - `serialize_escribe_ordenado`: lo que `serialize_justifications` deja
     en `state.justifications_roots` esta ordenado y son las raices del mapa.
   - `serialize_raices_canonicas`: y no depende del orden en que el mapa las
     tenia. Es lo que dice el comentario del codigo de ethlambda ("sorting
     ensures that every node produces identical state representation"),
     demostrado para ese campo.

   Como. El lazo interno (`burbujear`) baja el elemento de la posicion `i`
   intercambiando vecinos. El invariante (`InvB`) dice tres cosas: sacando
   la posicion por la que va, las primeras `i + 1` estan en orden; el
   elemento que baja es menor estricto que todos los que ya paso; y si
   freno, es mayor o igual que los de su izquierda. La parte de listas
   (`invB_intercambio`, `invB_frena`, `invB_salida`) no nombra el codigo.
   La parte del codigo usa cuatro lemas con contenido: que `raiz_de` lee la
   posicion, que `get_mut` mas la escritura es `set`, que `push` agrega al
   final, y la comparacion.

   De que depende. Los tres primeros resultados, de los tres axiomas de
   Lean y nada mas. Pero se apoyan en una afirmacion de modelado: que el
   `Ord` de `[u8; 32]` es el orden lexicografico (supuestos/FunsExternal.lean,
   `cmp_listas`). Es una definicion, asi que `#print axioms` no la lista.
   Este es el primer teorema que usa su CONTENIDO y no solo que devuelve.

   Lo que NO esta aca: que `justifications_validators` quede en el mismo
   orden que las raices (el volcado de votos), ni que el estado entero sea
   el mismo en dos nodos. Es el teorema 27.

   Controles negativos, en la bitacora: sin la hipotesis de que el prefijo
   ya estaba ordenado queda abierta `MenorIgual a b` para dos posiciones
   del prefijo; y con la comparacion al reves no cierra ninguno de los tres
   casos del `Ordering`.
   =========================================================================== -/

namespace ORD
open mini_stf
open Std.Tactic
open ST3 JS NP NP2 NP3 NP4 VC VI HC

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   El orden.
   ==================================================================== -/

/-- Los bytes de una raiz, como lista de naturales. -/
def bytes (a : tipos.H256) : List Nat := a.val.map (·.val)

/-- `a < b`: orden lexicografico de los bytes. Es el `<` de Lean sobre
    listas, no una definicion nuestra. -/
def Menor (a b : tipos.H256) : Prop := bytes a < bytes b

/-- `a ≤ b` en el mismo orden: `b` no es menor que `a`. -/
def MenorIgual (a b : tipos.H256) : Prop := ¬ Menor b a

theorem menorIgual_trans {a b c : tipos.H256}
    (h1 : MenorIgual a b) (h2 : MenorIgual b c) : MenorIgual a c := by
  unfold MenorIgual Menor at *
  exact List.le_trans (α := Nat) (l₁ := bytes a) (l₂ := bytes b) (l₃ := bytes c) h1 h2

theorem menorIgual_of_menor {a b : tipos.H256} (h : Menor a b) : MenorIgual a b := by
  unfold MenorIgual Menor at *
  exact List.le_of_lt (α := Nat) h

/-- La comparacion traducida de dos listas de bytes da `Less` exactamente
    cuando la primera es menor en el orden lexicografico. -/
theorem cmp_listas_u8_menor (a b : List Std.U8) (o : core.cmp.Ordering)
    (h : core.Array.Insts.CoreCmpOrd.cmp_listas core.U8.Insts.CoreCmpOrd a b = ok o) :
    o = core.cmp.Ordering.Less ↔ a.map (·.val) < b.map (·.val) := by
  induction a generalizing b o with
  | nil =>
    cases b with
    | nil =>
      simp [core.Array.Insts.CoreCmpOrd.cmp_listas] at h
      subst h; simp
    | cons y ys =>
      simp [core.Array.Insts.CoreCmpOrd.cmp_listas] at h
      subst h; simp
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [core.Array.Insts.CoreCmpOrd.cmp_listas] at h
      subst h; simp
    | cons y ys =>
      simp only [core.Array.Insts.CoreCmpOrd.cmp_listas, core.U8.Insts.CoreCmpOrd,
        core.mkUOrd] at h
      simp only [List.map_cons, List.cons_lt_cons_iff]
      cases hc : compare x.val y.val <;> simp [hc] at h
      · subst h
        have := Nat.compare_eq_lt.mp hc
        simp [this]
      · have he := Nat.compare_eq_eq.mp hc
        rw [ih ys o h]
        simp [he]
      · subst h
        have := Nat.compare_eq_gt.mp hc
        simp
        omega

/- ====================================================================
   Listas: ordenada hasta una posicion, y el intercambio de dos vecinos.
   ==================================================================== -/

/-- Las primeras `n` posiciones de `l` estan en orden. -/
def OrdHasta (l : List tipos.H256) (n : Nat) : Prop :=
  ∀ p q a b, p < q → q < n → l[p]? = some a → l[q]? = some b → MenorIgual a b

theorem ordHasta_pairwise (l : List tipos.H256) (h : OrdHasta l l.length) :
    l.Pairwise MenorIgual := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h i j _ _ hij hj (by simp [hi]) (by simp [hj])

/-- Intercambiar dos vecinos da una permutacion. -/
theorem intercambio_perm {α : Type} (l : List α) (k : Nat) (a b : α)
    (ha : l[k]? = some a) (hb : l[k + 1]? = some b) :
    ((l.set k b).set (k + 1) a).Perm l := by
  induction l generalizing k with
  | nil => simp at ha
  | cons x xs ih =>
    cases k with
    | zero =>
      cases xs with
      | nil => simp at hb
      | cons y ys =>
        simp at ha hb
        subst ha hb
        simp
        exact List.Perm.swap _ _ _
    | succ k =>
      simp at ha hb
      simp
      exact ih k ha hb

/- ====================================================================
   El invariante del lazo interno, sobre listas.

   `burbujear(v, i)` baja el elemento de la posicion `i` hasta su lugar.
   En cada vuelta ese elemento esta en la posicion `j`. Lo que vale:

   - sacando la posicion `j`, las primeras `i + 1` estan en orden;
   - el de la posicion `j` es menor estricto que todos los que ya paso;
   - si el lazo freno (`seguir = false`), es mayor o igual que todos los
     de su izquierda.
   ==================================================================== -/

def InvB (l0 : List tipos.H256) (i : Nat) (l : List tipos.H256) (j : Nat)
    (seguir : Bool) : Prop :=
  l.length = l0.length ∧ l.Perm l0 ∧ j ≤ i ∧ i < l.length ∧
  (∀ p q a b, p < q → q ≤ i → p ≠ j → q ≠ j →
     l[p]? = some a → l[q]? = some b → MenorIgual a b) ∧
  (∀ q a b, j < q → q ≤ i → l[j]? = some a → l[q]? = some b → Menor a b) ∧
  (seguir = false → ∀ p a b, p < j → l[p]? = some a → l[j]? = some b → MenorIgual a b)

theorem invB_inicial (l0 : List tipos.H256) (i : Nat) (hi : i < l0.length)
    (ho : OrdHasta l0 i) : InvB l0 i l0 i true := by
  refine ⟨rfl, List.Perm.refl _, Nat.le_refl _, hi, ?_, ?_, ?_⟩
  · intro p q a b hpq hq hp hqi ha hb
    exact ho p q a b hpq (by omega) ha hb
  · intro q a b h1 h2
    omega
  · intro h
    cases h

theorem invB_intercambio (l0 l : List tipos.H256) (i j : Nat) (a b : tipos.H256)
    (hinv : InvB l0 i l j true) (hj : 0 < j)
    (ha : l[j - 1]? = some a) (hb : l[j]? = some b) (hm : Menor b a) :
    InvB l0 i ((l.set (j - 1) b).set j a) (j - 1) true := by
  obtain ⟨hlen, hperm, hji, hil, h4, h5, -⟩ := hinv
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  refine ⟨by simp [hlen], (intercambio_perm l k a b ha hb).trans hperm, by omega,
    by simp; omega, ?_, ?_, ?_⟩
  · intro p q x y hpq hq hp hqk hx hy
    simp only [List.getElem?_set] at hx hy
    by_cases hp1 : p = k + 1
    · -- `p` es donde quedo `a`, que venia de la posicion `k`.
      subst hp1
      have hqne : k ≠ q := by omega
      have hqne2 : k + 1 ≠ q := by omega
      simp [hqne, hqne2] at hy
      have hx' : x = a := by
        have : k + 1 < l.length := by omega
        simp [this] at hx
        exact hx.symm
      subst hx'
      exact h4 k q x y (by omega) hq (by omega) (by omega) ha hy
    · by_cases hq1 : q = k + 1
      · subst hq1
        have hpne : k ≠ p := by omega
        have hpne2 : k + 1 ≠ p := by omega
        simp [hpne, hpne2] at hx
        have hy' : y = a := by
          have : k + 1 < l.length := by omega
          simp [this] at hy
          exact hy.symm
        subst hy'
        exact h4 p k x y (by omega) (by omega) (by omega) (by omega) hx ha
      · have e1 : k ≠ p := by omega
        have e2 : k + 1 ≠ p := by omega
        have e3 : k ≠ q := by omega
        have e4 : k + 1 ≠ q := by omega
        simp [e1, e2] at hx
        simp [e3, e4] at hy
        exact h4 p q x y hpq hq (by omega) (by omega) hx hy
  · intro q x y hkq hq hx hy
    simp only [List.getElem?_set] at hx hy
    have hx' : x = b := by
      have h1 : k < l.length := by omega
      simp [h1] at hx
      exact hx.symm
    subst hx'
    by_cases hq1 : q = k + 1
    · subst hq1
      have hy' : y = a := by
        have : k + 1 < l.length := by omega
        simp [this] at hy
        exact hy.symm
      subst hy'
      exact hm
    · have e3 : k ≠ q := by omega
      have e4 : k + 1 ≠ q := by omega
      simp [e3, e4] at hy
      exact h5 q x y (by omega) hq hb hy
  · intro h
    cases h

theorem invB_frena (l0 l : List tipos.H256) (i j : Nat) (a b : tipos.H256)
    (hinv : InvB l0 i l j true) (hj : 0 < j)
    (ha : l[j - 1]? = some a) (hb : l[j]? = some b) (hm : ¬ Menor b a) :
    InvB l0 i l j false := by
  obtain ⟨hlen, hperm, hji, hil, h4, h5, -⟩ := hinv
  refine ⟨hlen, hperm, hji, hil, h4, h5, ?_⟩
  intro _ p x y hp hx hy
  have hy' : y = b := by rw [hb] at hy; exact (Option.some.inj hy).symm
  subst hy'
  by_cases hp1 : p = j - 1
  · subst hp1
    have hx' : x = a := by rw [ha] at hx; exact (Option.some.inj hx).symm
    subst hx'
    exact hm
  · exact menorIgual_trans
      (h4 p (j - 1) x a (by omega) (by omega) (by omega) (by omega) hx ha) hm

theorem invB_salida (l0 l : List tipos.H256) (i j : Nat) (seguir : Bool)
    (hinv : InvB l0 i l j seguir) (hfin : seguir = false ∨ j = 0) :
    OrdHasta l (i + 1) ∧ l.Perm l0 ∧ l.length = l0.length := by
  obtain ⟨hlen, hperm, hji, hil, h4, h5, h6⟩ := hinv
  refine ⟨?_, hperm, hlen⟩
  intro p q a b hpq hq ha hb
  by_cases hpj : p = j
  · subst hpj
    exact menorIgual_of_menor (h5 q a b hpq (by omega) ha hb)
  · by_cases hqj : q = j
    · subst hqj
      rcases hfin with hs | h0
      · exact h6 hs p a b hpq ha hb
      · omega
    · exact h4 p q a b hpq (by omega) hpj hqj ha hb

/-- Si lo que se leyo de una posicion que existe coincide con cualquier cosa
    que haya ahi, es lo que hay ahi. -/
theorem leido {α : Type} (l : List α) (k : Nat) (r : α) (hk : k < l.length)
    (h : ∀ x, l[k]? = some x → r = x) : l[k]? = some r := by
  have e : l[k]? = some l[k] := by simp [hk]
  rw [h _ e]
  exact e

/- ====================================================================
   Las piezas del codigo, con contenido.
   ==================================================================== -/

section
attribute [local spec] vec_deref_total slice_get_total

/-- `raiz_de(v, i)` devuelve lo que hay en la posicion `i`. -/
theorem raiz_de_contenido (v : alloc.vec.Vec tipos.H256) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.raiz_de v i
    ⦃ ⇓ r => ⌜ ∀ x, v.val[i.val]? = some x → r = x ⌝ ⦄ := by
  unfold mapa.raiz_de
  hax_mvcgen
  all_goals simp_all

/-- `clave(i)` devuelve la clave de la posicion `i`. -/
theorem clave_contenido (m : mapa.MapaVotos) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.clave m i
    ⦃ ⇓ r => ⌜ ∀ x, m.claves.val[i.val]? = some x → r = x ⌝ ⦄ := by
  unfold mapa.MapaVotos.clave
  hax_mvcgen
  all_goals simp_all
end

/-- `<` sobre `H256` devuelve `true` exactamente cuando el primero es menor
    en el orden lexicografico de los bytes. -/
theorem lt_default_orden (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 a b
    ⦃ ⇓ r => ⌜ r = true ↔ Menor a b ⌝ ⦄ := by
  obtain ⟨o, ho⟩ := h256_cmp_devuelve a b
  have hm := cmp_listas_u8_menor a.val b.val o (by
    unfold tipos.H256.Insts.CoreCmpOrd.cmp core.Array.Insts.CoreCmpOrd.cmp at ho
    exact ho)
  refine triple_total_of ?_
  unfold core.cmp.PartialOrd.lt.default
  show ∃ r, (do
      let o ← tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp a b
      _) = ok r ∧ _
  unfold tipos.H256.Insts.CoreCmpPartialOrdH256.partial_cmp
  rw [ho]
  cases o <;> refine ⟨_, rfl, ?_⟩ <;> simpa [Menor, bytes] using hm

/-- `get_mut` sobre una posicion que existe: devuelve `Some`, y escribir por
    la referencia es `set`. -/
theorem slice_get_mut_contenido {T : Type} (s : Slice T) (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ r => ⌜ i.val < s.val.length →
        (∃ y, r.1 = core.option.Option.Some y) ∧
        ∀ x, (r.2 (core.option.Option.Some x)).val = s.val.set i.val x ⌝ ⦄ := by
  refine triple_total_of ?_
  simp [core.slice.Slice.get_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length]
  by_cases h : i.val < s.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize, Slice.set, Slice.setAtNat]
  · simp [h]

section
attribute [local spec] raiz_de_contenido lt_default_orden vec_deref_mut_total
  slice_get_mut_contenido

theorem burbujear_loop_ordena (v0 : alloc.vec.Vec tipos.H256) (i : Std.Usize)
    (hi : i.val < v0.val.length) (ho : OrdHasta v0.val i.val) :
    ⦃ ⌜ True ⌝ ⦄ mapa.burbujear_loop v0 i true
    ⦃ ⇓ r => ⌜ OrdHasta r.val (i.val + 1) ∧ r.val.Perm v0.val ∧
               r.val.length = v0.val.length ⌝ ⦄ := by
  unfold mapa.burbujear_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (alloc.vec.Vec tipos.H256) × Std.Usize × Bool =>
       InvB v0.val i.val x.1.val x.2.1.val x.2.2)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => 2 * x.2.1.val + (if x.2.2 then 1 else 0))
  · exact Nat.lt_wfRel.wf
  · exact invB_inicial v0.val i.val hi ho
  · intro x hinv
    obtain ⟨v, j, seguir⟩ := x
    simp only at hinv
    have hji : j.val ≤ i.val := hinv.2.2.1
    have hil : i.val < v.val.length := hinv.2.2.2.1
    unfold mapa.burbujear_loop.body
    hax_mvcgen
    -- 1 y 2. El primer `get_mut` no puede dar `None`: la posicion existe.
    · exfalso
      rename_i hs hj jm hjm h1j a ha b hb lt hlt hltm d hd g hg hx1 d2 hd2 g2 hg2 hx2
      obtain ⟨⟨y, hy⟩, -⟩ := hg (by rw [hd.1]; scalar_tac)
      rw [hy] at hx1
      simp at hx1
    · exfalso
      rename_i hs hj jm hjm h1j a ha b hb lt hlt hltm d hd g hg hx1 d2 hd2 g2 hg2 c2 hx2
      obtain ⟨⟨y, hy⟩, -⟩ := hg (by rw [hd.1]; scalar_tac)
      rw [hy] at hx1
      simp at hx1
    -- 3. El segundo tampoco: el primero no cambio el largo.
    · exfalso
      rename_i hs hj jm hjm h1j a ha b hb lt hlt hltm d hd g hg c1 hx1 d2 hd2 g2 hg2 hx2
      have hg' := (hg (by rw [hd.1]; scalar_tac)).2
      obtain ⟨⟨y, hy⟩, -⟩ := hg2 (by
        rw [hd2.1, hd.2, hg', List.length_set, hd.1]; scalar_tac)
      rw [hy] at hx2
      simp at hx2
    -- 4. El intercambio.
    · rename_i hs hj jm hjm h1j a ha b hb lt hlt hltm d hd g hg c1 hx1 d2 hd2 g2 hg2 c2 hx2
      subst hs
      have hj0 : 0 < j.val := by scalar_tac
      have hjm' : jm.val = j.val - 1 := by scalar_tac
      have ea := leido v.val (j.val - 1) a (by omega) (by rw [← hjm']; exact ha)
      have eb := leido v.val j.val b (by omega) hb
      have hstep := invB_intercambio v0.val v.val i.val j.val a b hinv hj0 ea eb
        (hltm.mp hlt)
      have hg' := (hg (by rw [hd.1]; scalar_tac)).2
      have e0 : d2.1.val = v.val.set (j.val - 1) b := by
        rw [hd2.1, hd.2, hg', hd.1, hjm']
      have hg2' := (hg2 (by rw [e0, List.length_set]; omega)).2
      have e1 : (d2.2 (g2.2 (core.option.Option.Some a))).val =
          (v.val.set (j.val - 1) b).set j.val a := by
        rw [hd2.2, hg2', e0]
      refine ⟨?_, Or.inl ?_⟩
      · rw [e1, hjm']
        exact hstep
      · simp [hjm']
        omega
    -- 5. No es menor que el de la izquierda: frena.
    · rename_i hs hj jm hjm h1j a ha b hb lt hlt hltm
      subst hs
      have hj0 : 0 < j.val := by scalar_tac
      have hjm' : jm.val = j.val - 1 := by scalar_tac
      have ea := leido v.val (j.val - 1) a (by omega) (by rw [← hjm']; exact ha)
      have eb := leido v.val j.val b (by omega) hb
      refine ⟨invB_frena v0.val v.val i.val j.val a b hinv hj0 ea eb
        (fun hm => hlt (hltm.mpr hm)), Or.inl ?_⟩
      simp
    -- 6. La resta `j - 1` esta protegida por `j > 0`.
    · exfalso
      scalar_tac
    -- 7. Llego al principio.
    · show OrdHasta v.val (i.val + 1) ∧ v.val.Perm v0.val ∧ v.val.length = v0.val.length
      exact invB_salida _ _ _ _ _ hinv (Or.inr (by scalar_tac))
    -- 8. Habia frenado.
    · show OrdHasta v.val (i.val + 1) ∧ v.val.Perm v0.val ∧ v.val.length = v0.val.length
      exact invB_salida _ _ _ _ _ hinv (Or.inl (by simp_all))
end

/-- `burbujear(v, i)`: si las primeras `i` posiciones estaban en orden,
    quedan en orden las primeras `i + 1`, con los mismos elementos. -/
theorem burbujear_ordena (v : alloc.vec.Vec tipos.H256) (i : Std.Usize)
    (hi : i.val < v.val.length) (ho : OrdHasta v.val i.val) :
    ⦃ ⌜ True ⌝ ⦄ mapa.burbujear v i
    ⦃ ⇓ r => ⌜ OrdHasta r.val (i.val + 1) ∧ r.val.Perm v.val ∧
               r.val.length = v.val.length ⌝ ⦄ :=
  burbujear_loop_ordena v i hi ho

theorem ordHasta_mono {l : List tipos.H256} {n m : Nat} (h : OrdHasta l n)
    (hm : m ≤ n) : OrdHasta l m := by
  intro p q a b hpq hq ha hb
  exact h p q a b hpq (by omega) ha hb

/-- Pasado el final de la lista no hay nada que ordenar. -/
theorem ordHasta_largo {l : List tipos.H256} {n : Nat} (h : OrdHasta l n)
    (hn : l.length ≤ n) : OrdHasta l l.length :=
  ordHasta_mono h hn

/-- `push` con contenido. -/
theorem push_contenido {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.push v x
    ⦃ ⇓ r => ⌜ r.val = v.val ++ [x] ⌝ ⦄ := by
  have hle : (v.val ++ [x]).length ≤ Usize.max := by simp; omega
  refine triple_total_of ⟨⟨v.val ++ [x], hle⟩, ?_, rfl⟩
  simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push]
  rw [dif_pos hle]
  rfl

section
attribute [local spec] clave_contenido push_contenido burbujear_ordena

/-- El loop que copia las claves las copia en orden, todas. -/
theorem claves_loop0_copia (n : Std.Usize) (c : alloc.vec.Vec tipos.H256)
    (vs : alloc.vec.Vec (alloc.vec.Vec Bool)) (s0 : alloc.vec.Vec tipos.H256)
    (hcap : s0.val.length + n.val ≤ Usize.max) (hn : n.val ≤ c.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.claves_ordenadas_loop0 { start := 0#usize, «end» := n } c vs s0
    ⦃ ⇓ r => ⌜ r.val = s0.val ++ c.val.take n.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.claves_ordenadas_loop0
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.val = s0.val ++ c.val.take x.1.start.val)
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
    · rw [hlen]
      simp
      omega
    -- 2. Se copio la clave de la posicion `desde`.
    · rename_i hlt s hs r hr w hw
      have e := leido c.val desde.val r (by omega) hr
      refine ⟨⟨trivial, by omega, ?_⟩, Or.inl (by omega)⟩
      rw [hw, hlen, hs, List.take_add_one, e]
      simp
    -- 3. Se termino el rango.
    · show v.val = s0.val ++ c.val.take hasta.val
      have e : desde.val = hasta.val := by omega
      rw [hlen, e]

/-- El loop del ordenamiento por insercion. -/
theorem claves_loop1_ordena (d n : Std.Usize) (s0 : alloc.vec.Vec tipos.H256)
    (hn : n.val = s0.val.length) (ho : OrdHasta s0.val d.val) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.claves_ordenadas_loop1 { start := d, «end» := n } s0
    ⦃ ⇓ r => ⌜ OrdHasta r.val r.val.length ∧ r.val.Perm s0.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.claves_ordenadas_loop1
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × (alloc.vec.Vec tipos.H256) =>
       x.1.«end» = n ∧ OrdHasta x.2.val x.1.start.val ∧ x.2.val.Perm s0.val ∧
       x.2.val.length = s0.val.length)
    (γ := Nat) (rel := (· < ·))
    (termination := fun x => x.1.«end».val - x.1.start.val)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, ho, List.Perm.refl _, rfl⟩
  · intro x hinv
    obtain ⟨iter, v⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hord, hperm, hlen⟩ := hinv
    simp only at hend hord hperm hlen
    subst hend
    unfold mapa.MapaVotos.claves_ordenadas_loop1.body
    hax_mvcgen
    -- 1. `burbujear` recibe una posicion que existe.
    · omega
    -- 2. Una vuelta: el prefijo ordenado crece en uno.
    · rename_i hlt s hs r hr
      obtain ⟨h1, h2, h3⟩ := hr
      exact ⟨⟨trivial, by rw [hs]; exact h1, h2.trans hperm, by omega⟩,
        Or.inl (by omega)⟩
    -- 3. Se termino el rango: el prefijo ordenado es la lista entera.
    · show OrdHasta v.val v.val.length ∧ v.val.Perm s0.val
      exact ⟨ordHasta_largo hord (by omega), hperm⟩
end

section
attribute [local spec] vec_new_total vec_len_total claves_loop0_copia
  claves_loop1_ordena

theorem claves_ordenadas_ordena_spec (m : mapa.MapaVotos) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.claves_ordenadas m
    ⦃ ⇓ r => ⌜ r.val.Pairwise MenorIgual ∧ r.val.Perm m.claves.val ⌝ ⦄ := by
  unfold mapa.MapaVotos.claves_ordenadas
  hax_mvcgen
  -- 1 y 2. La copia tiene lugar y recorre todas las claves.
  · scalar_tac
  · omega
  -- 3. La lista copiada es la de las claves; el segundo loop la ordena.
  · rename_i s hs n hn c hc n1 hn1 r hord hperm
    have e : c.val = m.claves.val := by
      rw [hc, List.eq_nil_of_length_eq_zero hs, hn]
      simp
    exact ⟨ordHasta_pairwise _ hord, by rw [← e]; exact hperm⟩
  -- 4. El rango del segundo loop llega hasta el final.
  · assumption
  -- 5. Una sola posicion ya esta en orden.
  · intro p q a b hpq hq
    exfalso
    scalar_tac
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- `claves_ordenadas` ordena: lo que devuelve esta en orden lexicografico
    de bytes, y son las mismas raices que habia, con sus repeticiones. -/
theorem claves_ordenadas_ordena (m : mapa.MapaVotos)
    (r : alloc.vec.Vec tipos.H256)
    (h : mapa.MapaVotos.claves_ordenadas m = ok r) :
    r.val.Pairwise MenorIgual ∧ r.val.Perm m.claves.val := by
  obtain ⟨r', hr', hp⟩ := of_triple_total (claves_ordenadas_ordena_spec m)
  rw [h] at hr'
  cases hr'
  exact hp

/-- Dos raices que no son menores una que la otra son la misma. -/
theorem menorIgual_antisimetrica {a b : tipos.H256}
    (h1 : MenorIgual a b) (h2 : MenorIgual b a) : a = b := by
  unfold MenorIgual Menor at *
  have h1' : @LE.le (List Nat) List.instLE (bytes a) (bytes b) := h1
  have h2' : @LE.le (List Nat) List.instLE (bytes b) (bytes a) := h2
  have hb : bytes a = bytes b := List.le_antisymm h1' h2'
  unfold bytes at hb
  apply Subtype.ext
  exact List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) hb

/-- El resultado no depende del orden en que estaban las claves: dos mapas
    con las mismas raices dan la misma lista. Es para lo que esta el
    ordenamiento. -/
theorem claves_ordenadas_canonica (m1 m2 : mapa.MapaVotos)
    (r1 r2 : alloc.vec.Vec tipos.H256)
    (hp : m1.claves.val.Perm m2.claves.val)
    (h1 : mapa.MapaVotos.claves_ordenadas m1 = ok r1)
    (h2 : mapa.MapaVotos.claves_ordenadas m2 = ok r2) :
    r1 = r2 := by
  obtain ⟨o1, p1⟩ := claves_ordenadas_ordena m1 r1 h1
  obtain ⟨o2, p2⟩ := claves_ordenadas_ordena m2 r2 h2
  apply Subtype.ext
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => menorIgual_antisimetrica hab hba) o1 o2
    ((p1.trans hp).trans p2.symm)

/-- La comparacion traducida, como ecuacion: `a < b` da `true` exactamente
    cuando `a` es menor en el orden lexicografico de los bytes. -/
theorem comparacion_es_lexicografica (a b : tipos.H256) (r : Bool)
    (h : core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 a b
           = ok r) :
    r = true ↔ Menor a b := by
  obtain ⟨r', hr', hp⟩ := of_triple_total (lt_default_orden a b)
  rw [h] at hr'
  cases hr'
  exact hp

/-- Lo que `serialize_justifications` deja en `justifications_roots` esta
    ordenado, y son las raices del mapa. -/
theorem serialize_escribe_ordenado (state state' : tipos.State)
    (m : mapa.MapaVotos) (vc : Std.Usize)
    (h : stf.serialize_justifications state m vc = ok state') :
    state'.justifications_roots.items.val.Pairwise MenorIgual ∧
    state'.justifications_roots.items.val.Perm m.claves.val := by
  unfold stf.serialize_justifications at h
  obtain ⟨jr, hjr, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨_, _, h⟩ := bind_da_ok h
  obtain ⟨r1, hr1, h⟩ := bind_da_ok h
  obtain ⟨sl, hsl, h⟩ := bind_da_ok h
  simp only [RustM.ok.injEq] at h
  subst h
  have e1 := of_triple_mayThrow (ST7.expect_modelo_spec _ r1 _) hsl
  have e2 := of_triple_mayThrow (ST7.try_from_modelo_spec 262144#usize jr) hr1 sl e1
  show sl.items.val.Pairwise MenorIgual ∧ sl.items.val.Perm m.claves.val
  rw [e2]
  exact claves_ordenadas_ordena m jr hjr

/-- Y por eso no depende del orden en que el mapa tenia las raices: dos
    mapas con las mismas raices dejan la misma lista en el estado. Es lo que
    dice el comentario del codigo ("every node produces identical state
    representation"), para este campo. -/
theorem serialize_raices_canonicas (s1 s1' s2 s2' : tipos.State)
    (m1 m2 : mapa.MapaVotos) (vc1 vc2 : Std.Usize)
    (hp : m1.claves.val.Perm m2.claves.val)
    (h1 : stf.serialize_justifications s1 m1 vc1 = ok s1')
    (h2 : stf.serialize_justifications s2 m2 vc2 = ok s2') :
    s1'.justifications_roots.items = s2'.justifications_roots.items := by
  obtain ⟨o1, p1⟩ := serialize_escribe_ordenado s1 s1' m1 vc1 h1
  obtain ⟨o2, p2⟩ := serialize_escribe_ordenado s2 s2' m2 vc2 h2
  apply Subtype.ext
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => menorIgual_antisimetrica hab hba) o1 o2
    ((p1.trans hp).trans p2.symm)

end ORD

/- ===========================================================================
   Teorema 26 — la cota de raices sale de un invariante

   La ausencia de panico de la transicion (teoremas 20, 21 y 23) pedia una
   cosa de cada bloque: que las raices pendientes del estado mas las
   attestations del bloque no pasaran de 262144. Era una cota gruesa -- cada
   attestation agrega a lo sumo una raiz -- y no era un invariante: habia que
   suponerla bloque por bloque. Aca se la reemplaza por lo que de verdad pasa.

   El invariante (`RaicesBuenas`): las raices pendientes del estado no se
   repiten, y todas estan en el historial de hashes. De ahi sale la cota por
   palomar: no hay mas raices pendientes que hashes en el historial, y el
   historial tiene a lo sumo 262144 (teorema 13).

   Por que vale. Al mapa de votos le entran raices por dos lados: las que el
   estado ya tenia (`construir_mapa_de_votos`) y la raiz del target de cada
   voto valido. `is_valid_vote` solo acepta un voto si
   `historical_block_hashes[target.slot] == target.root`, asi que esa raiz
   esta en el historial. Y todo lo que entra, entra por `poner` (las del
   estado) o por `poner_si_falta` (las de los votos), y ninguna de las dos
   repite. `sin`, `filtrado` y `try_finalize` solo sacan. Al final
   `serialize_justifications` escribe en el estado exactamente las claves del
   mapa: eso es el teorema 25, y por eso este lo necesitaba.

   Que se prueba:

   - `h256_eq_iff`: la igualdad traducida de `H256` es la igualdad, en los
     dos sentidos. El teorema 7 tenia uno; para saber que `poner_si_falta` no
     repite hacia falta el otro (dos raices iguales dan `true`).
   - `poner_si_falta_no_repite`.
   - `state_transition_conserva_raices`: la transicion conserva el
     invariante, acepte o rechace.
   - `alcanzable_raices`: vale en todo estado alcanzable.
   - `raices_pendientes_acotadas`: en todo estado alcanzable hay a lo sumo
     262144 raices pendientes.
   - `process_attestations_devuelve_con_invariante` y
     `state_transition_devuelve_con_invariante`: la ausencia de panico, con
     el invariante en lugar de la cota por bloque.
   - `state_transition_devuelve_desde_genesis`: la transicion no entra en
     panico en ningun estado alcanzable.

   Lo que el resultado final pide: `usize` de 64 bits; que el hash devuelva;
   y UNA cosa del bloque, que su lista de attestations no tenga mas de 4096
   elementos. Eso ultimo es la capacidad del tipo: en Rust el campo de
   `SszList` es privado y `try_from` la chequea, asi que un bloque no puede
   tener mas. La traduccion a Lean no conserva esa garantia (ahi `SszList` es
   una estructura con un campo libre) y por eso hay que pedirla. Hace falta
   para que el contador del lazo de attestations no desborde.

   Como. Mismo molde que el teorema 17, que llevo "las listas de votos son
   cortas" por todo el lazo de attestations: un spec parcial por funcion del
   mapa, con la propiedad cuantificada ("para todo `h`, si era buena en `h`
   sigue siendo"), y al final `total_con` para juntarlo con la terminacion.
   Los lazos de `sin` y `filtrado` dicen que lo que agregan es una SUBLISTA
   de las claves originales, que es lo que conserva "no se repiten".

   Controles negativos, en la bitacora: sin saber que el target de un voto
   valido esta en el historial, el lazo de attestations no cierra; y sin
   saber que la busqueda que no encuentra la clave es porque no esta,
   `poner_si_falta` queda con `k ∉ claves` abierta.
   =========================================================================== -/

namespace RZ
open mini_stf
open Std.Tactic
open ST3 ST7 JS NP NP2 NP3 NP4 NP5 NP6 NP7 NP8 RV GEN MV VC VI HC ORD

set_option mvcgen.warning false
set_option maxHeartbeats 8000000

/- ====================================================================
   La propiedad, y lo que se necesita de las listas.
   ==================================================================== -/

/-- Las claves del mapa no se repiten y todas estan en `h`. -/
def Buenas (h : List tipos.H256) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.Nodup ∧ ∀ r ∈ m.claves.val, r ∈ h

/-- Palomar: claves distintas, todas dentro de `h`, no pueden ser mas que
    los elementos de `h`. -/
theorem buenas_cota {h : List tipos.H256} {m : mapa.MapaVotos}
    (hb : Buenas h m) : m.claves.val.length ≤ h.length :=
  (List.Nodup.subperm hb.1 (fun r hr => hb.2 r hr)).length_le

theorem buenas_sublista {h : List tipos.H256} {m m' : mapa.MapaVotos}
    (hb : Buenas h m) (hs : m'.claves.val.Sublist m.claves.val) : Buenas h m' :=
  ⟨hb.1.sublist hs, fun r hr => hb.2 r (hs.subset hr)⟩

theorem buenas_vacio (h : List tipos.H256) (m : mapa.MapaVotos)
    (e : m.claves.val = []) : Buenas h m := by
  unfold Buenas
  rw [e]
  simp

theorem buenas_push {h : List tipos.H256} {m : mapa.MapaVotos}
    (cl' : alloc.vec.Vec tipos.H256) (vl' : alloc.vec.Vec (alloc.vec.Vec Bool))
    (k : tipos.H256) (hb : Buenas h m) (hk : k ∉ m.claves.val) (hkh : k ∈ h)
    (e : cl'.val = m.claves.val ++ [k]) :
    Buenas h { claves := cl', valores := vl' } := by
  unfold Buenas
  simp only
  rw [e]
  refine ⟨?_, ?_⟩
  · simp only [List.nodup_append, hb.1, List.nodup_singleton, true_and]
    intro a ha b hb' hab
    simp at hb'
    subst hb'
    subst hab
    exact hk ha
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h1
    · exact hb.2 r h1
    · simp at h1
      rw [h1]
      exact hkh

/- ====================================================================
   La igualdad traducida, del otro lado: dos raices iguales dan `true`.
   ==================================================================== -/

theorem array_eq_loop_refl_spec (a b : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreCmpPartialEqArray.eq_loop
      core.U8.Insts.CoreCmpPartialEqU8 a b 0#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ a = b → r = true ⌝) ⦄ := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  apply Aeneas.Std.loop_spec
    (inv := fun _ : Std.Usize => True)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · trivial
  · intro i hinv
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    simp only [core.U8.Insts.CoreCmpPartialEqU8]
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- un byte distinto: no eran iguales.
    · rename_i hlt ra hra rb hrb hne
      simp only [PostCond.okAssertion]
      intro e
      subst e
      obtain ⟨_, rfl⟩ := hra
      obtain ⟨_, rfl⟩ := hrb
      simp at hne
    -- se recorrieron los 32 bytes: devuelve `true`.
    · simp [PostCond.okAssertion]

/-- Dos raices iguales dan `true` en la igualdad traducida. -/
theorem h256_eq_refl_spec (a b : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ tipos.H256.Insts.CoreCmpPartialEqH256.eq a b
    ⦃ PostCond.mayThrow (fun r => ⌜ a = b → r = true ⌝) ⦄ := by
  unfold tipos.H256.Insts.CoreCmpPartialEqH256.eq
  exact array_eq_loop_refl_spec a b

/-- Si `clave_es` dice que si, la clave de esa posicion es la buscada. -/
theorem clave_es_esta (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256)
    (h : mapa.MapaVotos.clave_es m p k = ok true) :
    m.claves.val[p.val]? = some k := by
  rw [NP4.clave_es_eq] at h
  cases hc : m.claves.val[p.val]? with
  | none =>
    rw [hc] at h
    have h' : (ok false : RustM Bool) = ok true := h
    simp at h'
  | some c =>
    rw [hc] at h
    have h' : tipos.H256.Insts.CoreCmpPartialEqH256.eq c k = ok true := h
    rw [ST7.h256_eq_true c k h']

/-- Y si la clave de esa posicion es la buscada, `clave_es` dice que si. -/
theorem clave_es_refl (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256)
    (r : Bool) (hk : m.claves.val[p.val]? = some k)
    (h : mapa.MapaVotos.clave_es m p k = ok r) : r = true := by
  rw [NP4.clave_es_eq, hk] at h
  have h' : tipos.H256.Insts.CoreCmpPartialEqH256.eq k k = ok r := h
  exact of_triple_mayThrow (RZ.h256_eq_refl_spec k k) h' rfl

/-- `clave_es`, exacta. -/
theorem clave_es_exacta_spec (m : mapa.MapaVotos) (p : Std.Usize) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.clave_es m p k
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true ↔ m.claves.val[p.val]? = some k ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr =>
    ⟨fun h => clave_es_esta m p k (h ▸ hr), fun hk => clave_es_refl m p k r hk hr⟩)

section
attribute [local spec] vec_len_total is_none_spec clave_es_exacta_spec

/-- Si la busqueda lineal no encuentra la clave, es que no esta. -/
theorem posicion_falta_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄
    mapa.MapaVotos.posicion_loop m k 0#usize core.option.Option.None
    ⦃ PostCond.mayThrow (fun r => ⌜ r = none → k ∉ m.claves.val ⌝) ⦄ := by
  unfold mapa.MapaVotos.posicion_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Std.Usize × (core.option.Option Std.Usize) =>
       x.2 = none → ∀ p c, p < x.1.val → m.claves.val[p]? = some c → c ≠ k)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro _ p c hp
    simp at hp
  · intro x hinv
    obtain ⟨i, enc⟩ := x
    simp only at hinv
    unfold mapa.MapaVotos.posicion_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. La clave de la posicion `i` no es la buscada.
    · rename_i b hbt hb n hlt hn b1 hb1 hbf i2 hi2
      intro he p c hp hc
      by_cases hpi : p < i.val
      · exact hinv he p c hpi hc
      · have e : p = i.val := by scalar_tac
        subst e
        intro hck
        subst hck
        exact hbf (hb1.mpr hc)
    -- 2. Se recorrio todo sin encontrarla.
    · rename_i b hbt hb n hge hn
      show enc = none → k ∉ m.claves.val
      intro he hmem
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hmem
      have hpl : p < m.claves.val.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hp
        cases hp
      exact hinv he p k (by scalar_tac) hp rfl
    -- 3. Corto porque ya la habia encontrado: no hay nada que probar.
    · rename_i b hbf hb
      show enc = none → k ∉ m.claves.val
      intro he
      exact absurd (hb.mpr he) hbf
end

section
attribute [local spec] posicion_falta_spec MV.push_largo_spec vec_len_total

/-- `poner_si_falta` conserva la propiedad si la clave que agrega esta en
    `h`: la agrega solo si no estaba. -/
theorem poner_si_falta_buenas_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner_si_falta m k v
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ h, Buenas h m → k ∈ h → Buenas h r.2 ⌝) ⦄ := by
  unfold mapa.MapaVotos.poner_si_falta
  hax_mvcgen
  -- no estaba: se agrega al final, y no repite.
  · exact buenas_push _ _ k (by assumption) (by assumption) (by assumption)
      (by assumption)
  -- ya estaba: no se toca.
  · assumption
end

section
attribute [local spec] posicion_falta_spec MV.push_largo_spec
  vec_deref_mut_total MV.slice_get_mut_contenido_spec

/-- `poner` conserva la propiedad si la clave esta en `h`: la agrega solo si
    no estaba, y si estaba le cambia los votos y nada mas. -/
theorem poner_buenas_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.poner m k v
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ h, Buenas h m → k ∈ h → Buenas h r ⌝) ⦄ := by
  unfold mapa.MapaVotos.poner
  hax_mvcgen
  -- no estaba: se agrega al final, y no repite.
  · exact buenas_push _ _ k (by assumption) (by assumption) (by assumption)
      (by assumption)
  -- estaba: las claves quedan como estaban.
  · exact (by assumption : Buenas _ m)
  · exact (by assumption : Buenas _ m)
end

section
attribute [local spec] vec_deref_mut_total MV.slice_get_mut_contenido_spec

/-- `votar` no toca las claves. -/
theorem votar_buenas_spec (m : mapa.MapaVotos) (p j : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.votar m p j
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ h, Buenas h m → Buenas h r ⌝) ⦄ := by
  unfold mapa.MapaVotos.votar
  hax_mvcgen
  all_goals exact (by assumption : Buenas _ m)
end

section
attribute [local spec] MV.bit_en_trivial_spec votar_buenas_spec

theorem marcar_votos_loop_buenas_spec (it : core.ops.range.Range Std.Usize)
    (m0 : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos_loop it m0 p atts idx
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ h, Buenas h m0 → Buenas h r ⌝) ⦄ := by
  unfold stf.marcar_votos_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       ∀ h, Buenas h m0 → Buenas h x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · intro h hb
    exact hb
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
    intro h hh
    exact hr h (hinv h hh)
end

section
attribute [local spec] MV.bits_largo_trivial_spec marcar_votos_loop_buenas_spec

/-- `marcar_votos` no toca las claves. -/
theorem marcar_votos_buenas_spec (m : mapa.MapaVotos) (p : Std.Usize)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (idx : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.marcar_votos m p atts idx
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ h, Buenas h m → Buenas h r ⌝) ⦄ := by
  unfold stf.marcar_votos
  hax_mvcgen
end

section
attribute [local spec] ORD.clave_contenido ne_default_total MV.push_largo_spec
  tomar_votos_total

/-- El loop de `sin` agrega claves de la lista original, en su orden y a lo
    sumo una vez cada una. -/
theorem sin_loop_claves_spec (it : core.ops.range.Range Std.Usize)
    (s : mapa.MapaVotos) (k : tipos.H256) (m0 : mapa.MapaVotos)
    (hb : it.«end».val ≤ s.claves.val.length) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin_loop it s k m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∃ l, r.claves.val = m0.claves.val ++ l ∧ l.Sublist s.claves.val ⌝) ⦄ := by
  unfold mapa.MapaVotos.sin_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = it.«end» ∧ x.2.1.claves = s.claves ∧
       ∃ l, x.2.2.claves.val = m0.claves.val ++ l ∧
            l.Sublist (s.claves.val.take x.1.start.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, rfl, [], by simp, List.nil_sublist _⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hcl, l, hl, hsub⟩ := hinv
    simp only at hend hcl hl hsub
    subst hend
    unfold mapa.MapaVotos.sin_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    -- 1. La clave de la posicion `desde` se agrega.
    · rename_i hlt j hj c hc b hbt cl2 hcl2 tv htv vl2 hvl2
      rw [hcl] at hc
      have e := leido s.claves.val desde.val c (by omega) hc
      refine ⟨trivial, htv.1.trans hcl, l ++ [c], ?_, ?_⟩
      · show cl2.val = m0.claves.val ++ (l ++ [c])
        rw [hcl2, hl, List.append_assoc]
      · show (l ++ [c]).Sublist (s.claves.val.take j.val)
        rw [hj, List.take_add_one, e]
        exact hsub.append (List.Sublist.refl _)
    -- 2. Es la que se saca: no se agrega nada.
    · rename_i hlt j hj c hc b hbf
      refine ⟨trivial, hcl, l, hl, ?_⟩
      show l.Sublist (s.claves.val.take j.val)
      rw [hj, List.take_add_one]
      exact hsub.trans (List.sublist_append_left _ _)
    -- 3. Se termino el rango.
    · show ∃ l, m.claves.val = m0.claves.val ++ l ∧ l.Sublist s.claves.val
      exact ⟨l, hl, hsub.trans (List.take_sublist _ _)⟩
end

/-- Lo que dejan los loops de `sin` y de `filtrado` cuando arrancan de un
    mapa vacio: una sublista de las claves que habia. -/
theorem buenas_de_loop {h : List tipos.H256} {m n r : mapa.MapaVotos}
    (hb : Buenas h m) (hn : n.claves.val = [])
    (hr : ∃ l, r.claves.val = n.claves.val ++ l ∧ l.Sublist m.claves.val) :
    Buenas h r := by
  obtain ⟨l, hl, hs⟩ := hr
  rw [hn, List.nil_append] at hl
  exact buenas_sublista hb (by rw [hl]; exact hs)

theorem nuevo_claves_spec :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.nuevo
    ⦃ PostCond.mayThrow (fun r => ⌜ r.claves.val = [] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold mapa.MapaVotos.nuevo at hr
    simp [alloc.vec.Vec.new, rust_primitives.sequence.seq_empty] at hr
    subst hr
    rfl)

section
attribute [local spec] nuevo_claves_spec vec_len_total sin_loop_claves_spec

/-- `sin` deja una sublista de las claves. -/
theorem sin_buenas_spec (m : mapa.MapaVotos) (k : tipos.H256) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.sin m k
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ h, Buenas h m → Buenas h r ⌝) ⦄ := by
  unfold mapa.MapaVotos.sin
  hax_mvcgen
  · exact buenas_de_loop (by assumption) (by assumption) (by assumption)
  · omega
end

section
attribute [local spec] MV.bandera_spec ORD.clave_contenido MV.push_largo_spec
  tomar_votos_total

theorem filtrado_loop_claves_spec (it : core.ops.range.Range Std.Usize)
    (s : mapa.MapaVotos) (cons : Slice Bool) (m0 : mapa.MapaVotos)
    (hb : it.«end».val ≤ s.claves.val.length) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado_loop it s cons m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∃ l, r.claves.val = m0.claves.val ++ l ∧ l.Sublist s.claves.val ⌝) ⦄ := by
  unfold mapa.MapaVotos.filtrado_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos × mapa.MapaVotos =>
       x.1.«end» = it.«end» ∧ x.2.1.claves = s.claves ∧
       ∃ l, x.2.2.claves.val = m0.claves.val ++ l ∧
            l.Sublist (s.claves.val.take x.1.start.val))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, rfl, [], by simp, List.nil_sublist _⟩
  · intro x hinv
    obtain ⟨iter, s1, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hcl, l, hl, hsub⟩ := hinv
    simp only at hend hcl hl hsub
    subst hend
    unfold mapa.MapaVotos.filtrado_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | (simp [PostCond.mayThrow]; done)
    -- 1. La posicion esta marcada: su clave se agrega.
    · rename_i hlt j hj b hbt c hc cl2 hcl2 tv htv vl2 hvl2
      rw [hcl] at hc
      have e := leido s.claves.val desde.val c (by omega) hc
      refine ⟨trivial, htv.1.trans hcl, l ++ [c], ?_, ?_⟩
      · show cl2.val = m0.claves.val ++ (l ++ [c])
        rw [hcl2, hl, List.append_assoc]
      · show (l ++ [c]).Sublist (s.claves.val.take j.val)
        rw [hj, List.take_add_one, e]
        exact hsub.append (List.Sublist.refl _)
    -- 2. No esta marcada.
    · rename_i hlt j hj b hbf
      refine ⟨trivial, hcl, l, hl, ?_⟩
      show l.Sublist (s.claves.val.take j.val)
      rw [hj, List.take_add_one]
      exact hsub.trans (List.sublist_append_left _ _)
    -- 3. Se termino el rango.
    · show ∃ l, m.claves.val = m0.claves.val ++ l ∧ l.Sublist s.claves.val
      exact ⟨l, hl, hsub.trans (List.take_sublist _ _)⟩
end

section
attribute [local spec] nuevo_claves_spec vec_len_total filtrado_loop_claves_spec

/-- `filtrado` deja una sublista de las claves. -/
theorem filtrado_buenas_spec (m : mapa.MapaVotos) (cons : Slice Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.filtrado m cons
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ h, Buenas h m → Buenas h r ⌝) ⦄ := by
  unfold mapa.MapaVotos.filtrado
  hax_mvcgen
  · exact buenas_de_loop (by assumption) (by assumption) (by assumption)
  · omega
end

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_buenas_spec MV.shift_trivial_spec

theorem try_finalize_claves_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r => ⌜ ∀ h, Buenas h j → Buenas h r.2 ⌝) ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
  all_goals assumption
end

section
attribute [local spec] hay_slot_spec inc_fin_spec vec_new_spec largo_spec
  tf_loop_spec vec_deref_spec filtrado_spec shift_trivial_spec

theorem try_finalize_raices_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.1.justifications_roots = state.justifications_roots ⌝) ⦄ := by
  unfold stf.try_finalize
  hax_mvcgen
end

/-- `try_finalize` no toca el historial ni las raices pendientes del estado,
    y al mapa a lo sumo le saca claves. -/
theorem try_finalize_buenas_spec (state : tipos.State)
    (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.1.historical_block_hashes = state.historical_block_hashes ∧
          r.1.justifications_roots = state.justifications_roots ∧
          ∀ h, Buenas h j → Buenas h r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv => by
    obtain ⟨st', j'⟩ := v
    exact ⟨(ST7.try_finalize_adelante state st' source target j j' rts hv).2,
      of_triple_mayThrow (try_finalize_raices_spec state source target j rts) hv,
      of_triple_mayThrow (try_finalize_claves_spec state source target j rts) hv⟩)

/-- Un voto que `is_valid_vote` acepta tiene la raiz de su target entre las
    del historial. -/
theorem is_valid_vote_miembro_spec (st : tipos.State) (d : tipos.AttestationData) :
    ⦃ ⌜ True ⌝ ⦄ stf.is_valid_vote st d
    ⦃ PostCond.mayThrow (fun r => ⌜ r = core.result.Result.Ok true →
        d.target.root ∈ st.historical_block_hashes.items.val ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hok => by
    have h := of_triple_mayThrow (ST7.is_valid_vote_historial_spec st d) hv hok
    unfold ST7.EnElHistorial at h
    exact List.mem_of_getElem? h)

section
attribute [local spec] ssz_get_total

theorem raiz_just_contenido (roots : ssz.SszList tipos.H256 262144#usize)
    (i : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raiz_justificacion_en roots i
    ⦃ ⇓ r => ⌜ ∀ x, roots.items.val[i.val]? = some x → r = x ⌝ ⦄ := by
  unfold stf.raiz_justificacion_en
  hax_mvcgen
  all_goals simp_all
end

section
attribute [local spec] raiz_just_contenido MV.votos_del_segmento_largo_spec
  poner_buenas_spec

theorem construir_mapa_buscando_loop_buenas_spec (it : core.ops.range.Range Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos)
    (hb : it.«end».val ≤ sl2.items.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_buscando_loop it sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ h, (∀ x ∈ sl2.items.val, x ∈ h) → Buenas h m0 → Buenas h r ⌝) ⦄ := by
  unfold stf.construir_mapa_buscando_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = it.«end» ∧
       ∀ h, (∀ x ∈ sl2.items.val, x ∈ h) → Buenas h m0 → Buenas h x.2)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, fun h _ hb0 => hb0⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hinv⟩ := hinv
    simp only at hend hinv
    subst hend
    unfold stf.construir_mapa_buscando_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | assumption
    rename_i hlt s hs r hr v hv p hp
    refine ⟨trivial, ?_⟩
    intro h hall hb0
    exact hp h (hinv h hall hb0)
      (hall r (List.mem_of_getElem? (leido sl2.items.val desde.val r (by omega) hr)))
end

section
attribute [local spec] nuevo_claves_spec ssz_len_total
  construir_mapa_buscando_loop_buenas_spec

/-- El mapa que arma `construir_mapa_buscando` no repite claves, y todas
    son raices pendientes del estado. -/
theorem construir_mapa_buscando_buenas_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_buscando st vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ h, (∀ x ∈ st.justifications_roots.items.val, x ∈ h) → Buenas h r ⌝) ⦄ := by
  unfold stf.construir_mapa_buscando
  hax_mvcgen
  · exact (by assumption : ∀ h, _ → Buenas h _ → Buenas h _) _ (by assumption)
      (buenas_vacio _ _ (by assumption))
  · omega
end

/-- El orden de las raices es transitivo. -/
theorem menor_trans {a b c : tipos.H256} (h1 : ORD.Menor a b) (h2 : ORD.Menor b c) :
    ORD.Menor a c := by
  unfold ORD.Menor at *
  exact List.lt_trans h1 h2

/-- Y ninguna raiz es menor que si misma. -/
theorem menor_irrefl (a : tipos.H256) : ¬ ORD.Menor a a := by
  unfold ORD.Menor
  exact List.lt_irrefl _

/-- Si cada raiz de una lista es menor que la que le sigue, cada una es
    menor que todas las que vienen despues. -/
theorem pairwise_de_cadena : ∀ (l : List tipos.H256),
    (∀ j a b, l[j]? = some a → l[j + 1]? = some b → ORD.Menor a b) →
    l.Pairwise ORD.Menor
  | [] => fun _ => List.Pairwise.nil
  | [_] => fun _ => List.pairwise_singleton _ _
  | a :: b :: t => fun h => by
    have hab : ORD.Menor a b := h 0 a b rfl rfl
    have ht := pairwise_de_cadena (b :: t) (fun j x y hx hy => h (j + 1) x y hx hy)
    refine List.Pairwise.cons ?_ ht
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact menor_trans hab ((List.pairwise_cons.mp ht).1 c hc)

/-- Y entonces ninguna se repite. -/
theorem nodup_de_cadena (l : List tipos.H256)
    (h : ∀ j a b, l[j]? = some a → l[j + 1]? = some b → ORD.Menor a b) : l.Nodup :=
  List.Pairwise.imp (fun hab heq => by subst heq; exact menor_irrefl _ hab)
    (pairwise_de_cadena l h)

section
attribute [local spec] raiz_just_contenido ORD.lt_default_orden ssz_len_total

/-- Si el lazo de `raices_en_orden` termina diciendo que si, cada raiz es
    menor que la que le sigue. -/
theorem raices_en_orden_loop_spec (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raices_en_orden_loop roots true 1#usize
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true →
        ∀ j a b, roots.items.val[j]? = some a → roots.items.val[j + 1]? = some b →
          ORD.Menor a b ⌝) ⦄ := by
  unfold stf.raices_en_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : Bool × Std.Usize => 1 ≤ x.2.val ∧
       (x.1 = true → ∀ j a b, j + 1 < x.2.val → roots.items.val[j]? = some a →
          roots.items.val[j + 1]? = some b → ORD.Menor a b))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨by simp, ?_⟩
    intro _ j a b hj
    simp at hj
  · intro x hinv
    obtain ⟨eo, i⟩ := x
    obtain ⟨h1, hinv⟩ := hinv
    simp only at h1 hinv
    unfold stf.raices_en_orden_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. La raiz `i - 1` es menor que la `i`: un par mas en orden.
    · rename_i heo n hlt hn i2 hi2 h1' ra hra rb hrb bb hb hbt i3 hi3
      refine ⟨by scalar_tac, ?_⟩
      intro j a b hj ha hbj
      by_cases hji : j + 1 < i.val
      · exact hinv heo j a b hji ha hbj
      · have e : j + 1 = i.val := by scalar_tac
        have e2 : i2.val = j := by scalar_tac
        rw [e2] at hra
        rw [← e] at hrb
        rw [hra a ha, hrb b hbj] at hb
        exact hb.mp hbt
    -- 2. No lo es: la bandera se apaga y no hay nada que sostener.
    · scalar_tac
    -- 3. Se recorrieron todas con la bandera prendida.
    · rename_i heo n hge hn
      show true = true → ∀ (j : ℕ) (a b : tipos.H256),
        roots.items.val[j]? = some a → roots.items.val[j + 1]? = some b → ORD.Menor a b
      intro _ j a b ha hb
      have hjl := (List.getElem?_eq_some_iff.mp hb).1
      exact hinv heo j a b (by scalar_tac) ha hb
    -- 4. Corto con la bandera apagada.
    · show false = true → ∀ (j : ℕ) (a b : tipos.H256),
        roots.items.val[j]? = some a → roots.items.val[j + 1]? = some b → ORD.Menor a b
      intro h
      cases h
end

/-- Lo mismo, dicho de `raices_en_orden`. -/
theorem raices_en_orden_cadena_spec (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raices_en_orden roots
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true →
        ∀ j a b, roots.items.val[j]? = some a → roots.items.val[j + 1]? = some b →
          ORD.Menor a b ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold stf.raices_en_orden at hr
    exact of_triple_mayThrow (raices_en_orden_loop_spec roots) hr)

/-- Si `raices_en_orden` dice que si, las raices no se repiten: cada una es
    menor que la que sigue, en el orden lexicografico de los bytes. -/
theorem raices_en_orden_nodup_spec (roots : ssz.SszList tipos.H256 262144#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.raices_en_orden roots
    ⦃ PostCond.mayThrow (fun r => ⌜ r = true → roots.items.val.Nodup ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr h =>
    nodup_de_cadena _ (of_triple_mayThrow (raices_en_orden_cadena_spec roots) hr h))

/-- `agregar` pone la clave al final. -/
theorem agregar_claves_spec (m : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) :
    ⦃ ⌜ True ⌝ ⦄ mapa.MapaVotos.agregar m k v
    ⦃ PostCond.mayThrow (fun r => ⌜ r.claves.val = m.claves.val ++ [k] ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => (MV.agregar_eq m k v r hr).1)

section
attribute [local spec] raiz_just_contenido MV.votos_del_segmento_largo_spec
  agregar_claves_spec

/-- El lazo de `construir_mapa_directo` deja en el mapa las raices que
    recorrio, en el mismo orden. -/
theorem construir_mapa_directo_loop_claves_spec (n : Std.Usize)
    (sc : tipos.StateConfig) (i : Std.U64) (bh : tipos.BlockHeader)
    (c c1 : tipos.Checkpoint) (sl : ssz.SszList tipos.H256 262144#usize)
    (sb : ssz.SszBitlist 262144#usize)
    (sl1 : ssz.SszList tipos.Validator 4096#usize)
    (sl2 : ssz.SszList tipos.H256 262144#usize)
    (sb1 : ssz.SszBitlist 1073741824#usize) (vc : Std.Usize)
    (m0 : mapa.MapaVotos)
    (hn : n.val = sl2.items.val.length) (h0 : m0.claves.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_directo_loop { start := 0#usize, «end» := n }
      sc i bh c c1 sl sb sl1 sl2 sb1 vc m0
    ⦃ PostCond.mayThrow (fun r => ⌜ r.claves.val = sl2.items.val ⌝) ⦄ := by
  unfold stf.construir_mapa_directo_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       x.2.claves.val = sl2.items.val.take x.1.start.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, by simp, by simp [h0]⟩
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcl⟩ := hinv
    simp only at hend hle hcl
    subst hend
    unfold stf.construir_mapa_directo_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    -- 1. Una raiz mas, al final.
    · rename_i hlt s hs r hr v hv m1 hm1
      refine ⟨by omega, ?_⟩
      have hroot : sl2.items.val[desde.val]? = some r :=
        ORD.leido sl2.items.val desde.val r (by omega) hr
      rw [hm1, hcl, hs]
      simp [List.take_add_one, hroot]
    -- 2. Se recorrieron todas.
    · rename_i hge
      show m.claves.val = sl2.items.val
      rw [hcl]
      exact List.take_of_length_le (by omega)
end

/-- El mapa que arma `construir_mapa_directo` tiene por claves las raices
    pendientes del estado, en el orden del estado. -/
theorem construir_mapa_directo_claves_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_directo st vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.claves.val = st.justifications_roots.items.val ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold stf.construir_mapa_directo at hr
    obtain ⟨m0, hm0, hr⟩ := bind_da_ok hr
    obtain ⟨n, hn, hr⟩ := bind_da_ok hr
    have e0 : m0.claves.val = [] := of_triple_mayThrow nuevo_claves_spec hm0
    have en : n.val = st.justifications_roots.items.val.length :=
      NP4.de_total (ssz_len_total st.justifications_roots) hn
    exact of_triple_mayThrow
      (construir_mapa_directo_loop_claves_spec n _ _ _ _ _ _ _ _ _ _ vc m0 en e0) hr)

/- --------------------------------------------------------------------
   Teorema 66, tercera parte: las claves del mapa armado desde un orden.
   -------------------------------------------------------------------- -/

/-- Agregar al final una raiz mayor que la ultima conserva el orden
    estricto entre vecinas. -/
theorem consecutivas_agrega (l : List tipos.H256) (k : tipos.H256)
    (h : ∀ j a b, l[j]? = some a → l[j + 1]? = some b → ORD.Menor a b)
    (hk : l = [] ∨ ∃ c, l[l.length - 1]? = some c ∧ ORD.Menor c k) :
    ∀ j a b, (l ++ [k])[j]? = some a → (l ++ [k])[j + 1]? = some b →
      ORD.Menor a b := by
  intro j a b ha hb
  by_cases hj : j + 1 < l.length
  · rw [List.getElem?_append_left (by omega)] at ha hb
    exact h j a b ha hb
  · rcases hk with rfl | ⟨c, hc, hck⟩
    · simp at hb
    · have hl := (List.getElem?_eq_some_iff.mp hc).1
      have hjb := (List.getElem?_eq_some_iff.mp hb).1
      simp at hjb
      have hjl : j + 1 = l.length := by omega
      have ej : j = l.length - 1 := by omega
      rw [List.getElem?_append_left (by omega), ej, hc] at ha
      rw [hjl, List.getElem?_append_right (Nat.le_refl _)] at hb
      simp at hb
      cases ha
      rw [← hb]
      exact hck

section
attribute [local spec] NP6.indice_en_total raiz_just_contenido
  MV.votos_del_segmento_largo_spec MV.poner_al_final_formas_spec

/-- El lazo de `construir_mapa_desde_orden` deja las claves en orden
    estrictamente creciente, y todas son raices pendientes del estado. -/
theorem construir_mapa_desde_orden_loop_claves_spec (st : tipos.State)
    (vc : Std.Usize) (orden : alloc.vec.Vec Std.Usize) (n : Std.Usize)
    (m0 : mapa.MapaVotos)
    (hran : ∀ k, k < n.val →
      NP6.indiceDe orden.val k < st.justifications_roots.items.val.length)
    (h0 : m0.claves.val = []) :
    ⦃ ⌜ True ⌝ ⦄
    stf.construir_mapa_desde_orden_loop { start := 0#usize, «end» := n } st vc orden m0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ (∀ j a b, r.claves.val[j]? = some a → r.claves.val[j + 1]? = some b →
            ORD.Menor a b) ∧
          ∀ x ∈ r.claves.val, x ∈ st.justifications_roots.items.val ⌝) ⦄ := by
  unfold stf.construir_mapa_desde_orden_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × mapa.MapaVotos =>
       x.1.«end» = n ∧ x.1.start.val ≤ n.val ∧
       (∀ j a b, x.2.claves.val[j]? = some a → x.2.claves.val[j + 1]? = some b →
          ORD.Menor a b) ∧
       ∀ y ∈ x.2.claves.val, y ∈ st.justifications_roots.items.val)
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp [h0]
  · intro x hinv
    obtain ⟨iter, m⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hend, hle, hcad, hsub⟩ := hinv
    simp only at hend hle hcad hsub
    subst hend
    unfold stf.construir_mapa_desde_orden_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | trivial
      | simp [PostCond.mayThrow]
    rename_i hlt s hs i hi r hr v hv m1 hm1
    have hil := hran _ hlt
    rw [← hi] at hil
    have er : st.justifications_roots.items.val[i.val]? = some r :=
      ORD.leido _ _ r hil hr
    rcases hm1 with ⟨hc1, -, hult⟩ | ⟨hc1, -, -, -⟩
    -- la raiz se agrego al final: es mayor que la ultima
    · refine ⟨by scalar_tac, ?_, ?_⟩
      · rw [hc1]
        apply consecutivas_agrega _ _ hcad
        rcases hult with h | ⟨c, hc, hlt'⟩
        · exact Or.inl h
        · exact Or.inr ⟨c, hc, (NP4.de_total (ORD.lt_default_orden c r) hlt').mp rfl⟩
      · intro y hy
        rw [hc1] at hy
        rcases List.mem_append.mp hy with h | h
        · exact hsub y h
        · simp at h
          rw [h]
          exact List.mem_of_getElem? er
    -- las claves quedaron como estaban
    · refine ⟨by scalar_tac, ?_, ?_⟩
      · rw [hc1]
        exact hcad
      · rw [hc1]
        exact hsub
end

/-- Las claves del mapa que arma `construir_mapa_desde_orden` no se repiten
    y son raices pendientes del estado, si los indices del orden estan en
    rango. No se repiten porque quedan en orden estrictamente creciente, sea
    cual sea el orden que le pasen. -/
theorem construir_mapa_desde_orden_buenas (st : tipos.State) (vc : Std.Usize)
    (orden : alloc.vec.Vec Std.Usize) (m : mapa.MapaVotos)
    (h : stf.construir_mapa_desde_orden st vc orden = ok m)
    (hran : ∀ k, k < orden.val.length →
      NP6.indiceDe orden.val k < st.justifications_roots.items.val.length) :
    ∀ hs, (∀ x ∈ st.justifications_roots.items.val, x ∈ hs) → Buenas hs m := by
  unfold stf.construir_mapa_desde_orden at h
  obtain ⟨m0, hm0, h⟩ := bind_da_ok h
  obtain ⟨n, hn, h⟩ := bind_da_ok h
  have e0 : m0.claves.val = [] := of_triple_mayThrow nuevo_claves_spec hm0
  have en : n.val = orden.val.length := NP4.de_total (vec_len_total orden) hn
  obtain ⟨hcad, hsub⟩ := of_triple_mayThrow
    (construir_mapa_desde_orden_loop_claves_spec st vc orden n m0
      (by rw [en]; exact hran) e0) h
  intro hs hall
  exact ⟨nodup_de_cadena _ hcad, fun x hx => hall x (hsub x hx)⟩

/-- El mapa que arma `construir_mapa_de_votos` no repite claves, y todas
    son raices pendientes del estado. Vale por los tres caminos: buscando,
    porque `poner` busca antes de agregar; directo, porque ese camino se
    toma solo con las raices en orden estrictamente creciente; y desde un
    orden, porque `poner_al_final` deja las claves en orden creciente. -/
theorem construir_mapa_buenas_spec (st : tipos.State) (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ ∀ h, (∀ x ∈ st.justifications_roots.items.val, x ∈ h) → Buenas h r ⌝) ⦄ :=
  triple_mayThrow_of (fun r hr => by
    unfold stf.construir_mapa_de_votos at hr
    obtain ⟨b, hb, hr⟩ := bind_da_ok hr
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨o, ho, hr⟩ := bind_da_ok hr
      obtain ⟨b2, hb2, hr⟩ := bind_da_ok hr
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr
        exact of_triple_mayThrow (construir_mapa_buscando_buenas_spec st vc) hr
      · simp only [↓reduceIte] at hr
        obtain ⟨hlen, hran, -, -⟩ :=
          NP4.de_total (NP6.orden_valido_total st.justifications_roots o) hb2 rfl
        exact construir_mapa_desde_orden_buenas st vc o r hr
          (by rw [hlen]; exact hran)
    · simp only [↓reduceIte] at hr
      have hnd := of_triple_mayThrow
        (raices_en_orden_nodup_spec st.justifications_roots) hb rfl
      have hcl := of_triple_mayThrow (construir_mapa_directo_claves_spec st vc) hr
      intro h hall
      refine ⟨?_, ?_⟩
      · rw [hcl]
        exact hnd
      · intro x hx
        rw [hcl] at hx
        exact hall x hx)

section
attribute [local spec] is_none_spec dato_en_spec bits_en_uno_en_spec
  primer_bit_spec votos_vacios_spec poner_si_falta_buenas_spec
  marcar_votos_buenas_spec cuenta_votos_spec sin_buenas_spec div_ceil_spec
  set_justified_spec is_valid_vote_miembro_spec try_finalize_buenas_spec

/-- El loop de attestations conserva la propiedad: no toca el historial ni
    las raices pendientes del estado, y al mapa solo le entran raices de
    targets validos, que estan en el historial. -/
theorem process_attestations_loop_buenas_spec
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
        ⌜ r.1.historical_block_hashes = s0.historical_block_hashes ∧
          r.1.justifications_roots = s0.justifications_roots ∧
          (Buenas s0.historical_block_hashes.items.val j0 →
           Buenas s0.historical_block_hashes.items.val r.2.2.1) ⌝) ⦄ := by
  unfold stf.process_attestations_loop
  apply Aeneas.Std.loop_spec
    (inv := fun x : (core.ops.range.Range Std.Usize) × Acc =>
       x.2.1.historical_block_hashes = s0.historical_block_hashes ∧
       x.2.1.justifications_roots = s0.justifications_roots ∧
       (Buenas s0.historical_block_hashes.items.val j0 →
        Buenas s0.historical_block_hashes.items.val x.2.2.2.1))
    (γ := Nat) (rel := (· < ·)) (termination := fun _ => 0)
  · exact Nat.lt_wfRel.wf
  · exact ⟨rfl, rfl, fun h => h⟩
  · intro x hinv
    obtain ⟨iter, st, ap, jj, fl⟩ := x
    obtain ⟨desde, hasta⟩ := iter
    obtain ⟨hh, hr, hinv⟩ := hinv
    simp only at hh hr hinv
    unfold stf.process_attestations_loop.body
    hax_mvcgen
    all_goals try (refine ⟨?_, Or.inr ?_⟩)
    all_goals try first
      | rfl
      | assumption
      | trivial
      | exact ⟨hh, hr, hinv⟩
      | simp [PostCond.div, PostCond.mayThrow]
    -- Quedan las vueltas que tocan el mapa. El historial no cambia (a lo
    -- sumo pasa por `try_finalize`, que no lo toca), y al mapa le entra la
    -- raiz de un target valido, que esta en el historial.
    all_goals (
      refine ⟨?_, ?_, fun h0 => ?_⟩
      · grind
      · grind
      · have hj := hinv h0
        grind)
end

/- ====================================================================
   El invariante sobre el estado.
   ==================================================================== -/

/-- Las raices pendientes del estado no se repiten y estan todas en el
    historial de hashes. -/
def RaicesBuenas (st : tipos.State) : Prop :=
  st.justifications_roots.items.val.Nodup ∧
  ∀ r ∈ st.justifications_roots.items.val,
    r ∈ st.historical_block_hashes.items.val

/-- De ahi sale la cota: no hay mas raices pendientes que hashes en el
    historial. -/
theorem raicesBuenas_cota {st : tipos.State} (h : RaicesBuenas st) :
    st.justifications_roots.items.val.length ≤
      st.historical_block_hashes.items.val.length :=
  (List.Nodup.subperm h.1 (fun r hr => h.2 r hr)).length_le

/-- `serialize_justifications` escribe las claves del mapa, y no toca el
    historial. -/
theorem serialize_raices_spec (st : tipos.State) (j : mapa.MapaVotos)
    (vc : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.serialize_justifications st j vc
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.historical_block_hashes = st.historical_block_hashes ∧
          r.justifications_roots.items.val.Perm j.claves.val ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv =>
    ⟨ST7.serialize_no_toca_historial st v j vc hv,
     (ORD.serialize_escribe_ordenado st v j vc hv).2⟩)

/-- Lo que deja `serialize_justifications` cuando el mapa era bueno. -/
theorem raicesBuenas_tras_serialize {s0 s1 s2 : tipos.State} {j : mapa.MapaVotos}
    (hh1 : s1.historical_block_hashes = s0.historical_block_hashes)
    (hb : Buenas s0.historical_block_hashes.items.val j)
    (hs : s2.historical_block_hashes = s1.historical_block_hashes ∧
          s2.justifications_roots.items.val.Perm j.claves.val) :
    RaicesBuenas s2 := by
  obtain ⟨e, hp⟩ := hs
  unfold RaicesBuenas
  rw [e, hh1]
  exact ⟨hp.nodup_iff.mpr hb.1, fun r hr => hb.2 r (hp.subset hr)⟩

section
attribute [local spec] timer_spec inc_procesadas_spec contar_datos_spec
  hay_raiz_cero_spec construir_mapa_buenas_spec construir_rts_spec ssz_len_spec
  bitlist_len_spec serialize_raices_spec process_attestations_loop_buenas_spec

/-- `process_attestations` conserva el invariante, acepte o rechace. -/
theorem process_attestations_raices_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesBuenas state → RaicesBuenas r.2 ⌝) ⦄ := by
  unfold stf.process_attestations
  hax_mvcgen
  all_goals try first
    | rfl
    | assumption
    | trivial
    | exact fun h => h
    | simp [PostCond.div, PostCond.mayThrow]
  -- 1. Se serializa: las raices nuevas son las claves del mapa.
  · rename_i m hmapa rts n r hfl hloop s2 hser u hrb
    obtain ⟨e1, e2, e3⟩ := hloop
    exact raicesBuenas_tras_serialize e1 (e3 (hmapa _ hrb.2)) hser
  -- 2. Un voto invalido corto el bloque: no se llego a serializar, y el loop
  --    no toca ni el historial ni las raices pendientes.
  · rename_i m hmapa rts n r e hfl hloop hrb
    obtain ⟨e1, e2, e3⟩ := hloop
    unfold RaicesBuenas
    rw [e1, e2]
    exact hrb
end

section
attribute [local spec] ssz_len_spec ST3H.current_proposer_spec ST3H.ok_or_spec
  ST3H.branch_spec ST3H.header_hash_spec ST3H.ne_default_spec ST3H.extend_spec
  ST3H.body_hash_spec ST3H.from_residual_spec
  take_modelo_spec into_inner_modelo_spec push_modelo_spec
  header_loop_prefijo_spec try_from_modelo_spec expect_modelo_spec

/-- `process_block_header` solo agrega al final del historial, en el genesis
    y fuera de el. -/
theorem header_prefijo_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ state.historical_block_hashes.items.val <+:
            r.2.historical_block_hashes.items.val ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  all_goals grind [List.IsPrefix.trans]
end

theorem header_raices (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (hb : RaicesBuenas state)
    (h : stf.process_block_header state block = ok (res, state')) :
    RaicesBuenas state' := by
  have hp : state.historical_block_hashes.items.val <+:
      state'.historical_block_hashes.items.val :=
    of_triple_mayThrow (header_prefijo_spec state block) h
  have hr : state'.justifications_roots = state.justifications_roots :=
    (of_triple_mayThrow (header_registro_spec state block) h).2
  unfold RaicesBuenas at *
  rw [hr]
  exact ⟨hb.1, fun r hr' => hp.subset (hb.2 r hr')⟩

theorem slots_raices (state state' : tipos.State) (t : Std.U64)
    (res : core.result.Result Unit stf.Error) (hb : RaicesBuenas state)
    (h : stf.process_slots state t = ok (res, state')) : RaicesBuenas state' := by
  have hr := (process_slots_no_toca_registro state state' t res h).2
  have hh := (ST7.process_slots_no_toca state state' t res h).2.2.1
  unfold RaicesBuenas at *
  rw [hr, hh]
  exact hb

theorem header_raices_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesBuenas state → RaicesBuenas r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hb => by
    obtain ⟨res, st'⟩ := v
    exact header_raices state st' block res hb hv)

theorem slots_raices_spec (state : tipos.State) (t : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesBuenas state → RaicesBuenas r.2 ⌝) ⦄ :=
  triple_mayThrow_of (fun v hv hb => by
    obtain ⟨res, st'⟩ := v
    exact slots_raices state st' t res hb hv)

section
attribute [local spec] ST3H.branch_spec ST3H.from_residual_spec
  ST3T.time_block_spec header_raices_spec process_attestations_raices_spec

theorem process_block_raices_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesBuenas state → RaicesBuenas r.2 ⌝) ⦄ := by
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
  slots_raices_spec process_block_raices_spec

theorem state_transition_raices_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block
    ⦃ PostCond.mayThrow (fun r => ⌜ RaicesBuenas state → RaicesBuenas r.2 ⌝) ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | rfl
    | assumption
    | simp_all
end

/-- La transicion de un bloque conserva el invariante de las raices
    pendientes, acepte el bloque o lo rechace. -/
theorem state_transition_conserva_raices
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (hb : RaicesBuenas state)
    (h : stf.state_transition state block = ok (res, state')) :
    RaicesBuenas state' :=
  of_triple_mayThrow (state_transition_raices_spec state block) h hb

/-- Y vale en todo estado alcanzable: en el genesis no hay raices
    pendientes. -/
theorem alcanzable_raices (st : tipos.State) (ha : Alcanzable st) :
    RaicesBuenas st := by
  induction ha with
  | genesis t vs st h =>
    obtain ⟨-, -, -, -, -, -, -, hroots, -⟩ := of_triple_mayThrow (from_genesis_spec t vs) h
    unfold RaicesBuenas
    rw [hroots]
    simp
  | paso st st' block res _ h ih =>
    exact state_transition_conserva_raices st st' block res ih h

/- ====================================================================
   La ausencia de panico, con la cota que sale del invariante.
   ==================================================================== -/

theorem construir_mapa_fino_spec (st : tipos.State) (vc : Std.Usize)
    (hprod : st.justifications_roots.items.val.length * vc.val ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄ stf.construir_mapa_de_votos st vc
    ⦃ ⇓ r => ⌜ ((r.claves.val.length ≤ st.justifications_roots.items.val.length ∧
                  r.valores.val.length ≤ st.justifications_roots.items.val.length) ∧
                 VotosAcotados vc.val r) ∧
                ∀ h, (∀ x ∈ st.justifications_roots.items.val, x ∈ h) → Buenas h r ⌝ ⦄ :=
  total_con (construir_mapa_loop_spec' st vc hprod) (construir_mapa_buenas_spec st vc)

theorem loop_fino_spec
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
    ⦃ ⇓ r => ⌜ (VotosAcotados vc.val r.2.2.1 ∧
                 r.2.2.1.claves.val.length ≤
                   max j0.claves.val.length j0.valores.val.length + n.val) ∧
                (r.1.historical_block_hashes = s0.historical_block_hashes ∧
                 r.1.justifications_roots = s0.justifications_roots ∧
                 (Buenas s0.historical_block_hashes.items.val j0 →
                  Buenas s0.historical_block_hashes.items.val r.2.2.1)) ⌝ ⦄ :=
  total_con (process_attestations_loop_spec s0 atts vc n j0 rts hvc hcap hj hC)
    (process_attestations_loop_buenas_spec s0 atts vc n j0 rts)

section
attribute [local spec] time_att_total contar_datos_total ssz_len_total bl_len_total
  hay_raiz_cero_total construir_mapa_fino_spec construir_rts_total
  loop_fino_spec serialize_justifications_total_spec inc_att_total

theorem process_attestations_total_fino (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hrb : RaicesBuenas state)
    (hhist : state.historical_block_hashes.items.val.length ≤ 262144)
    (hatts : atts.items.val.length ≤ 4096)
    (hfin : state.latest_finalized.slot.val < U64.max)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  have hraices := raicesBuenas_cota hrb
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
  all_goals try first
    | omega
    | grind [VotosAcotados]
    | (exfalso; grind [VotosAcotados])
    | scalar_tac
    | (exfalso; scalar_tac)
  -- Queda una sola: que las claves del mapa entren en `justifications_roots`.
  -- Aca se usa el invariante: son distintas y estan en el historial, asi que
  -- no son mas que los hashes del historial.
  rename_i m hmapa rts n hn r hfl hloop
  have hb := hloop.2.2.2 (hmapa.2 _ hrb.2)
  exact Nat.le_trans (buenas_cota hb) hhist
end

/- ====================================================================
   Los enunciados.
   ==================================================================== -/

/-- La igualdad traducida de `H256` es la igualdad, en los dos sentidos. -/
theorem h256_eq_iff (a b : tipos.H256) (r : Bool)
    (h : tipos.H256.Insts.CoreCmpPartialEqH256.eq a b = ok r) :
    r = true ↔ a = b :=
  ⟨fun hr => ST7.h256_eq_true a b (hr ▸ h),
   of_triple_mayThrow (h256_eq_refl_spec a b) h⟩

/-- `poner_si_falta` no repite claves. -/
theorem poner_si_falta_no_repite (m m' : mapa.MapaVotos) (k : tipos.H256)
    (v : alloc.vec.Vec Bool) (p : Std.Usize)
    (hn : m.claves.val.Nodup)
    (h : mapa.MapaVotos.poner_si_falta m k v = ok (p, m')) :
    m'.claves.val.Nodup :=
  (of_triple_mayThrow (poner_si_falta_buenas_spec m k v) h (k :: m.claves.val)
    ⟨hn, fun _ hr => List.mem_cons_of_mem _ hr⟩ List.mem_cons_self).1

/-- En todo estado alcanzable hay a lo sumo tantas raices pendientes como
    hashes en el historial, y por lo tanto a lo sumo 262144. -/
theorem raices_pendientes_acotadas (st : tipos.State)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st) :
    st.justifications_roots.items.val.length ≤ 262144 := by
  obtain ⟨-, hh, -, -⟩ := alcanzable_cumple st h64 ha
  have := raicesBuenas_cota (alcanzable_raices st ha)
  have := hh.1
  have := hh.2
  omega

/-- `process_attestations` no entra en panico. La cota de raices ya no es
    una hipotesis sobre el bloque: sale del invariante. -/
theorem process_attestations_devuelve_con_invariante (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hatts : atts.items.val.length ≤ 4096)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ∃ r, stf.process_attestations state atts = ok r := by
  have hcap := ventana_en_capacidad state hv hh
  have hfin : state.latest_finalized.slot.val < U64.max := by
    unfold VentanaNoPasa at hv
    have := hh.2
    scalar_tac
  have hhist : state.historical_block_hashes.items.val.length ≤ 262144 := by
    rw [hh.1]
    exact hh.2
  obtain ⟨r, hr, -⟩ := of_triple_total
    (process_attestations_total_fino state atts hval hrb hhist hatts hfin hcap)
  exact ⟨r, hr⟩

theorem slots_fino_spec (state : tipos.State) (t : Std.U64)
    (hd : HashDevuelve) (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_slots state t
    ⦃ ⇓ r => ⌜ VentanaNoPasa r.2 ∧ HistorialAcotado r.2 ∧
                r.2.validators = state.validators ∧ RaicesBuenas r.2 ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := process_slots_devuelve state t (hd.estado state)
  obtain ⟨res, st'⟩ := r
  have e := process_slots_no_toca_registro state st' t res hr
  exact triple_total_of ⟨(res, st'), hr,
    slots_ventana state st' t res hv hr, slots_historial state st' t res hh hr,
    e.1, slots_raices state st' t res hrb hr⟩

theorem header_fino_spec (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve) (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ ⇓ r => ⌜ VentanaNoPasa r.2 ∧ HistorialAcotado r.2 ∧
                r.2.validators = state.validators ∧ RaicesBuenas r.2 ⌝ ⦄ := by
  obtain ⟨r, hr⟩ := process_block_header_devuelve state block h64 hh.1
    (hd.header _) (hd.cuerpo _)
  obtain ⟨res, st'⟩ := r
  have e := of_triple_mayThrow (header_registro_spec state block) hr
  exact triple_total_of ⟨(res, st'), hr,
    (header_ventana state st' block res h64 hv hr).1,
    header_historial state st' block res h64 hh hr, e.1,
    header_raices state st' block res hrb hr⟩

theorem atts_fino_spec (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (hval : state.validators.items.val.length ≤ 4096)
    (hatts : atts.items.val.length ≤ 4096)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_attestations state atts ⦃ ⇓ _ => ⌜ True ⌝ ⦄ :=
  devuelve_spec _
    (process_attestations_devuelve_con_invariante state atts hval hatts hv hh hrb)

section
attribute [local spec] time_block_total header_fino_spec
  atts_fino_spec branch_total from_residual_total

theorem process_block_total_fino (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hatts : block.body.attestations.items.val.length ≤ 4096)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block state block ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.process_block
  hax_mvcgen
  all_goals first
    | assumption
    | grind
end

section
attribute [local spec] time_transition_total slots_fino_spec
  process_block_total_fino hash_estado_total ne_default_total branch_total
  from_residual_total

theorem state_transition_total_fino (state : tipos.State) (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hatts : block.body.attestations.items.val.length ≤ 4096)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ⦃ ⌜ True ⌝ ⦄ stf.state_transition state block ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold stf.state_transition
  hax_mvcgen
  all_goals first
    | assumption
    | grind
end

/-- La transicion entera no entra en panico, con los tres invariantes y sin
    la cota de raices por bloque. -/
theorem state_transition_devuelve_con_invariante (state : tipos.State)
    (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64)
    (hd : HashDevuelve)
    (hval : state.validators.items.val.length ≤ 4096)
    (hatts : block.body.attestations.items.val.length ≤ 4096)
    (hv : VentanaNoPasa state) (hh : HistorialAcotado state)
    (hrb : RaicesBuenas state) :
    ∃ r, stf.state_transition state block = ok r := by
  obtain ⟨r, hr, -⟩ := of_triple_total
    (state_transition_total_fino state block h64 hd hval hatts hv hh hrb)
  exact ⟨r, hr⟩

/-- La transicion no entra en panico en ningun estado alcanzable desde el
    genesis. Del bloque se pide una sola cosa: que su lista de attestations
    respete la capacidad de su tipo. -/
theorem state_transition_devuelve_desde_genesis (st : tipos.State)
    (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64) (hd : HashDevuelve)
    (ha : Alcanzable st)
    (hatts : block.body.attestations.items.val.length ≤ 4096) :
    ∃ r, stf.state_transition st block = ok r := by
  obtain ⟨hv, hh, hval, -⟩ := alcanzable_cumple st h64 ha
  exact state_transition_devuelve_con_invariante st block h64 hd hval hatts hv hh
    (alcanzable_raices st ha)

end RZ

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
   - `coincide_64`: con `usize` de 64 bits, "coincide" se lee directo sobre
     el slot, sin el `as usize` en el medio.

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
  hist[(UScalar.cast .Usize c.slot).val]? = some c.root

section
attribute [local spec] h256_eq_exacta_spec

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

/-- Con `usize` de 64 bits el `as usize` no trunca, y `Coincide` se lee
    directo sobre el slot. -/
theorem coincide_64 (h64 : UScalarTy.Usize.numBits = 64) (hist : List tipos.H256)
    (c : tipos.Checkpoint) : Coincide hist c ↔ hist[c.slot.val]? = some c.root := by
  unfold Coincide
  rw [VI.cast_usize_64 h64]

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

   Los ultimos cuatro piden `usize` de 64 bits, por el indice de la ventana.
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

/-- Lo que `is_slot_justified` responde, exacto, con `usize` de 64 bits. -/
theorem is_slot_justified_exacta (h64 : UScalarTy.Usize.numBits = 64)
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
  · have hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits := by
      rw [h64]; scalar_tac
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
        unfold justified_slots_ops.is_slot_justified
        rw [hidx]
        simp [get_eq, hn, hnone, core.option.Option.ok_or]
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
theorem is_valid_vote_acepta_iff (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData) :
    stf.is_valid_vote st d = ok (.Ok true) ↔ VotoCuenta st d := by
  obtain ⟨rs, hrs, hs1, -, -⟩ :=
    is_slot_justified_exacta h64 st.justified_slots st.latest_finalized.slot d.source.slot
  obtain ⟨rt, hrt, -, ht2, -⟩ :=
    is_slot_justified_exacta h64 st.justified_slots st.latest_finalized.slot d.target.slot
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
theorem is_valid_vote_error_iff (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData) (e : stf.Error) :
    stf.is_valid_vote st d = ok (.Err e) ↔
      ∃ n : Std.Usize, n.val = st.justified_slots.bits.val.length ∧
        ((FueraDeLaVentana st d.source.slot.val ∧
            e = stf.Error.JustifiedSlotOutOfRange d.source.slot st.latest_finalized.slot n) ∨
         (Justificado st d.source.slot.val ∧ FueraDeLaVentana st d.target.slot.val ∧
            e = stf.Error.JustifiedSlotOutOfRange d.target.slot st.latest_finalized.slot n)) := by
  obtain ⟨rs, hrs, hs1, -, hs3⟩ :=
    is_slot_justified_exacta h64 st.justified_slots st.latest_finalized.slot d.source.slot
  obtain ⟨rt, hrt, -, -, ht3⟩ :=
    is_slot_justified_exacta h64 st.justified_slots st.latest_finalized.slot d.target.slot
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
theorem is_valid_vote_rechaza_iff (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData) :
    (∃ e, stf.is_valid_vote st d = ok (.Err e)) ↔ VotoInvalidaElBloque st d := by
  obtain ⟨n, -, hn⟩ := len_eq st.justified_slots
  unfold VotoInvalidaElBloque
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨m, -, (⟨hf, -⟩ | ⟨hj, hf, -⟩)⟩ := (is_valid_vote_error_iff h64 st d e).mp he
    · exact Or.inl hf
    · exact Or.inr ⟨hj, hf⟩
  · rintro (hf | ⟨hj, hf⟩)
    · exact ⟨_, (is_valid_vote_error_iff h64 st d _).mpr ⟨n, hn, Or.inl ⟨hf, rfl⟩⟩⟩
    · exact ⟨_, (is_valid_vote_error_iff h64 st d _).mpr ⟨n, hn, Or.inr ⟨hj, hf, rfl⟩⟩⟩

/-- Y en todos los demas casos descarta el voto sin rechazar el bloque. -/
theorem is_valid_vote_descarta_iff (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData) :
    stf.is_valid_vote st d = ok (.Ok false) ↔
      ¬ VotoCuenta st d ∧ ¬ VotoInvalidaElBloque st d := by
  have ha := is_valid_vote_acepta_iff h64 st d
  have hre := is_valid_vote_rechaza_iff h64 st d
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
   - `try_finalize_exacta`: todo junto con la funcion devolviendo, bajo las
     dos hipotesis del teorema 18.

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

   Los cuatro resultados sobre `try_finalize` piden `usize` de 64 bits, por
   el `as usize` de la distancia que se corre la ventana.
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

theorem hay_slot_exacta_spec (a b f : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄ stf.hay_slot_justificable a b f
    ⦃ ⇓ r => ⌜ r = true ↔ HayJustificable a.val b.val f.val ⌝ ⦄ :=
  triple_total_of (hay_slot_justificable_exacta a b f)

section
attribute [local spec] hay_slot_exacta_spec inc_fin_total JS.shift_window_spec
  vec_new_total largo_total tf_loop_exacta vec_deref_total filtrado_exacta_spec

theorem try_finalize_exacta_spec (h64 : UScalarTy.Usize.numBits = 64)
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global) :
    ⦃ ⌜ True ⌝ ⦄ stf.try_finalize state source target j rts
    ⦃ PostCond.mayThrow (fun r => ⌜
        (¬ Finaliza state source target → r = (state, j)) ∧
        (Finaliza state source target →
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
    exact ⟨fun _ => trivial, fun hf => absurd hf.1 (by scalar_tac)⟩
  -- 2. hay un slot justificable en el medio: no hace nada
  · rename_i hgt s1 hs1 b hbt hiff u
    refine ⟨fun _ => trivial, fun hf => absurd (hiff.mp hbt) ?_⟩
    rw [hs1, h1]
    exact hf.2
  -- 3. la lista de banderas tiene una por raiz
  · omega
  -- 4. finaliza
  · rename_i hgt s1 hs1 b hbf hiff u i1 hi1 hle delta hdelta sb hdrop c0 hc0 n hn c1 hc1 cons hcons r h
    have hfin : Finaliza state source target := by
      refine ⟨by scalar_tac, fun hh => hbf (hiff.mpr ?_)⟩
      rw [hs1, h1]
      exact hh
    have hb : cons.val = j.claves.val.map (quedaB rts source.slot) := by
      rw [hcons, hc1, List.length_eq_zero_iff.mp hc0, hn, List.take_length]
      simp
    refine ⟨fun hn => absurd hfin hn, fun _ => ⟨trivial, ?_, ?_, ?_⟩⟩
    · rw [hdrop, hdelta, VI.cast_usize_64 h64, hi1]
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
theorem try_finalize_no_finaliza (h64 : UScalarTy.Usize.numBits = 64)
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (r : tipos.State × mapa.MapaVotos)
    (h : stf.try_finalize state source target j rts = ok r)
    (hno : ¬ Finaliza state source target) : r = (state, j) :=
  (of_triple_mayThrow (try_finalize_exacta_spec h64 state source target j rts) h).1 hno

/-- Cuando finaliza, lo que deja: el finalizado pasa a ser el source, la
    ventana pierde los bits de los slots que quedaron atras, el resto del
    estado no cambia, y del mapa quedan las posiciones cuyas raices
    `root_to_slot` pone despues del source, en su orden y con sus votos. -/
theorem try_finalize_finaliza (h64 : UScalarTy.Usize.numBits = 64)
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (r : tipos.State × mapa.MapaVotos)
    (h : stf.try_finalize state source target j rts = ok r)
    (hsi : Finaliza state source target) :
    r.1 = { state with latest_finalized := source,
                       justified_slots := r.1.justified_slots } ∧
    r.1.justified_slots.bits.val = state.justified_slots.bits.val.drop
      (source.slot.val - state.latest_finalized.slot.val) ∧
    r.2.claves.val = (quedan j rts source.slot).filterMap (fun i => j.claves.val[i]?) ∧
    r.2.valores.val.map (·.val) = (quedan j rts source.slot).map (votosDe j) :=
  (of_triple_mayThrow (try_finalize_exacta_spec h64 state source target j rts) h).2 hsi

/-- Las raices que quedan, dicho sin posiciones: las del mapa que cumplen
    `Queda`, en el mismo orden. -/
theorem try_finalize_raices (h64 : UScalarTy.Usize.numBits = 64)
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (r : tipos.State × mapa.MapaVotos)
    (h : stf.try_finalize state source target j rts = ok r)
    (hsi : Finaliza state source target) :
    r.2.claves.val = j.claves.val.filter (quedaB rts source.slot) := by
  rw [(try_finalize_finaliza h64 state source target j rts r h hsi).2.2.1]
  unfold quedan
  rw [marcados_filtra _ _ _ (Nat.le_refl _), List.take_length]

/-- Todo junto, con la funcion devolviendo: bajo las dos hipotesis con que
    `try_finalize` no entra en panico, devuelve, y lo que devuelve es lo de
    arriba. -/
theorem try_finalize_exacta (h64 : UScalarTy.Usize.numBits = 64)
    (state : tipos.State) (source target : tipos.Checkpoint) (j : mapa.MapaVotos)
    (rts : std.collections.hash.map.HashMap tipos.H256 Std.U64
             std.hash.random.RandomState alloc.alloc.Global)
    (horden : source.slot.val < target.slot.val)
    (hcap : state.justified_slots.bits.val.length ≤ 262144) :
    ∃ r, stf.try_finalize state source target j rts = ok r ∧
      (¬ Finaliza state source target → r = (state, j)) ∧
      (Finaliza state source target →
        r.1.latest_finalized = source ∧
        r.1.justified_slots.bits.val = state.justified_slots.bits.val.drop
          (source.slot.val - state.latest_finalized.slot.val) ∧
        r.2.claves.val = j.claves.val.filter (quedaB rts source.slot)) := by
  obtain ⟨r, hr⟩ := try_finalize_devuelve state source target j rts horden hcap
  refine ⟨r, hr, try_finalize_no_finaliza h64 state source target j rts r hr, fun hsi => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := try_finalize_finaliza h64 state source target j rts r hr hsi
  exact ⟨by rw [h1], h2, try_finalize_raices h64 state source target j rts r hr hsi⟩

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
     ser `elegido` (el target, salvo que su slot sea menor que el del
     justificado que habia), se prende el bit del target en la ventana, la
     raiz del target sale del mapa de votos, y sobre eso corre
     `try_finalize` (teorema 31). El justificado que queda al final de la
     vuelta es `elegido`.

   El umbral es `3 * c >= 2 * vc` con `c` y `vc` enteros: dos tercios
   exactos alcanzan. Con 3 validadores alcanzan 2; con 4 hacen falta 3.

   `elegido` usa `>=`, no `>`: ante un target en el mismo slot que el
   justificado, gana el target. Es el punto donde el codigo se aparta de
   la especificacion (teorema 7).

   Como. `vuelta_que_cuenta` reduce el cuerpo del lazo, que es largo, a lo
   que queda despues de los pasos de `VotoQueCuenta`: un `if` sobre la
   comparacion. Sale desplegando el cuerpo y simplificando con las
   ecuaciones de cada paso. `mul_valor` dice que las dos multiplicaciones,
   cuando devuelven, dan el producto.
   =========================================================================== -/

/-- El justificado que queda al justificar `target`: el target, salvo que su
    slot sea menor que el del justificado que habia. -/
def elegido (state : tipos.State) (target : tipos.Checkpoint) : tipos.Checkpoint :=
  if target.slot ≥ state.latest_justified.slot then target else state.latest_justified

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
          let sb ← justified_slots_ops.set_justified state.justified_slots
                     state.latest_finalized.slot datos.target.slot
          let _ ← core.num.Usize.div_ceil i1 3#usize
          let j3 ← mapa.MapaVotos.sin j2 datos.target.root
          let (state1, j4) ←
            stf.try_finalize
              { state with latest_justified := elegido state datos.target,
                           justified_slots := sb }
              datos.source datos.target j3 rts
          ok (cont (iter1, state1, ap1, j4, none)))
      else ok (cont (iter1, state, ap1, j2, none)) := by
  obtain ⟨idx, b1, v, hnext, hdatos, hbits, hb1, hvalido, hfuera, hap, hvac, hpon, hmar,
    hcta, h3, h2⟩ := h
  unfold stf.process_attestations_loop.body
  simp [hnext, hdatos, hbits, hb1, hvalido, hfuera, hap, hvac, hpon, hmar, hcta, h3, h2,
    core.option.Option.is_none, core.option.Option.is_some]
  by_cases hu : i1.val ≤ i.val
  · rw [if_pos hu, if_pos hu]
    by_cases hs : state.latest_justified.slot.val ≤ datos.target.slot.val
    · have he : elegido state datos.target = datos.target := by
        unfold elegido
        rw [if_pos (by scalar_tac)]
      simp [hs, he]
    · have he : elegido state datos.target = state.latest_justified := by
        unfold elegido
        rw [if_neg (by scalar_tac)]
      simp [hs, he]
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
              state.latest_finalized.slot datos.target.slot = ok sb)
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

   Hipotesis: `usize` de 64 bits, por las dos conversiones entre `u64` y
   `usize`. El hash entra como lo que devuelve: los enunciados nombran la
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

theorem cast_u64_de_usize (h64 : UScalarTy.Usize.numBits = 64) (x : Std.Usize) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  have h2 : 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 := by rw [h64]
  exact lt_of_lt_of_eq hx h2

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

/-- El estado con los dos checkpoints anclados a la raiz del padre, cuando el
    padre es el header del genesis. Si no, el estado como esta. -/
def anclado (state : tipos.State) (pr : tipos.H256) : tipos.State :=
  if state.latest_block_header.slot = 0#u64 then
    { state with latest_justified := { state.latest_justified with root := pr },
                 latest_finalized := { state.latest_finalized with root := pr } }
  else state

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
      state.latest_finalized.slot u = ok st'.justified_slots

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
         (∃ g l : Std.Usize,
            g.val = block.slot.val - state.latest_block_header.slot.val - 1 ∧
            l.val = state.historical_block_hashes.items.val.length ∧
            res = .Err (.SlotGapTooLarge g l tipos.HISTORICAL_ROOTS_LIMIT)) ∧
         st' = anclado state pr) ∨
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

theorem header_exacta_spec (state : tipos.State) (block : tipos.Block) :
    ⦃ ⌜ True ⌝ ⦄ stf.process_block_header state block
    ⦃ PostCond.mayThrow (fun r => ⌜ UScalarTy.Usize.numBits = 64 →
        HeaderHizo state block r.1 r.2 ⌝) ⦄ := by
  unfold stf.process_block_header
  hax_mvcgen
  -- 1. el slot del bloque no es el del estado
  · rename_i hne h64
    exact Or.inl ⟨by simpa using hne, rfl, rfl⟩
  -- 2. el padre no es anterior
  · rename_i hs hle h64
    exact Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac, rfl, rfl⟩)
  -- 3. el proponente no es el que toca
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac, by omega,
      val, by rw [hval, hnv'], by simpa using hpi, rfl, rfl⟩)))
  -- 4. la raiz del padre no coincide
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbt hb h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac,
      by omega, by rw [hpi', hval, hnv'], Or.inl ⟨hb.mp hbt, rfl, rfl⟩⟩)))
  -- 5. el hueco de slots no entra en el historial (padre del genesis)
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb hgen
      d hd hd2 g hg hg2 l hl l1 hl1 tot htot hgt h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hgv := VI.cast_usize_64 h64 g
    have hlim := HC.limite_val
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inl ⟨hroot, by scalar_tac,
        ⟨UScalar.cast .Usize g, l, by scalar_tac, hl, rfl⟩, ?_⟩)⟩)))
    unfold anclado
    rw [if_pos hgen]
  -- 6. acepta (padre del genesis)
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb hgen
      d hd hd2 g hg hg2 l hl l1 hl1 tot htot hle tk htk v hv v1 hv1 v2 hv2 tf htf
      sl1 hsl1 u hu hu2 sb hsb br hbody h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hgv := VI.cast_usize_64 h64 g
    have hlim := HC.limite_val
    have hitems : sl1.items = v2 := htf sl1 hsl1
    have hgval : g.val = block.slot.val - state.latest_block_header.slot.val - 1 := by
      scalar_tac
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inr ⟨hroot, by scalar_tac, rfl,
        br, hbody, ?_⟩)⟩)))
    refine ⟨?_, ?_, ⟨u, by scalar_tac, hsb⟩⟩
    · unfold anclado
      rw [if_pos hgen]
    · show sl1.items.val = _
      rw [hitems, hv2, hv1, hv, htk, hgv, hgval]
      simp
  -- 7. el hueco no entra (padre que no es el del genesis)
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb hgen
      d hd hd2 g hg hg2 l hl l1 hl1 tot htot hgt h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hgv := VI.cast_usize_64 h64 g
    have hlim := HC.limite_val
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inl ⟨hroot, by scalar_tac,
        ⟨UScalar.cast .Usize g, l, by scalar_tac, hl, rfl⟩, ?_⟩)⟩)))
    unfold anclado
    rw [if_neg hgen]
  -- 8. acepta (padre que no es el del genesis)
  · rename_i hs hps n hn nv hnv o ho r hr cf val hcf hpi hbr pr hpr b hbf hb hgen
      d hd hd2 g hg hg2 l hl l1 hl1 tot htot hle tk htk v hv v1 hv1 v2 hv2 tf htf
      sl1 hsl1 u hu hu2 sb hsb br hbody h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hn0, hval⟩ := sigue_es_proponente block.slot nv o r val ho hr hbr
    have hpi' : block.proposer_index = val := UScalar.eq_of_val_eq (by simpa using hpi)
    have hroot : block.parent_root = pr := by
      by_contra hne
      exact hbf (hb.mpr hne)
    have hgv := VI.cast_usize_64 h64 g
    have hlim := HC.limite_val
    have hitems : sl1.items = v2 := htf sl1 hsl1
    have hgval : g.val = block.slot.val - state.latest_block_header.slot.val - 1 := by
      scalar_tac
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pr, hpr, UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac,
      by omega, by rw [hpi', hval, hnv'], Or.inr (Or.inr ⟨hroot, by scalar_tac, rfl,
        br, hbody, ?_⟩)⟩)))
    refine ⟨?_, ?_, ⟨u, by scalar_tac, hsb⟩⟩
    · unfold anclado
      rw [if_neg hgen]
    · show sl1.items.val = _
      rw [hitems, hv2, hv1, hv, htk, hgv, hgval]
      simp
  -- 9. no hay validadores
  · rename_i hs hps n hn nv hnv o ho r hr cf res0 hcf hbr res hres h64
    have hnv' : nv.val = state.validators.items.val.length := by
      rw [hnv, cast_u64_de_usize h64, hn]
    obtain ⟨hz, hres0⟩ := corta_es_sin_validadores block.slot nv o r res0 ho hr hbr
    have e := hres _ hres0
    subst e
    exact Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by simpa using hs), by scalar_tac, by omega, rfl, rfl⟩))
end

/-- `process_block_header`, exacta: lo que devuelve y el estado que deja son
    una de las siete ramas de `HeaderHizo`. -/
theorem process_block_header_exacta (h64 : UScalarTy.Usize.numBits = 64)
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_block_header state block = ok (res, state')) :
    HeaderHizo state block res state' :=
  of_triple_mayThrow (header_exacta_spec state block) h h64

/-- Lo que `process_block_header` le pide al bloque, con `pr` la raiz del
    ultimo header del estado. -/
def HeaderAcepta (state : tipos.State) (block : tipos.Block) (pr : tipos.H256) : Prop :=
  block.slot = state.slot ∧
  state.latest_block_header.slot.val < block.slot.val ∧
  state.validators.items.val.length ≠ 0 ∧
  block.proposer_index.val = block.slot.val % state.validators.items.val.length ∧
  block.parent_root = pr ∧
  state.historical_block_hashes.items.val.length +
    (block.slot.val - state.latest_block_header.slot.val) ≤ 262144

/-- `process_block_header` acepta EXACTAMENTE los bloques que cumplen las
    seis condiciones. -/
theorem process_block_header_acepta_iff (h64 : UScalarTy.Usize.numBits = 64)
    (state state' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error) (pr : tipos.H256)
    (hpr : tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
             state.latest_block_header = ok pr)
    (h : stf.process_block_header state block = ok (res, state')) :
    res = .Ok () ↔ HeaderAcepta state block pr := by
  have hh := process_block_header_exacta h64 state state' block res h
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
      rcases hh with ⟨-, he, -⟩ | ⟨-, -, ⟨g, l, -, -, he⟩, -⟩ | ⟨h5, h6, -, -⟩
      · cases he
      · cases he
      · exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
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
      rcases hh with ⟨hne, -, -⟩ | ⟨-, hgt, -, -⟩ | ⟨-, -, hok, -⟩
      · exact absurd a5 hne
      · omega
      · exact hok

/-- Cuando acepta, el bloque cumple las seis condiciones y el estado que
    queda es el de `HeaderDeja`. -/
theorem process_block_header_deja (h64 : UScalarTy.Usize.numBits = 64)
    (state state' : tipos.State) (block : tipos.Block)
    (h : stf.process_block_header state block = ok (.Ok (), state')) :
    ∃ pr br,
      tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
        state.latest_block_header = ok pr ∧
      tipos.BlockBody.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root block.body = ok br ∧
      HeaderAcepta state block pr ∧ HeaderDeja state block pr br state' := by
  have hh := process_block_header_exacta h64 state state' block _ h
  unfold HeaderHizo at hh
  rcases hh with ⟨-, he, -⟩ | ⟨-, -, he, -⟩ | ⟨-, -, -, he, -⟩ |
    ⟨-, -, -, x, -, -, he, -⟩ | ⟨pr, hpr, h1, h2, h3, h4, hh⟩
  · cases he
  · cases he
  · cases he
  · cases he
  · rcases hh with ⟨-, he, -⟩ | ⟨-, -, ⟨g, l, -, -, he⟩, -⟩ | ⟨h5, h6, -, br, hbr, hd⟩
    · cases he
    · cases he
    · exact ⟨pr, br, hpr, hbr, ⟨h1, h2, h3, h4, h5, h6⟩, hd⟩

/-- Cuando rechaza, el estado queda como estaba, salvo en un caso: si el
    hueco de slots no entra en el historial, los dos checkpoints ya quedaron
    anclados a la raiz del padre. -/
theorem process_block_header_rechaza (h64 : UScalarTy.Usize.numBits = 64)
    (state state' : tipos.State) (block : tipos.Block) (e : stf.Error)
    (h : stf.process_block_header state block = ok (.Err e, state')) :
    state' = state ∨
    ∃ pr g l,
      tipos.BlockHeader.Insts.Mini_stfTiposHashTreeRoot.hash_tree_root
        state.latest_block_header = ok pr ∧
      e = .SlotGapTooLarge g l tipos.HISTORICAL_ROOTS_LIMIT ∧
      state' = anclado state pr := by
  have hh := process_block_header_exacta h64 state state' block _ h
  unfold HeaderHizo at hh
  rcases hh with ⟨-, -, hs⟩ | ⟨-, -, -, hs⟩ | ⟨-, -, -, -, hs⟩ |
    ⟨-, -, -, x, -, -, -, hs⟩ | ⟨pr, hpr, -, -, -, -, hh⟩
  · exact Or.inl hs
  · exact Or.inl hs
  · exact Or.inl hs
  · exact Or.inl hs
  · rcases hh with ⟨-, -, hs⟩ | ⟨-, -, ⟨g, l, -, -, he⟩, hs⟩ | ⟨-, -, he, -⟩
    · exact Or.inl hs
    · cases he
      exact Or.inr ⟨pr, g, l, hpr, rfl, hs⟩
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
    stf.contar_datos_distintos_loop { start := 0#usize, «end» := n } atts v0
    ⦃ PostCond.mayThrow (fun r =>
        ⌜ r.val.Nodup ∧ ∀ d, d ∈ r.val ↔ d ∈ (datosDe atts).take n.val ⌝) ⦄ := by
  unfold stf.contar_datos_distintos_loop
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
    unfold stf.contar_datos_distintos_loop.body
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

/-- `contar_datos_distintos`, exacta: devuelve la cantidad de datos distintos
    del bloque. Dicho sin contar: hay una lista sin repetidos con exactamente
    los datos del bloque, y lo que devuelve es su largo. -/
theorem contar_datos_exacta
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c) :
    ∃ vistos : List tipos.AttestationData,
      vistos.Nodup ∧ (∀ d, d ∈ vistos ↔ d ∈ datosDe atts) ∧ c.val = vistos.length := by
  unfold stf.contar_datos_distintos at h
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
           st.latest_finalized.slot d.target.slot = ok sb) :
    sb.bits.val = st.justified_slots.bits.val.set
      (d.target.slot.val - st.latest_finalized.slot.val - 1) true := by
  have hlt : st.latest_finalized.slot.val < d.target.slot.val := hc.2.1.1
  obtain ⟨o, ho, hn, hval⟩ :=
    JS.relative_index_eq d.target.slot st.latest_finalized.slot
  rcases JS.set_justified_eq _ _ _ _ h with ⟨hnone, -⟩ | ⟨ix, hix, -, hset⟩
  · rw [ho] at hnone
    cases hnone
    have := hn.mp rfl
    omega
  · rw [ho] at hix
    cases hix
    have e := hval ix rfl
    rw [h64, Nat.mod_eq_of_lt (by scalar_tac)] at e
    rw [hset, e]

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
            obtain ⟨sb, hset, hbody0⟩ := bind_da_ok hbody0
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
            · have hdeja := try_finalize_finaliza h64 _ _ _ _ _ _ hfin' hF
              exact ⟨st4, ap1, j4, none, d, rfl, hd,
                Paso.finaliza state st4 j j1 j2 j3 j4 p.val sb hc hsi hdentro hent hsum
                  hmas hbit hsac hF hdeja⟩
            · have hno := try_finalize_no_finaliza h64 _ _ _ _ _ _ hfin' hF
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
  obtain ⟨i1, hi1, h⟩ := bind_da_ok h
  obtain ⟨b, hb, h⟩ := bind_da_ok h
  have em : m0.entradas = [] := by
    simp [std.collections.hash.map.HashMapKVRandomStateGlobal.new] at hm0
    rw [← hm0]
  have ea : a.val = st.latest_finalized.slot.val + 1 := by
    have := add_valor_u64 _ _ _ ha
    simpa using this
  have ei : i1.val = st.historical_block_hashes.items.val.length :=
    NP4.de_total (ssz_len_total st.historical_block_hashes) hi1
  have eb : b = UScalar.cast .U64 i1 := by
    have hb' : (ok (UScalar.cast .U64 i1) : RustM Std.U64) = ok b := hb
    simp only [RustM.ok.injEq] at hb'
    exact hb'.symm
  have ebv : b.val = st.historical_block_hashes.items.val.length := by
    rw [eb, HDR.cast_u64_de_usize h64, ei]
  obtain ⟨n, hn, hvis⟩ := of_triple_mayThrow
    (construir_rts_loop_exacta h64 a b _ _ _ _ _ _ _ _ _ _ _ m0
      (fun r => by rw [em]; rfl)) h
  refine ⟨n, by omega, ?_⟩
  rw [← ea]
  exact hvis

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
  by_cases hge : d.target.slot ≥ st.latest_justified.slot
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
    (HDR.anclado st pr).latest_justified.slot = st.latest_justified.slot ∧
    (HDR.anclado st pr).latest_finalized.slot = st.latest_finalized.slot ∧
    (HDR.anclado st pr).justified_slots = st.justified_slots := by
  unfold HDR.anclado
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- `process_block_header` conserva el invariante, acepte o rechace: anclar
    cambia las raices y no los slots, y extender la ventana no pierde
    bits. -/
theorem header_conserva (h64 : UScalarTy.Usize.numBits = 64) (state st' : tipos.State)
    (block : tipos.Block) (res : core.result.Result Unit stf.Error)
    (h : stf.process_block_header state block = ok (res, st'))
    (hb : JustBien state) : JustBien st' := by
  cases res with
  | Err e =>
    rcases HDR.process_block_header_rechaza h64 state st' block e h with
      e1 | ⟨pr, g, l, -, -, e1⟩
    · rw [e1]
      exact hb
    · rw [e1]
      obtain ⟨a1, a2, a3⟩ := anclado_slots state pr
      exact justBien_de_campos hb a1 a2 a3
  | Ok u =>
    cases u
    obtain ⟨pr, br, -, -, -, hd1, -, u, -, hext⟩ :=
      HDR.process_block_header_deja h64 state st' block h
    obtain ⟨a1, a2, a3⟩ := anclado_slots state pr
    have e1 : st'.latest_justified.slot = state.latest_justified.slot := by
      rw [hd1]
      exact a1
    have e2 : st'.latest_finalized.slot = state.latest_finalized.slot := by
      rw [hd1]
      exact a2
    unfold JustBien Justificado at *
    rw [e1, e2]
    rcases hb with hle | hbit
    · exact Or.inl hle
    · exact Or.inr (JS.extend_to_slot_no_pierde_bits _ _ _ _ hext _ _ hbit)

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
   si ademas falla el chequeo del orden; lo de aca sigue valiendo igual.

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

#print axioms bind_da_ok
#print axioms try_finalize_no_retrocede
#print axioms try_finalize_no_toca_justified
#print axioms ST3.process_attestations_loop_no_retrocede
#print axioms ST3.process_attestations_no_retrocede
#print axioms ST3.process_slots_no_toca_checkpoints
#print axioms ST3F.process_attestations_fin_no_retrocede
#print axioms ST3H.process_block_header_no_mueve_slots
#print axioms ST3T.process_block_no_retrocede
#print axioms ST3.state_transition_no_retrocede
#print axioms ST7.h256_eq_true
#print axioms ST7.process_attestations_adelante
#print axioms ST7.process_block_header_no_toca_checkpoints
#print axioms ST7.state_transition_adelante
#print axioms ST1.process_slots_avanza
#print axioms ST1.process_slots_rechaza
#print axioms ST2.process_block_header_slot
#print axioms ST2.state_transition_conserva_no_genesis
#print axioms ST4.state_transition_justificado_ge_finalizado
#print axioms ST6.finalizacion_irreversible
#print axioms JS.set_luego_is_justified
#print axioms JS.extend_to_slot_no_pierde_bits
#print axioms JS.shift_window_corre
#print axioms JS.extend_to_slot_conserva_respuestas
#print axioms JS.finalizar_conserva_justificados
#print axioms NP.is_slot_justified_total
#print axioms NP.set_justified_total
#print axioms NP.set_justified_panico
#print axioms NP.set_justified_tras_voto_valido
#print axioms NP.extend_to_slot_devuelve
#print axioms NP.shift_window_devuelve
#print axioms NP.finalizar_conserva_justificados_total
#print axioms VC.tras_header_cubre
#print axioms VC.tras_header_rechaza
#print axioms VI.state_transition_conserva_ventana
#print axioms VI.state_transition_ventana_justa
#print axioms VI.tras_header_rechaza_inv
#print axioms HC.header_acepta_slot_acotado
#print axioms HC.state_transition_conserva_acotado
#print axioms HC.shift_window_no_falla
#print axioms NP2.current_proposer_eq
#print axioms NP2.is_proposer_total
#print axioms NP2.slot_is_justifiable_total
#print axioms NP2.matches_chain_total
#print axioms NP2.is_valid_vote_total
#print axioms NP3.process_slots_devuelve
#print axioms NP3.process_block_header_devuelve
#print axioms NP4.claves_ordenadas_devuelve
#print axioms NP4.serialize_justifications_devuelve
#print axioms MV.construir_mapa_acotado
#print axioms MV.loop_conserva_acotado
#print axioms MV.serialize_tras_attestations_devuelve
#print axioms NP5.filtrado_devuelve
#print axioms NP5.try_finalize_devuelve
#print axioms NP5.try_finalize_devuelve_inv
#print axioms NP6.contar_datos_devuelve
#print axioms NP6.hay_raiz_cero_devuelve
#print axioms NP6.primer_bit_devuelve
#print axioms NP6.votos_vacios_devuelve
#print axioms NP6.poner_si_falta_devuelve
#print axioms NP6.marcar_votos_devuelve
#print axioms NP6.cuenta_votos_devuelve
#print axioms NP6.sin_devuelve
#print axioms NP6.construir_mapa_devuelve
#print axioms NP6.construir_rts_devuelve
#print axioms NP7.process_attestations_devuelve
#print axioms NP7.process_attestations_devuelve_inv
#print axioms NP8.process_block_devuelve
#print axioms NP8.state_transition_devuelve
#print axioms NP4.h256_cmp_devuelve
#print axioms NP6.hashmap_devuelve
#print axioms RV.state_transition_no_toca_validadores
#print axioms RV.state_transition_conserva_hipotesis
#print axioms GEN.genesis_devuelve
#print axioms GEN.genesis_exige_validadores
#print axioms GEN.genesis_cumple_hipotesis
#print axioms GEN.alcanzable_cumple
#print axioms GEN.st4_alcanzable
#print axioms GEN.state_transition_devuelve_alcanzable
#print axioms G7.aceptar_saca_del_genesis
#print axioms G7.state_transition_conserva_inv7
#print axioms G7.alcanzable_inv7
#print axioms G7.justificado_en_el_historial
#print axioms G7.st7_alcanzable
#print axioms ORD.comparacion_es_lexicografica
#print axioms ORD.claves_ordenadas_ordena
#print axioms ORD.claves_ordenadas_canonica
#print axioms ORD.serialize_escribe_ordenado
#print axioms ORD.serialize_raices_canonicas
#print axioms RZ.h256_eq_iff
#print axioms RZ.poner_si_falta_no_repite
#print axioms RZ.state_transition_conserva_raices
#print axioms RZ.alcanzable_raices
#print axioms RZ.raices_pendientes_acotadas
#print axioms RZ.process_attestations_devuelve_con_invariante
#print axioms RZ.state_transition_devuelve_con_invariante
#print axioms RZ.state_transition_devuelve_desde_genesis
#print axioms CAN.volcar_votos_mismas
#print axioms CAN.serialize_no_depende_del_orden
#print axioms CAN.serialize_canonica
#print axioms EX.slot_is_justifiable_exacta
#print axioms EX.slot_is_justifiable_regla
#print axioms EX.slot_is_justifiable_pronic_grande
#print axioms EX.matches_chain_exacta
#print axioms EX.coincide_64
#print axioms EX.is_valid_vote_guardas
#print axioms EX.is_slot_justified_exacta
#print axioms EX.is_valid_vote_acepta_iff
#print axioms EX.is_valid_vote_error_iff
#print axioms EX.is_valid_vote_rechaza_iff
#print axioms EX.is_valid_vote_descarta_iff
#print axioms FIN.hay_slot_justificable_exacta
#print axioms FIN.quedaB_iff
#print axioms FIN.try_finalize_no_finaliza
#print axioms FIN.try_finalize_finaliza
#print axioms FIN.try_finalize_raices
#print axioms FIN.try_finalize_exacta
#print axioms PS.process_slots_exacta
#print axioms PS.process_slots_es_el_lazo
#print axioms PS.process_slots_no_es_el_lazo
#print axioms SER.voto_exacta
#print axioms SER.serialize_exacta
#print axioms VOT.cuenta_votos_exacta
#print axioms VOT.marcar_votos_exacta
#print axioms VOT.agregar_bit
#print axioms VOT.agregar_y_contar
#print axioms VOT.vuelta_sin_supermayoria
#print axioms VOT.vuelta_con_supermayoria
#print axioms ATA.poner_es_agregar
#print axioms ATA.construir_mapa_directo_es_buscando
#print axioms ATA.posiciones_de_es_posicion
#print axioms MVX.ne_h256_exacta
#print axioms MVX.poner_si_falta_exacta
#print axioms MVX.sin_exacta
#print axioms HDR.process_block_header_exacta
#print axioms HDR.process_block_header_acepta_iff
#print axioms HDR.process_block_header_deja
#print axioms HDR.process_block_header_rechaza
#print axioms CMP.vuelta_fin
#print axioms CMP.vuelta_ya_fallo
#print axioms CMP.vuelta_voto_descartado
#print axioms CMP.vuelta_voto_invalida
#print axioms CMP.vuelta_bits_vacios
#print axioms CMP.vuelta_bit_fuera
#print axioms CMP.lazo_tras_error
#print axioms CMP.hay_raiz_cero_exacta
#print axioms CMP.process_attestations_exacta
#print axioms DAT.attdata_eq_iff
#print axioms DAT.dato_es_exacta
#print axioms DAT.dato_visto_exacta
#print axioms DAT.contar_datos_exacta
#print axioms DAT.contar_datos_cualquiera
#print axioms SEG.votos_del_segmento_exacta
#print axioms SEG.construir_mapa_exacta
#print axioms SEG.construir_mapa_votos
#print axioms SEG.construir_mapa_alcanzable
#print axioms IDA.state_transition_conserva_orden
#print axioms IDA.alcanzable_orden
#print axioms IDA.ida_y_vuelta
#print axioms IDA.ida_y_vuelta_alcanzable
#print axioms IDA.sin_attestations_no_cambia
#print axioms ESP.votos_vacios_exacta
#print axioms ESP.bits_en_uno_exacta
#print axioms ESP.primer_bit_exacta
#print axioms ESP.bit_del_target
#print axioms ESP.vuelta_es_paso
#print axioms ESP.lazo_corre
#print axioms ESP.process_attestations_acepta_es_correr
#print axioms ESP.poner_si_falta_primera
#print axioms UNI.paso_unico
#print axioms UNI.corre_unico
#print axioms UNI.deja_unico
#print axioms UNI.acepta_deja
#print axioms DIC.dic_voto
#print axioms DIC.dic_sacada
#print axioms DIC.dic_finalizado
#print axioms DIC.paso_a_dic
#print axioms DIC.corre_a_dic
#print axioms DIC.dic_inicial
#print axioms DIC.serializa_dic
#print axioms DIC.acepta_deja_dic
#print axioms DIC.acepta_deja_dic_alcanzable
#print axioms RTS.hm_buscar_exacta
#print axioms RTS.hm_poner_exacta
#print axioms RTS.construir_rts_exacta
#print axioms RTS.queda_pura
#print axioms RTS.acepta_deja_puro
#print axioms RTS.acepta_deja_puro_alcanzable
#print axioms JB.paso_conserva
#print axioms JB.corre_conserva
#print axioms JB.state_transition_conserva_just
#print axioms JB.alcanzable_just
#print axioms JB.sin_empate_alcanzable
#print axioms ABS.pasoD_a_abstracto
#print axioms ABS.pasoA_unico
#print axioms ABS.correA_unico
#print axioms ABS.escribeD_unico
#print axioms ABS.dejaA_unico
#print axioms ABS.acepta_dejaA
#print axioms ABS.acepta_dejaA_alcanzable
#print axioms RAP.raices_en_orden_exacta
#print axioms RAP.camino_rapido
#print axioms RAP.camino_rapido_alcanzable
#print axioms RAP.camino_lento_no_alcanzable
#print axioms GZ.h256_default_cero
#print axioms GZ.checkpoint_default_cero
#print axioms GZ.genesis_raiz
#print axioms ABS.cumple_haceA
#print axioms ABS.haceA_unico
#print axioms ABS.process_attestations_haceA
#print axioms ABS.process_attestations_haceA_alcanzable
#print axioms MV.poner_al_final_formas_spec
#print axioms MV.construir_mapa_desde_orden_acotados_spec
#print axioms NP6.ordenar_indices_total
#print axioms NP6.orden_valido_total
#print axioms NP6.construir_mapa_desde_orden_total
#print axioms RZ.construir_mapa_desde_orden_buenas
#print axioms SEG.construir_mapa_desde_orden_exacta
#print axioms SEG.construir_mapa_entradas
