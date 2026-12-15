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
   Herramienta: conversiones y sumas chequeadas (dic 2026)

   Desde el porte del parche de ethlambda, el Rust ya no convierte con `as`
   ni suma a secas en los lugares donde un estado mal formado podia hacerlo
   desbordar: pasa por `a_usize` (el reemplazo de `usize::try_from`) y por
   `checked_add`. Estos tres lemas dicen que devuelve cada una cuando
   termina, para poder abrirlas como cualquier otro bind.
   =========================================================================== -/

open mini_stf in
theorem a_usize_da (x : Std.U64) (r : core.option.Option Std.Usize)
    (h : justified_slots_ops.a_usize x = ok r) :
    (r = none ∧ ¬ x ≤ UScalar.cast .U64 core.num.Usize.MAX) ∨
    (r = some (UScalar.cast .Usize x) ∧ x ≤ UScalar.cast .U64 core.num.Usize.MAX) := by
  unfold justified_slots_ops.a_usize at h
  simp only [lift] at h
  obtain ⟨i, hi, h⟩ := bind_da_ok h
  simp only [RustM.ok.injEq] at hi
  subst hi
  split at h
  · obtain ⟨j, hj, h⟩ := bind_da_ok h
    simp only [RustM.ok.injEq] at hj h
    subst hj; subst h
    exact Or.inr ⟨rfl, by assumption⟩
  · simp only [RustM.ok.injEq] at h
    subst h
    exact Or.inl ⟨rfl, by assumption⟩





theorem suma_chequeada_u64_da (x y : Std.U64) (r : core.option.Option Std.U64)
    (h : core.num.U64.checked_add x y = ok r) :
    (r = none ∧ x.val + y.val > UScalar.max .U64) ∨
    (∃ s, r = some s ∧ s.val = x.val + y.val) := by
  unfold core.num.U64.checked_add core.num.U64.overflowing_add
    rust_primitives.arithmetic.overflowing_add_u64 at h
  have he := UScalar.overflowing_add_eq x y
  obtain ⟨p, hp, h⟩ := bind_da_ok h
  simp only [RustM.ok.injEq] at hp
  subst hp
  generalize UScalar.overflowing_add x y = p at he h
  obtain ⟨a, b⟩ := p
  simp only at he h
  split at he
  · obtain ⟨-, h2⟩ := he
    rw [h2] at h
    simp at h
    subst h
    exact Or.inl ⟨rfl, by assumption⟩
  · obtain ⟨h1, h2⟩ := he
    rw [h2] at h
    simp at h
    subst h
    exact Or.inr ⟨_, rfl, h1⟩

theorem suma_chequeada_usize_da (x y : Std.Usize) (r : core.option.Option Std.Usize)
    (h : core.num.Usize.checked_add x y = ok r) :
    (r = none ∧ x.val + y.val > UScalar.max .Usize) ∨
    (∃ s, r = some s ∧ s.val = x.val + y.val) := by
  unfold core.num.Usize.checked_add core.num.Usize.overflowing_add
    rust_primitives.arithmetic.overflowing_add_usize at h
  have he := UScalar.overflowing_add_eq x y
  obtain ⟨p, hp, h⟩ := bind_da_ok h
  simp only [RustM.ok.injEq] at hp
  subst hp
  generalize UScalar.overflowing_add x y = p at he h
  obtain ⟨a, b⟩ := p
  simp only at he h
  split at he
  · obtain ⟨-, h2⟩ := he
    rw [h2] at h
    simp at h
    subst h
    exact Or.inl ⟨rfl, by assumption⟩
  · obtain ⟨h1, h2⟩ := he
    rw [h2] at h
    simp at h
    subst h
    exact Or.inr ⟨_, rfl, h1⟩

open mini_stf in
/-- `a_usize` devuelve siempre, y que devuelve: la conversion de siempre si
    el numero entra en un `usize`, y nada si no. -/
theorem a_usize_eq (x : Std.U64) :
    justified_slots_ops.a_usize x =
      ok (if x ≤ UScalar.cast .U64 core.num.Usize.MAX
          then some (UScalar.cast .Usize x) else none) := by
  unfold justified_slots_ops.a_usize
  simp only [lift]
  change (if x ≤ UScalar.cast .U64 core.num.Usize.MAX
          then ok (core.option.Option.Some (UScalar.cast .Usize x))
          else ok core.option.Option.None) = _
  split <;> rfl

open mini_stf in
/-- Si el numero entra en un `usize`, `a_usize` lo devuelve tal cual. -/
theorem a_usize_entra (x : Std.U64) (h : x.val < 2 ^ UScalarTy.Usize.numBits) :
    justified_slots_ops.a_usize x = ok (some (UScalar.cast .Usize x)) ∧
    (UScalar.cast .Usize x).val = x.val := by
  have hc : x ≤ UScalar.cast .U64 core.num.Usize.MAX := by
    simp
    scalar_tac
  refine ⟨by rw [a_usize_eq]; simp only [hc, ↓reduceIte], ?_⟩
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

/-- La suma chequeada devuelve siempre; si no desborda, da la suma. -/
theorem suma_chequeada_u64_eq (x y : Std.U64)
    (h : x.val + y.val ≤ UScalar.max .U64) :
    ∃ s : Std.U64, core.num.U64.checked_add x y = ok (some s) ∧
      s.val = x.val + y.val := by
  unfold core.num.U64.checked_add core.num.U64.overflowing_add
    rust_primitives.arithmetic.overflowing_add_u64
  have he := UScalar.overflowing_add_eq x y
  generalize UScalar.overflowing_add x y = p at he
  obtain ⟨a, b⟩ := p
  simp only at he
  split at he
  · omega
  · obtain ⟨h1, h2⟩ := he
    subst h2
    exact ⟨a, rfl, h1⟩

open mini_stf in
/-- Si `a_usize` devuelve un indice, vale lo mismo que el numero. -/
theorem a_usize_some_val (x : Std.U64) (i : Std.Usize)
    (h : justified_slots_ops.a_usize x = ok (some i)) : i.val = x.val := by
  rcases a_usize_da x _ h with ⟨e, -⟩ | ⟨e, hc⟩
  · cases e
  · injection e with e
    subst e
    have hlt : x.val < 2 ^ UScalarTy.Usize.numBits := by
      simp at hc
      scalar_tac
    exact (a_usize_entra x hlt).2
