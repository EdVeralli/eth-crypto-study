import Wifi.Especificacion
import LambdaHDL.Protocols.Streaming

/-!
# Lo que hay que saber del mezclador y del control de errores

Son cuentas sobre las funciones de `Especificacion.lean`, sin circuitos ni
tics. Aca estan las tres ideas de fondo de la demo:

1. **El receptor deduce la semilla.** Dos mezcladores que reciben los mismos 7
   bits quedan iguales, tuvieran lo que tuvieran antes.
2. **Una trama que llega entera da siempre el mismo numero.** Si por el
   registro del control se pasan los bits de una trama y despues los 32 bits
   de su control, queda `residuo`. Vale para cualquier trama, de cualquier
   largo.
3. **Un bit cambiado se nota siempre.** Si a esa tira se le da vuelta un bit,
   uno solo, en cualquier lugar, ya no queda `residuo`. Tambien para cualquier
   trama y cualquier largo.

De lambda-hdl se usan aca dos lemas chicos sobre vectores de bits que trae en
`Protocols.Streaming`: `extractLsb'_zero_one_eq` y `ushiftRight_ushiftRight'`.
-/

namespace Wifi

/-! ## El mezclador: dos que reciben lo mismo terminan iguales -/

/-- Si dos mezcladores coinciden salvo en sus `k + 1` bits de arriba y a los
    dos les entra el mismo bit, despues coinciden salvo en sus `k` bits de
    arriba. ("Correr `k` lugares" tira justo los `k` bits de arriba.) -/
theorem entra_corrido (a c : BitVec 7) (b : Bool) (k : Nat)
    (h : a <<< (k + 1) = c <<< (k + 1)) : entra a b <<< k = entra c b <<< k := by
  unfold entra
  rw [BitVec.shiftLeft_or_distrib, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
    ← BitVec.shiftLeft_add, Nat.add_comm 1 k, h]

/-- Correr 7 lugares un registro de 7 bits lo deja en cero. -/
theorem corrido_siete (a : BitVec 7) : a <<< 7 = 0#7 :=
  BitVec.shiftLeft_eq_zero (by omega)

/-! ## El control: las cuentas de un paso -/

/-- El numero que se aplica (o no) en un paso. -/
def aplica (c : Bool) : BitVec 32 := if c then polinomio else 0#32

theorem pasoCrc_eq (a : BitVec 32) (b : Bool) :
    pasoCrc a b = (a >>> 1) ^^^ aplica (impar a != b) := rfl

theorem aplica_bne (x y : Bool) : aplica (x != y) = aplica x ^^^ aplica y := by
  cases x <;> cases y <;> simp [aplica]

theorem impar_eq (a : BitVec 32) : impar a = a.getLsbD 0 :=
  LambdaHDL.Streaming.extractLsb'_zero_one_eq a

theorem impar_xor (a b : BitVec 32) : impar (a ^^^ b) = (impar a != impar b) := by
  simp only [impar_eq, BitVec.getLsbD_xor]

/-- **El paso es lineal.** Pasar un bit por dos registros sumados (con xor) es
    lo mismo que pasarlo por uno y sumarle el otro avanzado sin nada. -/
theorem pasoCrc_xor (a e : BitVec 32) (b : Bool) :
    pasoCrc (a ^^^ e) b = pasoCrc a b ^^^ pasoCrc e false := by
  have h0 : aplica false = 0#32 := rfl
  simp only [pasoCrc_eq, impar_xor, aplica_bne, BitVec.ushiftRight_xor_distrib, h0,
    BitVec.xor_zero]
  ac_rfl

/-- Si el bit que entra se da vuelta, el resultado cambia justo en `polinomio`. -/
theorem pasoCrc_not (a : BitVec 32) (b : Bool) :
    pasoCrc a (!b) = pasoCrc a b ^^^ polinomio := by
  have h1 : aplica true = polinomio := rfl
  have hb : (impar a != !b) = ((impar a != b) != true) := by
    cases impar a <;> cases b <;> rfl
  rw [pasoCrc_eq, pasoCrc_eq, hb, aplica_bne, h1, BitVec.xor_assoc]

/-- **El paso sin nada no pierde informacion.** Si un registro avanza un paso
    con un bit en cero y queda en cero, es que ya estaba en cero. -/
theorem pasoCrc_cero (e : BitVec 32) (h : pasoCrc e false = 0#32) : e = 0#32 := by
  rw [pasoCrc_eq] at h
  have hbit : impar e = decide (e.toNat % 2 = 1) := by
    rw [impar_eq]
    simp [BitVec.getLsbD, Nat.testBit_zero]
  cases hi : impar e
  · -- El bit de abajo es 0 y el resto, corrido, da 0: todo era 0.
    rw [hi] at h hbit
    have h2 : e >>> 1 = 0#32 := by simpa [aplica] using h
    have h3 := congrArg BitVec.toNat h2
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h3
    have h4 : e.toNat % 2 ≠ 1 := by simpa using hbit.symm
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · -- El bit de abajo es 1: el resto corrido tendria que ser `polinomio`, que
    -- tiene prendido el bit de mas arriba. No puede ser.
    rw [hi] at h
    have h2 : e >>> 1 = polinomio := by
      have := BitVec.xor_eq_zero_iff.mp h
      simpa [aplica] using this
    have h3 := congrArg BitVec.toNat h2
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, polinomio] at h3
    have := e.isLt
    omega

/-! ## Una trama que llega entera da siempre el mismo numero -/

/-- El registro despues de `k` bits depende solo de esos `k` bits. -/
theorem crcHasta_congr (g g' : Nat → Bool) (k : Nat) (h : ∀ i, i < k → g i = g' i) :
    crcHasta g k = crcHasta g' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show pasoCrc (crcHasta g k) (g k) = pasoCrc (crcHasta g' k) (g' k)
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- Lo que queda de pasar `i` unos por un registro en cero. -/
def unos : Nat → BitVec 32
  | 0 => 0#32
  | i + 1 => pasoCrc (unos i) true

/-- Con 32 unos queda `residuo`. Lo calcula el nucleo de Lean. -/
theorem unos_32 : unos 32 = residuo := by decide

/-- La cuenta de un bit del control. El emisor manda el bit de abajo de su
    registro, negado. Al pasarlo por el registro del receptor, que hasta ahi
    era igual, la parte que depende de la trama se corre un lugar y lo demas
    avanza como si hubiera entrado un 1. -/
theorem pasoCrc_control (x k : BitVec 32) :
    pasoCrc (x ^^^ k) (!(impar x)) = (x >>> 1) ^^^ pasoCrc k true := by
  have hb : ((impar x != impar k) != !(impar x)) = (impar k != true) := by
    cases impar x <;> cases impar k <;> rfl
  rw [pasoCrc_eq, pasoCrc_eq, impar_xor, hb, BitVec.ushiftRight_xor_distrib, BitVec.xor_assoc]

/-- Mientras pasan los bits del control: despues de `i`, en el registro queda
    lo que dejo la trama corrido `i` lugares, mas lo que dejan `i` unos. -/
theorem crc_durante_el_control (d : Nat → Bool) (n i : Nat) :
    crcHasta (conFcs d n) (n + i) = (crcHasta d n >>> i) ^^^ unos i := by
  induction i with
  | zero =>
    have h : crcHasta (conFcs d n) n = crcHasta d n :=
      crcHasta_congr _ _ n (fun k hk => by simp [conFcs, hk])
    simp [unos, h]
  | succ i ih =>
    show pasoCrc (crcHasta (conFcs d n) (n + i)) (conFcs d n (n + i)) = _
    have hb : conFcs d n (n + i) = !(impar (crcHasta d n >>> i)) := by
      simp [conFcs, bitFcs, show ¬ (n + i < n) by omega]
    rw [ih, hb, pasoCrc_control, LambdaHDL.Streaming.ushiftRight_ushiftRight']
    rfl

/-- **Una trama que llega entera da siempre el mismo numero.** Para cualquier
    trama `d` de cualquier largo `n`: pasar por el registro sus `n` bits y los
    32 de su control deja `residuo`. -/
theorem trama_entera_da_el_residuo (d : Nat → Bool) (n : Nat) :
    crcHasta (conFcs d n) (n + 32) = residuo := by
  rw [crc_durante_el_control, unos_32]
  have h : crcHasta d n >>> 32 = 0#32 := BitVec.ushiftRight_eq_zero (by omega)
  simp [h]

/-! ## Un bit cambiado se nota siempre -/

/-- Un registro que avanza `k` pasos sin que le entre nada. -/
def empuja : Nat → BitVec 32 → BitVec 32
  | 0, e => e
  | k + 1, e => pasoCrc (empuja k e) false

/-- Si no era cero, no se vuelve cero por mas que avance. -/
theorem empuja_no_cero (e : BitVec 32) (he : e ≠ 0#32) (k : Nat) : empuja k e ≠ 0#32 := by
  induction k with
  | zero => exact he
  | succ k ih => exact fun h => ih (pasoCrc_cero _ h)

/-- Dos tiras de bits que difieren en un solo lugar, el `j`. Despues de pasar
    por el registro ese bit y `m` mas, los dos registros difieren en
    `polinomio` avanzado `m` pasos. -/
theorem crc_un_bit_cambiado (g g' : Nat → Bool) (j m : Nat) (hj : g' j = !g j)
    (hotros : ∀ i, i < j + 1 + m → i ≠ j → g' i = g i) :
    crcHasta g' (j + 1 + m) = crcHasta g (j + 1 + m) ^^^ empuja m polinomio := by
  induction m with
  | zero =>
    show pasoCrc (crcHasta g' j) (g' j) = pasoCrc (crcHasta g j) (g j) ^^^ polinomio
    rw [crcHasta_congr g' g j (fun i hi => hotros i (by omega) (by omega)), hj, pasoCrc_not]
  | succ m ih =>
    show pasoCrc (crcHasta g' (j + 1 + m)) (g' (j + 1 + m)) =
      pasoCrc (crcHasta g (j + 1 + m)) (g (j + 1 + m)) ^^^ pasoCrc (empuja m polinomio) false
    rw [ih (fun i hi hne => hotros i (by omega) hne), hotros (j + 1 + m) (by omega) (by omega),
      pasoCrc_xor]

/-- **Un bit cambiado se nota siempre.** Para cualquier trama `d` de cualquier
    largo `n`: si a la tira "trama y control" se le da vuelta un solo bit, el
    `j`, y los demas quedan igual, el registro no termina en `residuo`. -/
theorem un_bit_cambiado_no_da_el_residuo (d : Nat → Bool) (n : Nat) (g' : Nat → Bool) (j : Nat)
    (hj : j < n + 32) (hcambia : g' j = !conFcs d n j)
    (hotros : ∀ i, i < n + 32 → i ≠ j → g' i = conFcs d n i) :
    crcHasta g' (n + 32) ≠ residuo := by
  obtain ⟨m, hm⟩ : ∃ m, n + 32 = j + 1 + m := ⟨n + 32 - (j + 1), by omega⟩
  rw [hm, crc_un_bit_cambiado (conFcs d n) g' j m hcambia (fun i hi => hotros i (by omega)),
    ← hm, trama_entera_da_el_residuo]
  intro h
  have hne := empuja_no_cero polinomio (by decide) m
  apply hne
  have h2 : residuo ^^^ (residuo ^^^ empuja m polinomio) = residuo ^^^ residuo := by rw [h]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h2
  exact h2

/-- Si no cambia ningun bit, queda `residuo`. -/
theorem sin_cambios_da_el_residuo (d : Nat → Bool) (n : Nat) (g' : Nat → Bool)
    (h : ∀ i, i < n + 32 → g' i = conFcs d n i) : crcHasta g' (n + 32) = residuo := by
  rw [crcHasta_congr g' (conFcs d n) (n + 32) h, trama_entera_da_el_residuo]

end Wifi
