import Wifi.TeoremasCrc

/-!
# Una trama, tic por tic (demostrado sobre las reglas)

Estos teoremas hablan de las funciones de `Especificacion.lean`, sin circuitos.
Que los circuitos hacen lo mismo que esas funciones se demuestra aparte, en
`TeoremasCircuito.lean`.

Se sigue a una trama desde que se pide mandarla hasta que el receptor avisa
que termino. Los tiempos, contando desde el tic `t` en que se pide:

    tic t                  se pide enviar; el emisor estaba en reposo
    tics t+1  a t+16       el arranque: 16 ceros, mezclados
                           (en los 7 primeros el receptor arma la semilla)
    tics t+17 a t+16+n     los n bits de la trama
    tics t+17+n a t+48+n   los 32 bits del control
    tic t+49+n             no hay mas senal: el receptor avisa que termino

Lo que se demuestra, para cualquier trama, cualquier largo y cualquier semilla:

- por el aire va todo eso mezclado con la secuencia de la semilla;
- el receptor queda con el mismo mezclador que el emisor, sin que nadie le
  diga la semilla;
- lo que entrega el receptor, bit por bit, es lo que se mando, dado vuelta
  solo donde hubo ruido.
-/

namespace Wifi

/-! ## Las cuentas de los contadores -/

theorem cuenta_mas_uno (j : Nat) : BitVec.ofNat 5 j + 1#5 = BitVec.ofNat 5 (j + 1) := by
  rw [BitVec.ofNat_add]

theorem cuenta_distinta (j k : Nat) (hj : j < 32) (hk : k < 32) (h : j ≠ k) :
    BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
  intro he
  have := congrArg BitVec.toNat he
  simp at this
  omega

theorem cuenta_menor (j k : Nat) (hj : j < 32) (hk : k < 32) :
    (BitVec.ofNat 5 j).ult (BitVec.ofNat 5 k) = decide (j < k) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]

/-! ## Un tic de cada uno, segun en que parte esta -/

/-- Un estado del receptor es sus dos registros. -/
theorem Receptor.igual (s : Receptor.Estado) (c : BitVec 5) (m : BitVec 7)
    (hc : s.cuenta = c) (hm : s.mezcla = m) : s = { cuenta := c, mezcla := m } := by
  cases s
  simp_all

theorem Emisor.paso_reposo (s : Emisor.Estado) (sem : BitVec 7) (dato : Bool)
    (h : s.fase = 0#2) :
    Emisor.siguiente s true sem dato =
      { fase := 1#2, cuenta := 0#5, mezcla := sem, crc := 0xFFFFFFFF#32 } := by
  simp [Emisor.siguiente, h]

theorem Emisor.paso_arranque (c : BitVec 5) (m : BitVec 7) (crc : BitVec 32) (enviar : Bool)
    (sem : BitVec 7) (dato : Bool) :
    Emisor.siguiente { fase := 1#2, cuenta := c, mezcla := m, crc := crc } enviar sem dato =
      { fase := if c = 15#5 then 2#2 else 1#2, cuenta := c + 1#5, mezcla := avanza m,
        crc := crc } := rfl

theorem Emisor.paso_trama (c : BitVec 5) (m : BitVec 7) (crc : BitVec 32)
    (sem : BitVec 7) (dato : Bool) :
    Emisor.siguiente { fase := 2#2, cuenta := c, mezcla := m, crc := crc } true sem dato =
      { fase := 2#2, cuenta := c, mezcla := avanza m, crc := pasoCrc crc dato } := rfl

theorem Emisor.paso_corte (c : BitVec 5) (m : BitVec 7) (crc : BitVec 32)
    (sem : BitVec 7) (dato : Bool) :
    Emisor.siguiente { fase := 2#2, cuenta := c, mezcla := m, crc := crc } false sem dato =
      { fase := 3#2, cuenta := 1#5, mezcla := avanza m, crc := crc >>> 1 } := rfl

theorem Emisor.paso_control (c : BitVec 5) (m : BitVec 7) (crc : BitVec 32) (enviar : Bool)
    (sem : BitVec 7) (dato : Bool) :
    Emisor.siguiente { fase := 3#2, cuenta := c, mezcla := m, crc := crc } enviar sem dato =
      { fase := if c = 31#5 then 0#2 else 3#2, cuenta := c + 1#5, mezcla := avanza m,
        crc := crc >>> 1 } := rfl

/-! ## La trama que se manda -/

/-- **Se manda una trama.** En el tic `t` el emisor esta en reposo y le piden
    enviar, con la semilla `sem`. Desde el tic `t + 17` le dan los `n` bits de
    `d`, uno por tic, con `enviar` en 1. En el tic `t + 17 + n` bajan `enviar`.
    No se pide nada sobre lo que el emisor o el receptor hicieron antes. -/
structure Manda (es : Nat → Entrada) (t n : Nat) (sem : BitVec 7) (d : Nat → Bool) : Prop where
  libre : activoEn es t = false
  empezar : (es t).enviar = true
  semilla : (es t).semilla = sem
  seguir : ∀ k, k < n → (es (t + 17 + k)).enviar = true ∧ (es (t + 17 + k)).dato = d k
  cortar : (es (t + 17 + n)).enviar = false

section Trama

variable {es : Nat → Entrada} {t n : Nat} {sem : BitVec 7} {d : Nat → Bool}

theorem tx_paso (m : Nat) :
    (correr es (m + 1)).tx =
      Emisor.siguiente (correr es m).tx (es m).enviar (es m).semilla (es m).dato := rfl

theorem rx_paso (m : Nat) :
    (correr es (m + 1)).rx =
      Receptor.siguiente (correr es m).rx (activoEn es m) (bitRecibido (correr es m) (es m)) :=
  rfl

/-! ### El emisor, parte por parte -/

/-- Durante el arranque. -/
theorem tx_arranque (h : Manda es t n sem d) (j : Nat) (hj : j < 16) :
    (correr es (t + 1 + j)).tx =
      { fase := 1#2, cuenta := BitVec.ofNat 5 j, mezcla := avanzaN j sem,
        crc := 0xFFFFFFFF#32 } := by
  induction j with
  | zero =>
    have hf : (correr es t).tx.fase = 0#2 := by
      have := h.libre
      simpa [activoEn, Emisor.activo] using this
    show (correr es (t + 1)).tx = _
    rw [tx_paso, h.empezar, h.semilla, Emisor.paso_reposo _ _ _ hf]
    rfl
  | succ j ih =>
    show (correr es (t + 1 + j + 1)).tx = _
    rw [tx_paso, ih (by omega), Emisor.paso_arranque,
      if_neg (cuenta_distinta j 15 (by omega) (by omega) (by omega)), cuenta_mas_uno]
    rfl

/-- Durante la trama. -/
theorem tx_trama (h : Manda es t n sem d) (k : Nat) (hk : k ≤ n) :
    (correr es (t + 17 + k)).tx =
      { fase := 2#2, cuenta := 16#5, mezcla := avanzaN (16 + k) sem, crc := crcHasta d k } := by
  induction k with
  | zero =>
    show (correr es (t + 1 + 15 + 1)).tx = _
    rw [tx_paso, tx_arranque h 15 (by omega), Emisor.paso_arranque]
    rfl
  | succ k ih =>
    show (correr es (t + 17 + k + 1)).tx = _
    obtain ⟨he, hd⟩ := h.seguir k (by omega)
    rw [tx_paso, ih (by omega), he, hd, Emisor.paso_trama]
    rfl

/-- Durante el control, despues de su primer bit. -/
theorem tx_control (h : Manda es t n sem d) (i : Nat) (hi : i ≤ 30) :
    (correr es (t + 17 + n + (i + 1))).tx =
      { fase := 3#2, cuenta := BitVec.ofNat 5 (i + 1), mezcla := avanzaN (16 + n + (i + 1)) sem,
        crc := crcHasta d n >>> (i + 1) } := by
  induction i with
  | zero =>
    show (correr es (t + 17 + n + 1)).tx = _
    rw [tx_paso, tx_trama h n (Nat.le_refl n), h.cortar, Emisor.paso_corte]
    rfl
  | succ i ih =>
    show (correr es (t + 17 + n + (i + 1) + 1)).tx = _
    rw [tx_paso, ih (by omega), Emisor.paso_control,
      if_neg (cuenta_distinta (i + 1) 31 (by omega) (by omega) (by omega)), cuenta_mas_uno,
      LambdaHDL.Streaming.ushiftRight_ushiftRight']
    rfl

/-- Al terminar el control el emisor vuelve al reposo. -/
theorem tx_fin (h : Manda es t n sem d) : activoEn es (t + 17 + n + 32) = false := by
  show Emisor.activo (correr es (t + 17 + n + (30 + 1) + 1)).tx = false
  rw [tx_paso, tx_control h 30 (by omega), Emisor.paso_control]
  rfl

/-- **Lo que hace el emisor en cada tic de la trama.** En el tic `t + 1 + j`,
    para `j` de 0 a `47 + n`: hay senal, su mezclador es el de la semilla
    avanzado `j` veces, y el bit que quiere mandar es el que toca: un cero del
    arranque, un bit de la trama o un bit del control. -/
theorem tx_en_la_trama (h : Manda es t n sem d) (j : Nat) (hj : j < 48 + n) :
    activoEn es (t + 1 + j) = true ∧ (correr es (t + 1 + j)).tx.mezcla = avanzaN j sem ∧
    claroEn es (t + 1 + j) = campo d n j := by
  by_cases h1 : j < 16
  · -- El arranque.
    have hs := tx_arranque h j h1
    refine ⟨?_, ?_, ?_⟩
    · simp [activoEn, Emisor.activo, hs]
    · rw [hs]
    · simp [claroEn, Emisor.claro, hs, campo, h1]
  · by_cases h2 : j < 16 + n
    · -- Un bit de la trama.
      obtain ⟨k, rfl⟩ : ∃ k, j = 16 + k := ⟨j - 16, by omega⟩
      have e : t + 1 + (16 + k) = t + 17 + k := by omega
      have hs := tx_trama h k (by omega)
      obtain ⟨he, hd⟩ := h.seguir k (by omega)
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · simp [activoEn, Emisor.activo, hs]
      · rw [hs]
      · simp [claroEn, Emisor.claro, hs, he, hd, campo, conFcs, show k < n by omega]
    · by_cases h3 : j = 16 + n
      · -- El primer bit del control: `enviar` acaba de bajar.
        subst h3
        have e : t + 1 + (16 + n) = t + 17 + n := by omega
        have hs := tx_trama h n (Nat.le_refl n)
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · simp [activoEn, Emisor.activo, hs]
        · rw [hs]
        · simp [claroEn, Emisor.claro, hs, h.cortar, campo, conFcs, bitFcs]
      · -- Los demas bits del control.
        obtain ⟨i, rfl⟩ : ∃ i, j = 16 + n + (i + 1) := ⟨j - 16 - n - 1, by omega⟩
        have e : t + 1 + (16 + n + (i + 1)) = t + 17 + n + (i + 1) := by omega
        have hs := tx_control h i (by omega)
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · simp [activoEn, Emisor.activo, hs]
        · rw [hs]
        · have e2 : 16 + n + (i + 1) - 16 - n = i + 1 := by omega
          simp [claroEn, Emisor.claro, hs, campo, conFcs, bitFcs, e2, h1,
            show ¬ (16 + n + (i + 1) - 16 < n) by omega]

/-- **Lo que va por el aire.** En el tic `t + 1 + j` el emisor pone en el aire
    el bit que toca, dado vuelta segun la secuencia de la semilla. -/
theorem aire_en_la_trama (h : Manda es t n sem d) (j : Nat) (hj : j < 48 + n) :
    aireEn es (t + 1 + j) = (campo d n j != secuencia sem j) := by
  obtain ⟨ha, hm, hc⟩ := tx_en_la_trama h j hj
  have hc' : Emisor.claro (correr es (t + 1 + j)).tx (es (t + 1 + j)).enviar
      (es (t + 1 + j)).dato = campo d n j := hc
  have ha' : Emisor.activo (correr es (t + 1 + j)).tx = true := ha
  simp [aireEn, Emisor.mezclado, ha', hc', hm, secuencia]

/-! ### El receptor, parte por parte -/

/-- Lo que le llega al receptor en el tic `t + 1 + j`: lo del aire, dado
    vuelta si hubo ruido. -/
theorem llega_en_la_trama (h : Manda es t n sem d) (j : Nat) (hj : j < 48 + n) :
    bitRecibido (correr es (t + 1 + j)) (es (t + 1 + j)) =
      ((campo d n j != secuencia sem j) != (es (t + 1 + j)).ruido) := by
  have := aire_en_la_trama h j hj
  simp only [aireEn] at this
  simp [bitRecibido, this]

/-- **El receptor arma la semilla.** Si no hay ruido en los 7 primeros bits,
    despues de `j` de ellos el mezclador del receptor ya coincide con el del
    emisor salvo en sus `7 - j` bits de arriba. No importa que tenia antes. -/
theorem rx_semilla (h : Manda es t n sem d)
    (hlimpio : ∀ j, j < 7 → (es (t + 1 + j)).ruido = false) (j : Nat) (hj : j ≤ 7) :
    (correr es (t + 1 + j)).rx.cuenta = BitVec.ofNat 5 j ∧
    (correr es (t + 1 + j)).rx.mezcla <<< (7 - j) = avanzaN j sem <<< (7 - j) := by
  induction j with
  | zero =>
    show (correr es (t + 1)).rx.cuenta = _ ∧ _
    rw [rx_paso, h.libre]
    exact ⟨rfl, by rw [corrido_siete, corrido_siete]⟩
  | succ j ih =>
    obtain ⟨hc, hm⟩ := ih (by omega)
    show (correr es (t + 1 + j + 1)).rx.cuenta = _ ∧
      (correr es (t + 1 + j + 1)).rx.mezcla <<< (7 - (j + 1)) = _
    have hll := llega_en_la_trama h j (by omega)
    have hcampo : campo d n j = false := by simp [campo, show j < 16 by omega]
    rw [hcampo, hlimpio j (by omega)] at hll
    have hll' : bitRecibido (correr es (t + 1 + j)) (es (t + 1 + j)) =
        saleMezcla (avanzaN j sem) := by simpa [secuencia] using hll
    have hult : (correr es (t + 1 + j)).rx.cuenta.ult 7#5 = true := by
      rw [hc, cuenta_menor j 7 (by omega) (by omega)]
      simp; omega
    rw [rx_paso, (tx_en_la_trama h j (by omega)).1, hll']
    simp only [Receptor.siguiente, hult, if_true]
    refine ⟨by rw [hc, cuenta_mas_uno], ?_⟩
    apply entra_corrido
    rw [show 7 - (j + 1) + 1 = 7 - j by omega]
    exact hm

/-- Desde el bit 7 del arranque, el receptor tiene el mismo mezclador que el
    emisor. -/
theorem rx_arranque (h : Manda es t n sem d)
    (hlimpio : ∀ j, j < 7 → (es (t + 1 + j)).ruido = false) (m : Nat) (hm : m ≤ 9) :
    (correr es (t + 1 + (7 + m))).rx =
      { cuenta := BitVec.ofNat 5 (7 + m), mezcla := avanzaN (7 + m) sem } := by
  induction m with
  | zero =>
    obtain ⟨hc, hmz⟩ := rx_semilla h hlimpio 7 (Nat.le_refl 7)
    simp only [Nat.sub_self, BitVec.shiftLeft_zero] at hmz
    exact Receptor.igual _ _ _ hc hmz
  | succ m ih =>
    show (correr es (t + 1 + (7 + m) + 1)).rx = _
    rw [rx_paso, ih (by omega), (tx_en_la_trama h (7 + m) (by omega)).1]
    have h7 : (BitVec.ofNat 5 (7 + m)).ult 7#5 = false := by
      rw [cuenta_menor (7 + m) 7 (by omega) (by omega)]
      simp
    have h16 : (BitVec.ofNat 5 (7 + m)).ult 16#5 = true := by
      rw [cuenta_menor (7 + m) 16 (by omega) (by omega)]
      simp; omega
    simp only [Receptor.siguiente, h7, h16, if_true]
    rw [cuenta_mas_uno]
    rfl

/-- Durante la trama y su control, lo mismo. -/
theorem rx_trama (h : Manda es t n sem d)
    (hlimpio : ∀ j, j < 7 → (es (t + 1 + j)).ruido = false) (k : Nat) (hk : k ≤ n + 32) :
    (correr es (t + 17 + k)).rx = { cuenta := 16#5, mezcla := avanzaN (16 + k) sem } := by
  induction k with
  | zero => exact rx_arranque h hlimpio 9 (Nat.le_refl 9)
  | succ k ih =>
    show (correr es (t + 17 + k + 1)).rx = _
    have e : t + 17 + k = t + 1 + (16 + k) := by omega
    have ha := (tx_en_la_trama h (16 + k) (by omega)).1
    rw [← e] at ha
    rw [rx_paso, ih (by omega), ha]
    rfl

/-! ### Lo que se ve desde afuera -/

/-- **Lo que entrega el receptor.** En el tic `t + 17 + k`, para `k` de 0 a
    `n + 31`, el receptor entrega un bit, y es el bit `k` de "la trama y su
    control", dado vuelta solo si en ese tic hubo ruido. El verificador no se
    esta limpiando. -/
theorem entrega_en_la_trama (h : Manda es t n sem d)
    (hlimpio : ∀ j, j < 7 → (es (t + 1 + j)).ruido = false) (k : Nat) (hk : k < n + 32) :
    saleEn es (t + 17 + k) = true ∧
    recibidoEn es (t + 17 + k) = (conFcs d n k != (es (t + 17 + k)).ruido) ∧
    limpiarEn es (t + 17 + k) = false := by
  have e : t + 17 + k = t + 1 + (16 + k) := by omega
  have hrx := rx_trama h hlimpio k (by omega)
  have ha := (tx_en_la_trama h (16 + k) (by omega)).1
  have hll := llega_en_la_trama h (16 + k) (by omega)
  rw [← e] at ha hll
  have hcampo : campo d n (16 + k) = conFcs d n k := by simp [campo]
  refine ⟨?_, ?_, ?_⟩
  · simp [saleEn, Receptor.sale, ha, hrx, BitVec.ult]
  · simp only [recibidoEn, Receptor.claro, hll, hrx, hcampo, secuencia]
    cases conFcs d n k <;> cases saleMezcla (avanzaN (16 + k) sem) <;>
      cases (es (t + 17 + k)).ruido <;> rfl
  · simp [limpiarEn, Receptor.limpiar, hrx, BitVec.ult]

/-- En el ultimo tic del arranque el verificador todavia se esta limpiando. -/
theorem limpia_antes_de_la_trama (h : Manda es t n sem d)
    (hlimpio : ∀ j, j < 7 → (es (t + 1 + j)).ruido = false) :
    limpiarEn es (t + 16) = true := by
  have hrx := rx_arranque h hlimpio 8 (by omega)
  have e : t + 1 + (7 + 8) = t + 16 := by omega
  rw [e] at hrx
  simp [limpiarEn, Receptor.limpiar, hrx, BitVec.ult]

/-- **El final.** En el tic `t + 17 + n + 32` ya no hay senal, el receptor
    avisa que la trama termino y el verificador sigue sin limpiarse: es el
    momento de mirar el veredicto. -/
theorem termina_la_trama (h : Manda es t n sem d)
    (hlimpio : ∀ j, j < 7 → (es (t + 1 + j)).ruido = false) :
    activoEn es (t + 17 + n + 32) = false ∧ terminoEn es (t + 17 + n + 32) = true ∧
    limpiarEn es (t + 17 + n + 32) = false := by
  have hrx := rx_trama h hlimpio (n + 32) (Nat.le_refl _)
  have e : t + 17 + (n + 32) = t + 17 + n + 32 := by omega
  rw [e] at hrx
  have ha := tx_fin h
  refine ⟨ha, ?_, ?_⟩
  · simp [terminoEn, Receptor.termino, ha, hrx, BitVec.ult]
  · simp [limpiarEn, Receptor.limpiar, hrx, BitVec.ult]

end Trama

end Wifi
