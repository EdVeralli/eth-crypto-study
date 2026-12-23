import Serie.Especificacion
import LambdaHDL.Tactics.BitBlast

/-!
# Lo que se manda es lo que llega (demostrado sobre las reglas)

Estos teoremas hablan de las funciones de `Especificacion.lean`, sin circuitos.
Que los circuitos hacen lo mismo que esas funciones se demuestra aparte, en
`TeoremasCircuito.lean`.

La demostracion tiene tres partes.

1. **El viaje de un byte.** Con todo en reposo, el transmisor toma un byte `b`.
   Se sigue al enlace tic por tic durante 41 tics y se revisa todo lo que
   importa: que hay en la linea, cuando avisa el receptor, que byte muestra, y
   que al final los dos quedan igual que recien encendidos. Esto se hace para
   **los 256 bytes posibles, uno por uno**, y lo verifica el nucleo de Lean.
2. **Como puede estar el enlace.** En cualquier tic, pidan lo que pidan, el
   enlace esta en reposo o esta en algun punto del viaje de un byte que el
   transmisor tomo. No hay otra posibilidad.
3. **Los teoremas.** De 1 y 2 sale que todo byte que el transmisor toma llega
   40 tics despues, igual; que el receptor no avisa nada que no se haya
   mandado; y que la tira de bytes que llegan es la tira de bytes que salieron,
   en el mismo orden, para tiras de cualquier largo.
-/

namespace Serie

/-! ## Parte 1: el viaje de un byte, revisado para los 256 -/

/-- `k` tics seguidos sin pedir nada. -/
def avanzar (s : Estado) : Nat → Estado
  | 0 => s
  | k + 1 => avanzar (siguiente s nada) k

theorem avanzar_succ (s : Estado) (k : Nat) :
    avanzar s (k + 1) = siguiente (avanzar s k) nada := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (siguiente s nada)

/-- El enlace `k + 1` tics despues de que el transmisor, con todo en reposo,
    toma el byte `b`. Durante el viaje no se le pide nada mas. -/
def enViaje (b : BitVec 8) (k : Nat) : Estado :=
  avanzar (siguiente inicial { enviar := true, byte := b }) k

/-- Lo que tiene que cumplir el enlace en el paso `k` del viaje del byte `b`
    (`k` va de 0 a 39):
    - el transmisor esta ocupado;
    - en la linea esta el bit de la trama que corresponde (4 tics cada uno);
    - el receptor avisa en el paso 39 y solo en ese;
    - en el paso 39 el byte que muestra el receptor es `b`. -/
def bienEnPaso (b : BitVec 8) (k : Nat) (s : Estado) : Bool :=
  s.tx.ocupado &&
  (Transmisor.linea s.tx == bitDeTrama b (k / 4)) &&
  (s.rx.aviso == (k == 39)) &&
  (k != 39 || s.rx.armado == b)

/-- Sigue el viaje desde el estado `s`, que es el del paso `k`, durante `f`
    pasos, revisando `bienEnPaso` en cada uno. Al terminar, el enlace tiene que
    estar igual que recien encendido. -/
def revisar (b : BitVec 8) : Nat → Nat → Estado → Bool
  | 0, _, s => decide (s = inicial)
  | f + 1, k, s => bienEnPaso b k s && revisar b f (k + 1) (siguiente s nada)

/-- Si la revision da bien, valen las propiedades paso por paso. -/
theorem revisar_sirve (b : BitVec 8) : ∀ (f k : Nat) (s : Estado), revisar b f k s = true →
    (∀ j, j < f → bienEnPaso b (k + j) (avanzar s j) = true) ∧ avanzar s f = inicial := by
  intro f
  induction f with
  | zero =>
    intro k s h
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    simpa [revisar, avanzar] using h
  | succ f ih =>
    intro k s h
    simp only [revisar, Bool.and_eq_true] at h
    obtain ⟨h0, hr⟩ := h
    obtain ⟨hj, hf⟩ := ih (k + 1) (siguiente s nada) hr
    refine ⟨?_, hf⟩
    intro j hlt
    cases j with
    | zero => exact h0
    | succ j =>
      have hprev := hj j (by omega)
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact hprev

/-- **La revision, para los 256 bytes.** La tactica `bv_cases` de lambda-hdl
    abre un caso por cada valor de `b`, y en cada caso el nucleo de Lean
    calcula el viaje completo, 41 tics. -/
theorem viaje_revisado (b : BitVec 8) :
    revisar b 40 0 (siguiente inicial { enviar := true, byte := b }) = true := by
  bv_cases b <;> decide +kernel

theorem viaje_bien (b : BitVec 8) (k : Nat) (hk : k < 40) :
    bienEnPaso b k (enViaje b k) = true := by
  have h := (revisar_sirve b 40 0 _ (viaje_revisado b)).1 k hk
  rw [Nat.zero_add] at h
  exact h

/-- Las cuatro cosas que dice `bienEnPaso`, por separado. -/
theorem bienEnPaso_partes {b : BitVec 8} {k : Nat} {s : Estado} (h : bienEnPaso b k s = true) :
    s.tx.ocupado = true ∧ Transmisor.linea s.tx = bitDeTrama b (k / 4) ∧
    s.rx.aviso = (k == 39) ∧ (k = 39 → s.rx.armado = b) := by
  unfold bienEnPaso at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun hk => ?_⟩
  cases h4 with
  | inl hne => exact absurd hk hne
  | inr heq => exact heq

/-- Durante el viaje el transmisor esta ocupado. -/
theorem viaje_tx_ocupado (b : BitVec 8) (k : Nat) (hk : k < 40) :
    (enViaje b k).tx.ocupado = true :=
  (bienEnPaso_partes (viaje_bien b k hk)).1

/-- Durante el viaje, en la linea esta el bit de la trama que corresponde. -/
theorem viaje_linea (b : BitVec 8) (k : Nat) (hk : k < 40) :
    Transmisor.linea (enViaje b k).tx = bitDeTrama b (k / 4) :=
  (bienEnPaso_partes (viaje_bien b k hk)).2.1

/-- Durante el viaje el receptor avisa en el paso 39, y solo en ese. -/
theorem viaje_aviso (b : BitVec 8) (k : Nat) (hk : k < 40) :
    (enViaje b k).rx.aviso = true ↔ k = 39 := by
  rw [(bienEnPaso_partes (viaje_bien b k hk)).2.2.1]
  simp

/-- En el paso 39 el receptor muestra el byte que se mando. -/
theorem viaje_armado (b : BitVec 8) : (enViaje b 39).rx.armado = b :=
  (bienEnPaso_partes (viaje_bien b 39 (by omega))).2.2.2 rfl

/-- Al terminar el viaje, los dos quedan igual que recien encendidos. -/
theorem viaje_termina (b : BitVec 8) : enViaje b 40 = inicial :=
  (revisar_sirve b 40 0 _ (viaje_revisado b)).2

/-! ## Parte 2: como puede estar el enlace en un tic cualquiera -/

/-- Mientras el transmisor esta ocupado no escucha pedidos: da lo mismo que le
    pidan algo o que no le pidan nada. -/
theorem ocupado_no_escucha (s : Estado) (p : Pedido) (h : s.tx.ocupado = true) :
    siguiente s p = siguiente s nada := by
  simp [siguiente, Transmisor.siguiente, h]

/-- En reposo y sin pedido, el enlace sigue en reposo. -/
theorem reposo_sin_pedido (p : Pedido) (h : p.enviar = false) :
    siguiente inicial p = inicial := by
  obtain ⟨e, b⟩ := p
  have he : e = false := h
  subst he
  rfl

/-- En reposo y con pedido, empieza el viaje de ese byte. -/
theorem reposo_con_pedido (p : Pedido) (h : p.enviar = true) :
    siguiente inicial p = enViaje p.byte 0 := by
  obtain ⟨e, b⟩ := p
  have he : e = true := h
  subst he
  rfl

/-- Como esta el enlace en el tic `n`. -/
inductive Situacion (ps : Nat → Pedido) (n : Nat) : Prop where
  /-- En reposo: igual que recien encendido. -/
  | reposo (h : correr ps n = inicial)
  /-- Llevando un byte: el transmisor lo tomo en el tic `m`, hace `k + 1` tics. -/
  | viaje (m k : Nat) (hn : n = m + k + 1) (hk : k < 40) (hm : correr ps m = inicial)
      (he : (ps m).enviar = true) (hs : correr ps n = enViaje (ps m).byte k)

/-- **No hay otra posibilidad.** Pidan lo que pidan, en cada tic el enlace esta
    en reposo o en algun punto del viaje de un byte que el transmisor tomo. -/
theorem situacion (ps : Nat → Pedido) (n : Nat) : Situacion ps n := by
  induction n with
  | zero => exact .reposo rfl
  | succ n ih =>
    cases ih with
    | reposo h =>
      cases he : (ps n).enviar with
      | false =>
        refine .reposo ?_
        show siguiente (correr ps n) (ps n) = inicial
        rw [h]
        exact reposo_sin_pedido _ he
      | true =>
        refine .viaje n 0 rfl (by omega) h he ?_
        show siguiente (correr ps n) (ps n) = _
        rw [h]
        exact reposo_con_pedido _ he
    | viaje m k hn hk hm he hs =>
      have hpaso : correr ps (n + 1) = enViaje (ps m).byte (k + 1) := by
        show siguiente (correr ps n) (ps n) = _
        rw [hs, ocupado_no_escucha _ _ (viaje_tx_ocupado _ k hk)]
        exact (avanzar_succ _ k).symm
      by_cases hk' : k + 1 < 40
      · exact .viaje m (k + 1) (by omega) hk' hm he hpaso
      · have h40 : k + 1 = 40 := by omega
        refine .reposo ?_
        rw [hpaso, h40]
        exact viaje_termina _

/-- Si el transmisor toma un byte, es que el enlace entero estaba en reposo. -/
theorem reposo_si_toma (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true) :
    correr ps n = inicial ∧ (ps n).enviar = true := by
  simp only [toma, Transmisor.listo, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨he, hl⟩ := h
  cases situacion ps n with
  | reposo h0 => exact ⟨h0, he⟩
  | viaje m k hn hk hm hem hs =>
    rw [hs, viaje_tx_ocupado _ k hk] at hl
    exact absurd hl (by decide)

/-- Desde el reposo, si se pide enviar en el tic `n`, los 41 tics que siguen
    son el viaje de ese byte. -/
theorem desde_reposo (ps : Nat → Pedido) (n : Nat) (h : correr ps n = inicial)
    (he : (ps n).enviar = true) (k : Nat) (hk : k ≤ 40) :
    correr ps (n + 1 + k) = enViaje (ps n).byte k := by
  induction k with
  | zero =>
    show siguiente (correr ps n) (ps n) = _
    rw [h]
    exact reposo_con_pedido _ he
  | succ k ih =>
    have hprev := ih (by omega)
    show siguiente (correr ps (n + 1 + k)) (ps (n + 1 + k)) = _
    rw [hprev, ocupado_no_escucha _ _ (viaje_tx_ocupado _ k (by omega))]
    exact (avanzar_succ _ k).symm

/-! ## Parte 3: los teoremas -/

/-- **Todo lo que el transmisor toma, llega.** Si en el tic `n` el transmisor
    toma un byte, 40 tics despues el receptor avisa y muestra ese mismo byte.
    Vale para cualquier byte y para cualquier forma de pedir los envios. -/
theorem lo_tomado_llega (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true) :
    llega ps (n + demora) = true ∧ recibido ps (n + demora) = (ps n).byte := by
  obtain ⟨h0, he⟩ := reposo_si_toma ps n h
  have hs := desde_reposo ps n h0 he 39 (by omega)
  have hn : n + demora = n + 1 + 39 := by unfold demora; omega
  unfold llega recibido
  rw [hn, hs]
  exact ⟨(viaje_aviso _ 39 (by omega)).mpr rfl, viaje_armado _⟩

/-- **El receptor no inventa nada.** Si en el tic `n` el receptor avisa, es
    porque 40 tics antes el transmisor tomo un byte, y es ese el que muestra. -/
theorem lo_que_llega_fue_tomado (ps : Nat → Pedido) (n : Nat) (h : llega ps n = true) :
    demora ≤ n ∧ toma ps (n - demora) = true ∧ recibido ps n = (ps (n - demora)).byte := by
  unfold llega at h
  cases situacion ps n with
  | reposo h0 =>
    rw [h0] at h
    exact absurd h (by decide)
  | viaje m k hn hk hm he hs =>
    rw [hs] at h
    have hk39 : k = 39 := (viaje_aviso _ k hk).mp h
    subst hk39
    have hd : demora ≤ n := by unfold demora; omega
    have hm' : n - demora = m := by unfold demora; omega
    refine ⟨hd, ?_, ?_⟩
    · rw [hm']
      simp only [toma, Transmisor.listo, he, hm, Bool.true_and]
      rfl
    · unfold recibido
      rw [hs, hm']
      exact viaje_armado _

/-- **La trama es la correcta.** Si en el tic `n` el transmisor toma el byte
    `b`, en los 40 tics siguientes pone en la linea, de a 4 tics cada uno: un 0
    de arranque, los 8 bits de `b` empezando por el menos pesado, y un 1 de
    parada. Es un teorema sobre el transmisor de lambda-hdl. -/
theorem trama_en_la_linea (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true)
    (j : Nat) (hj : j < 40) :
    lineaEn ps (n + 1 + j) = bitDeTrama (ps n).byte (j / ticsPorBit) := by
  obtain ⟨h0, he⟩ := reposo_si_toma ps n h
  unfold lineaEn
  rw [desde_reposo ps n h0 he j (by omega)]
  exact viaje_linea _ j hj

/-- Con el transmisor libre, la linea esta en reposo: vale 1. -/
theorem linea_en_reposo (ps : Nat → Pedido) (n : Nat)
    (h : Transmisor.listo (correr ps n).tx = true) : lineaEn ps n = true := by
  simp only [Transmisor.listo, Bool.not_eq_true'] at h
  simp [lineaEn, Transmisor.linea, h]

/-- En los primeros 40 tics no puede haber avisos. -/
theorem sin_avisos_al_principio (ps : Nat → Pedido) (n : Nat) (hn : n ≤ demora) :
    recibidos ps n = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hno : llega ps n = false := by
      cases h : llega ps n with
      | false => rfl
      | true =>
        have := (lo_que_llega_fue_tomado ps n h).1
        omega
    simp [recibidos, hno, ih (by omega)]

/-- **El teorema principal.** La tira de bytes que el receptor aviso hasta el
    tic `n + 40` es exactamente la tira de bytes que el transmisor tomo hasta
    el tic `n`: los mismos, en el mismo orden, sin que falte ni sobre ninguno.
    Vale para tiras de cualquier largo y para cualquier forma de pedir. -/
theorem recibidos_eq_tomados (ps : Nat → Pedido) (n : Nat) :
    recibidos ps (n + demora) = tomados ps n := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact sin_avisos_al_principio ps demora (Nat.le_refl _)
  | succ n ih =>
    rw [show n + 1 + demora = (n + demora) + 1 by omega]
    simp only [recibidos, tomados]
    cases ht : toma ps n with
    | true =>
      obtain ⟨hl, hr⟩ := lo_tomado_llega ps n ht
      simp [hl, hr, ih]
    | false =>
      have hno : llega ps (n + demora) = false := by
        cases h : llega ps (n + demora) with
        | false => rfl
        | true =>
          have h2 := (lo_que_llega_fue_tomado ps _ h).2.1
          rw [Nat.add_sub_cancel, ht] at h2
          exact absurd h2 (by decide)
      simp [hno, ih]

/-! ## El receptor solo: el ruido corto se descarta -/

/-- El receptor solo, despues de `n` tics, si en el tic `i` la linea vale `ls i`.
    Aca la linea puede traer cualquier cosa: no hay transmisor. -/
def Receptor.correr (ls : Nat → Bool) : Nat → Receptor.Estado
  | 0 => Receptor.inicial
  | n + 1 => Receptor.siguiente (Receptor.correr ls n) (ls n)

/-- **El ruido corto se descarta.** El receptor esta en reposo y la linea baja a
    0 en el tic `n`. Si dos tics despues ya volvio a 1 (el pulso duro uno o dos
    tics), el receptor no avisa nada y en el tic `n + 3` esta otra vez igual que
    recien encendido. Para esto mira la linea en el tercer tic del arranque. -/
theorem ruido_corto_se_descarta (ls : Nat → Bool) (n : Nat)
    (h0 : Receptor.correr ls n = Receptor.inicial) (h1 : ls n = false)
    (h2 : ls (n + 2) = true) :
    (Receptor.correr ls (n + 1)).aviso = false ∧ (Receptor.correr ls (n + 2)).aviso = false ∧
    Receptor.correr ls (n + 3) = Receptor.inicial := by
  have e1 : Receptor.correr ls (n + 1) = Receptor.siguiente Receptor.inicial false := by
    show Receptor.siguiente (Receptor.correr ls n) (ls n) = _
    rw [h0, h1]
  have e2 : Receptor.correr ls (n + 2) =
      Receptor.siguiente (Receptor.siguiente Receptor.inicial false) (ls (n + 1)) := by
    show Receptor.siguiente (Receptor.correr ls (n + 1)) (ls (n + 1)) = _
    rw [e1]
  have e3 : Receptor.correr ls (n + 3) =
      Receptor.siguiente
        (Receptor.siguiente (Receptor.siguiente Receptor.inicial false) (ls (n + 1))) true := by
    show Receptor.siguiente (Receptor.correr ls (n + 2)) (ls (n + 2)) = _
    rw [e2, h2]
  rw [e1, e2, e3]
  cases ls (n + 1) <;> decide

end Serie
