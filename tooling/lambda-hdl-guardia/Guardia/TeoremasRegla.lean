import Guardia.Regla

/-!
# Lo que cumple la regla

Aca todavia no hay circuito. Se demuestra, sobre las funciones de
`Regla.lean`, lo que se le pide a la guardia:

1. **Nunca firma dos votos que se contradigan**, ni dos bloques del mismo
   turno. Vale para cualquier tira de pedidos, de cualquier largo.
2. **No rechaza de mas.** Firma exactamente los pedidos bien formados que
   avanzan respecto de todo lo que ya firmo. Sin esto, lo de arriba lo
   cumpliria tambien una guardia que no firma nunca nada.
3. **Un rechazo no anota nada**, y las marcas nunca bajan.

Son demostraciones que revisa el nucleo de Lean: valen para todos los
numeros de 64 bits, no para algunos casos de prueba.
-/

namespace Guardia

/-! ## Cuentas chicas -/

/-- Si el nuevo no es menor que el viejo, el mas grande es el nuevo. -/
theorem mayor_nuevo {viejo nuevo : BitVec 64} (h : ¬ nuevo < viejo) :
    mayor viejo nuevo = nuevo := by
  unfold mayor
  split
  · rfl
  · bv_omega

/-! ## Que quiere decir "se firma" -/

/-- Un voto se firma exactamente cuando su origen no esta pasado y, si ya
    habia votos firmados, supera al destino mas alto y no baja del origen mas
    alto. -/
theorem revisarVoto_firma (r : Registro) (o d : BitVec 64) :
    (r.revisarVoto o d).firma = true ↔
      origenPasado o d = false ∧ ∀ f, r.voto = some f → f.destino < d ∧ f.origen ≤ o := by
  unfold Registro.revisarVoto
  cases hp : origenPasado o d
  · cases hv : r.voto with
    | none => simp [Veredicto.firma]
    | some f =>
      by_cases h1 : d ≤ f.destino
      · simp only [h1, Veredicto.firma]
        constructor
        · intro h; cases h
        · rintro ⟨-, h⟩
          have := (h f rfl).1
          bv_omega
      · by_cases h2 : o < f.origen
        · simp only [h1, h2, Veredicto.firma]
          constructor
          · intro h; cases h
          · rintro ⟨-, h⟩
            have := (h f rfl).2
            bv_omega
        · simp only [h1, h2, Veredicto.firma]
          refine ⟨fun _ => ⟨by simp, ?_⟩, fun _ => by simp⟩
          intro g hg
          cases hg
          constructor <;> bv_omega
  · simp [Veredicto.firma]

/-- Un bloque se firma exactamente cuando, si ya habia bloques firmados, su
    turno supera al mas alto. -/
theorem revisarBloque_firma (r : Registro) (t : BitVec 64) :
    (r.revisarBloque t).firma = true ↔ ∀ f, r.turno = some f → f < t := by
  unfold Registro.revisarBloque
  cases ht : r.turno with
  | none => simp [Veredicto.firma]
  | some f =>
    by_cases h : t ≤ f
    · simp only [h, Veredicto.firma]
      constructor
      · intro h'; cases h'
      · intro h'
        have := h' f rfl
        bv_omega
    · simp only [h, Veredicto.firma]
      refine ⟨fun _ g hg => ?_, fun _ => by simp⟩
      cases hg
      bv_omega

/-- Cuando un voto se firma, lo que queda anotado es ese voto. En ethlambda
    se anota "el mas alto de los dos"; como el voto paso la revision, el mas
    alto es siempre el nuevo. Por eso al circuito le alcanza con copiarlo. -/
theorem conVoto_firmado (r : Registro) (o d : BitVec 64)
    (h : (r.revisarVoto o d).firma = true) :
    r.conVoto o d = { r with voto := some { origen := o, destino := d } } := by
  have hf := ((revisarVoto_firma r o d).mp h).2
  unfold Registro.conVoto
  cases hv : r.voto with
  | none => rfl
  | some f =>
    obtain ⟨h1, h2⟩ := hf f hv
    have e1 : mayor f.origen o = o := mayor_nuevo (by bv_omega)
    have e2 : mayor f.destino d = d := mayor_nuevo (by bv_omega)
    simp only [e1, e2]

/-- Lo mismo para un bloque. -/
theorem conBloque_firmado (r : Registro) (t : BitVec 64)
    (h : (r.revisarBloque t).firma = true) :
    r.conBloque t = { r with turno := some t } := by
  have hf := (revisarBloque_firma r t).mp h
  unfold Registro.conBloque
  cases ht : r.turno with
  | none => rfl
  | some f =>
    have h1 := hf f ht
    have e : mayor f t = t := mayor_nuevo (by bv_omega)
    simp only [e]

/-! ## Como queda el registro despues de un tic -/

/-- Las marcas de los votos despues de un tic: si el voto se firmo, son las
    de ese voto; si no, quedan como estaban. -/
theorem siguiente_voto (r : Registro) (p : Pedido) :
    (siguiente r p).voto =
      if firmaVoto r p then some { origen := p.origen, destino := p.destino } else r.voto := by
  unfold siguiente
  cases hv : firmaVoto r p <;> cases hb : firmaBloque r p <;>
    simp only [Registro.conBloque, Bool.false_eq_true, ↓reduceIte]
  · have h : (r.revisarVoto p.origen p.destino).firma = true := by
      simp only [firmaVoto, Bool.and_eq_true] at hv
      exact hv.2
    rw [conVoto_firmado r _ _ h]
  · have h : (r.revisarVoto p.origen p.destino).firma = true := by
      simp only [firmaVoto, Bool.and_eq_true] at hv
      exact hv.2
    rw [conVoto_firmado r _ _ h]

/-- La marca de los bloques despues de un tic. -/
theorem siguiente_turno (r : Registro) (p : Pedido) :
    (siguiente r p).turno = if firmaBloque r p then some p.turno else r.turno := by
  unfold siguiente
  have hrev : firmaBloque r p = true → (r.revisarBloque p.turno).firma = true := by
    intro h
    simp only [firmaBloque, Bool.and_eq_true] at h
    exact h.2
  cases hv : firmaVoto r p <;> cases hb : firmaBloque r p <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [conBloque_firmado r _ (hrev hb)]
  · rfl
  · -- Anotar el voto no toca la marca de los bloques.
    have h : ((r.conVoto p.origen p.destino).revisarBloque p.turno).firma = true := hrev hb
    rw [conBloque_firmado _ _ h]

/-- **Un rechazo no anota nada.** Si en un tic no se firma ni el voto ni el
    bloque, el registro queda igual. -/
theorem rechazo_no_anota (r : Registro) (p : Pedido)
    (hv : firmaVoto r p = false) (hb : firmaBloque r p = false) : siguiente r p = r := by
  simp [siguiente, hv, hb]

/-! ## Las marcas nunca bajan -/

/-- Las marcas del registro estan a la altura del voto `(o, d)` o mas arriba. -/
def Registro.cubreVoto (r : Registro) (o d : BitVec 64) : Prop :=
  ∃ f, r.voto = some f ∧ o ≤ f.origen ∧ d ≤ f.destino

/-- La marca del registro esta a la altura del turno `t` o mas arriba. -/
def Registro.cubreBloque (r : Registro) (t : BitVec 64) : Prop :=
  ∃ f, r.turno = some f ∧ t ≤ f

/-- Recien firmado, un voto queda cubierto. -/
theorem firmado_queda_cubierto (r : Registro) (p : Pedido) (h : firmaVoto r p = true) :
    (siguiente r p).cubreVoto p.origen p.destino := by
  refine ⟨{ origen := p.origen, destino := p.destino }, ?_, ?_, ?_⟩
  · rw [siguiente_voto, h]; rfl
  · show p.origen ≤ p.origen
    bv_omega
  · show p.destino ≤ p.destino
    bv_omega

/-- Lo que estaba cubierto sigue cubierto un tic despues, se pida lo que se
    pida: las marcas de los votos no bajan. -/
theorem cubierto_sigue_cubierto (r : Registro) (q : Pedido) (o d : BitVec 64)
    (h : r.cubreVoto o d) : (siguiente r q).cubreVoto o d := by
  obtain ⟨f, hf, ho, hd⟩ := h
  cases hq : firmaVoto r q
  · exact ⟨f, by rw [siguiente_voto, hq]; simpa using hf, ho, hd⟩
  · have hrev : (r.revisarVoto q.origen q.destino).firma = true := by
      simp only [firmaVoto, Bool.and_eq_true] at hq
      exact hq.2
    obtain ⟨h1, h2⟩ := ((revisarVoto_firma r _ _).mp hrev).2 f hf
    refine ⟨{ origen := q.origen, destino := q.destino }, ?_, ?_, ?_⟩
    · rw [siguiente_voto, hq]; rfl
    · show o ≤ q.origen
      bv_omega
    · show d ≤ q.destino
      bv_omega

/-- Un voto que se firma supera a todo lo cubierto: llega mas lejos y no
    parte de antes. -/
theorem firmado_supera_a_lo_cubierto (r : Registro) (p : Pedido) (o d : BitVec 64)
    (hc : r.cubreVoto o d) (h : firmaVoto r p = true) : d < p.destino ∧ o ≤ p.origen := by
  obtain ⟨f, hf, ho, hd⟩ := hc
  have hrev : (r.revisarVoto p.origen p.destino).firma = true := by
    simp only [firmaVoto, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨h1, h2⟩ := ((revisarVoto_firma r _ _).mp hrev).2 f hf
  constructor <;> bv_omega

theorem bloque_firmado_queda_cubierto (r : Registro) (p : Pedido) (h : firmaBloque r p = true) :
    (siguiente r p).cubreBloque p.turno := by
  refine ⟨p.turno, ?_, ?_⟩
  · rw [siguiente_turno, h]; rfl
  · bv_omega

theorem bloque_cubierto_sigue_cubierto (r : Registro) (q : Pedido) (t : BitVec 64)
    (h : r.cubreBloque t) : (siguiente r q).cubreBloque t := by
  obtain ⟨f, hf, ht⟩ := h
  cases hq : firmaBloque r q
  · exact ⟨f, by rw [siguiente_turno, hq]; simpa using hf, ht⟩
  · have hrev : (r.revisarBloque q.turno).firma = true := by
      simp only [firmaBloque, Bool.and_eq_true] at hq
      exact hq.2
    have h1 := (revisarBloque_firma r _).mp hrev f hf
    refine ⟨q.turno, ?_, ?_⟩
    · rw [siguiente_turno, hq]; rfl
    · bv_omega

theorem bloque_firmado_supera_a_lo_cubierto (r : Registro) (p : Pedido) (t : BitVec 64)
    (hc : r.cubreBloque t) (h : firmaBloque r p = true) : t < p.turno := by
  obtain ⟨f, hf, ht⟩ := hc
  have hrev : (r.revisarBloque p.turno).firma = true := by
    simp only [firmaBloque, Bool.and_eq_true] at h
    exact h.2
  have h1 := (revisarBloque_firma r _).mp hrev f hf
  bv_omega

/-! ## A lo largo de muchos tics -/

/-- En el tic `n` la regla firma el voto que le piden. -/
def firmaVotoEn (ps : Nat → Pedido) (n : Nat) : Bool := firmaVoto (correr ps n) (ps n)

/-- En el tic `n` la regla firma el bloque que le piden. -/
def firmaBloqueEn (ps : Nat → Pedido) (n : Nat) : Bool := firmaBloque (correr ps n) (ps n)

/-- Un voto firmado en el tic `i` sigue cubierto en todos los tics que vienen. -/
theorem voto_cubierto_despues (ps : Nat → Pedido) (i : Nat) (hi : firmaVotoEn ps i = true) :
    ∀ j, i < j → (correr ps j).cubreVoto (ps i).origen (ps i).destino := by
  intro j hij
  induction j with
  | zero => omega
  | succ j ih =>
    show (siguiente (correr ps j) (ps j)).cubreVoto _ _
    by_cases h : i = j
    · subst h
      exact firmado_queda_cubierto _ _ hi
    · exact cubierto_sigue_cubierto _ _ _ _ (ih (by omega))

theorem bloque_cubierto_despues (ps : Nat → Pedido) (i : Nat) (hi : firmaBloqueEn ps i = true) :
    ∀ j, i < j → (correr ps j).cubreBloque (ps i).turno := by
  intro j hij
  induction j with
  | zero => omega
  | succ j ih =>
    show (siguiente (correr ps j) (ps j)).cubreBloque _
    by_cases h : i = j
    · subst h
      exact bloque_firmado_queda_cubierto _ _ hi
    · exact bloque_cubierto_sigue_cubierto _ _ _ (ih (by omega))

/-- **Los votos firmados avanzan.** De dos votos firmados, el de despues
    apunta a un destino mayor y no parte de un origen menor. -/
theorem votos_firmados_avanzan (ps : Nat → Pedido) (i j : Nat) (hij : i < j)
    (hi : firmaVotoEn ps i = true) (hj : firmaVotoEn ps j = true) :
    (ps i).destino < (ps j).destino ∧ (ps i).origen ≤ (ps j).origen :=
  firmado_supera_a_lo_cubierto _ _ _ _ (voto_cubierto_despues ps i hi j hij) hj

/-- **Nunca se firman dos votos que se contradigan.** Ni dos con el mismo
    destino, ni uno que rodee a otro. Para cualquier tira de pedidos. -/
theorem votos_firmados_no_se_contradicen (ps : Nat → Pedido) (i j : Nat) (hij : i < j)
    (hi : firmaVotoEn ps i = true) (hj : firmaVotoEn ps j = true) :
    ¬ seContradicen (ps i).origen (ps i).destino (ps j).origen (ps j).destino := by
  obtain ⟨hd, ho⟩ := votos_firmados_avanzan ps i j hij hi hj
  unfold seContradicen
  rintro (h | ⟨-, h⟩ | ⟨h, -⟩) <;> bv_omega

/-- **Los bloques firmados avanzan**: el de despues es de un turno mayor. En
    particular, nunca se firman dos bloques del mismo turno. -/
theorem bloques_firmados_avanzan (ps : Nat → Pedido) (i j : Nat) (hij : i < j)
    (hi : firmaBloqueEn ps i = true) (hj : firmaBloqueEn ps j = true) :
    (ps i).turno < (ps j).turno :=
  bloque_firmado_supera_a_lo_cubierto _ _ _ (bloque_cubierto_despues ps i hi j hij) hj

/-! ## No rechaza de mas -/

/-- Las marcas de los votos salen siempre de un voto que se firmo. -/
theorem marcas_de_un_voto_firmado (ps : Nat → Pedido) (n : Nat) (f : Firmado)
    (h : (correr ps n).voto = some f) :
    ∃ i, i < n ∧ firmaVotoEn ps i = true ∧ f.origen = (ps i).origen ∧
      f.destino = (ps i).destino := by
  induction n with
  | zero => simp [correr, inicial] at h
  | succ n ih =>
    have hs : (siguiente (correr ps n) (ps n)).voto = some f := h
    rw [siguiente_voto] at hs
    cases hq : firmaVoto (correr ps n) (ps n)
    · rw [hq] at hs
      obtain ⟨i, hi, hfi, ho, hd⟩ := ih (by simpa using hs)
      exact ⟨i, by omega, hfi, ho, hd⟩
    · rw [hq] at hs
      simp only [↓reduceIte, Option.some.injEq] at hs
      exact ⟨n, by omega, hq, by rw [← hs], by rw [← hs]⟩

theorem marca_de_un_bloque_firmado (ps : Nat → Pedido) (n : Nat) (f : BitVec 64)
    (h : (correr ps n).turno = some f) :
    ∃ i, i < n ∧ firmaBloqueEn ps i = true ∧ f = (ps i).turno := by
  induction n with
  | zero => simp [correr, inicial] at h
  | succ n ih =>
    have hs : (siguiente (correr ps n) (ps n)).turno = some f := h
    rw [siguiente_turno] at hs
    cases hq : firmaBloque (correr ps n) (ps n)
    · rw [hq] at hs
      obtain ⟨i, hi, hfi, ht⟩ := ih (by simpa using hs)
      exact ⟨i, by omega, hfi, ht⟩
    · rw [hq] at hs
      simp only [↓reduceIte, Option.some.injEq] at hs
      exact ⟨n, by omega, hq, hs.symm⟩

/-- **La regla firma exactamente lo que avanza.** En el tic `n` se firma el
    voto si y solo si: lo piden, su origen no esta pasado, y supera a todos
    los votos firmados antes (destino mayor, origen no menor).

    Hacia un lado es la seguridad de arriba. Hacia el otro dice que la regla
    no rechaza de mas: un validador que pide votos que avanzan los firma
    todos. -/
theorem firma_voto_sii (ps : Nat → Pedido) (n : Nat) :
    firmaVotoEn ps n = true ↔
      (ps n).pideVoto = true ∧ origenPasado (ps n).origen (ps n).destino = false ∧
      ∀ i, i < n → firmaVotoEn ps i = true →
        (ps i).destino < (ps n).destino ∧ (ps i).origen ≤ (ps n).origen := by
  constructor
  · intro h
    have h' := h
    simp only [firmaVotoEn, firmaVoto, Bool.and_eq_true] at h'
    exact ⟨h'.1, ((revisarVoto_firma _ _ _).mp h'.2).1,
      fun i hi hfi => votos_firmados_avanzan ps i n hi hfi h⟩
  · rintro ⟨hp, hforma, hav⟩
    simp only [firmaVotoEn, firmaVoto, Bool.and_eq_true]
    refine ⟨hp, (revisarVoto_firma _ _ _).mpr ⟨hforma, ?_⟩⟩
    intro f hf
    obtain ⟨i, hi, hfi, ho, hd⟩ := marcas_de_un_voto_firmado ps n f hf
    have := hav i hi hfi
    rw [ho, hd]
    exact this

/-- Lo mismo para los bloques: se firma si y solo si lo piden y su turno
    supera al de todos los bloques firmados antes. -/
theorem firma_bloque_sii (ps : Nat → Pedido) (n : Nat) :
    firmaBloqueEn ps n = true ↔
      (ps n).pideBloque = true ∧
      ∀ i, i < n → firmaBloqueEn ps i = true → (ps i).turno < (ps n).turno := by
  constructor
  · intro h
    have h' := h
    simp only [firmaBloqueEn, firmaBloque, Bool.and_eq_true] at h'
    exact ⟨h'.1, fun i hi hfi => bloques_firmados_avanzan ps i n hi hfi h⟩
  · rintro ⟨hp, hav⟩
    simp only [firmaBloqueEn, firmaBloque, Bool.and_eq_true]
    refine ⟨hp, (revisarBloque_firma _ _).mpr ?_⟩
    intro f hf
    obtain ⟨i, hi, hfi, ht⟩ := marca_de_un_bloque_firmado ps n f hf
    rw [ht]
    exact hav i hi hfi

/-! ## El registro queda sano -/

/-- **En el registro, el origen nunca queda despues del destino.** Es para lo
    que sirve rechazar los votos con el origen pasado: si uno asi se anotara,
    la guardia rechazaria todos los votos buenos que vinieran despues. -/
theorem registro_sano (ps : Nat → Pedido) (n : Nat) (f : Firmado)
    (h : (correr ps n).voto = some f) : f.origen ≤ f.destino := by
  obtain ⟨i, -, hfi, ho, hd⟩ := marcas_de_un_voto_firmado ps n f h
  have hforma := ((firma_voto_sii ps i).mp hfi).2.1
  rw [ho, hd]
  simp only [origenPasado, Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    at hforma
  rcases hforma with h1 | h1
  · bv_omega
  · rw [h1]
    bv_omega

end Guardia
