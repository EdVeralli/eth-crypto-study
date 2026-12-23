import I2C.Especificacion
import LambdaHDL.Tactics.BitBlast

/-!
# Lo que se escribe es lo que se lee (demostrado sobre las reglas)

Estos teoremas hablan de las funciones de `Especificacion.lean`, sin circuitos.
Que los circuitos hacen lo mismo que esas funciones se demuestra aparte, en
`TeoremasCircuito.lean` y `TeoremasBus.lean`.

La demostracion tiene cuatro partes.

1. **Una conversacion, tic por tic.** Con el bus en reposo, el controlador toma
   un pedido. Se sigue al bus durante toda la conversacion y se revisa todo lo
   que importa: que hay en los dos cables en cada tic, que nunca tiran las dos
   puntas a la vez, cuando avisa el controlador, que contesta y que queda
   guardado. Hay tres casos (una escritura, una lectura y un llamado a una
   direccion donde no hay nadie) y cada uno se sigue con el dato, la direccion
   y el byte guardado **sin fijar**: vale para todos sus valores a la vez.
2. **Como puede estar el bus.** En cualquier tic, pidan lo que pidan, el bus
   esta en reposo o esta en algun punto de una conversacion que el controlador
   tomo. No hay otra posibilidad.
3. **Los teoremas.** De 1 y 2 sale lo que promete el titulo.
4. **El bus como una variable.** Visto desde afuera, el bus con su periferico
   se comporta como una variable de un byte: para listas de pedidos de
   cualquier largo, contesta lo mismo que un modelo de cuatro renglones.

De lambda-hdl se usan aca dos tacticas: `bv_cases` (abre un caso por cada valor
de un vector de bits) y `bv_bits` (compara dos vectores bit por bit).
-/

namespace I2C

/-! ## Parte 0: cuentas con bytes -/

theorem unBit_false : unBit false = 0#1 := rfl
theorem unBit_true : unBit true = 1#1 := rfl

/-- **Ocho bits que pasan de una punta a la otra.** Una punta saca los 8 bits
    de `x`, de arriba hacia abajo (`primero`, `correr1`). La otra los va
    metiendo por abajo en un byte vacio (`empujar`). Al final tiene `x`.
    Revisado para los 256 valores de `x`. -/
theorem ocho_pasadas (x : BitVec 8) :
    empujar (empujar (empujar (empujar (empujar (empujar (empujar (empujar 0#8
      (primero x))
      (primero (correr1 x)))
      (primero (correr1 (correr1 x))))
      (primero (correr1 (correr1 (correr1 x)))))
      (primero (correr1 (correr1 (correr1 (correr1 x))))))
      (primero (correr1 (correr1 (correr1 (correr1 (correr1 x)))))))
      (primero (correr1 (correr1 (correr1 (correr1 (correr1 (correr1 x))))))))
      (primero (correr1 (correr1 (correr1 (correr1 (correr1 (correr1 (correr1 x)))))))) = x := by
  bv_cases x <;> decide +kernel

/-- De los 8 bits que viajan primero, los 7 de arriba son la direccion. -/
theorem extraer_direccion (a : BitVec 7) (l : Bool) : (a ++ unBit l).extractLsb' 1 7 = a := by
  cases l <;> simp [unBit] <;> bv_bits

/-- Y el de abajo es el sentido. -/
theorem extraer_sentido (a : BitVec 7) (l : Bool) :
    ((a ++ unBit l).extractLsb' 0 1 == 1#1) = l := by
  cases l <;> bv_cases a <;> decide +kernel

/-! ## Parte 1: una conversacion, seguida tic por tic -/

/-- `k` tics seguidos sin pedir nada. -/
def avanzar (s : Estado) : Nat → Estado
  | 0 => s
  | k + 1 => avanzar (siguiente s nada) k

theorem avanzar_succ (s : Estado) (k : Nat) :
    avanzar s (k + 1) = siguiente (avanzar s k) nada := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (siguiente s nada)

/-- **El bus esta en reposo.** El controlador esta libre y suelta los dos
    cables; el periferico no esta atendiendo, suelta el cable de datos y vio
    los dos cables en 1 en el tic anterior. Lo demas (el byte guardado, lo
    ultimo que contesto el controlador, restos de la conversacion anterior)
    puede valer cualquier cosa. -/
def enReposo (s : Estado) : Bool :=
  !s.c.ocupado && s.c.scl && s.c.sda &&
  s.p.sclAntes && s.p.sdaAntes && s.p.fase == 0#3 && s.p.sda

theorem duracion_pos (p : Pedido) : 0 < duracion p := by
  unfold duracion demora demoraSinRespuesta
  split <;> omega

/-- Lo que tiene que cumplir el bus en el paso `k` de la conversacion del
    pedido `p`, si al empezar el periferico tenia guardado `g`:
    - el controlador esta ocupado;
    - las dos puntas no tiran del cable de datos a la vez;
    - el controlador avisa que termino en el ultimo paso y solo en ese;
    - en los dos cables esta lo que corresponde;
    - en el ultimo paso, lo que contesta el controlador y lo que queda guardado
      en el periferico es lo que dice el modelo. -/
def bienEnPaso (p : Pedido) (g : BitVec 8) (k : Nat) (s : Estado) : Bool :=
  s.c.ocupado &&
  !tiranLosDos s &&
  (Controlador.termino s.c == (k + 1 == duracion p)) &&
  (sclDe s == relojEn k) &&
  (sdaDe s == datoEn (mensajeDe p g) (duracion p) k) &&
  (k + 1 != duracion p ||
    (s.c.contesto == (modelo g p).1.contesto && s.c.entrante == (modelo g p).1.leido &&
      s.p.guardado == (modelo g p).2))

/-- Lo que tiene que cumplir el bus cuando la conversacion termino: esta otra
    vez en reposo, y la respuesta y el byte guardado son los del modelo. -/
def bienAlFinal (p : Pedido) (g : BitVec 8) (s : Estado) : Bool :=
  enReposo s && s.c.contesto == (modelo g p).1.contesto &&
  s.c.entrante == (modelo g p).1.leido && s.p.guardado == (modelo g p).2

/-- Sigue la conversacion desde el estado `s`, que es el del paso `k`, durante
    `f` pasos, revisando `bienEnPaso` en cada uno y `bienAlFinal` al terminar. -/
def revisar (p : Pedido) (g : BitVec 8) : Nat → Nat → Estado → Bool
  | 0, _, s => bienAlFinal p g s
  | f + 1, k, s => bienEnPaso p g k s && revisar p g f (k + 1) (siguiente s nada)

/-- Si la revision da bien, valen las propiedades paso por paso. -/
theorem revisar_sirve (p : Pedido) (g : BitVec 8) :
    ∀ (f k : Nat) (s : Estado), revisar p g f k s = true →
      (∀ j, j < f → bienEnPaso p g (k + j) (avanzar s j) = true) ∧
      bienAlFinal p g (avanzar s f) = true := by
  intro f
  induction f with
  | zero =>
    intro k s h
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), h⟩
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

open Lean.Parser.Tactic in
/-- Sigue una conversacion entera, tic por tic, con los datos sin fijar. -/
local macro "seguir" "[" hs:simpLemma,* "]" : tactic =>
  `(tactic| simp [revisar, bienEnPaso, bienAlFinal, enReposo, tiranLosDos, modelo, duracion,
      demora, demoraSinRespuesta, mensajeDe, datoEn, valorDe, relojEn, nesimo,
      Controlador.termino, siguiente, Controlador.siguiente, Periferico.siguiente, sdaDe, sclDe,
      Controlador.esArranque, Controlador.esRespuesta, Controlador.esParada, Controlador.esDato,
      direccionPropia, unBit_false, unBit_true, ocho_pasadas, extraer_direccion,
      extraer_sentido, $hs,*])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Una escritura, revisada.** Desde cualquier reposo, con cualquier byte
    guardado y para cualquier dato `d`. -/
theorem revisada_escritura (s : Estado) (h : enReposo s = true) (d : BitVec 8) :
    revisar { pedir := true, leer := false, direccion := direccionPropia, dato := d }
      s.p.guardado 80 0
      (siguiente s { pedir := true, leer := false, direccion := direccionPropia, dato := d }) =
        true := by
  obtain ⟨⟨oc, ind, cu, scl, sda, sal, pen, ley, ent, con⟩,
    ⟨sclA, sdaA, fase, cuP, arm, gua, sdaP⟩⟩ := s
  simp only [enReposo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  seguir []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Una lectura, revisada.** Desde cualquier reposo y con cualquier byte
    guardado. El dato del pedido no se usa. -/
theorem revisada_lectura (s : Estado) (h : enReposo s = true) (d : BitVec 8) :
    revisar { pedir := true, leer := true, direccion := direccionPropia, dato := d }
      s.p.guardado 80 0
      (siguiente s { pedir := true, leer := true, direccion := direccionPropia, dato := d }) =
        true := by
  obtain ⟨⟨oc, ind, cu, scl, sda, sal, pen, ley, ent, con⟩,
    ⟨sclA, sdaA, fase, cuP, arm, gua, sdaP⟩⟩ := s
  simp only [enReposo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  seguir []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Un llamado a una direccion donde no hay nadie, revisado.** Desde
    cualquier reposo, para cualquier direccion `a` distinta de la del
    periferico, cualquier sentido y cualquier dato. -/
theorem revisada_sin_respuesta (s : Estado) (h : enReposo s = true) (l : Bool) (a : BitVec 7)
    (ha : a ≠ direccionPropia) (d : BitVec 8) :
    revisar { pedir := true, leer := l, direccion := a, dato := d } s.p.guardado 44 0
      (siguiente s { pedir := true, leer := l, direccion := a, dato := d }) = true := by
  obtain ⟨⟨oc, ind, cu, scl, sda, sal, pen, ley, ent, con⟩,
    ⟨sclA, sdaA, fase, cuP, arm, gua, sdaP⟩⟩ := s
  simp only [enReposo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have ha' : ¬ a = 80#7 := ha
  seguir [ha']

/-- **Cualquier conversacion, revisada.** Los tres casos juntos: desde
    cualquier reposo y para cualquier pedido. -/
theorem revisada (s : Estado) (h : enReposo s = true) (p : Pedido) (hp : p.pedir = true) :
    revisar p s.p.guardado (duracion p) 0 (siguiente s p) = true := by
  obtain ⟨pe, le, di, da⟩ := p
  have hpe : pe = true := hp
  subst hpe
  by_cases hd : di = direccionPropia
  · subst hd
    cases le
    · exact revisada_escritura s h da
    · exact revisada_lectura s h da
  · have hdur : duracion { pedir := true, leer := le, direccion := di, dato := da } = 44 := by
      simp [duracion, demoraSinRespuesta, hd]
    rw [hdur]
    exact revisada_sin_respuesta s h le di hd da

/-- Durante la conversacion, en cada paso vale `bienEnPaso`. -/
theorem en_conversacion (s : Estado) (h : enReposo s = true) (p : Pedido) (hp : p.pedir = true)
    (k : Nat) (hk : k < duracion p) :
    bienEnPaso p s.p.guardado k (avanzar (siguiente s p) k) = true := by
  have hr := (revisar_sirve p s.p.guardado (duracion p) 0 _ (revisada s h p hp)).1 k hk
  rw [Nat.zero_add] at hr
  exact hr

/-- Al terminar la conversacion vale `bienAlFinal`. -/
theorem fin_de_conversacion (s : Estado) (h : enReposo s = true) (p : Pedido)
    (hp : p.pedir = true) :
    bienAlFinal p s.p.guardado (avanzar (siguiente s p) (duracion p)) = true :=
  (revisar_sirve p s.p.guardado (duracion p) 0 _ (revisada s h p hp)).2

/-- Las cosas que dice `bienEnPaso`, por separado. -/
theorem bienEnPaso_partes {p : Pedido} {g : BitVec 8} {k : Nat} {s : Estado}
    (h : bienEnPaso p g k s = true) :
    s.c.ocupado = true ∧ tiranLosDos s = false ∧
    Controlador.termino s.c = (k + 1 == duracion p) ∧
    sclDe s = relojEn k ∧ sdaDe s = datoEn (mensajeDe p g) (duracion p) k ∧
    (k + 1 = duracion p → s.c.contesto = (modelo g p).1.contesto ∧
      s.c.entrante = (modelo g p).1.leido ∧ s.p.guardado = (modelo g p).2) := by
  unfold bienEnPaso at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun hk => ?_⟩
  cases h6 with
  | inl hne => exact absurd hk hne
  | inr heq => exact ⟨heq.1.1, heq.1.2, heq.2⟩

/-- Las cosas que dice `bienAlFinal`, por separado. -/
theorem bienAlFinal_partes {p : Pedido} {g : BitVec 8} {s : Estado}
    (h : bienAlFinal p g s = true) :
    enReposo s = true ∧ s.c.contesto = (modelo g p).1.contesto ∧
    s.c.entrante = (modelo g p).1.leido ∧ s.p.guardado = (modelo g p).2 := by
  unfold bienAlFinal at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## Parte 2: como puede estar el bus en un tic cualquiera -/

/-- Mientras el controlador esta ocupado no escucha pedidos: da lo mismo que le
    pidan algo o que no le pidan nada. -/
theorem ocupado_no_escucha (s : Estado) (p : Pedido) (h : s.c.ocupado = true) :
    siguiente s p = siguiente s nada := by
  simp [siguiente, Controlador.siguiente, h]

/-- En reposo y sin pedido, el bus no cambia en nada. -/
theorem reposo_quieto (s : Estado) (h : enReposo s = true) (p : Pedido)
    (hp : p.pedir = false) : siguiente s p = s := by
  obtain ⟨⟨oc, ind, cu, scl, sda, sal, pen, ley, ent, con⟩,
    ⟨sclA, sdaA, fase, cuP, arm, gua, sdaP⟩⟩ := s
  simp only [enReposo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  simp [siguiente, Controlador.siguiente, Periferico.siguiente, sdaDe, sclDe, hp]

/-- En reposo el controlador esta libre. -/
theorem reposo_libre {s : Estado} (h : enReposo s = true) : s.c.ocupado = false := by
  simp only [enReposo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact h.1.1.1.1.1.1

/-- En reposo los dos cables estan en 1 y nadie tira del de datos. -/
theorem reposo_cables {s : Estado} (h : enReposo s = true) :
    sclDe s = true ∧ sdaDe s = true ∧ tiranLosDos s = false := by
  simp only [enReposo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp [sclDe, sdaDe, tiranLosDos, h2, h3, h7]

/-- Los pedidos que el controlador tomo antes del tic `n`, en orden. -/
def tomados (ps : Nat → Pedido) : Nat → List Pedido
  | 0 => []
  | n + 1 => if toma ps n then tomados ps n ++ [ps n] else tomados ps n

/-- La respuesta que muestra el controlador en el tic `n`. Vale cuando avisa
    que termino. -/
def respuestaEn (ps : Nat → Pedido) (n : Nat) : Respuesta :=
  { contesto := contestoEn ps n, leido := leidoEn ps n }

/-- Las respuestas que dio el bus antes del tic `n`, en orden: una por cada
    aviso de que termino. -/
def respuestas (ps : Nat → Pedido) : Nat → List Respuesta
  | 0 => []
  | n + 1 => if termina ps n then respuestas ps n ++ [respuestaEn ps n] else respuestas ps n

/-- El modelo, para una lista de pedidos: las respuestas, una atras de la otra,
    si al empezar hay guardado `g`. -/
def responder (g : BitVec 8) : List Pedido → List Respuesta
  | [] => []
  | p :: resto => (modelo g p).1 :: responder (modelo g p).2 resto

/-- El modelo, para una lista de pedidos: el byte que queda guardado al final. -/
def memoria (g : BitVec 8) : List Pedido → BitVec 8
  | [] => g
  | p :: resto => memoria (modelo g p).2 resto

theorem responder_append (g : BitVec 8) (l : List Pedido) (p : Pedido) :
    responder g (l ++ [p]) = responder g l ++ [(modelo (memoria g l) p).1] := by
  induction l generalizing g with
  | nil => rfl
  | cons q resto ih => simp [responder, memoria, ih]

theorem memoria_append (g : BitVec 8) (l : List Pedido) (p : Pedido) :
    memoria g (l ++ [p]) = (modelo (memoria g l) p).2 := by
  induction l generalizing g with
  | nil => rfl
  | cons q resto ih => simp [memoria, ih]

/-- Como esta el bus en el tic `n`, con lo que lleva contestado. -/
inductive Cuadro (ps : Nat → Pedido) (n : Nat) : Prop where
  /-- En reposo. Lo que contesto hasta ahora y lo que tiene guardado el
      periferico es lo que dice el modelo para los pedidos que tomo. -/
  | reposo (h : enReposo (correr ps n) = true)
      (hr : respuestas ps n = responder 0#8 (tomados ps n))
      (hg : guardadoEn ps n = memoria 0#8 (tomados ps n))
  /-- En una conversacion: el controlador tomo un pedido en el tic `m`, hace
      `k + 1` tics, y todavia no contesto ese. -/
  | conversando (m k : Nat) (hn : n = m + 1 + k) (hk : k < duracion (ps m))
      (hm : enReposo (correr ps m) = true) (hp : (ps m).pedir = true)
      (hs : correr ps n = avanzar (siguiente (correr ps m) (ps m)) k)
      (ht : tomados ps n = tomados ps m ++ [ps m])
      (hr : respuestas ps n = responder 0#8 (tomados ps m))
      (hg : guardadoEn ps m = memoria 0#8 (tomados ps m))

/-- **No hay otra posibilidad.** Pidan lo que pidan, en cada tic el bus esta en
    reposo o en algun punto de una conversacion que el controlador tomo. -/
theorem cuadro (ps : Nat → Pedido) (n : Nat) : Cuadro ps n := by
  induction n with
  | zero => exact .reposo rfl rfl rfl
  | succ n ih =>
    cases ih with
    | reposo h hr hg =>
      have hlibre := reposo_libre h
      have hnt : termina ps n = false := by
        simp [termina, Controlador.termino, hlibre]
      cases hp : (ps n).pedir with
      | false =>
        have hq : correr ps (n + 1) = correr ps n := reposo_quieto _ h _ hp
        have hno : toma ps n = false := by simp [toma, hp]
        refine .reposo ?_ ?_ ?_
        · rw [hq]
          exact h
        · simp only [respuestas, tomados, hnt, hno]
          exact hr
        · simp only [guardadoEn, tomados, hno, hq]
          exact hg
      | true =>
        have hsi : toma ps n = true := by simp [toma, hp, Controlador.listo, hlibre]
        refine .conversando n 0 rfl (duracion_pos _) h hp rfl ?_ ?_ hg
        · simp only [tomados, hsi]
          rfl
        · simp only [respuestas, hnt]
          exact hr
    | conversando m k hn hk hm hp hs ht hr hg =>
      obtain ⟨hoc, _, hter, _, _, hfin⟩ := bienEnPaso_partes (en_conversacion _ hm _ hp k hk)
      rw [← hs] at hoc hter hfin
      have hno : toma ps n = false := by simp [toma, Controlador.listo, hoc]
      have hpaso : correr ps (n + 1) = avanzar (siguiente (correr ps m) (ps m)) (k + 1) := by
        show siguiente (correr ps n) (ps n) = _
        rw [ocupado_no_escucha _ _ hoc, hs]
        exact (avanzar_succ _ k).symm
      by_cases hk' : k + 1 < duracion (ps m)
      · have hnt : termina ps n = false := by
          show Controlador.termino (correr ps n).c = false
          rw [hter]
          simp
          omega
        refine .conversando m (k + 1) (by omega) hk' hm hp hpaso ?_ ?_ hg
        · simp only [tomados, hno]
          exact ht
        · simp only [respuestas, hnt]
          exact hr
      · have hult : k + 1 = duracion (ps m) := by omega
        have hsi : termina ps n = true := by
          show Controlador.termino (correr ps n).c = true
          rw [hter]
          simp [hult]
        obtain ⟨hc, he, _⟩ := hfin hult
        obtain ⟨hrep, _, _, hgua⟩ := bienAlFinal_partes (fin_de_conversacion _ hm _ hp)
        have ht' : tomados ps (n + 1) = tomados ps m ++ [ps m] := by
          simp only [tomados, hno]
          exact ht
        refine .reposo ?_ ?_ ?_
        · rw [hpaso, hult]
          exact hrep
        · have hresp : respuestaEn ps n = (modelo (memoria 0#8 (tomados ps m)) (ps m)).1 := by
            rw [← hg]
            show ({ contesto := (correr ps n).c.contesto, leido := (correr ps n).c.entrante } :
              Respuesta) = _
            rw [hc, he]
            rfl
          simp only [respuestas, hsi]
          rw [ht', responder_append, hr, hresp]
          rfl
        · rw [ht', memoria_append, ← hg]
          show (correr ps (n + 1)).p.guardado = _
          rw [hpaso, hult]
          exact hgua

/-! ## Parte 3: los teoremas -/

/-- Si el controlador toma un pedido, es que el bus entero estaba en reposo. -/
theorem reposo_si_toma (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true) :
    enReposo (correr ps n) = true ∧ (ps n).pedir = true := by
  simp only [toma, Controlador.listo, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hp, hl⟩ := h
  cases cuadro ps n with
  | reposo h0 _ _ => exact ⟨h0, hp⟩
  | conversando m k hn hk hm hpm hs _ _ _ =>
    have hoc := (bienEnPaso_partes (en_conversacion _ hm _ hpm k hk)).1
    rw [← hs, hl] at hoc
    exact absurd hoc (by decide)

/-- Desde el reposo, si se pide algo en el tic `n`, los tics que siguen son la
    conversacion de ese pedido. -/
theorem desde_reposo (ps : Nat → Pedido) (n : Nat) (h : enReposo (correr ps n) = true)
    (hp : (ps n).pedir = true) (k : Nat) (hk : k ≤ duracion (ps n)) :
    correr ps (n + 1 + k) = avanzar (siguiente (correr ps n) (ps n)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (by omega)
    have hoc := (bienEnPaso_partes (en_conversacion _ h _ hp k (by omega))).1
    show siguiente (correr ps (n + 1 + k)) (ps (n + 1 + k)) = _
    rw [hprev, ocupado_no_escucha _ _ hoc]
    exact (avanzar_succ _ k).symm

/-- **Todo pedido tomado se cumple.** Si en el tic `n` el controlador toma un
    pedido, cuando pasa lo que dura su conversacion (80 tics, o 44 si en esa
    direccion no hay nadie) avisa que termino. En ese tic, lo que contesta y lo
    que queda guardado en el periferico es lo que dice el modelo. Vale para
    cualquier pedido y para cualquier forma de pedir. -/
theorem se_cumple (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true) :
    termina ps (n + duracion (ps n)) = true ∧
    contestoEn ps (n + duracion (ps n)) = (modelo (guardadoEn ps n) (ps n)).1.contesto ∧
    leidoEn ps (n + duracion (ps n)) = (modelo (guardadoEn ps n) (ps n)).1.leido ∧
    guardadoEn ps (n + duracion (ps n)) = (modelo (guardadoEn ps n) (ps n)).2 := by
  obtain ⟨h0, hp⟩ := reposo_si_toma ps n h
  have hpos := duracion_pos (ps n)
  have hk : duracion (ps n) - 1 < duracion (ps n) := by omega
  have hs := desde_reposo ps n h0 hp (duracion (ps n) - 1) (by omega)
  have hn : n + duracion (ps n) = n + 1 + (duracion (ps n) - 1) := by omega
  obtain ⟨_, _, hter, _, _, hfin⟩ := bienEnPaso_partes (en_conversacion _ h0 _ hp _ hk)
  obtain ⟨hc, he, hgu⟩ := hfin (by omega)
  rw [← hs, ← hn] at hter hc he hgu
  refine ⟨?_, hc, he, hgu⟩
  show Controlador.termino (correr ps (n + duracion (ps n))).c = true
  rw [hter]
  simp
  omega

/-- **Una escritura guarda el dato.** Si el controlador toma una escritura a la
    direccion del periferico, 80 tics despues avisa que termino, el periferico
    contesto y tiene guardado ese dato. -/
theorem escritura_guarda (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true)
    (hd : (ps n).direccion = direccionPropia) (hl : (ps n).leer = false) :
    termina ps (n + demora) = true ∧ contestoEn ps (n + demora) = true ∧
    guardadoEn ps (n + demora) = (ps n).dato := by
  obtain ⟨h1, h2, _, h4⟩ := se_cumple ps n h
  have hdur : duracion (ps n) = demora := by simp [duracion, hd]
  have m2 : (modelo (guardadoEn ps n) (ps n)).1.contesto = true := by simp [modelo, hd, hl]
  have m4 : (modelo (guardadoEn ps n) (ps n)).2 = (ps n).dato := by simp [modelo, hd, hl]
  rw [hdur] at h1 h2 h4
  rw [m2] at h2
  rw [m4] at h4
  exact ⟨h1, h2, h4⟩

/-- **Una lectura devuelve lo guardado.** Si el controlador toma una lectura a
    la direccion del periferico, 80 tics despues avisa que termino, el
    periferico contesto y el byte leido es el que el periferico tenia guardado.
    El byte guardado no cambia. -/
theorem lectura_devuelve (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true)
    (hd : (ps n).direccion = direccionPropia) (hl : (ps n).leer = true) :
    termina ps (n + demora) = true ∧ contestoEn ps (n + demora) = true ∧
    leidoEn ps (n + demora) = guardadoEn ps n ∧
    guardadoEn ps (n + demora) = guardadoEn ps n := by
  obtain ⟨h1, h2, h3, h4⟩ := se_cumple ps n h
  have hdur : duracion (ps n) = demora := by simp [duracion, hd]
  have m2 : (modelo (guardadoEn ps n) (ps n)).1.contesto = true := by simp [modelo, hd, hl]
  have m3 : (modelo (guardadoEn ps n) (ps n)).1.leido = guardadoEn ps n := by
    simp [modelo, hd, hl]
  have m4 : (modelo (guardadoEn ps n) (ps n)).2 = guardadoEn ps n := by simp [modelo, hd, hl]
  rw [hdur] at h1 h2 h3 h4
  rw [m2] at h2
  rw [m3] at h3
  rw [m4] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- **Si no hay nadie en esa direccion, no pasa nada.** Si el controlador toma
    un pedido a una direccion que no es la del periferico, 44 tics despues
    avisa que termino y que nadie contesto. El byte guardado no cambia. -/
theorem sin_respuesta (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true)
    (hd : (ps n).direccion ≠ direccionPropia) :
    termina ps (n + demoraSinRespuesta) = true ∧
    contestoEn ps (n + demoraSinRespuesta) = false ∧
    guardadoEn ps (n + demoraSinRespuesta) = guardadoEn ps n := by
  obtain ⟨h1, h2, _, h4⟩ := se_cumple ps n h
  have hdur : duracion (ps n) = demoraSinRespuesta := by simp [duracion, hd]
  have m2 : (modelo (guardadoEn ps n) (ps n)).1.contesto = false := by simp [modelo, hd]
  have m4 : (modelo (guardadoEn ps n) (ps n)).2 = guardadoEn ps n := by simp [modelo, hd]
  rw [hdur] at h1 h2 h4
  rw [m2] at h2
  rw [m4] at h4
  exact ⟨h1, h2, h4⟩

/-- **El controlador no inventa avisos.** Si en el tic `n` avisa que termino,
    es porque tomo un pedido, y hace exactamente lo que dura su conversacion. -/
theorem aviso_fue_pedido (ps : Nat → Pedido) (n : Nat) (h : termina ps n = true) :
    ∃ m, toma ps m = true ∧ n = m + duracion (ps m) := by
  cases cuadro ps n with
  | reposo h0 _ _ =>
    have hlibre := reposo_libre h0
    simp [termina, Controlador.termino, hlibre] at h
  | conversando m k hn hk hm hp hs _ _ _ =>
    have hter := (bienEnPaso_partes (en_conversacion _ hm _ hp k hk)).2.2.1
    rw [← hs] at hter
    have h' : Controlador.termino (correr ps n).c = true := h
    rw [hter] at h'
    have hult : k + 1 = duracion (ps m) := by simpa using h'
    refine ⟨m, ?_, by omega⟩
    simp [toma, hp, Controlador.listo, reposo_libre hm]

/-- **Habla uno solo.** En ningun tic las dos puntas tiran a la vez del cable
    de datos. Vale siempre, pidan lo que pidan. -/
theorem habla_uno_solo (ps : Nat → Pedido) (n : Nat) : tiranLosDos (correr ps n) = false := by
  cases cuadro ps n with
  | reposo h0 _ _ => exact (reposo_cables h0).2.2
  | conversando m k hn hk hm hp hs _ _ _ =>
    rw [hs]
    exact (bienEnPaso_partes (en_conversacion _ hm _ hp k hk)).2.1

/-- **Lo que viaja por los cables es lo que manda I2C.** Si en el tic `n` el
    controlador toma un pedido, durante toda la conversacion en el cable de
    reloj esta `relojEn` y en el de datos esta `datoEn`: el arranque, la
    direccion y el sentido, la respuesta, el dato, la segunda respuesta y la
    parada, cada bit con el reloj como corresponde. -/
theorem cables_en_conversacion (ps : Nat → Pedido) (n : Nat) (h : toma ps n = true)
    (k : Nat) (hk : k < duracion (ps n)) :
    sclEn ps (n + 1 + k) = relojEn k ∧
    sdaEn ps (n + 1 + k) =
      datoEn (mensajeDe (ps n) (guardadoEn ps n)) (duracion (ps n)) k := by
  obtain ⟨h0, hp⟩ := reposo_si_toma ps n h
  have hs := desde_reposo ps n h0 hp k (by omega)
  obtain ⟨_, _, _, hscl, hsda, _⟩ := bienEnPaso_partes (en_conversacion _ h0 _ hp k hk)
  unfold sclEn sdaEn
  rw [hs]
  exact ⟨hscl, hsda⟩

/-- Con el controlador libre, los dos cables estan en reposo: valen 1. -/
theorem cables_en_reposo (ps : Nat → Pedido) (n : Nat)
    (h : Controlador.listo (correr ps n).c = true) : sclEn ps n = true ∧ sdaEn ps n = true := by
  simp only [Controlador.listo, Bool.not_eq_true'] at h
  cases cuadro ps n with
  | reposo h0 _ _ => exact ⟨(reposo_cables h0).1, (reposo_cables h0).2.1⟩
  | conversando m k hn hk hm hp hs _ _ _ =>
    have hoc := (bienEnPaso_partes (en_conversacion _ hm _ hp k hk)).1
    rw [← hs, h] at hoc
    exact absurd hoc (by decide)

/-! ## Parte 4: el bus como una variable de un byte -/

/-- **El teorema principal.** Cada vez que el bus esta en reposo, la lista de
    respuestas que dio hasta ese momento es exactamente la que da el modelo
    para la lista de pedidos que tomo, y el periferico tiene guardado lo que
    dice el modelo. Vale para listas de cualquier largo y para cualquier forma
    de pedir.

    Dicho de otro modo: visto desde afuera, todo el bus (dos circuitos, dos
    cables, 80 tics por conversacion) se comporta como una variable de un byte
    que arranca en 0. -/
theorem como_una_variable (ps : Nat → Pedido) (n : Nat)
    (h : Controlador.listo (correr ps n).c = true) :
    respuestas ps n = responder 0#8 (tomados ps n) ∧
    guardadoEn ps n = memoria 0#8 (tomados ps n) := by
  simp only [Controlador.listo, Bool.not_eq_true'] at h
  cases cuadro ps n with
  | reposo _ hr hg => exact ⟨hr, hg⟩
  | conversando m k hn hk hm hp hs _ _ _ =>
    have hoc := (bienEnPaso_partes (en_conversacion _ hm _ hp k hk)).1
    rw [← hs, h] at hoc
    exact absurd hoc (by decide)

/-- Mientras no se tome ningun pedido, el bus en reposo no cambia. -/
theorem quieto_sin_tomas (ps : Nat → Pedido) (a : Nat) (h : enReposo (correr ps a) = true)
    (j : Nat) (hno : ∀ i, a ≤ i → i < a + j → toma ps i = false) :
    correr ps (a + j) = correr ps a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (fun i h1 h2 => hno i h1 (by omega))
    have hsin := hno (a + j) (by omega) (by omega)
    have hlibre := reposo_libre h
    have hp : (ps (a + j)).pedir = false := by
      simpa [toma, Controlador.listo, hprev, hlibre] using hsin
    show siguiente (correr ps (a + j)) (ps (a + j)) = _
    rw [hprev]
    exact reposo_quieto _ h _ hp

/-- **Lo que se escribe es lo que se lee.** El controlador toma una escritura
    del dato `d` en el tic `n`. Mas tarde, en el tic `m`, toma una lectura, sin
    haber tomado ningun otro pedido en el medio. Entonces, 80 tics despues de
    `m`, avisa que termino, el periferico contesto y el byte leido es `d`. -/
theorem lo_escrito_se_lee (ps : Nat → Pedido) (n m : Nat)
    (hw : toma ps n = true) (hwd : (ps n).direccion = direccionPropia)
    (hwl : (ps n).leer = false)
    (hr : toma ps m = true) (hrd : (ps m).direccion = direccionPropia)
    (hrl : (ps m).leer = true)
    (hnm : n < m) (hno : ∀ i, n < i → i < m → toma ps i = false) :
    termina ps (m + demora) = true ∧ contestoEn ps (m + demora) = true ∧
    leidoEn ps (m + demora) = (ps n).dato := by
  obtain ⟨h0, hp⟩ := reposo_si_toma ps n hw
  have hdur : duracion (ps n) = demora := by simp [duracion, hwd]
  -- Al terminar la escritura el bus queda en reposo con `d` guardado.
  have hfin := bienAlFinal_partes (fin_de_conversacion _ h0 _ hp)
  have hs := desde_reposo ps n h0 hp (duracion (ps n)) (Nat.le_refl _)
  rw [← hs, hdur] at hfin
  obtain ⟨hrep, _, _, hgua⟩ := hfin
  have hmod : (modelo (correr ps n).p.guardado (ps n)).2 = (ps n).dato := by
    simp [modelo, hwd, hwl]
  rw [hmod] at hgua
  -- La lectura no pudo empezar antes de que termine la escritura.
  have hlejos : n + 1 + demora ≤ m := by
    apply Nat.le_of_not_lt
    intro hcerca
    have hk : m - (n + 1) < duracion (ps n) := by omega
    have hsm := desde_reposo ps n h0 hp (m - (n + 1)) (by omega)
    have hoc := (bienEnPaso_partes (en_conversacion _ h0 _ hp _ hk)).1
    rw [← hsm, show n + 1 + (m - (n + 1)) = m by omega] at hoc
    have hl := (reposo_libre (reposo_si_toma ps m hr).1)
    rw [hl] at hoc
    exact absurd hoc (by decide)
  -- Desde ahi hasta la lectura, el bus no cambia.
  have hq := quieto_sin_tomas ps (n + 1 + demora) hrep (m - (n + 1 + demora))
    (fun i h1 h2 => hno i (by omega) (by omega))
  rw [show n + 1 + demora + (m - (n + 1 + demora)) = m by omega] at hq
  obtain ⟨l1, l2, l3, _⟩ := lectura_devuelve ps m hr hrd hrl
  refine ⟨l1, l2, ?_⟩
  rw [l3]
  show (correr ps m).p.guardado = _
  rw [hq]
  exact hgua

end I2C
