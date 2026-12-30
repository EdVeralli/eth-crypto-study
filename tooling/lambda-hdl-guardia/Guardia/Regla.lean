/-!
# La regla contra la doble firma, escrita como funciones comunes de Lean

Esto **no es un circuito**. Es la vara contra la que se mide el circuito.

## De donde sale

Es la regla que usa ethlambda en su proteccion contra la doble firma, pasada
a mano de Rust a Lean, funcion por funcion. Lo que se leyo:

    crates/validator/src/slashing_protection/mod.rs
    commit 0fa4bbf6ec3a856dde73589c7509c1a185d2e57d (29 dic 2026)

Es la variante minima de la norma EIP-3076. De cada validador se guardan tres
**marcas**: el turno mas alto en que firmo un bloque, y el origen y el destino
mas altos de los votos que firmo. La regla:

- un bloque se firma solo si su turno es mayor que el mas alto firmado;
- un voto se firma solo si su destino es mayor que el mas alto firmado y su
  origen no es menor que el mas alto firmado.

El pasaje es a mano: no hay una herramienta que traduzca de Rust a Lean. Por
eso `Ejemplos.lean` repite aca los casos con que ethlambda prueba su regla.

## Las palabras

- **Validador**: una computadora que participa de la cadena de bloques. Firma
  mensajes con una llave propia.
- **Turno** (en ingles, slot): el momento en que a un validador le toca
  proponer un bloque.
- **Epoca** (epoch): un tramo de tiempo, hecho de varios turnos.
- **Voto** (attestation): el validador dice "partiendo de la epoca `origen`,
  apoyo la epoca `destino`".
- **Marca**: el numero mas alto firmado hasta ahora.

Turnos y epocas son numeros de 64 bits sin signo, igual que en ethlambda.
-/

namespace Guardia

/-- El mas grande de dos numeros. -/
def mayor (a b : BitVec 64) : BitVec 64 := if a < b then b else a

/-- Las marcas de los votos: el origen y el destino mas altos firmados.
    En ethlambda, `Signed`. -/
structure Firmado where
  origen : BitVec 64
  destino : BitVec 64
  deriving DecidableEq, Repr

/-- Lo que se sabe de un validador: sus marcas. En ethlambda, `Record`.

    `none` quiere decir "nunca firmo". No es lo mismo que cero: el turno 0 y
    la epoca 0 existen, y se pueden firmar una vez y solo una. -/
structure Registro where
  /-- El turno mas alto en que firmo un bloque. -/
  turno : Option (BitVec 64)
  /-- El origen y el destino mas altos de los votos que firmo. -/
  voto : Option Firmado
  deriving DecidableEq, Repr

/-- Por que se rechaza un pedido. En ethlambda, `Refusal`.

    Alla hay un motivo mas, "la llave no tiene registro". Aca no hace falta:
    la guardia cuida una sola llave y siempre tiene su registro. -/
inductive Rechazo where
  /-- El origen del voto esta en su destino o mas alla. -/
  | origenPasado
  /-- El destino del voto no supera al mas alto firmado. Es la forma del
      voto doble. -/
  | destinoNoAvanza
  /-- El origen del voto es menor que el mas alto firmado. Es la forma del
      voto que rodea a otro. -/
  | origenRetrocede
  /-- El turno del bloque no supera al mas alto firmado. -/
  | turnoNoAvanza
  deriving DecidableEq, Repr

/-- Lo que se contesta a un pedido. -/
inductive Veredicto where
  | firmar
  | rechazar (motivo : Rechazo)
  deriving DecidableEq, Repr

/-- El veredicto, como un si o un no. -/
def Veredicto.firma : Veredicto → Bool
  | .firmar => true
  | .rechazar _ => false

/-- Un voto cuyo origen esta en su destino o mas alla. Nunca es valido, salvo
    el del arranque de la cadena de bloques, que va de la epoca 0 a la 0.
    En ethlambda, `is_impossible_source`. -/
def origenPasado (origen destino : BitVec 64) : Bool :=
  decide (destino ≤ origen) && origen != 0

/-- Revisar un bloque contra el registro. En ethlambda, `Record::check_block`. -/
def Registro.revisarBloque (r : Registro) (turno : BitVec 64) : Veredicto :=
  match r.turno with
  | some firmado => if turno ≤ firmado then .rechazar .turnoNoAvanza else .firmar
  | none => .firmar

/-- Revisar un voto contra el registro. En ethlambda,
    `Record::check_attestation`. El orden de las preguntas es el de alla. -/
def Registro.revisarVoto (r : Registro) (origen destino : BitVec 64) : Veredicto :=
  if origenPasado origen destino then .rechazar .origenPasado
  else match r.voto with
    | none => .firmar
    | some f =>
      if destino ≤ f.destino then .rechazar .destinoNoAvanza
      else if origen < f.origen then .rechazar .origenRetrocede
      else .firmar

/-- Anotar un bloque: la marca sube al turno nuevo, y nunca baja.
    En ethlambda, `Record::with_block`. -/
def Registro.conBloque (r : Registro) (turno : BitVec 64) : Registro :=
  { r with turno := some (match r.turno with
      | some firmado => mayor firmado turno
      | none => turno) }

/-- Anotar un voto: cada marca sube al valor nuevo, y nunca baja.
    En ethlambda, `Record::with_attestation`. -/
def Registro.conVoto (r : Registro) (origen destino : BitVec 64) : Registro :=
  { r with voto := some (match r.voto with
      | some f => { origen := mayor f.origen origen, destino := mayor f.destino destino }
      | none => { origen := origen, destino := destino }) }

/-- Lo que se le pide a la guardia en un tic del reloj. Puede venir un voto,
    un bloque, los dos o ninguno. -/
structure Pedido where
  /-- Piden firmar un voto. -/
  pideVoto : Bool
  /-- La epoca de la que parte el voto. -/
  origen : BitVec 64
  /-- La epoca a la que apunta el voto. -/
  destino : BitVec 64
  /-- Piden firmar un bloque. -/
  pideBloque : Bool
  /-- El turno del bloque. -/
  turno : BitVec 64
  deriving DecidableEq, Repr

/-- Un tic sin pedidos. -/
def Pedido.nada : Pedido :=
  { pideVoto := false, origen := 0, destino := 0, pideBloque := false, turno := 0 }

/-- Un tic en que piden firmar un voto y nada mas. -/
def Pedido.voto (origen destino : BitVec 64) : Pedido :=
  { pideVoto := true, origen := origen, destino := destino, pideBloque := false, turno := 0 }

/-- Un tic en que piden firmar un bloque y nada mas. -/
def Pedido.bloque (turno : BitVec 64) : Pedido :=
  { pideVoto := false, origen := 0, destino := 0, pideBloque := true, turno := turno }

/-- Un tic en que piden las dos cosas a la vez. -/
def Pedido.ambos (origen destino turno : BitVec 64) : Pedido :=
  { pideVoto := true, origen := origen, destino := destino, pideBloque := true, turno := turno }

/-- La guardia autoriza a firmar el voto de este pedido. -/
def firmaVoto (r : Registro) (p : Pedido) : Bool :=
  p.pideVoto && (r.revisarVoto p.origen p.destino).firma

/-- La guardia autoriza a firmar el bloque de este pedido. -/
def firmaBloque (r : Registro) (p : Pedido) : Bool :=
  p.pideBloque && (r.revisarBloque p.turno).firma

/-- **Un tic de la regla.** Se revisa el pedido y, si pasa, se anota. El
    orden es el de ethlambda: revisar, anotar y recien despues firmar. Asi
    una firma que salio esta siempre anotada.

    El voto y el bloque van por marcas separadas: uno no frena al otro. -/
def siguiente (r : Registro) (p : Pedido) : Registro :=
  let r1 := if firmaVoto r p then r.conVoto p.origen p.destino else r
  if firmaBloque r p then r1.conBloque p.turno else r1

/-- Al encender: nunca firmo nada. -/
def inicial : Registro := { turno := none, voto := none }

/-- El registro despues de `n` tics, dados los pedidos de cada tic. -/
def correr (ps : Nat → Pedido) : Nat → Registro
  | 0 => inicial
  | n + 1 => siguiente (correr ps n) (ps n)

/-- El registro despues de atender una lista de pedidos, uno por tic. -/
def despues (ps : List Pedido) : Registro := ps.foldl siguiente inicial

/-- Lo que contesta la regla a una lista de pedidos, uno por tic. Por cada
    tic, un par: si firma el voto y si firma el bloque. -/
def contestar (ps : List Pedido) : List (Bool × Bool) :=
  (ps.foldl (fun (acc : Registro × List (Bool × Bool)) p =>
    (siguiente acc.1 p, acc.2 ++ [(firmaVoto acc.1 p, firmaBloque acc.1 p)])) (inicial, [])).2

/-! ## Que es contradecirse

Son las dos faltas por las que la red multa a un validador que vota.
-/

/-- Dos votos **se contradicen** si pasa alguna de estas cosas:

    - tienen el mismo destino (voto doble);
    - el primero rodea al segundo: parte de antes y llega mas lejos;
    - el segundo rodea al primero.

    Ojo con el primer caso: la red multa dos votos *distintos* con el mismo
    destino. La guardia ve solo las epocas, no el resto del voto, asi que no
    puede saber si son distintos. Por eso aca "mismo destino" ya cuenta, y es
    mas estricto que la falta. -/
def seContradicen (o1 d1 o2 d2 : BitVec 64) : Prop :=
  d1 = d2 ∨ (o1 < o2 ∧ d2 < d1) ∨ (o2 < o1 ∧ d1 < d2)

instance (o1 d1 o2 d2 : BitVec 64) : Decidable (seContradicen o1 d1 o2 d2) := by
  unfold seContradicen
  infer_instance

end Guardia
