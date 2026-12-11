/- ===========================================================================
   El modelo en Lean de la especificacion, ejecutado.

   Este archivo NO demuestra nada. Es un programa: lee los casos que vuelca
   la comparacion contra ethlambda (`../mini-stf-diferencial`, con la
   variable `VOLCAR_CASOS`), corre cada uno por `State.transition` del
   modelo de `formal-leanSpec` y compara lo que dio el modelo con lo que dio
   ethlambda.

   Se corre con `oraculo.sh`, que esta al lado de `regenerar.sh`.

   Que se compara, y que no:

   - Si ethlambda ACEPTO el bloque, el modelo tiene que aceptarlo y dejar el
     mismo estado en los campos que el modelo tiene: slot, ultimo header
     (slot, proponente, raiz del padre), los dos checkpoints, el historial,
     la ventana de justificados, las raices pendientes y los votos. Quedan
     afuera las raices de estado y de cuerpo del header, que el modelo pone
     en cero porque no calcula ningun hash.
   - Si ethlambda RECHAZO, el modelo tiene que rechazar con el error que le
     corresponde (`parejas`). Salvo en tres rechazos, que el modelo puede
     aceptar porque no tiene con que hacerlos: los dos que comparan un hash
     y el del tope del historial (`puedeAceptar`, con el motivo de cada
     uno).
   - Los panicos no se comparan: el modelo no tiene panicos.

   El formato de los casos esta descrito en
   `../mini-stf-diferencial/src/volcar.rs`.
   =========================================================================== -/

import LeanSpec.Forks.Lstar.StateTransition
import Std.Data.HashMap

open LeanSpec LeanSpec.Forks.Lstar

namespace Oraculo

/- ====================================================================
   Leer un renglon.
   ==================================================================== -/

/-- Un lector sobre los bytes de un renglon, con la posicion como estado. -/
abbrev P := ReaderT ByteArray (StateT Nat (Except String))

def falla {α : Type} (m : String) : P α := do
  let i ← get
  throw s!"{m} (columna {i})"

def espacios : P Unit := do
  let b ← read
  let mut i ← get
  while i < b.size && (b.get! i == 32 || b.get! i == 10 || b.get! i == 13) do
    i := i + 1
  set i

def nat : P Nat := do
  espacios
  let b ← read
  let i0 ← get
  let mut i := i0
  let mut n := 0
  while i < b.size && 48 ≤ b.get! i && b.get! i ≤ 57 do
    n := n * 10 + ((b.get! i).toNat - 48)
    i := i + 1
  if i == i0 then falla "esperaba un numero"
  set i
  return n

def u64 : P UInt64 := do
  let n ← nat
  if n ≥ 2 ^ 64 then falla "numero fuera de u64"
  return n.toUInt64

def hexa (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

def raiz : P Root := do
  espacios
  let b ← read
  let i ← get
  if i + 64 > b.size then falla "raiz cortada"
  let mut a : Array UInt8 := Array.mkEmpty 32
  for k in [0:32] do
    match hexa (b.get! (i + 2 * k)), hexa (b.get! (i + 2 * k + 1)) with
    | some h, some l => a := a.push (h * 16 + l)
    | _, _ => falla "raiz: no es hexadecimal"
  set (i + 64)
  let ba : ByteArray := ⟨a⟩
  if h : ba.size = 32 then return ⟨ba, h⟩ else falla "raiz: largo distinto de 32"

/-- Una tira de `0` y `1`, o `-` si no hay ninguno. -/
def bits : P (Array Bool) := do
  espacios
  let b ← read
  let mut i ← get
  if i < b.size && b.get! i == 45 then
    set (i + 1)
    return #[]
  let mut a : Array Bool := #[]
  while i < b.size && (b.get! i == 48 || b.get! i == 49) do
    a := a.push (b.get! i == 49)
    i := i + 1
  set i
  return a

def palabra : P String := do
  espacios
  let b ← read
  let i0 ← get
  let mut i := i0
  while i < b.size && !(b.get! i == 32 || b.get! i == 10 || b.get! i == 13) do
    i := i + 1
  set i
  return String.fromUTF8! (b.extract i0 i)

def raices : P (Array Root) := do
  let n ← nat
  let mut a : Array Root := Array.mkEmpty n
  for _ in [0:n] do
    a := a.push (← raiz)
  return a

def punto : P Checkpoint := do
  let r ← raiz
  let s ← u64
  return { root := r, slot := s }

/-- Un estado, sin la `E` del principio. Los validadores se arman sin
    claves: el modelo solo mira cuantos son. -/
def estado : P State := do
  let genesis ← u64
  let slot ← u64
  let hslot ← u64
  let hprop ← u64
  let hpadre ← raiz
  let hestado ← raiz
  let hcuerpo ← raiz
  let just ← punto
  let fin ← punto
  let nval ← nat
  -- De cada validador vienen las dos claves y el indice. El modelo no las
  -- usa.
  for _ in [0:nval] do
    let _ ← palabra
    let _ ← palabra
    let _ ← nat
  let hist ← raices
  let ventana ← bits
  let pendientes ← raices
  let votos ← bits
  return {
    config := { genesisTime := genesis }
    slot := slot
    latestBlockHeader := {
      slot := hslot, proposerIndex := hprop, parentRoot := hpadre
      stateRoot := hestado, bodyRoot := hcuerpo }
    latestJustified := just
    latestFinalized := fin
    historicalBlockHashes := hist
    justifiedSlots := ventana
    validators := (Array.range nval).map fun i =>
      { attestationPublicKey := ByteArray.empty
        proposalPublicKey := ByteArray.empty
        index := i.toUInt64 }
    justificationsRoots := pendientes
    justificationsValidators := votos }

def attestation : P AggregatedAttestation := do
  let b ← bits
  let slot ← u64
  let head ← punto
  let target ← punto
  let source ← punto
  return { aggregationBits := b, data := { slot, head, target, source } }

def correr {α : Type} (renglon : String) (p : P α) : Except String α :=
  ((p.run renglon.toUTF8).run' 0)

/- ====================================================================
   Comparar.
   ==================================================================== -/

/-- El nombre del error del modelo, sin sus campos. -/
def nombre (e : STError) : String :=
  let t := ((toString (repr e)).replace "\n" " ").replace "(" " "
  let primera := ((t.splitOn " ").filter (· ≠ "")).headD ""
  (primera.splitOn ".").getLastD primera

/-- Los campos en que difieren el estado que dejo el modelo y el que dejo
    ethlambda. Vacio si coinciden. -/
def diferencias (m e : State) : List String :=
  (if m.slot == e.slot then [] else ["slot"]) ++
  (if m.latestBlockHeader.slot == e.latestBlockHeader.slot then [] else ["header.slot"]) ++
  (if m.latestBlockHeader.proposerIndex == e.latestBlockHeader.proposerIndex
    then [] else ["header.proponente"]) ++
  (if m.latestBlockHeader.parentRoot == e.latestBlockHeader.parentRoot
    then [] else ["header.padre"]) ++
  (if m.latestJustified == e.latestJustified then [] else ["justificado"]) ++
  (if m.latestFinalized == e.latestFinalized then [] else ["finalizado"]) ++
  (if m.validators.size == e.validators.size then [] else ["validadores"]) ++
  (if m.historicalBlockHashes == e.historicalBlockHashes then [] else ["historial"]) ++
  (if m.justifiedSlots == e.justifiedSlots then [] else ["ventana"]) ++
  (if m.justificationsRoots == e.justificationsRoots then [] else ["pendientes"]) ++
  (if m.justificationsValidators == e.justificationsValidators then [] else ["votos"])

/-- Las raices pendientes vienen en orden estricto: ordenadas y sin repetir.
    Vale en todo estado alcanzable desde el genesis. -/
def pendientesEnOrden (s : State) : Bool :=
  let r := s.justificationsRoots
  (List.range (r.size - 1)).all fun i =>
    Root.lexLe r[i]! r[i + 1]! && r[i]! != r[i + 1]!

/-- El slot del checkpoint justificado figura como justificado en la
    ventana. Vale en todo estado alcanzable desde el genesis. -/
def justificadoMarcado (s : State) : Bool :=
  match JustifiedSlots.isSlotJustified s.justifiedSlots
      s.latestFinalized.slot s.latestJustified.slot with
  | .ok b => b
  | .error _ => false

/-- Las dos condiciones de arriba. Son hipotesis del teorema que une el
    crate con el modelo (`MOD.transicion_modelo`): fuera de ellas el modelo
    y el codigo pueden dejar estados distintos, y no es un hallazgo nuevo.
    Los estados que no las cumplen salen del test que rompe invariantes a
    proposito. -/
def dentroDeLasHipotesis (s : State) : Bool :=
  pendientesEnOrden s && justificadoMarcado s

/-- Rechazos de ethlambda que el modelo puede aceptar, y por que. Cualquier
    otro rechazo que el modelo acepte cuenta como diferencia. -/
def puedeAceptar : List (String × String) := [
  ("parent_root_mismatch",
    "el modelo no calcula la raiz del ultimo header, asi que no la compara"),
  ("state_root_mismatch",
    "el modelo no calcula la raiz del estado final"),
  ("slot_gap",
    "el modelo no tiene el tope de largo del historial")]

/-- Para los demas rechazos, el error con que tiene que rechazar el modelo. -/
def parejas : List (String × String) := [
  ("target_slot", "slotNotInFuture"),
  ("parent_slot", "headerSlotNotNewer"),
  ("no_validators_in_state", "emptyValidatorRegistry"),
  ("invalid_proposer", "proposerMismatch"),
  ("block_carries", "tooManyAttestationData"),
  ("aggregated_attestation_has_no_participants", "emptyAggregationBits"),
  ("aggregation_bit_set_at_index", "validatorIndexOutOfRange"),
  ("justified_slot", "justifiedSlotOutOfRange"),
  ("zero_hash_found_in_justifications_roots", "zeroHashJustificationRoot"),
  ("justification_vote_list_length", "justificationVotesLengthMismatch")]

/-- El modelo avanza los slots de a uno. Un bloque mas lejos que esto no se
    corre: se anota aparte. -/
def saltoMaximo : Nat := 1000000

/-- Motivos de rechazo del Python que comparan un hash. El modelo no los
    tiene: ante uno de estos puede aceptar, o rechazar mas adelante. -/
def motivosConHash : List String := ["PARENT_ROOT_MISMATCH", "STATE_ROOT_MISMATCH"]

/-- Para los demas motivos del Python, el error con que tiene que rechazar
    el modelo. -/
def parejasPython : List (String × String) := [
  ("BLOCK_SLOT_NOT_IN_FUTURE", "slotNotInFuture"),
  ("BLOCK_SLOT_MISMATCH", "invalidSlot"),
  ("BLOCK_OLDER_THAN_LATEST_HEADER", "headerSlotNotNewer"),
  ("EMPTY_VALIDATOR_REGISTRY", "emptyValidatorRegistry"),
  ("WRONG_PROPOSER", "proposerMismatch"),
  ("TOO_MANY_ATTESTATION_DATA", "tooManyAttestationData"),
  ("EMPTY_AGGREGATION_BITS", "emptyAggregationBits"),
  ("VALIDATOR_INDEX_OUT_OF_RANGE", "validatorIndexOutOfRange"),
  ("JUSTIFIED_SLOT_OUT_OF_RANGE", "justifiedSlotOutOfRange"),
  ("ZERO_HASH_JUSTIFICATION_ROOT", "zeroHashJustificationRoot"),
  ("JUSTIFICATION_VOTES_LENGTH_MISMATCH", "justificationVotesLengthMismatch")]

/-- Lo que dio la especificacion en Python en un caso. -/
inductive Python where
  | acepta (post : State)
  | rechaza (motivo : String)
  | otra (excepcion : String)

structure Cuenta where
  casos : Nat := 0
  salteados : Nat := 0
  tabla : Std.HashMap String Nat := {}
  malos : Nat := 0
  detalle : Std.HashMap String Nat := {}
  /-- Lo mismo, del modelo contra el Python. -/
  tablaPy : Std.HashMap String Nat := {}
  malosPy : Nat := 0
  detallePy : Std.HashMap String Nat := {}

def Cuenta.sumar (c : Cuenta) (clave : String) : Cuenta :=
  { c with tabla := c.tabla.insert clave (c.tabla.getD clave 0 + 1) }

def Cuenta.malo (c : Cuenta) (m : String) : Cuenta :=
  { c with malos := c.malos + 1
           detalle := c.detalle.insert m (c.detalle.getD m 0 + 1) }

def Cuenta.sumarPy (c : Cuenta) (clave : String) : Cuenta :=
  { c with tablaPy := c.tablaPy.insert clave (c.tablaPy.getD clave 0 + 1) }

def Cuenta.maloPy (c : Cuenta) (m : String) : Cuenta :=
  { c with malosPy := c.malosPy + 1
           detallePy := c.detallePy.insert m (c.detallePy.getD m 0 + 1) }

/-- El estado trae una raiz pendiente mas de una vez. No pasa en ningun
    estado alcanzable desde el genesis.

    Aca el modelo NO es fiel al Python, y es lo unico que encontro esta
    comparacion. El Python arma un diccionario de raiz a votos: una raiz
    repetida queda una sola vez, con los votos de su ultima aparicion. El
    modelo arma una lista (`unpackJustifications`) y no saca las repetidas:
    la raiz sale dos veces en el estado final, las dos con los votos de la
    primera aparicion (`lookupVotes` devuelve la primera). ethlambda hace lo
    mismo que el Python. -/
def pendientesRepetidas (s : State) : Bool :=
  let r := s.justificationsRoots.toList
  r.eraseDups.length != r.length

/-- El modelo contra el Python, en un caso. Aca no hay hipotesis: el modelo
    es una traduccion del Python y tiene que dar lo mismo en cualquier
    estado, bien formado o no. La unica diferencia que se deja pasar es la de
    `pendientesRepetidas`. -/
def contraPython (c : Cuenta) (test : String) (pre : State) (py : Python)
    (r : ST.Result State) : Cuenta :=
  match py, r with
  | .otra x, _ => c.sumarPy s!"python: excepcion {x} | modelo: no se compara"
  | .acepta post, .ok m =>
    let d := diferencias m post
    if d.isEmpty then c.sumarPy "python: acepta | modelo: acepta, mismo estado"
    else if pendientesRepetidas pre then
      c.sumarPy s!"python: acepta | modelo: acepta, estado distinto en {d} (raices pendientes repetidas en la entrada: ver `pendientesRepetidas`)"
    else (c.sumarPy "python: acepta | modelo: acepta, ESTADO DISTINTO").maloPy
      s!"[{test}] python y modelo aceptan, estado distinto en: {d}"
  | .acepta _, .error e =>
    (c.sumarPy s!"python: acepta | modelo: {nombre e}").maloPy
      s!"[{test}] el python acepta y el modelo rechaza con {nombre e}"
  | .rechaza motivo, .error e =>
    let c := c.sumarPy s!"python: {motivo} | modelo: {nombre e}"
    if motivosConHash.contains motivo || parejasPython.contains (motivo, nombre e) then c
    else c.maloPy s!"[{test}] el python rechaza con {motivo} y el modelo con {nombre e}"
  | .rechaza motivo, .ok _ =>
    let c := c.sumarPy s!"python: {motivo} | modelo: acepta"
    if motivosConHash.contains motivo then c
    else c.maloPy s!"[{test}] el python rechaza con {motivo} y el modelo acepta"

def renglon (h : IO.FS.Handle) : IO String := do
  let l ← h.getLine
  if l.isEmpty then throw (IO.userError "el archivo termina a mitad de un caso")
  return l

def leer {α : Type} (h : IO.FS.Handle) (letra : String) (p : P α) : IO α := do
  let l ← renglon h
  let conLetra : P α := do
    let w ← palabra
    if w == letra then p else falla s!"esperaba {letra}"
  match correr l conLetra with
  | .ok v => return v
  | .error m => throw (IO.userError s!"renglon mal formado: {m}: {l.take 80}")

/-- El resultado del Python para el caso que sigue. -/
def leerPython (h : IO.FS.Handle) : IO Python := do
  let l ← renglon h
  let primera := correr l (do let w ← palabra; let x ← palabra; return (w, x))
  match primera with
  | .ok ("A", _) => return .acepta (← leer h "E" estado)
  | .ok ("R", motivo) => return .rechaza motivo
  | .ok ("X", x) => return .otra x
  | _ => throw (IO.userError s!"renglon del python mal formado: {l.take 80}")

def unCaso (h : IO.FS.Handle) (hpy : Option IO.FS.Handle) (test : String)
    (c : Cuenta) : IO Cuenta := do
  let pre ← leer h "E" estado
  let (slot, prop, padre, raizEstado, natts) ← leer h "B" (do
    let s ← u64; let p ← u64; let r ← raiz; let e ← raiz; let n ← nat
    return (s, p, r, e, n))
  let mut atts : Array AggregatedAttestation := Array.mkEmpty natts
  for _ in [0:natts] do
    atts := atts.push (← leer h "A" attestation)
  let bloque : Block :=
    { slot := slot, proposerIndex := prop, parentRoot := padre
      stateRoot := raizEstado, body := { attestations := atts } }
  let (letra, clase) ← leer h "S" (do
    let l ← palabra
    let k ← (if l == "R" then palabra else pure "")
    return (l, k))
  let post? ← if letra == "A" then some <$> leer h "E" estado else pure none
  let py? ← match hpy with
    | some hp => some <$> leerPython hp
    | none => pure none
  let c := { c with casos := c.casos + 1 }
  if slot.toNat > pre.slot.toNat + saltoMaximo then
    return c.sumar s!"ethlambda: {if letra == "A" then "acepta" else clase} | modelo: no se corre (salto de slots grande)"
  let r := State.transition pre bloque
  let c := match py? with
    | some py => contraPython c test pre py r
    | none => c
  if letra == "P" then
    return c.sumar "ethlambda: panico | modelo: no se compara"
  match post?, r with
  | some post, .ok m =>
    let d := diferencias m post
    if d.isEmpty then
      return c.sumar "ethlambda: acepta | modelo: acepta, mismo estado"
    else if !dentroDeLasHipotesis pre then
      return c.sumar
        s!"ethlambda: acepta | modelo: acepta, estado distinto en {d} (estado de entrada fuera de las hipotesis) [{test}]"
    else
      return (c.sumar "ethlambda: acepta | modelo: acepta, ESTADO DISTINTO").malo
        s!"[{test}] los dos aceptan, estado distinto en: {d}"
  | some _, .error e =>
    return (c.sumar s!"ethlambda: acepta | modelo: {nombre e}").malo
      s!"[{test}] ethlambda acepta y el modelo rechaza con {nombre e}"
  | none, .error e =>
    let c := c.sumar s!"ethlambda: {clase} | modelo: {nombre e}"
    if puedeAceptar.any (·.1 == clase) || parejas.contains (clase, nombre e) then return c
    else return c.malo s!"[{test}] ethlambda rechaza con {clase} y el modelo con {nombre e}"
  | none, .ok _ =>
    let c := c.sumar s!"ethlambda: {clase} | modelo: acepta"
    if puedeAceptar.any (·.1 == clase) then return c
    else return c.malo s!"[{test}] ethlambda rechaza con {clase} y el modelo acepta"

end Oraculo

open Oraculo in
def main (args : List String) : IO UInt32 := do
  let (ruta, rutaPy?) ← match args with
    | [r] => pure (r, none)
    | [r, p] => pure (r, some p)
    | _ => throw (IO.userError "uso: Oraculo <archivo de casos> [resultados del python]")
  let h ← IO.FS.Handle.mk ruta .read
  let hpy ← match rutaPy? with
    | some p => some <$> IO.FS.Handle.mk p .read
    | none => pure none
  let mut c : Cuenta := {}
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    if l.startsWith "SALTEADO" then
      c := { c with salteados := c.salteados + 1 }
    else if l.startsWith "CASO " then
      c ← unCaso h hpy ((l.drop 5).trimAsciiEnd.toString) c
    else
      throw (IO.userError s!"renglon inesperado: {l.take 80}")
  IO.println s!"casos: {c.casos}   salteados por tamano: {c.salteados}"
  IO.println "\n== el modelo en Lean contra ethlambda"
  let filas := c.tabla.toArray.qsort (fun a b => a.1 < b.1)
  for (k, n) in filas do
    IO.println s!"{n}\t{k}"
  IO.println s!"diferencias no esperadas: {c.malos}"
  for (d, n) in c.detalle.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{n}\t{d}"
  if hpy.isSome then
    IO.println "\n== el modelo en Lean contra la especificacion en Python"
    for (k, n) in c.tablaPy.toArray.qsort (fun a b => a.1 < b.1) do
      IO.println s!"{n}\t{k}"
    IO.println s!"diferencias: {c.malosPy}"
    for (d, n) in c.detallePy.toArray.qsort (fun a b => a.1 < b.1) do
      IO.println s!"{n}\t{d}"
  return (if c.malos == 0 && c.malosPy == 0 then 0 else 1)
