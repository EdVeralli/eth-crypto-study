import Guardia.Regla
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check

/-!
# La guardia contra la doble firma, como circuito

Es un circuito chico que se pone delante de la llave de un validador. Todo
pedido de firma pasa por el. Contesta en el mismo tic: firmar o no firmar.

Entradas (lo que le piden en cada tic del reloj):

- `pide_voto`, de 1 bit, con `origen` y `destino`, de 64 bits cada uno;
- `pide_bloque`, de 1 bit, con `turno`, de 64 bits.

Salidas: `firmar_voto` y `firmar_bloque`, de 1 bit cada una.

Memoria: cinco registros, 194 bits en total.

- `firmo_voto` (1 bit): si ya firmo algun voto.
- `origen_firmado` y `destino_firmado` (64 bits cada uno): las marcas de los
  votos.
- `firmo_bloque` (1 bit) y `turno_firmado` (64 bits): lo mismo para bloques.

Son dos **reglas atomicas con guarda**: "cuando se firma un voto, anotarlo" y
"cuando se firma un bloque, anotarlo". Cada una escribe sus propios registros,
asi que nunca chocan.

Dos diferencias con la regla de ethlambda, las dos demostradas en
`TeoremasCircuito.lean`:

- "Nunca firmo" alla es un valor aparte (`None`). Aca es un bit mas al lado de
  cada marca (`firmo_voto`, `firmo_bloque`).
- Alla se anota "el mas alto entre la marca y el voto nuevo". Aca se copia el
  voto nuevo y listo: si paso la revision, es el mas alto. Ocupa menos
  piezas: 920 en lugar de 975, medido con Yosys (paso 12 del recorrido).

Que queda afuera: la firma en si, la llave, y guardar las marcas cuando se
corta la luz. Esta explicado en el README.
-/

namespace Guardia

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-- Formas de romper la guardia a proposito, para ver que los controles
    notan el error. -/
inductive Falla where
  /-- La guardia buena. -/
  | ninguna
  /-- Acepta un destino igual al mas alto firmado (un "menor o igual" donde
      va un "menor"). Deja pasar el voto doble. -/
  | mismoDestino
  /-- No mira el origen. Deja pasar un voto que rodea a otro. -/
  | sinOrigen
  /-- Acepta un turno igual al mas alto firmado. Deja pasar dos bloques del
      mismo turno. -/
  | mismoTurno
  deriving DecidableEq, Repr

/-- Los cables y registros de la guardia que usan las afirmaciones y el
    testigo. -/
structure Cables where
  origen : HExpr (.bv 64)
  destino : HExpr (.bv 64)
  turno : HExpr (.bv 64)
  firmarVoto : HExpr .bit
  firmarBloque : HExpr .bit
  firmoVoto : RegRef .bit
  origenFirmado : RegRef (.bv 64)
  destinoFirmado : RegRef (.bv 64)
  firmoBloque : RegRef .bit
  turnoFirmado : RegRef (.bv 64)

/-- **El circuito de la guardia**: entradas, registros, las dos reglas y las
    dos salidas. Con `Falla.ninguna` es la guardia buena. -/
def cuerpo (falla : Falla) : ModuleM Cables := do
  let pideVoto ← inputBit "pide_voto"
  let origen ← inputBV "origen" 64
  let destino ← inputBV "destino" 64
  let pideBloque ← inputBit "pide_bloque"
  let turno ← inputBV "turno" 64
  let firmoVoto ← reg (ty := .bit) "firmo_voto" false
  let origenFirmado ← reg (ty := .bv 64) "origen_firmado" (0#64)
  let destinoFirmado ← reg (ty := .bv 64) "destino_firmado" (0#64)
  let firmoBloque ← reg (ty := .bit) "firmo_bloque" false
  let turnoFirmado ← reg (ty := .bv 64) "turno_firmado" (0#64)
  -- El origen esta en el destino o mas alla, y no es cero: nunca es valido.
  let origenPasado : HExpr .bit :=
    ~~~(.bvUlt origen destino) &&& ~~~(.bvEq origen (.litBV (0#64)))
  -- El destino supera al mas alto firmado.
  let destinoAvanza : HExpr .bit :=
    if falla = .mismoDestino then ~~~(.bvUlt destino destinoFirmado.val)
    else .bvUlt destinoFirmado.val destino
  -- El origen no es menor que el mas alto firmado.
  let origenNoBaja : HExpr .bit :=
    if falla = .sinOrigen then .litBit true
    else ~~~(.bvUlt origen origenFirmado.val)
  -- El turno supera al mas alto firmado.
  let turnoAvanza : HExpr .bit :=
    if falla = .mismoTurno then ~~~(.bvUlt turno turnoFirmado.val)
    else .bvUlt turnoFirmado.val turno
  -- La decision. Si nunca firmo, alcanza con que el voto este bien formado.
  let firmarVoto : HExpr .bit :=
    pideVoto &&& ~~~origenPasado &&& (~~~firmoVoto.val ||| (destinoAvanza &&& origenNoBaja))
  let firmarBloque : HExpr .bit :=
    pideBloque &&& (~~~firmoBloque.val ||| turnoAvanza)
  -- Regla 1: cuando se firma un voto, queda anotado en el mismo tic.
  whenRule "anotar_voto" firmarVoto do
    firmoVoto <== .litBit true
    origenFirmado <== origen
    destinoFirmado <== destino
  -- Regla 2: lo mismo para un bloque.
  whenRule "anotar_bloque" firmarBloque do
    firmoBloque <== .litBit true
    turnoFirmado <== turno
  output "firmar_voto" firmarVoto
  output "firmar_bloque" firmarBloque
  return { origen, destino, turno, firmarVoto, firmarBloque, firmoVoto, origenFirmado,
           destinoFirmado, firmoBloque, turnoFirmado }

/-- Lo que se le pide al circuito y se puede decir mirando un solo tic. -/
def afirmaciones (c : Cables) : ModuleM Unit := do
  -- Lo que nunca debe pasar: un origen anotado despues de su destino.
  assertProp "registro_sano"
    (~~~c.firmoVoto.val ||| ~~~(.bvUlt c.destinoFirmado.val c.origenFirmado.val))
    "en el registro quedo un origen despues de su destino"
  -- Lo que tiene que poder pasar: firmar un segundo voto y un segundo bloque.
  coverProp "firma_otro_voto" (c.firmoVoto.val &&& c.firmarVoto)
    "llega a firmar un segundo voto"
  coverProp "firma_otro_bloque" (c.firmoBloque.val &&& c.firmarBloque)
    "llega a firmar un segundo bloque"

/-- **El testigo.** Las afirmaciones de lambda-hdl hablan de un solo tic, y
    "no firmar dos cosas que se contradigan" habla de dos momentos distintos.
    Para poder pedirselo a Z3 se agregan registros que se acuerdan de un voto
    y de un bloque ya firmados. Cual recuerdan lo decide la entrada
    `recordar`, que Z3 maneja como quiere: asi prueba con todos.

    El testigo no es parte de la guardia. Va solo en las copias de prueba.

    Con `conAyudas` se agregan dos afirmaciones mas, que hacen falta para la
    induccion: lo que recuerda el testigo esta cubierto por las marcas. -/
def testigo (c : Cables) (conAyudas : Bool) : ModuleM Unit := do
  let recordar ← inputBit "recordar"
  let hayVoto ← reg (ty := .bit) "testigo_hay_voto" false
  let tOrigen ← reg (ty := .bv 64) "testigo_origen" (0#64)
  let tDestino ← reg (ty := .bv 64) "testigo_destino" (0#64)
  let hayBloque ← reg (ty := .bit) "testigo_hay_bloque" false
  let tTurno ← reg (ty := .bv 64) "testigo_turno" (0#64)
  whenRule "recordar_voto" (recordar &&& c.firmarVoto) do
    hayVoto <== .litBit true
    tOrigen <== c.origen
    tDestino <== c.destino
  whenRule "recordar_bloque" (recordar &&& c.firmarBloque) do
    hayBloque <== .litBit true
    tTurno <== c.turno
  -- Las tres formas de contradecir al voto recordado.
  let mismoDestino : HExpr .bit := .bvEq c.destino tDestino.val
  let elViejoRodea : HExpr .bit :=
    .bvUlt tOrigen.val c.origen &&& .bvUlt c.destino tDestino.val
  let elNuevoRodea : HExpr .bit :=
    .bvUlt c.origen tOrigen.val &&& .bvUlt tDestino.val c.destino
  assertProp "votos_sin_contradiccion"
    (~~~(c.firmarVoto &&& hayVoto.val &&& (mismoDestino ||| elViejoRodea ||| elNuevoRodea)))
    "se firmo un voto que contradice a uno firmado antes"
  assertProp "bloques_sin_repetir"
    (~~~(c.firmarBloque &&& hayBloque.val &&& .bvEq c.turno tTurno.val))
    "se firmo un bloque de un turno ya firmado"
  -- Lo que tiene que poder pasar: firmar algo teniendo ya otra cosa recordada.
  -- Sin esto, las dos afirmaciones de arriba podrian valer "de vacio".
  coverProp "otro_voto_con_testigo" (c.firmarVoto &&& hayVoto.val)
    "llega a firmar un voto con otro ya recordado"
  coverProp "otro_bloque_con_testigo" (c.firmarBloque &&& hayBloque.val)
    "llega a firmar un bloque con otro ya recordado"
  if conAyudas then
    assertProp "testigo_voto_cubierto"
      (~~~hayVoto.val ||| (c.firmoVoto.val &&& ~~~(.bvUlt c.origenFirmado.val tOrigen.val)
        &&& ~~~(.bvUlt c.destinoFirmado.val tDestino.val)))
      "las marcas quedaron por debajo de un voto firmado"
    assertProp "testigo_bloque_cubierto"
      (~~~hayBloque.val ||| (c.firmoBloque.val &&& ~~~(.bvUlt c.turnoFirmado.val tTurno.val)))
      "la marca quedo por debajo de un bloque firmado"

/-- **La guardia.** Es lo que se fabricaria. -/
def guardia : HModule := buildModule "GuardiaFirma" do
  let c ← cuerpo .ninguna
  afirmaciones c

/-- La guardia con el testigo al lado. Solo para preguntarle a Z3. -/
def guardiaConTestigo : HModule := buildModule "GuardiaConTestigo" do
  let c ← cuerpo .ninguna
  afirmaciones c
  testigo c true

/-- Una guardia rota a proposito, con el testigo al lado. Sirve de control:
    Z3 tiene que encontrarle dos firmas que se contradicen. -/
def guardiaRota (falla : Falla) (nombre : String) : HModule := buildModule nombre do
  let c ← cuerpo falla
  testigo c false

/-- No compara bien el destino: deja pasar un voto con el mismo destino que
    el ya firmado. Es el error de escribir "mayor o igual" donde va "mayor". -/
def rotaMismoDestino : HModule := guardiaRota .mismoDestino "RotaMismoDestino"

/-- No mira el origen: deja pasar un voto que rodea a uno ya firmado. -/
def rotaSinOrigen : HModule := guardiaRota .sinOrigen "RotaSinOrigen"

/-- El mismo error de "mayor o igual", en el turno de los bloques. -/
def rotaMismoTurno : HModule := guardiaRota .mismoTurno "RotaMismoTurno"

/-- La guardia buena con el testigo, pero sin las dos afirmaciones de ayuda.
    Sirve para ver que la induccion de Z3 las necesita. -/
def guardiaSinAyudas : HModule := guardiaRota .ninguna "GuardiaSinAyudas"

/-- Un circuito, envuelto como diseno completo (un solo modulo). -/
def disenioDe (m : HModule) : HDesign := { top := m.name, modules := [m] }

def disenioGuardia : HDesign := disenioDe guardia
def disenioConTestigo : HDesign := disenioDe guardiaConTestigo

end Guardia
