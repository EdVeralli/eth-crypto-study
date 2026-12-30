import Guardia.Ejemplos
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa `generar`. Usa la guardia contra la doble firma (`Guardia/Circuito.lean`):

1. la pasa por el chequeador estatico de lambda-hdl,
2. lista sus reglas,
3. le hace pedidos durante 11 tics (la historia) y muestra que contesta,
4. sigue 2000 tics mas, con pedidos al azar, y revisa todo lo que firmo,
5. hace lo mismo con tres guardias rotas a proposito, para ver que se nota,
6. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3, la
   forma de onda y la traza de la simulacion.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Guardia

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Un pedido para Z3 que lambda-hdl se nego a generar empieza con "; ERROR". -/
def escribirSMT (ruta : System.FilePath) (texto : String) : IO Unit := do
  if (texto.splitOn "; ERROR").length > 1 then
    throw <| IO.userError s!"lambda-hdl no pudo generar {ruta}"
  escribir ruta texto

/-- Un numero alineado a la derecha en `ancho` lugares. -/
def alinear (n ancho : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (ancho - s.length) ' ') ++ s

/-- Un texto completado con espacios hasta `ancho` lugares. -/
def rellenar (s : String) (ancho : Nat) : String :=
  s ++ String.ofList (List.replicate (ancho - s.length) ' ')

/-- Un numero de 64 bits en 16 cifras hexadecimales. -/
def hex16 (b : BitVec 64) : String :=
  let cifras := "0123456789ABCDEF".toList
  String.ofList ((List.range 16).map fun i => cifras.getD ((b.toNat >>> (4 * (15 - i))) % 16) '?')

/-- Un numero para mostrar: en decimal si es chico, en hexadecimal si no. -/
def mostrar (b : BitVec 64) : String :=
  if b.toNat < 1000000 then toString b.toNat else "0x" ++ hex16 b

/-! ## La historia -/

/-- Un tic de la historia: lo que se pide, lo que tiene que contestar la
    guardia (escrito a mano, aparte) y por que. -/
structure Escena where
  pedido : Pedido
  voto : Bool
  bloque : Bool
  que : String

/-- La historia. Los numeros de los votos y de los bloques 96 y 128 son los
    que usa ethlambda en sus pruebas. -/
def historia : List Escena := [
  ⟨.voto 2 3,       true,  false, "primer voto"⟩,
  ⟨.voto 2 3,       false, false, "mismo destino: seria un voto doble"⟩,
  ⟨.voto 3 4,       true,  false, "avanza"⟩,
  ⟨.voto 1 5,       false, false, "el origen retrocede: rodearia al anterior"⟩,
  ⟨.voto 3 5,       true,  false, "avanza (el rechazo no habia anotado nada)"⟩,
  ⟨.voto 7 6,       false, false, "el origen esta despues del destino"⟩,
  ⟨.bloque 96,      false, true,  "primer bloque"⟩,
  ⟨.bloque 96,      false, false, "mismo turno: seria un bloque doble"⟩,
  ⟨.bloque 128,     false, true,  "avanza"⟩,
  ⟨.bloque 100,     false, false, "el turno retrocede"⟩,
  ⟨.ambos 5 6 129,  true,  true,  "voto y bloque juntos: marcas separadas"⟩ ]

/-- Los pedidos de la historia. -/
def pedidosHistoria : List Pedido := historia.map (·.pedido)

/-- Un pedido, en palabras. -/
def describir (p : Pedido) : String :=
  let v := s!"voto {mostrar p.origen} -> {mostrar p.destino}"
  let b := s!"bloque {mostrar p.turno}"
  if p.pideVoto && p.pideBloque then s!"{v} y {b}"
  else if p.pideVoto then v
  else if p.pideBloque then b
  else "(nada)"

/-- Una respuesta, en palabras. -/
def decir (p : Pedido) (r : Bool × Bool) : String :=
  let si (b : Bool) : String := if b then "FIRMAR" else "no firmar"
  if p.pideVoto && p.pideBloque then
    if r.1 && r.2 then "FIRMAR los dos"
    else if !r.1 && !r.2 then "no firmar"
    else s!"voto: {si r.1}; bloque: {si r.2}"
  else if p.pideVoto then si r.1
  else if p.pideBloque then si r.2
  else "-"

/-- Lo que tiene anotado un registro, en palabras. -/
def anotado (r : Registro) : String :=
  let v := match r.voto with
    | some f => s!"voto {mostrar f.origen} -> {mostrar f.destino}"
    | none => "ningun voto"
  let b := match r.turno with
    | some t => s!"bloque {mostrar t}"
    | none => "ningun bloque"
  s!"{v}; {b}"

/-! ## Los pedidos al azar -/

/-- Un generador de numeros al azar de los comunes (congruencial lineal). La
    tira es siempre la misma: la corrida se puede repetir. -/
def azar (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- Un numero de maquina, como numero de 64 bits del circuito. -/
def aBits (x : UInt64) : BitVec 64 := BitVec.ofNat 64 x.toNat

/-- Uno menos, sin dar la vuelta: de 0 no baja. -/
def menosUno (b : BitVec 64) : BitVec 64 := if b == 0 then 0 else b - 1

/-- `k` mas, sin dar la vuelta: del tope no pasa. -/
def mas (b : BitVec 64) (k : Nat) : BitVec 64 :=
  if b.toNat + k ≥ 2 ^ 64 then tope else BitVec.ofNat 64 (b.toNat + k)

/-- Un numero al azar que no supera a `b`. -/
def algunoHasta (x : UInt64) (b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (x.toNat % (b.toNat + 1))

/-- Un pedido armado cerca de las marcas, que es donde la guardia se puede
    equivocar: repetir, retroceder uno, avanzar uno, avanzar un poco, algo
    viejo. `x` es el numero al azar y `r` lo que lleva anotado la regla. -/
def unPedido (x : UInt64) (r : Registro) : Pedido :=
  let a := (x >>> 20).toNat
  let mo := (r.voto.map (·.origen)).getD 0
  let md := (r.voto.map (·.destino)).getD 0
  let mt := r.turno.getD 0
  let d : BitVec 64 := match (a / 8) % 6 with
    | 0 => md
    | 1 => menosUno md
    | 2 => mas md 1
    | 3 => mas md 2
    | 4 => mas md (1 + (a / 4096) % 40)
    | _ => algunoHasta (azar x) md
  let o : BitVec 64 := match (a / 48) % 7 with
    | 0 => mo
    | 1 => menosUno mo
    | 2 => mas mo 1
    | 3 => d
    | 4 => menosUno d
    | 5 => mas d 1
    | _ => 0
  let t : BitVec 64 := match (a / 336) % 5 with
    | 0 => mt
    | 1 => menosUno mt
    | 2 => mas mt 1
    | 3 => mas mt (1 + (a / 4096) % 40)
    | _ => algunoHasta (azar (azar x)) mt
  match a % 8 with
  | 0 => .nada
  | 1 | 2 | 3 => .voto o d
  | 4 | 5 => .bloque t
  | _ => .ambos o d t

/-- El primer numero con el bit mas alto en 1: dos a la 63. -/
def mitad : BitVec 64 := 0x8000000000000000#64

/-- En que tic de los pedidos al azar las marcas saltan por encima de dos a
    la 63. Desde ahi el circuito compara numeros con el bit mas alto en 1. -/
def ticDelSalto : Nat := 700

/-- Los ultimos doce pedidos llevan las marcas hasta el tope de 64 bits y
    siguen pidiendo. `k` va de 0 a 11. -/
def pedidoFinal (k : Nat) (x : UInt64) (r : Registro) : Pedido :=
  let mo := (r.voto.map (·.origen)).getD 0
  match k with
  | 0 => .voto mo (tope - 1)
  | 1 => .voto mo tope
  | 2 => .voto mo tope
  | 3 => .voto 0 0
  | 4 => .bloque (tope - 1)
  | 5 => .bloque tope
  | 6 => .bloque tope
  | 7 => .bloque 0
  | _ => unPedido x r

/-- `n` pedidos al azar, a partir de lo que ya lleva anotado la regla. -/
def alAzar (n : Nat) (r0 : Registro) : List Pedido :=
  ((List.range n).foldl (fun (acc : UInt64 × Registro × Array Pedido) i =>
      let x := azar acc.1
      let r := acc.2.1
      let mo := (r.voto.map (·.origen)).getD 0
      let p :=
        if i == ticDelSalto then .ambos mo (mitad + 5) (mitad + 7)
        else if i + 12 ≥ n then pedidoFinal (i + 12 - n) x r
        else unPedido x r
      (x, siguiente r p, acc.2.2.push p)) (20261230, r0, #[])).2.2.toList

/-! ## Revisar lo firmado, sin usar la regla -/

/-- Los votos que quedaron firmados, en orden: (origen, destino). -/
def votosFirmados (ps : List Pedido) (rs : List (Bool × Bool)) : Array (BitVec 64 × BitVec 64) :=
  ((ps.zip rs).filterMap fun (p, r) => if r.1 then some (p.origen, p.destino) else none).toArray

/-- Los turnos de los bloques que quedaron firmados, en orden. -/
def turnosFirmados (ps : List Pedido) (rs : List (Bool × Bool)) : Array (BitVec 64) :=
  ((ps.zip rs).filterMap fun (p, r) => if r.2 then some p.turno else none).toArray

/-- Cuantos pares de votos firmados se contradicen. Se miran todos los pares
    con la definicion `seContradicen`; no se usa la regla ni las marcas. -/
def votosEnFalta (vs : Array (BitVec 64 × BitVec 64)) : Nat := Id.run do
  let mut n := 0
  for i in [0:vs.size] do
    for j in [i+1:vs.size] do
      let a := vs[i]!
      let b := vs[j]!
      if decide (seContradicen a.1 a.2 b.1 b.2) then n := n + 1
  return n

/-- Cuantos pares de bloques firmados son del mismo turno. -/
def bloquesEnFalta (ts : Array (BitVec 64)) : Nat := Id.run do
  let mut n := 0
  for i in [0:ts.size] do
    for j in [i+1:ts.size] do
      if ts[i]! == ts[j]! then n := n + 1
  return n

/-- Cuantos pares se pueden armar con `n` cosas. -/
def pares (n : Nat) : Nat := n * (n - 1) / 2

/-- Cuantos pedidos hubo de cada clase y como salieron, segun la regla. -/
structure Cuenta where
  votos : Nat := 0
  votosFirmados : Nat := 0
  origenPasado : Nat := 0
  destinoNoAvanza : Nat := 0
  origenRetrocede : Nat := 0
  bloques : Nat := 0
  bloquesFirmados : Nat := 0
  turnoNoAvanza : Nat := 0

def contar (ps : List Pedido) : Cuenta :=
  (ps.foldl (fun (acc : Registro × Cuenta) p =>
    let r := acc.1
    let c := acc.2
    let c := if p.pideVoto then
        match r.revisarVoto p.origen p.destino with
        | .firmar => { c with votos := c.votos + 1, votosFirmados := c.votosFirmados + 1 }
        | .rechazar .origenPasado =>
          { c with votos := c.votos + 1, origenPasado := c.origenPasado + 1 }
        | .rechazar .destinoNoAvanza =>
          { c with votos := c.votos + 1, destinoNoAvanza := c.destinoNoAvanza + 1 }
        | .rechazar _ =>
          { c with votos := c.votos + 1, origenRetrocede := c.origenRetrocede + 1 }
      else c
    let c := if p.pideBloque then
        match r.revisarBloque p.turno with
        | .firmar => { c with bloques := c.bloques + 1, bloquesFirmados := c.bloquesFirmados + 1 }
        | .rechazar _ => { c with bloques := c.bloques + 1, turnoNoAvanza := c.turnoNoAvanza + 1 }
      else c
    (siguiente r p, c)) (inicial, {})).2

/-! ## Las guardias rotas, simuladas -/

/-- Lo que contesta una guardia de prueba (rota o no) a una lista de pedidos.
    La entrada `recordar` del testigo va siempre en 0: aca no se usa. -/
def respuestasDe (m : HModule) (ps : List Pedido) : List (Bool × Bool) :=
  (runDesign (disenioDe m) (ps.map fun p => (entradaDe p).setBit "recordar" false)).map fun s =>
    (s.bits "firmar_voto", s.bits "firmar_bloque")

/-! ## El programa -/

def generarGuardia : IO UInt32 := do
  IO.println "== G1. Chequeo estatico (Check.checkDesign) =="
  for (nombre, m) in [("la guardia (GuardiaFirma)", guardia),
                      ("la copia con testigo (GuardiaConTestigo)", guardiaConTestigo),
                      ("la copia sin ayudas (GuardiaSinAyudas)", guardiaSinAyudas),
                      ("rota: mismo destino (RotaMismoDestino)", rotaMismoDestino),
                      ("rota: sin mirar el origen (RotaSinOrigen)", rotaSinOrigen),
                      ("rota: mismo turno (RotaMismoTurno)", rotaMismoTurno)] do
    match Check.checkDesign (disenioDe m) with
    | .ok () => IO.println s!"  bien: {nombre} pasa el chequeador"
    | .error e => IO.println s!"  FALLO en {nombre}: {e}"; return 1
  IO.println "  (El chequeador mira la forma: nombres, anchos, cables sueltos. Que una"
  IO.println "  guardia rota 'pase' es lo esperado: el error esta en lo que hace.)"

  IO.println "== G2. Reglas =="
  let bitsDe (m : HModule) : Nat := (m.regs.map fun r => match r.ty with
    | .bit => 1
    | .bv w => w
    | _ => 0).sum
  IO.println s!"  {guardia.name}: {guardia.regs.length} registros ({bitsDe guardia} bits de memoria), {guardia.rules.length} reglas"
  for r in guardia.rules do
    IO.println s!"    regla {r.name}: escribe {r.targets}"
  IO.println (Schedule.reportSchedule guardia)
  if bitsDe guardia != 194 then
    IO.println "  FALLO: se esperaban 194 bits de memoria"; return 1
  IO.println "  bien: el analisis de lambda-hdl no marca ningun conflicto (C=0). Cada regla"
  IO.println "        escribe sus propios registros."

  let total := historia.length
  IO.println s!"== G3. Simulacion en Lean (runDesign): una historia de {total} tics =="
  IO.println "  Un voto se escribe 'origen -> destino' (son epocas). Un bloque lleva su"
  IO.println "  turno. La guardia contesta en el mismo tic."
  IO.println ""
  let rs := respuestas pedidosHistoria
  IO.println "    tic  le piden                   contesta        por que"
  for ((e, r), i) in (historia.zip rs).zipIdx do
    IO.println s!"    {alinear i 3}  {rellenar (describir e.pedido) 25}  {rellenar (decir e.pedido r) 14}  {e.que}"
  IO.println ""
  IO.println s!"  Al final queda anotado: {anotado (despues pedidosHistoria)}"
  if rs != historia.map (fun e => (e.voto, e.bloque)) then
    IO.println "  FALLO: no contesto lo esperado (la lista escrita a mano en Generar.lean)"
    return 1
  IO.println "  bien: contesto lo esperado en los 11 tics (la lista esta escrita a mano)"
  if rs != contestar pedidosHistoria then
    IO.println "  FALLO: el circuito y la regla no contestan lo mismo"; return 1
  IO.println "  bien: el circuito y la regla de Lean puro contestan lo mismo"

  let cuantos := 2000
  IO.println s!"== G4. {cuantos} tics mas, con pedidos al azar =="
  let ps := pedidosHistoria ++ alAzar cuantos (despues pedidosHistoria)
  let rsTodo := respuestas ps
  let c := contar ps
  IO.println "  Siguen a la historia, en la misma corrida. Se arman cerca de las marcas,"
  IO.println "  que es donde una guardia se puede equivocar: repetir lo firmado,"
  IO.println "  retroceder uno, avanzar uno, avanzar un poco, algo viejo. La tira de"
  IO.println "  numeros al azar es siempre la misma: la corrida se puede repetir."
  IO.println s!"  En total, {ps.length} tics:"
  IO.println s!"    votos pedidos    {alinear c.votos 5}   firmados {alinear c.votosFirmados 4}   rechazados {alinear (c.votos - c.votosFirmados) 4}"
  IO.println s!"        por origen despues del destino {alinear c.origenPasado 5}"
  IO.println s!"        por destino que no avanza      {alinear c.destinoNoAvanza 5}"
  IO.println s!"        por origen que retrocede       {alinear c.origenRetrocede 5}"
  IO.println s!"    bloques pedidos  {alinear c.bloques 5}   firmados {alinear c.bloquesFirmados 4}   rechazados {alinear c.turnoNoAvanza 4}"
  if c.votosFirmados < 100 || c.bloquesFirmados < 100 || c.origenPasado < 100 ||
      c.destinoNoAvanza < 100 || c.origenRetrocede < 100 || c.turnoNoAvanza < 100 then
    IO.println "  FALLO: la corrida al azar no ejercita bien todos los casos"; return 1
  IO.println "  bien: hay mas de 100 casos de cada clase"
  if rsTodo != contestar ps then
    IO.println "  FALLO: el circuito y la regla no contestan lo mismo"; return 1
  IO.println s!"  bien: el circuito y la regla contestan lo mismo en los {ps.length} tics"
  let vs := votosFirmados ps rsTodo
  let ts := turnosFirmados ps rsTodo
  if vs.size != c.votosFirmados || ts.size != c.bloquesFirmados then
    IO.println "  FALLO: no coincide la cantidad de firmados"; return 1
  if votosEnFalta vs != 0 then
    IO.println s!"  FALLO: {votosEnFalta vs} pares de votos firmados se contradicen"; return 1
  IO.println s!"  bien: de los {vs.size} votos que mando firmar, ningun par se contradice."
  IO.println s!"        Se miraron los {pares vs.size} pares, uno por uno, sin usar la regla."
  if bloquesEnFalta ts != 0 then
    IO.println s!"  FALLO: {bloquesEnFalta ts} pares de bloques firmados repiten turno"; return 1
  IO.println s!"  bien: de los {ts.size} bloques que mando firmar, ningun turno se repite"
  IO.println s!"        ({pares ts.size} pares mirados)."
  -- El salto por encima de dos a la 63.
  let ticSalto := total + ticDelSalto
  if rsTodo.getD ticSalto (false, false) != (true, true) then
    IO.println "  FALLO: no firmo el pedido que cruza dos a la 63"; return 1
  let despuesDelSalto := (rsTodo.drop (ticSalto + 1)).filter fun r => r.1 || r.2
  IO.println s!"  bien: en el tic {ticSalto} firma un voto con destino 0x{hex16 (mitad + 5)} y un"
  IO.println s!"        bloque del turno 0x{hex16 (mitad + 7)}. Desde ahi las marcas tienen el"
  IO.println s!"        bit mas alto en 1, y firma {despuesDelSalto.length} veces mas: compara sin signo."
  -- El tope.
  let finales := (ps.zip rsTodo).drop (ps.length - 12)
  let firmasAlFinal := (finales.map fun (_, r) => r)
  if firmasAlFinal.take 8 != [(true, false), (true, false), (false, false), (false, false),
      (false, true), (false, true), (false, false), (false, false)] ||
      (firmasAlFinal.drop 8).any (fun r => r.1 || r.2) then
    IO.println "  FALLO: los ultimos doce tics no salieron como se esperaba"; return 1
  IO.println "  bien: los ultimos doce tics llevan las marcas al tope de 64 bits"
  IO.println s!"        (0x{hex16 tope}). Firma el voto y el bloque que llegan al tope y,"
  IO.println "        desde ahi, nada mas. Es un limite de la regla: ver el README."
  IO.println s!"  Al final queda anotado: {anotado (despues ps)}"

  IO.println "== G5. Tres guardias rotas a proposito, simuladas =="
  IO.println "  Para ver que la revision de G4 sirve: a cada guardia rota se le hacen"
  IO.println "  los mismos pedidos y se cuenta cuantos pares de firmas quedan en falta."
  for (m, que, corto) in [
      (rotaMismoDestino, "acepta un voto con el mismo destino que el ya firmado",
        [Pedido.voto 2 3, Pedido.voto 2 3]),
      (rotaSinOrigen, "no mira si el origen retrocede",
        [Pedido.voto 3 4, Pedido.voto 1 5]),
      (rotaMismoTurno, "acepta un bloque del mismo turno que el ya firmado",
        [Pedido.bloque 96, Pedido.bloque 96])] do
    let rc := respuestasDe m corto
    let rr := respuestasDe m ps
    let malV := votosEnFalta (votosFirmados ps rr)
    let malB := bloquesEnFalta (turnosFirmados ps rr)
    IO.println s!"  {m.name}: {que}."
    IO.println s!"        A '{describir (corto.getD 0 .nada)}' y despues '{describir (corto.getD 1 .nada)}' contesta:"
    IO.println s!"        {decir (corto.getD 0 .nada) (rc.getD 0 (false, false))} y {decir (corto.getD 1 .nada) (rc.getD 1 (false, false))}."
    IO.println s!"        En los {ps.length} tics: {malV} pares de votos y {malB} pares de bloques en falta."
    if rc != [(corto.all (·.pideVoto), corto.all (·.pideBloque)),
              (corto.all (·.pideVoto), corto.all (·.pideBloque))] || malV + malB == 0 then
      IO.println "  FALLO: la guardia rota no se nota"; return 1
  IO.println "  bien: las tres se notan. La guardia buena dio 0 y 0."

  IO.println "== G6. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  escribir (dir / "GuardiaFirma.sv") (Backend.Verilog.emitDesign disenioGuardia)
  escribir (dir / "GuardiaFirma.fir") (Backend.FIRRTL.emitDesign disenioGuardia)
  escribir (dir / "GuardiaFirma.vcd")
    (Sim.VCD.dumpVCD disenioGuardia (pedidosHistoria.map entradaDe))
  -- La traza de Lean, para compararla despues con el Verilog simulado y con
  -- la cuenta aparte en Python. Cada linea:
  -- pide_voto origen destino pide_bloque turno | firmar_voto firmar_bloque
  -- (los tres numeros, en hexadecimal).
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut traza := ""
  for (p, r) in ps.zip rsTodo do
    traza := traza ++ s!"{bit p.pideVoto} {hex16 p.origen} {hex16 p.destino} {bit p.pideBloque} {hex16 p.turno} {bit r.1} {bit r.2}\n"
  escribir (dir / "traza_guardia_lean.txt") traza
  -- Pedidos para Z3. La guardia, con lo que se puede decir mirando un tic.
  escribirSMT (dir / "GuardiaFirma_bmc.smt2") (Backend.SMT2.emitBMC guardia 8)
  escribirSMT (dir / "GuardiaFirma_induccion.smt2") (Backend.SMT2.emitKInductionStep guardia 1)
  escribirSMT (dir / "GuardiaFirma_otro_voto.smt2")
    (Backend.SMT2.emitCoverBMC guardia "firma_otro_voto" 4)
  escribirSMT (dir / "GuardiaFirma_otro_bloque.smt2")
    (Backend.SMT2.emitCoverBMC guardia "firma_otro_bloque" 4)
  -- Otro modo de preguntar: que Z3 busque solo el invariante (Spacer). Aca
  -- las respuestas van al reves: `sat` quiere decir "seguro".
  escribirSMT (dir / "GuardiaFirma_chc.smt2") (Backend.SMT2.emitCHC guardia)
  -- La copia con testigo: lo que habla de dos momentos.
  escribirSMT (dir / "GuardiaConTestigo_bmc.smt2") (Backend.SMT2.emitBMC guardiaConTestigo 8)
  escribirSMT (dir / "GuardiaConTestigo_induccion.smt2")
    (Backend.SMT2.emitKInductionStep guardiaConTestigo 1)
  escribirSMT (dir / "GuardiaConTestigo_otro_voto.smt2")
    (Backend.SMT2.emitCoverBMC guardiaConTestigo "otro_voto_con_testigo" 4)
  escribirSMT (dir / "GuardiaConTestigo_otro_bloque.smt2")
    (Backend.SMT2.emitCoverBMC guardiaConTestigo "otro_bloque_con_testigo" 4)
  escribirSMT (dir / "GuardiaConTestigo_chc.smt2") (Backend.SMT2.emitCHC guardiaConTestigo)
  -- Sin las afirmaciones de ayuda, la induccion de un paso no alcanza.
  escribirSMT (dir / "GuardiaSinAyudas_induccion.smt2")
    (Backend.SMT2.emitKInductionStep guardiaSinAyudas 1)
  -- Rotas a proposito: Z3 tiene que encontrar el error en cada una; si no lo
  -- encuentra, el chequeo no sirve.
  for m in [rotaMismoDestino, rotaSinOrigen, rotaMismoTurno] do
    escribirSMT (dir / s!"{m.name}_bmc.smt2") (Backend.SMT2.emitBMC m 4)
  escribirSMT (dir / "RotaMismoDestino_chc.smt2") (Backend.SMT2.emitCHC rotaMismoDestino)
  return 0

def main : IO UInt32 := generarGuardia
