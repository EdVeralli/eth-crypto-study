import Ejemplo.Contador.Circuito
import Ejemplo.Blake2s.Teoremas
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa que usa los dos circuitos del ejemplo. Primero el contador
(`Ejemplo/Contador/Circuito.lean`):

1. lo pasa por el chequeador estatico de lambda-hdl,
2. lo simula en Lean (la semantica de referencia) y muestra la traza,
3. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3,
   la forma de onda y la traza de la simulacion.

Despues la mezcla `G` de BLAKE2s (`Ejemplo/Blake2s/Circuito.lean`): calcula
hashes completos usando el circuito simulado, los compara con los valores
conocidos y genera sus archivos.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Ejemplo

/-- Una entrada por ciclo: solo el bit `habilitar`. -/
def entradaContador (habilitar : Bool) : HEnv := HEnv.empty.setBit "habilitar" habilitar

/-- Doce ciclos: siete habilitados, dos en pausa, tres habilitados. -/
def estimulo : List Bool :=
  [true, true, true, true, true, true, true, false, false, true, true, true]

/-- Lo que tiene que dar la cuenta en cada ciclo, calculado a mano aparte. -/
def cuentaEsperada : List Nat := [0, 1, 2, 3, 4, 0, 1, 2, 2, 2, 3, 4]

/-- El mismo circuito con un error a proposito: una sola regla, que suma uno
    siempre que este habilitado, sin mirar el tope. La cuenta sigue de largo:
    5, 6, 7. Sirve de control negativo. -/
def contadorRoto : HModule :=
  { contador with
    name := "ContadorRoto"
    rules := [
      { name := "avanzar"
        guard := .ref .bit "habilitar"
        updates := [.setReg "cuenta" (.bv 3)
          (.bvAdd (.ref (.bv 3) "cuenta") (.litBV (1#3)))] } ] }

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Un pedido para Z3 que lambda-hdl se nego a generar empieza con "; ERROR". -/
def escribirSMT (ruta : System.FilePath) (texto : String) : IO Unit := do
  if (texto.splitOn "; ERROR").length > 1 then
    throw <| IO.userError s!"lambda-hdl no pudo generar {ruta}"
  escribir ruta texto

def generarContador : IO UInt32 := do
  IO.println "== C1. Chequeo estatico (Check.checkDesign) =="
  match Check.checkDesign disenio with
  | .ok () => IO.println "  bien: el diseno pasa el chequeador"
  | .error e => IO.println s!"  FALLO: {e}"; return 1

  IO.println "== C2. Reglas =="
  for r in contador.rules do
    IO.println s!"  regla {r.name}: escribe {r.targets}"
  IO.println (Schedule.reportSchedule contador)

  IO.println "== C3. Simulacion en Lean (runDesign), 12 ciclos =="
  let salidas := runDesign disenio (estimulo.map entradaContador)
  IO.println "  ciclo  habilitar  cuenta  pulso"
  let mut i := 0
  let mut cuentas : List Nat := []
  let mut traza := ""
  for (h, s) in estimulo.zip salidas do
    let c := (s.bvs 3 "cuenta_o").toNat
    let hN := if h then 1 else 0
    let pN := if s.bits "pulso" then 1 else 0
    cuentas := cuentas ++ [c]
    traza := traza ++ s!"{hN} {c} {pN}\n"
    let relleno := if i < 10 then " " else ""
    IO.println s!"  {relleno}{i}     {hN}          {c}       {pN}"
    i := i + 1
  if cuentas != cuentaEsperada then
    IO.println s!"  FALLO: se esperaba {cuentaEsperada}"; return 1
  IO.println "  bien: coincide con la cuenta esperada"

  IO.println "== C4. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  let n := contador.name
  escribir (dir / s!"{n}.sv") (Backend.Verilog.emitDesign disenio)
  escribir (dir / s!"{n}.fir") (Backend.FIRRTL.emitDesign disenio)
  escribirSMT (dir / s!"{n}_bmc.smt2") (Backend.SMT2.emitBMC contador 12)
  escribirSMT (dir / s!"{n}_induccion.smt2") (Backend.SMT2.emitKInductionStep contador 1)
  escribirSMT (dir / s!"{n}_alcanza_tope.smt2")
    (Backend.SMT2.emitCoverBMC contador "llega_al_tope" 12)
  escribir (dir / s!"{n}.vcd") (Sim.VCD.dumpVCD disenio (estimulo.map entradaContador))
  -- La traza de Lean, para compararla despues con el Verilog simulado.
  escribir (dir / "traza_lean.txt") traza
  -- Control negativo: el mismo pedido para el circuito roto. Z3 tiene que
  -- encontrar el error; si no lo encuentra, el chequeo no sirve.
  escribirSMT (dir / "ContadorRoto_bmc.smt2") (Backend.SMT2.emitBMC contadorRoto 12)
  return 0

/-! ## La mezcla `G` de BLAKE2s -/

open Ejemplo.Blake2s in
/-- Mensajes de prueba con su BLAKE2s-256. Los dos primeros son valores
    publicados (RFC 7693 y la implementacion de referencia); el tercero lo
    calculamos aparte con `hashlib.blake2s` de Python. -/
def hashesConocidos : List (String × String) :=
  [("abc", "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"),
   ("", "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9"),
   ("ethlambda", "621e36e8d313abd5c77d4cfeae7d8af26212ba8a039ef057198817ff0083c516")]

open Ejemplo.Blake2s in
/-- Entradas para comparar con el Verilog: dos casos de borde (todo ceros,
    todo unos) y 80 mezclas seguidas, donde la salida de una es la entrada
    de la siguiente. Cada elemento: `a b c d x y`. -/
def vectoresG : List (Palabra × Palabra × Palabra × Palabra × Palabra × Palabra) :=
  let unos : Palabra := 0xFFFFFFFF
  let borde : List (Palabra × Palabra × Palabra × Palabra × Palabra × Palabra) :=
    [(0, 0, 0, 0, 0, 0), (unos, unos, unos, unos, unos, unos)]
  let paso (acc : List _ × (Palabra × Palabra × Palabra × Palabra)) (i : Nat) :=
    let (lista, (a, b, c, d)) := acc
    let x := iv[i % 8]! * BitVec.ofNat 32 (2 * i + 1)
    let y := ~~~ iv[(i + 3) % 8]! + BitVec.ofNat 32 i
    (lista ++ [(a, b, c, d, x, y)], G a b c d x y)
  borde ++ ((List.range 80).foldl paso ([], (iv[0]!, iv[1]!, iv[2]!, iv[3]!))).1

def hex8 (w : BitVec 32) : String :=
  String.ofList ((Nat.toDigits 16 w.toNat).reverse.take 8
    |> fun ds => (List.replicate (8 - ds.length) '0') ++ ds.reverse)

open Ejemplo.Blake2s in
def generarBlake2s : IO UInt32 := do
  IO.println "== B1. Chequeo estatico (Check.checkDesign) =="
  match Check.checkDesign disenioG with
  | .ok () => IO.println "  bien: el diseno pasa el chequeador"
  | .error e => IO.println s!"  FALLO: {e}"; return 1

  IO.println "== B2. BLAKE2s completo, usando el circuito simulado como mezcla =="
  for (mensaje, esperado) in hashesConocidos do
    let obtenido := hash mezclaDelCircuito mensaje.toUTF8
    IO.println s!"  \"{mensaje}\" -> {obtenido}"
    if obtenido != esperado then
      IO.println s!"  FALLO: se esperaba {esperado}"; return 1
  IO.println "  bien: los tres coinciden con los valores conocidos"

  IO.println "== B3. Mezclas sueltas: el circuito contra la funcion G =="
  let mut traza := ""
  let mut entradas : List HEnv := []
  for (a, b, c, d, x, y) in vectoresG do
    let (ao, bo, co, d_o) := mezclaDelCircuito a b c d x y
    if (ao, bo, co, d_o) != G a b c d x y then
      IO.println "  FALLO: el circuito no dio lo mismo que G"; return 1
    entradas := entradas ++ [entradaDe a b c d x y]
    traza := traza ++ " ".intercalate ([a, b, c, d, x, y, ao, bo, co, d_o].map hex8) ++ "\n"
  IO.println s!"  bien: {vectoresG.length} mezclas iguales a G"

  IO.println "== B4. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  escribir (dir / "Blake2sG.sv") (Backend.Verilog.emitDesign disenioG)
  escribir (dir / "Blake2sG.fir") (Backend.FIRRTL.emitDesign disenioG)
  escribir (dir / "traza_g_lean.txt") traza
  -- Pedido para Z3: que su version del circuito de las mismas salidas que
  -- Lean en las primeras 8 mezclas. Tiene que responder unsat.
  let primeras := entradas.take 8
  let salidas := runModule mezclaG primeras
  escribirSMT (dir / "Blake2sG_traza.smt2")
    (Backend.SMT2.emitTraceEquivCheck mezclaG primeras salidas)
  -- Control negativo: la misma pregunta con una salida cambiada a proposito.
  let rotas := salidas.map fun o => o.setBV "a_o" (o.bvs 32 "a_o" + 1#32)
  escribirSMT (dir / "Blake2sG_traza_rota.smt2")
    (Backend.SMT2.emitTraceEquivCheck mezclaG primeras rotas)
  return 0

def main : IO UInt32 := do
  IO.println "#### Contador"
  let r ← generarContador
  if r != 0 then return r
  IO.println ""
  IO.println "#### BLAKE2s: la funcion de mezcla G"
  generarBlake2s
