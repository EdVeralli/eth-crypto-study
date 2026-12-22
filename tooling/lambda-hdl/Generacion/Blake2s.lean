import Ejemplo.Blake2s.Teoremas
import Generacion.Comun
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2

/-!
Usa la mezcla `G` de BLAKE2s (`Ejemplo/Blake2s/Circuito.lean`): calcula
hashes completos usando el circuito simulado, los compara con los valores
conocidos y escribe en `salida/` el SystemVerilog, el FIRRTL, la traza y los
pedidos para Z3.
-/

open LambdaHDL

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
