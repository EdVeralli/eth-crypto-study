import Ejemplo.Circuito
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa que usa el circuito de `Ejemplo/Circuito.lean`:

1. lo pasa por el chequeador estatico de lambda-hdl,
2. lo simula en Lean (la semantica de referencia) y muestra la traza,
3. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3,
   la forma de onda y la traza de la simulacion.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Ejemplo

/-- Una entrada por ciclo: solo el bit `habilitar`. -/
def entradaDe (habilitar : Bool) : HEnv := HEnv.empty.setBit "habilitar" habilitar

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

def main : IO UInt32 := do
  IO.println "== 1. Chequeo estatico (Check.checkDesign) =="
  match Check.checkDesign disenio with
  | .ok () => IO.println "  bien: el diseno pasa el chequeador"
  | .error e => IO.println s!"  FALLO: {e}"; return 1

  IO.println "== 2. Reglas =="
  for r in contador.rules do
    IO.println s!"  regla {r.name}: escribe {r.targets}"
  IO.println (Schedule.reportSchedule contador)

  IO.println "== 3. Simulacion en Lean (runDesign), 12 ciclos =="
  let salidas := runDesign disenio (estimulo.map entradaDe)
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

  IO.println "== 4. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  let n := contador.name
  escribir (dir / s!"{n}.sv") (Backend.Verilog.emitDesign disenio)
  escribir (dir / s!"{n}.fir") (Backend.FIRRTL.emitDesign disenio)
  escribirSMT (dir / s!"{n}_bmc.smt2") (Backend.SMT2.emitBMC contador 12)
  escribirSMT (dir / s!"{n}_induccion.smt2") (Backend.SMT2.emitKInductionStep contador 1)
  escribirSMT (dir / s!"{n}_alcanza_tope.smt2")
    (Backend.SMT2.emitCoverBMC contador "llega_al_tope" 12)
  escribir (dir / s!"{n}.vcd") (Sim.VCD.dumpVCD disenio (estimulo.map entradaDe))
  -- La traza de Lean, para compararla despues con el Verilog simulado.
  escribir (dir / "traza_lean.txt") traza
  -- Control negativo: el mismo pedido para el circuito roto. Z3 tiene que
  -- encontrar el error; si no lo encuentra, el chequeo no sirve.
  escribirSMT (dir / "ContadorRoto_bmc.smt2") (Backend.SMT2.emitBMC contadorRoto 12)
  return 0
