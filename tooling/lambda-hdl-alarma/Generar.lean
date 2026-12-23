import Alarma.Circuito
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa `generar`. Usa la alarma de gas (`Alarma/Circuito.lean`):

1. la pasa por el chequeador estatico de lambda-hdl,
2. le cuenta una historia de 36 ciclos (el sensor miente en frio, dos avisos
   cortos, gas sostenido, el boton) y muestra que hizo la luz,
3. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3,
   la forma de onda y la traza de la simulacion.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Alarma

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Un pedido para Z3 que lambda-hdl se nego a generar empieza con "; ERROR". -/
def escribirSMT (ruta : System.FilePath) (texto : String) : IO Unit := do
  if (texto.splitOn "; ERROR").length > 1 then
    throw <| IO.userError s!"lambda-hdl no pudo generar {ruta}"
  escribir ruta texto

/-- Lo que entra al circuito en un ciclo. -/
def entradaAlarma (gas boton : Bool) : HEnv :=
  (HEnv.empty.setBit "gas" gas).setBit "boton" boton

/-- Un tramo de la historia: tantos ciclos con el sensor y el boton asi. -/
structure Tramo where
  ciclos : Nat
  gas : Bool
  boton : Bool
  que : String

/-- La historia que se le cuenta al circuito. El sensor es simulado: esto es
    lo que diria su pata digital. -/
def historia : List Tramo := [
  ⟨2, false, false, "recien encendido"⟩,
  ⟨5, true,  false, "el sensor frio dice 'gas': no se le hace caso"⟩,
  ⟨3, false, false, "termina el calentamiento (ciclo 8)"⟩,
  ⟨1, true,  false, "aviso de 1 ciclo: se toma como ruido"⟩,
  ⟨2, false, false, ""⟩,
  ⟨2, true,  false, "aviso de 2 ciclos: todavia ruido"⟩,
  ⟨2, false, false, ""⟩,
  ⟨4, true,  false, "gas sostenido: al tercer ciclo se dispara la luz"⟩,
  ⟨3, false, false, "el gas se va: la luz sigue prendida"⟩,
  ⟨1, false, true,  "boton: la luz se apaga"⟩,
  ⟨2, false, false, ""⟩,
  ⟨3, true,  false, "gas sostenido otra vez: la luz se prende"⟩,
  ⟨1, true,  true,  "boton con gas presente: la luz NO se apaga"⟩,
  ⟨1, true,  false, ""⟩,
  ⟨1, false, false, "el gas se va"⟩,
  ⟨1, false, true,  "boton: ahora si se apaga"⟩,
  ⟨2, false, false, ""⟩ ]

/-- La historia, ciclo por ciclo: (gas, boton). -/
def estimuloAlarma : List (Bool × Bool) :=
  historia.flatMap fun t => List.replicate t.ciclos (t.gas, t.boton)

/-- En que ciclos tiene que estar prendida la luz, calculado a mano aparte.
    El aviso se dispara en los ciclos 19 y 29; la salida lo muestra un ciclo
    despues. El boton de los ciclos 24 y 33 la apaga para el ciclo siguiente. -/
def ledEsperado : List Nat := [20, 21, 22, 23, 24, 30, 31, 32, 33]

/-- A partir de que ciclo el sensor se da por listo. -/
def listoEsperado : Nat := 8

/-- La misma alarma con un error a proposito: las reglas no miran si el
    sensor ya calento. Con el sensor frio y tres avisos, la luz se prende.
    Sirve de control negativo. -/
def alarmaRota : HModule :=
  let gas : HExpr .bit := .ref .bit "gas"
  let boton : HExpr .bit := .ref .bit "boton"
  let pocos : HExpr .bit := .bvUlt (.ref (.bv 2) "seguidas") (.litBV avisosPrevios)
  let dispara : HExpr .bit := .bAnd gas (.bNot pocos)
  { alarmaGas with
    name := "AlarmaRota"
    rules := alarmaGas.rules.map fun r =>
      if r.name == "contar" then { r with guard := .bAnd gas pocos }
      else if r.name == "disparar" then { r with guard := dispara }
      else if r.name == "apagar" then { r with guard := .bAnd boton (.bNot dispara) }
      else r }

/-- Un numero alineado a la derecha en `ancho` lugares. -/
def alinear (n ancho : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (ancho - s.length) ' ') ++ s

/-- Una fila del dibujo: `#` donde vale, `.` donde no. -/
def fila (bits : List Bool) : String :=
  String.ofList (bits.map fun b => if b then '#' else '.')

def generarAlarma : IO UInt32 := do
  IO.println "== A1. Chequeo estatico (Check.checkDesign) =="
  match Check.checkDesign disenioAlarma with
  | .ok () => IO.println "  bien: el diseno pasa el chequeador"
  | .error e => IO.println s!"  FALLO: {e}"; return 1

  IO.println "== A2. Reglas =="
  for r in alarmaGas.rules do
    IO.println s!"  regla {r.name}: escribe {r.targets}"
  IO.println (Schedule.reportSchedule alarmaGas)

  let total := estimuloAlarma.length
  IO.println s!"== A3. Simulacion en Lean (runDesign), {total} ciclos =="
  IO.println "  La historia que se le cuenta al circuito (el sensor es simulado):"
  let mut desde := 0
  for t in historia do
    let hasta := desde + t.ciclos - 1
    let sensor := if t.gas then "GAS    " else "sin gas"
    let bot := if t.boton then "BOTON" else "     "
    IO.println s!"    ciclos {alinear desde 2} a {alinear hasta 2}  {sensor}  {bot}  {t.que}"
    desde := hasta + 1

  let salidas := runDesign disenioAlarma (estimuloAlarma.map fun (g, b) => entradaAlarma g b)
  let leds := salidas.map (·.bits "led")
  let listos := salidas.map (·.bits "listo")
  IO.println ""
  IO.println "  Lo que paso, ciclo por ciclo (# = si, . = no):"
  IO.println ("    ciclo  " ++ String.ofList ((List.range total).map fun i =>
    if i % 10 == 0 then Char.ofNat (48 + i / 10) else ' '))
  IO.println ("           " ++ String.ofList ((List.range total).map fun i =>
    Char.ofNat (48 + i % 10)))
  IO.println ("    gas    " ++ fila (estimuloAlarma.map (·.1)))
  IO.println ("    boton  " ++ fila (estimuloAlarma.map (·.2)))
  IO.println ("    listo  " ++ fila listos)
  IO.println ("    led    " ++ fila leds)
  IO.println ""

  let prendidos := (List.range total).filter fun i => leds.getD i false
  let listoDesde := (List.range total).filter fun i => listos.getD i false
  if prendidos != ledEsperado then
    IO.println s!"  FALLO: la luz estuvo prendida en {prendidos}, se esperaba {ledEsperado}"
    return 1
  IO.println s!"  bien: la luz estuvo prendida en los ciclos esperados, {ledEsperado}"
  if listoDesde != (List.range total).filter (· ≥ listoEsperado) then
    IO.println s!"  FALLO: 'listo' no arranco en el ciclo {listoEsperado}"
    return 1
  IO.println s!"  bien: el sensor se dio por listo desde el ciclo {listoEsperado}"

  IO.println "== A4. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  let n := alarmaGas.name
  let entradas := estimuloAlarma.map fun (g, b) => entradaAlarma g b
  escribir (dir / s!"{n}.sv") (Backend.Verilog.emitDesign disenioAlarma)
  escribir (dir / s!"{n}.fir") (Backend.FIRRTL.emitDesign disenioAlarma)
  escribirSMT (dir / s!"{n}_bmc.smt2") (Backend.SMT2.emitBMC alarmaGas 16)
  escribirSMT (dir / s!"{n}_induccion.smt2") (Backend.SMT2.emitKInductionStep alarmaGas 1)
  escribirSMT (dir / s!"{n}_se_prende.smt2")
    (Backend.SMT2.emitCoverBMC alarmaGas "se_prende" 16)
  escribir (dir / s!"{n}.vcd") (Sim.VCD.dumpVCD disenioAlarma entradas)
  -- La traza de Lean, para compararla despues con el Verilog simulado.
  -- Cada linea: gas boton listo led.
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut traza := ""
  for ((g, b), s) in estimuloAlarma.zip salidas do
    traza := traza ++ s!"{bit g} {bit b} {bit (s.bits "listo")} {bit (s.bits "led")}\n"
  escribir (dir / "traza_alarma_lean.txt") traza
  -- Control negativo: el mismo pedido para la alarma rota. Z3 tiene que
  -- encontrar el error; si no lo encuentra, el chequeo no sirve.
  escribirSMT (dir / "AlarmaRota_bmc.smt2") (Backend.SMT2.emitBMC alarmaRota 16)
  return 0

def main : IO UInt32 := generarAlarma
