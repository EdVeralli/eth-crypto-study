import Filtro.Ejemplos
import LambdaHDL.Core.Schedule
import LambdaHDL.Core.Estimate
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa `generar`. Usa los filtros de `Filtro/Circuito.lean`:

1. los pasa por el chequeador estatico de lambda-hdl,
2. lista sus registros y sus reglas,
3. les da las lecturas de una historia de 17 tics y muestra que sacan,
4. sigue 2000 tics mas, con lecturas de sensor y lecturas al azar,
5. prueba el filtro roto a proposito: con que pruebas se nota y con cuales no,
6. muestra lo que armo sola la pieza automatica de lambda-hdl y lo compara,
7. muestra la estimacion de velocidad que trae lambda-hdl,
8. escribe en `salida/` el SystemVerilog, el FIRRTL, las preguntas para Z3,
   las formas de onda y la traza de la simulacion.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Filtro

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Una pregunta para Z3 que lambda-hdl se nego a generar empieza con
    "; ERROR". -/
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

/-- Una lectura, como numero comun. -/
def num (l : Lectura) : Nat := l.toNat

/-- Un numero comun, como lectura. -/
def lec (n : Nat) : Lectura := BitVec.ofNat 8 n

/-! ## La historia -/

/-- Un tic de la historia: la lectura que entra y, si hace falta, que tiene
    de particular ese tic. -/
structure Escena where
  lectura : Nat
  que : String := ""

/-- La historia: un sensor que sube de a poco, con una lectura mala hacia
    arriba (200), una hacia abajo (0) y un cambio de verdad (salta a 80 y se
    queda). -/
def historia : List Escena := [
  ⟨20, ""⟩, ⟨21, ""⟩, ⟨21, ""⟩, ⟨22, ""⟩,
  ⟨200, "entra un pico: 200"⟩,
  ⟨22, ""⟩, ⟨23, ""⟩, ⟨23, ""⟩,
  ⟨0, "entra una lectura caida a 0"⟩,
  ⟨24, "el roto deja salir el 200"⟩,
  ⟨24, "el bueno saca la del medio de 200, 22 y 23"⟩,
  ⟨80, "cambio de verdad: sube a 80 y se queda"⟩,
  ⟨80, ""⟩,
  ⟨81, "el roto deja salir el 0"⟩,
  ⟨81, "el simple ya saca 80"⟩,
  ⟨81, ""⟩,
  ⟨81, "el filtro en etapas ya saca 80"⟩ ]

/-- Las lecturas de la historia. -/
def lecturasHistoria : List Lectura := historia.map fun e => lec e.lectura

/-- Lo que tiene que sacar el filtro simple en la historia. Esta escrito a
    mano, haciendo la cuenta en papel: no sale de ningun programa. -/
def esperadoSimple : List Nat := [0, 0, 0, 20, 21, 21, 22, 22, 23, 23, 23, 23, 24, 24, 80, 80, 81]

/-- Lo que tiene que sacar el filtro roto en la historia: las lecturas tal
    cual, 5 tics despues. Tambien a mano. -/
def esperadoRoto : List Nat := [0, 0, 0, 0, 0, 20, 21, 21, 22, 200, 22, 23, 23, 0, 24, 24, 80]

/-! ## Las lecturas de mas -/

/-- Un generador de numeros al azar de los comunes (congruencial lineal). La
    tira es siempre la misma: la corrida se puede repetir. -/
def azar (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- `n` lecturas "de sensor": un nivel que sube y baja de a uno, y cada tanto
    (8 de cada 100) una lectura mala, que puede valer cualquier cosa.
    Devuelve las lecturas y cuantas malas hubo. -/
def lecturasDeSensor (n : Nat) : List Lectura × Nat :=
  let r := (List.range n).foldl (fun (acc : UInt64 × Nat × Array Lectura × Nat) _ =>
      let x := azar acc.1
      let nivel := acc.2.1
      let a := (x >>> 33).toNat
      if a % 100 < 8 then
        (x, nivel, acc.2.2.1.push (lec ((a / 100) % 256)), acc.2.2.2 + 1)
      else
        let nivel' := match (a / 100) % 3 with
          | 0 => if nivel > 10 then nivel - 1 else nivel
          | 1 => nivel
          | _ => if nivel < 245 then nivel + 1 else nivel
        (x, nivel', acc.2.2.1.push (lec nivel'), acc.2.2.2)) (20261230, 81, #[], 0)
  (r.2.2.1.toList, r.2.2.2)

/-- `n` lecturas al azar: cualquier numero de 0 a 255. -/
def lecturasAlAzar (n : Nat) : List Lectura :=
  ((List.range n).foldl (fun (acc : UInt64 × Array Lectura) _ =>
      let x := azar acc.1
      (x, acc.2.push (lec ((x >>> 33).toNat % 256)))) (30122026, #[])).2.toList

/-- Dieciseis lecturas en los bordes: 0, 255 y los dos lados de 128. Si algun
    comparador mirara los numeros con signo, aca se notaria. -/
def lecturasDeBorde : List Lectura :=
  [0, 255, 0, 255, 255, 0, 0, 255, 127, 128, 127, 128, 129, 126, 128, 127].map lec

/-- Una rampa que sube de 0 a 255, de a 5. -/
def rampaLarga : List Lectura := (List.range 52).map fun i => lec (5 * i)

/-- Una senal quieta: treinta lecturas en 100. -/
def quieta : List Lectura := List.replicate 30 (lec 100)

/-! ## Comparar listas de salidas -/

/-- En cuantos tics dos listas de salidas son distintas. -/
def distintos (a b : List Lectura) : Nat := ((a.zip b).filter fun p => p.1 != p.2).length

/-- La misma lista, 2 tics despues: dos ceros adelante, y sin los dos
    ultimos. -/
def dosTicsDespues (a : List Lectura) : List Lectura := [0, 0] ++ a.take (a.length - 2)

/-- Lo que saca un diseno con partes adentro (el filtro automatico),
    simulado con una lista de lecturas. -/
def salidasDelDisenio (d : HDesign) (ls : List Lectura) : List Lectura :=
  (runDesign d (ls.map entradaDe)).map fun s => s.bvs 8 "salida"

/-- Cuantos bits de memoria tiene un modulo. -/
def bitsDe (m : HModule) : Nat := (m.regs.map fun r => match r.ty with
  | .bit => 1
  | .bv w => w
  | _ => 0).sum

/-! ## El programa -/

def generarFiltro : IO UInt32 := do
  IO.println "== G1. Chequeo estatico (Check.checkDesign) =="
  for (nombre, d) in [
      ("el filtro simple (FiltroSimple)", disenioDe filtroSimple),
      ("el filtro en etapas (FiltroEnEtapas)", disenioDe filtroEnEtapas),
      ("el simple con 2 tics de espera (FiltroSimpleConEspera)", disenioDe filtroSimpleConEspera),
      ("el roto a proposito (FiltroRoto)", disenioDe filtroRoto),
      ("el calculo sin memoria (NucleoMediana)", disenioDe nucleo),
      ("el filtro automatico (FiltroAutomatico, 2 modulos)", disenioAutomatico),
      ("la comparacion (Comparacion, 3 modulos)", disenioComparacion),
      ("la comparacion con el roto (ComparacionRota, 3 modulos)", disenioComparacionRota),
      ("la comparacion con el automatico (ComparacionAutomatica, 4 modulos)",
        disenioComparacionAutomatica)] do
    match Check.checkDesign d with
    | .ok () => IO.println s!"  bien: {nombre} pasa el chequeador"
    | .error e => IO.println s!"  FALLO en {nombre}: {e}"; return 1
  IO.println "  (El chequeador mira la forma: nombres, anchos, cables sueltos. Que el"
  IO.println "  filtro roto 'pase' es lo esperado: su error esta en lo que calcula.)"

  IO.println "== G2. Registros y reglas =="
  for m in [filtroSimple, filtroEnEtapas] do
    IO.println s!"  {m.name}: {m.regs.length} registros ({bitsDe m} bits de memoria), {m.rules.length} reglas"
    for r in m.rules do
      IO.println s!"    regla {rellenar r.name 17} escribe {r.targets}"
  IO.println "  Las reglas 'espera_c_d0_adv' y 'espera_lo_d0_adv', con sus registros, no"
  IO.println "  estan escritas en Circuito.lean: las armo Pipeline.delayMatch."
  if bitsDe filtroSimple != 32 || bitsDe filtroEnEtapas != 72 then
    IO.println "  FALLO: se esperaban 32 y 72 bits de memoria"; return 1
  IO.println "  bien: 32 bits de memoria en el simple y 72 en el de etapas. Partir en"
  IO.println "        etapas costo 5 registros de 8 bits: 40 bits mas."
  let analisis := Schedule.reportSchedule filtroEnEtapas
  IO.println analisis
  if (analisis.splitOn "C=0)").length != 2 then
    IO.println "  FALLO: el analisis de reglas marca un conflicto"; return 1
  IO.println "  bien: el analisis de lambda-hdl no marca ningun conflicto (C=0). Cada regla"
  IO.println "        escribe sus propios registros."

  let total := historia.length
  IO.println s!"== G3. Simulacion en Lean (runDesign): una historia de {total} tics =="
  IO.println "  Entra una lectura por tic. Cada columna es lo que saca un filtro en ese"
  IO.println "  tic. Los primeros tics sacan 0: todavia no les llego nada."
  IO.println ""
  let simple := salidas filtroSimple lecturasHistoria
  let etapas := salidas filtroEnEtapas lecturasHistoria
  let roto := salidas filtroRoto lecturasHistoria
  IO.println "    tic  entra  simple  en etapas  roto   que pasa"
  for ((((e, s), p), r), i) in (((historia.zip simple).zip etapas).zip roto).zipIdx do
    let marca := if p != r then " <-" else "   "
    IO.println s!"    {alinear i 3}  {alinear e.lectura 5}  {alinear (num s) 6}  {alinear (num p) 9}  {alinear (num r) 4}{marca} {e.que}"
  IO.println ""
  IO.println "  ('<-' marca los tics donde el filtro roto saca distinto que el bueno.)"
  if simple.map num != esperadoSimple then
    IO.println "  FALLO: el filtro simple no saco lo esperado (la lista escrita a mano)"; return 1
  IO.println s!"  bien: el filtro simple saco lo esperado en los {total} tics (la lista esta"
  IO.println "        escrita a mano en Generar.lean)"
  if simple != (List.range total).map (debeSalir (lecturasDeLista lecturasHistoria)) then
    IO.println "  FALLO: el circuito y la cuenta de Lean puro no dan lo mismo"; return 1
  IO.println "  bien: el circuito simulado y la cuenta de Lean puro dan lo mismo"
  if etapas != dosTicsDespues simple then
    IO.println "  FALLO: el filtro en etapas no saco lo mismo que el simple, 2 tics despues"
    return 1
  IO.println "  bien: la columna 'en etapas' es la columna 'simple', 2 tics despues"
  if simple.contains (lec 200) || etapas.contains (lec 200) ||
      (simple.drop 3).contains (lec 0) || (etapas.drop 5).contains (lec 0) then
    IO.println "  FALLO: una lectura mala salio por un filtro bueno"; return 1
  IO.println "  bien: el 200 y el 0 no salieron por el filtro simple ni por el de etapas"
  if roto.map num != esperadoRoto then
    IO.println "  FALLO: el filtro roto no saco lo esperado"; return 1
  IO.println "  bien (es el control): el filtro roto dejo salir el 200 y el 0"

  let (deSensor, malas) := lecturasDeSensor 1000
  let ls := lecturasHistoria ++ deSensor ++ lecturasAlAzar 984 ++ lecturasDeBorde
  IO.println s!"== G4. {ls.length - total} tics mas: lecturas de sensor y lecturas al azar =="
  IO.println "  Siguen a la historia, en la misma corrida:"
  IO.println s!"    1000 lecturas de sensor: un nivel que sube y baja de a uno, con {malas}"
  IO.println "         lecturas malas metidas al azar (a veces dos seguidas);"
  IO.println "     984 lecturas al azar: cualquier numero de 0 a 255;"
  IO.println "      16 lecturas en los bordes: 0, 255 y los dos lados de 128."
  IO.println "  La tira de numeros al azar es siempre la misma: la corrida se puede repetir."
  let simpleT := salidas filtroSimple ls
  let etapasT := salidas filtroEnEtapas ls
  let rotoT := salidas filtroRoto ls
  let altas := (ls.filter fun l => num l ≥ 128).length
  IO.println s!"  En total, {ls.length} tics. {altas} lecturas son de 128 o mas (el bit mas alto en 1)."
  if malas < 50 || altas < 400 then
    IO.println "  FALLO: la corrida no ejercita bien los casos"; return 1
  if simpleT != (List.range ls.length).map (debeSalir (lecturasDeLista ls)) then
    IO.println "  FALLO: el filtro simple y la cuenta de Lean puro no dan lo mismo"; return 1
  IO.println s!"  bien: el filtro simple saca la mediana de Lean puro en los {ls.length} tics"
  if etapasT != dosTicsDespues simpleT then
    IO.println "  FALLO: el filtro en etapas no saco lo mismo que el simple, 2 tics despues"
    return 1
  IO.println s!"  bien: el filtro en etapas saca lo mismo que el simple, 2 tics despues, en"
  IO.println s!"        los {ls.length} tics"
  let conEsperaT := salidas filtroSimpleConEspera ls
  if conEsperaT != etapasT then
    IO.println "  FALLO: el simple con espera y el de etapas no sacan lo mismo tic a tic"; return 1
  IO.println "  bien: el simple con 2 tics de espera saca lo mismo que el de etapas, tic a tic"

  IO.println "== G5. El filtro roto a proposito: con que prueba se nota =="
  IO.println "  Al filtro roto le falta un registro: la tercera lectura no espera su tic"
  IO.println "  (en Circuito.lean, la espera vale 0 en lugar de 1). Cuatro pruebas:"
  let pruebas : List (String × List Lectura) := [
    ("una rampa que sube de 0 a 255, de a 5", rampaLarga),
    ("una senal quieta en 100", quieta),
    ("la historia de G3, con el pico y la caida", lecturasHistoria),
    (s!"los {ls.length} tics de G4", ls)]
  let mut cuentas : Array Nat := #[]
  for (nombre, lista) in pruebas do
    let d := distintos (salidas filtroRoto lista) (salidas filtroEnEtapas lista)
    cuentas := cuentas.push d
    let veredicto := if d == 0 then "NO se nota: saca lo mismo que el bueno"
      else s!"se nota: saca distinto en {d} tics"
    IO.println s!"    {rellenar nombre 42} {alinear lista.length 4} tics  {veredicto}"
  if cuentas != #[0, 0, 3, distintos rotoT etapasT] || distintos rotoT etapasT < 500 then
    IO.println "  FALLO: las pruebas del filtro roto no salieron como se esperaba"; return 1
  IO.println "  bien: con la rampa y con la senal quieta el error no aparece. Con un"
  IO.println "        pico, si. Es lo que dicen los teoremas en_subida_el_roto_no_se_nota"
  IO.println "        y el_roto_no_filtra: no dependen de elegir bien la prueba."

  IO.println "== G6. La pieza automatica de lambda-hdl (AutoPipeline) =="
  let partido := nucleoPartido.1
  IO.println s!"  Se le dio el calculo de la mediana sin memoria ({nucleo.name}: {nucleo.inputs.length} entradas,"
  IO.println s!"  {nucleo.wires.length} cables) y un tope: que ninguna etapa pase de profundidad {profundidadPorEtapa}."
  IO.println s!"  Devolvio {partido.name}: {nucleoPartido.2} tics de demora y {partido.regs.length} registros que puso sola:"
  IO.println s!"    {partido.regs.map (·.name)}"
  IO.println "  Son los mismos cortes que el filtro en etapas hecho a mano:"
  IO.println "    a mano         automatico     que guarda"
  IO.println "    lo1            _ap_s1_lo      la menor de las dos primeras"
  IO.println "    hi1            _ap_s1_hi      la mayor de las dos primeras"
  IO.println "    espera_c_d0    _ap_s1_c       la tercera, que espera"
  IO.println "    espera_lo_d0   _ap_s2_lo      la menor, que espera"
  IO.println "    mid2           _ap_s2_mid     la menor entre la mayor y la tercera"
  if nucleoPartido.2 != 2 || partido.regs.length != 5 || bitsDe partido != 40 then
    IO.println "  FALLO: la pieza automatica no armo lo esperado"; return 1
  let autoT := salidasDelDisenio disenioAutomatico ls
  if autoT != etapasT then
    IO.println "  FALLO: el filtro automatico y el hecho a mano no sacan lo mismo"; return 1
  IO.println s!"  bien: el filtro armado con la pieza automatica saca lo mismo que el hecho"
  IO.println s!"        a mano, tic a tic, en los {ls.length} tics"
  for (td, esperado) in [(2, 3), (3, 2), (6, 1), (7, 0)] do
    let r := AutoPipeline.autoPipelineModule td nucleo
    let tics := if r.2 == 1 then "1 tic  de demora" else s!"{r.2} tics de demora"
    IO.println s!"    con tope {td}: {tics}, {r.1.regs.length} registros ({bitsDe r.1} bits)"
    if r.2 != esperado then
      IO.println "  FALLO: no dio la demora esperada"; return 1
  IO.println "  bien: el tope es la perilla. Mas chico, mas etapas y mas registros."

  IO.println "== G7. La estimacion de velocidad que trae lambda-hdl (Estimate) =="
  IO.println "  Antes de medir con herramientas de afuera, lambda-hdl hace una cuenta"
  IO.println "  rapida sobre el circuito: cuantos niveles de compuertas hay, como mucho,"
  IO.println "  entre un registro y el siguiente. Menos niveles = el tic puede durar"
  IO.println "  menos. Lo que sigue lo escribe lambda-hdl (en ingles):"
  IO.println ""
  for m in [filtroSimple, filtroEnEtapas] do
    for l in (Estimate.reportPPA m 4).splitOn "\n" do
      IO.println s!"    {l}"
    IO.println ""
  let nivS := (Estimate.estimateModule filtroSimple).maxDepth
  let nivE := (Estimate.estimateModule filtroEnEtapas).maxDepth
  if nivS != 7 || nivE != 3 then
    IO.println "  FALLO: se esperaban 7 y 3 niveles"; return 1
  IO.println s!"  bien: {nivS} niveles en el filtro simple y {nivE} en el de etapas."
  IO.println "  Los MHz que escribe son una cuenta gruesa, para otra familia de chips."
  IO.println "  La medida con herramientas de afuera esta en el paso 13 del recorrido."

  IO.println "== G8. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  for m in [filtroSimple, filtroEnEtapas, filtroSimpleConEspera, filtroRoto] do
    escribir (dir / s!"{m.name}.sv") (Backend.Verilog.emitDesign (disenioDe m))
  escribir (dir / "FiltroAutomatico.sv") (Backend.Verilog.emitDesign disenioAutomatico)
  for m in [filtroSimple, filtroEnEtapas] do
    escribir (dir / s!"{m.name}.fir") (Backend.FIRRTL.emitDesign (disenioDe m))
    escribir (dir / s!"{m.name}.vcd")
      (Sim.VCD.dumpVCD (disenioDe m) (lecturasHistoria.map entradaDe))
  -- El filtro automatico tiene un modulo adentro de otro: sirve para probar
  -- tambien el FIRRTL de un diseno con partes.
  escribir (dir / "FiltroAutomatico.fir") (Backend.FIRRTL.emitDesign disenioAutomatico)
  -- La traza de Lean, para compararla despues con el Verilog simulado y con
  -- la cuenta aparte en Python. Cada linea, en decimal:
  --   entra  simple  en_etapas  roto
  let mut traza := ""
  for (((l, s), p), r) in ((ls.zip simpleT).zip etapasT).zip rotoT do
    traza := traza ++ s!"{num l} {num s} {num p} {num r}\n"
  escribir (dir / "traza_filtro_lean.txt") traza
  -- Preguntas para Z3. Las arman los generadores de lambda-hdl para disenos
  -- con partes adentro.
  escribirSMT (dir / "Comparacion_bmc.smt2") (Backend.SMT2.emitDesignBMC disenioComparacion 12)
  escribirSMT (dir / "Comparacion_induccion.smt2")
    (Backend.SMT2.emitDesignKInductionStep disenioComparacion 6)
  -- Con 5 tics de historia la induccion no alcanza: sirve para ver por que 6.
  escribirSMT (dir / "Comparacion_induccion_corta.smt2")
    (Backend.SMT2.emitDesignKInductionStep disenioComparacion 5)
  escribirSMT (dir / "Comparacion_sale_algo.smt2")
    (Backend.SMT2.emitDesignCoverBMC disenioComparacion "sale_algo" 8)
  -- El control. Al final se le pide a Z3 que diga con que lecturas lo
  -- encontro y que saco cada filtro.
  let ticsDelCaso := 8
  let nombres := (List.range ticsDelCaso).flatMap fun t =>
    [s!"dato_t{t}", s!"simple_salida_t{t}", s!"roto_salida_t{t}"]
  escribirSMT (dir / "ComparacionRota_bmc.smt2")
    (Backend.SMT2.emitDesignBMC disenioComparacionRota ticsDelCaso ++
      s!"(get-value ({String.intercalate " " nombres}))\n")
  escribirSMT (dir / "ComparacionAutomatica_bmc.smt2")
    (Backend.SMT2.emitDesignBMC disenioComparacionAutomatica 12)
  escribirSMT (dir / "ComparacionAutomatica_induccion.smt2")
    (Backend.SMT2.emitDesignKInductionStep disenioComparacionAutomatica 6)
  return 0

def main : IO UInt32 := generarFiltro
