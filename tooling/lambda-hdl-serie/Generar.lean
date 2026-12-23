import Serie.Circuitos
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD
import LambdaHDL.Examples.TinyTapeout

/-!
Programa `generar`. Usa los circuitos del enlace serie (`Serie/Circuitos.lean`):

1. los pasa por el chequeador estatico de lambda-hdl,
2. manda el texto "HOLA" por el enlace, simulado en Lean, y muestra la linea,
3. pasa los 256 bytes posibles por el enlace,
4. le mete ruido al receptor solo,
5. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3, la
   forma de onda y la traza de la simulacion.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Serie

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Un pedido para Z3 que lambda-hdl se nego a generar empieza con "; ERROR". -/
def escribirSMT (ruta : System.FilePath) (texto : String) : IO Unit := do
  if (texto.splitOn "; ERROR").length > 1 then
    throw <| IO.userError s!"lambda-hdl no pudo generar {ruta}"
  escribir ruta texto

/-- Lo que entra al enlace en un tic. -/
def entradaEnlace (enviar : Bool) (dato : BitVec 8) : HEnv :=
  (HEnv.empty.setBit "enviar" enviar).setBV "dato" dato

/-- Lo que entra al receptor solo en un tic. -/
def entradaReceptor (rx : Bool) : HEnv := HEnv.empty.setBit "rx" rx

/-- Un byte en dos cifras hexadecimales. -/
def hex2 (b : BitVec 8) : String :=
  let cifras := "0123456789ABCDEF".toList
  String.ofList [cifras.getD (b.toNat / 16) '?', cifras.getD (b.toNat % 16) '?']

/-- Un byte como letra, si es una letra que se puede mostrar. -/
def comoLetra (b : BitVec 8) : String :=
  if 32 < b.toNat ∧ b.toNat < 127 then s!"'{Char.ofNat b.toNat}'" else "   "

/-- Un numero alineado a la derecha en `ancho` lugares. -/
def alinear (n ancho : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (ancho - s.length) ' ') ++ s

/-- Saca los espacios del final de una linea. -/
def sinEspaciosAlFinal (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == ' ')).reverse

/-- "1 regla", "8 reglas". -/
def cuantos (n : Nat) (uno : String) : String :=
  if n == 1 then s!"1 {uno}" else s!"{n} {uno}s"

/-- `#` donde vale 1, `.` donde vale 0. -/
def marca (b : Bool) : Char := if b then '#' else '.'

/-- Dibuja varias filas entre los tics `desde` y `hasta`, con la regla arriba. -/
def dibujar (desde hasta : Nat) (filas : List (String × (Nat → Char))) : IO Unit := do
  let tics := (List.range (hasta - desde)).map (· + desde)
  let etiqueta (s : String) : String :=
    "    " ++ s ++ String.ofList (List.replicate (9 - s.length) ' ')
  IO.println (sinEspaciosAlFinal (etiqueta "tic" ++ String.ofList (tics.map fun i =>
    if i % 10 == 0 then Char.ofNat (48 + (i / 10) % 10) else ' ')))
  IO.println (etiqueta "" ++ String.ofList (tics.map fun i => Char.ofNat (48 + i % 10)))
  for (nombre, f) in filas do
    IO.println (sinEspaciosAlFinal (etiqueta nombre ++ String.ofList (tics.map f)))

/-! ## La historia: se manda "HOLA" -/

def texto : String := "HOLA"

/-- Los bytes del texto. -/
def letras : List (BitVec 8) := texto.toList.map fun c => BitVec.ofNat 8 c.toNat

/-- Tics que se le dedica a cada letra: los 40 de la trama y uno mas, que es lo
    que tarda el transmisor en quedar libre de nuevo. -/
def ticsPorLetra : Nat := 41

def ticsAntes : Nat := 2
def ticsDespues : Nat := 6

/-- La historia, tic por tic: (enviar, dato). Se pide enviar todo el tiempo,
    cambiando de letra cada 41 tics. -/
def estimuloHola : List (Bool × BitVec 8) :=
  List.replicate ticsAntes (false, 0#8) ++
  letras.flatMap (fun b => List.replicate ticsPorLetra (true, b)) ++
  List.replicate ticsDespues (false, 0#8)

/-- En que tics tiene que tomar el transmisor cada letra, calculado aparte. -/
def tomaEsperada : List Nat := (List.range letras.length).map fun i => ticsAntes + ticsPorLetra * i

/-- En que tics tiene que avisar el receptor: 40 tics despues. -/
def llegaEsperada : List Nat := tomaEsperada.map (· + demora)

/-- Lo que tiene que haber en la linea en el tic `i`, calculado con las reglas
    de la trama (`bitDeTrama`), sin simular nada. -/
def lineaEsperada (i : Nat) : Bool := Id.run do
  let mut v := true
  for (t, b) in tomaEsperada.zip letras do
    if t < i ∧ i ≤ t + 40 then v := bitDeTrama b ((i - t - 1) / ticsPorBit)
  return v

/-! ## El receptor roto, para el control negativo -/

/-- El mismo receptor con un error a proposito: arma el byte al reves. El bit
    que llega entra por abajo en vez de entrar por arriba. Es un error real y
    comun: confundir cual bit viaja primero. -/
def receptorRoto : HModule :=
  { receptor with
    rules := receptor.rules.map fun r =>
      if r.name == "tomar_bit" then
        { r with updates := [
            .setReg "armado" (.bv 8)
              (HExpr.bvCat (HExpr.bvSlice (.ref (.bv 8) "armado") 0 7)
                (HExpr.bitToBV1 (.ref .bit "rx"))),
            .setReg "indice" (.bv 4) (.bvAdd (.ref (.bv 4) "indice") (.litBV (1#4))) ] }
      else r }

/-- El enlace con el receptor roto adentro. -/
def disenioRoto : HDesign :=
  { top := "EnlaceSerie", modules := [enlace, transmisor, receptorRoto] }

/-! ## Dos reglas del receptor nunca escriben el mismo registro a la vez -/

/-- Se prueban todos los contenidos posibles de los registros del receptor y los
    dos valores de la linea: 2^17 = 131072 casos. Devuelve en cuantos hay dos
    reglas que valen a la vez y escriben el mismo registro. -/
def choquesDelReceptor : Nat := Id.run do
  let mut choques := 0
  for n in [0:131072] do
    let env := HEnv.empty
      |>.setBit "rx" (n.testBit 0)
      |>.setBit "recibiendo" (n.testBit 1)
      |>.setBit "aviso" (n.testBit 2)
      |>.setBV "cuenta" (BitVec.ofNat 2 (n >>> 3))
      |>.setBV "indice" (BitVec.ofNat 4 (n >>> 5))
      |>.setBV "armado" (BitVec.ofNat 8 (n >>> 9))
    let escritos := (receptor.rules.filter fun r => r.guard.eval env).flatMap (·.targets)
    if escritos.eraseDups.length != escritos.length then choques := choques + 1
  return choques

/-! ## Historias para el receptor solo -/

/-- La trama del byte `b`, tic por tic (40 tics). Si `paradaRota`, el bit de
    parada va en 0. -/
def trama (b : BitVec 8) (paradaRota : Bool := false) : List Bool :=
  (List.range 40).map fun j =>
    if paradaRota ∧ j ≥ 36 then false else bitDeTrama b (j / ticsPorBit)

/-- Ruido y despues una trama buena: (tics, valor de la linea o trama, que es). -/
def lineaConRuido : List Bool :=
  List.replicate 3 true ++ [false] ++ List.replicate 5 true ++ [false, false] ++
  List.replicate 5 true ++ trama 0x4B#8 ++ List.replicate 8 true

/-- Corre el receptor solo con esa linea y devuelve sus salidas. -/
def correrReceptor (linea : List Bool) : List HEnv :=
  runDesign disenioReceptor (linea.map entradaReceptor)

def generarSerie : IO UInt32 := do
  IO.println "== S1. Chequeo estatico (Check.checkDesign) =="
  for (nombre, d) in [("el transmisor de lambda-hdl (UARTTx)", disenioTransmisor),
                      ("nuestro receptor (ReceptorSerie)", disenioReceptor),
                      ("el enlace completo (EnlaceSerie)", disenioEnlace)] do
    match Check.checkDesign d with
    | .ok () => IO.println s!"  bien: {nombre} pasa el chequeador"
    | .error e => IO.println s!"  FALLO en {nombre}: {e}"; return 1

  IO.println "== S2. Reglas =="
  for m in [transmisor, receptor, enlace] do
    IO.println s!"  {m.name}: {cuantos m.regs.length "registro"}, {cuantos m.rules.length "regla"}"
    for r in m.rules do
      IO.println s!"    regla {r.name}: escribe {r.targets}"
    IO.println (Schedule.reportSchedule m)
  IO.println "  Como leer el analisis de lambda-hdl: mira las reglas de a pares. 'C'"
  IO.println "  cuenta los pares que escriben algun registro en comun, y tambien los"
  IO.println "  pares en que cada regla lee un registro que la otra escribe. Lo segundo"
  IO.println "  no cambia lo que hace el circuito: todas las reglas leen los valores de"
  IO.println "  antes del tic. El analisis no mira cuando vale cada regla. Si dos que"
  IO.println "  escriben el mismo registro valen a la vez, gana la que esta escrita"
  IO.println "  despues."
  let choques := choquesDelReceptor
  if choques != 0 then
    IO.println s!"  FALLO: en {choques} casos dos reglas del receptor escriben el mismo registro"
    return 1
  IO.println "  bien: en el receptor eso no pasa nunca. Probados los 131072 casos"
  IO.println "  (todo contenido de los registros y los dos valores de la linea): nunca"
  IO.println "  valen a la vez dos reglas que escriban el mismo registro."

  let total := estimuloHola.length
  IO.println s!"== S3. Simulacion en Lean (runDesign): se manda \"{texto}\", {total} tics =="
  IO.println "  La historia: 2 tics sin pedir nada; despues se pide enviar todo el"
  IO.println "  tiempo, una letra cada 41 tics (H, O, L, A); al final, 6 tics sin pedir."
  let entradas := estimuloHola.map fun (e, d) => entradaEnlace e d
  let salidas := runDesign disenioEnlace entradas
  let sal (i : Nat) : HEnv := salidas.getD i HEnv.empty
  let listo (i : Nat) : Bool := (sal i).bits "listo"
  let linea (i : Nat) : Bool := (sal i).bits "linea"
  let llego (i : Nat) : Bool := (sal i).bits "llego"
  let recibido (i : Nat) : BitVec 8 := (sal i).bvs 8 "recibido"
  let enviar (i : Nat) : Bool := (estimuloHola.getD i (false, 0#8)).1
  IO.println ""
  IO.println "  La primera letra, 'H' (0x48 = 01001000), tic por tic (# = 1, . = 0)."
  IO.println "  Las filas:"
  IO.println "    enviar  le piden al transmisor que mande (entrada)"
  IO.println "    listo   el transmisor esta libre y puede tomar un byte"
  IO.println "    bit     donde empieza cada bit de la trama: A = arranque,"
  IO.println "            0 a 7 = los bits del byte, P = parada"
  IO.println "    linea   el cable: un solo bit que va del transmisor al receptor"
  IO.println "    llego   el receptor avisa que tiene un byte completo"
  let nombreBit (i : Nat) : Char :=
    if i < 3 ∨ i > 42 ∨ (i - 3) % 4 != 0 then ' '
    else let k := (i - 3) / 4
         if k == 0 then 'A' else if k == 9 then 'P' else Char.ofNat (48 + k - 1)
  dibujar 0 47 [("enviar", fun i => marca (enviar i)), ("listo", fun i => marca (listo i)),
    ("bit", nombreBit), ("linea", fun i => marca (linea i)), ("llego", fun i => marca (llego i))]
  IO.println ""

  let tics := List.range total
  let tomaReal := tics.filter fun i => enviar i && listo i
  let llegaReal := tics.filter llego
  IO.println "  Letra por letra:"
  IO.println "    letra  byte   la toma en el tic   llega en el tic   lo que llego"
  for ((b, t), l) in (letras.zip tomaReal).zip llegaReal do
    IO.println s!"     {comoLetra b}   0x{hex2 b}        {alinear t 3}               {alinear l 3}           {comoLetra (recibido l)} 0x{hex2 (recibido l)}"
  let bytesRecibidos := llegaReal.map recibido
  let textoRecibido := String.ofList (bytesRecibidos.map fun b => Char.ofNat b.toNat)
  IO.println s!"  Texto recibido: \"{textoRecibido}\""
  if tomaReal != tomaEsperada then
    IO.println s!"  FALLO: el transmisor tomo en {tomaReal}, se esperaba {tomaEsperada}"; return 1
  IO.println s!"  bien: el transmisor tomo las letras en los tics esperados, {tomaEsperada}"
  if llegaReal != llegaEsperada then
    IO.println s!"  FALLO: el receptor aviso en {llegaReal}, se esperaba {llegaEsperada}"; return 1
  IO.println s!"  bien: el receptor aviso 40 tics despues de cada una, {llegaEsperada}"
  if bytesRecibidos != letras then
    IO.println "  FALLO: no llego lo que se mando"; return 1
  IO.println s!"  bien: llego \"{textoRecibido}\", lo mismo que se mando"
  let lineaMal := tics.filter fun i => linea i != lineaEsperada i
  if !lineaMal.isEmpty then
    IO.println s!"  FALLO: la linea no coincide con la trama esperada en los tics {lineaMal}"; return 1
  IO.println s!"  bien: en los {total} tics la linea coincide con la trama calculada a mano"
  -- Una segunda opinion: el decodificador que lambda-hdl usa en sus propias
  -- pruebas (`decodeUart`, un programa, no un circuito) lee la misma linea.
  let decod := LambdaHDL.Examples.TinyTapeout.decodeUart (tics.map linea) ticsPorBit
  if decod != letras.map (·.toNat) then
    IO.println s!"  FALLO: el decodificador de prueba de lambda-hdl leyo {decod}"; return 1
  IO.println s!"  bien: el decodificador de prueba de lambda-hdl lee lo mismo en esa linea, {decod}"
  -- Las reglas en Lean puro tienen que dar la misma linea y los mismos avisos.
  let pedidos (i : Nat) : Pedido :=
    let (e, d) := estimuloHola.getD i (false, 0#8)
    { enviar := e, byte := d }
  let distintos := tics.filter fun i =>
    lineaEn pedidos i != linea i || llega pedidos i != llego i ||
      Serie.recibido pedidos i != recibido i
  if !distintos.isEmpty then
    IO.println s!"  FALLO: las reglas y el circuito difieren en los tics {distintos}"; return 1
  IO.println s!"  bien: las reglas de Lean puro y el circuito dan lo mismo en los {total} tics"

  IO.println "== S4. Los 256 bytes posibles, uno por uno, por el enlace completo =="
  let mut bien := 0
  for n in List.range 256 do
    let b := BitVec.ofNat 8 n
    let ins := (List.range 46).map fun i => entradaEnlace (i == 1) (if i == 1 then b else 0#8)
    let outs := runDesign disenioEnlace ins
    let avisos := (List.range 46).filter fun i => (outs.getD i HEnv.empty).bits "llego"
    if avisos == [41] && (outs.getD 41 HEnv.empty).bvs 8 "recibido" == b then bien := bien + 1
  if bien != 256 then
    IO.println s!"  FALLO: solo {bien} de 256 bytes llegaron bien"; return 1
  IO.println "  bien: 256 de 256. Cada byte, pedido en el tic 1, llego igual en el tic 41"
  IO.println "  y el receptor no aviso en ningun otro tic."
  -- El receptor roto, para ver que la comparacion detecta un error.
  let insH := (List.range 46).map fun i => entradaEnlace (i == 1) (if i == 1 then 0x48#8 else 0#8)
  let rotoH := (runDesign disenioRoto insH).getD 41 HEnv.empty
  IO.println s!"  control: con el receptor roto (arma el byte al reves), 0x48 llega como 0x{hex2 (rotoH.bvs 8 "recibido")}"
  if rotoH.bvs 8 "recibido" == 0x48#8 then
    IO.println "  FALLO: el receptor roto no se nota"; return 1

  IO.println "== S5. El receptor solo, con ruido en la linea =="
  IO.println "  La historia: un pulso de 1 tic, un pulso de 2 tics y despues una trama"
  IO.println "  buena, la de 'K' (0x4B). Los pulsos son ruido: no tienen que producir nada."
  let n5 := lineaConRuido.length
  let sal5 := correrReceptor lineaConRuido
  let rx5 (i : Nat) : Bool := lineaConRuido.getD i true
  let ocu5 (i : Nat) : Bool := (sal5.getD i HEnv.empty).bits "ocupado"
  let lle5 (i : Nat) : Bool := (sal5.getD i HEnv.empty).bits "llego"
  dibujar 0 n5 [("rx", fun i => marca (rx5 i)), ("ocupado", fun i => marca (ocu5 i)),
    ("llego", fun i => marca (lle5 i))]
  let avisos5 := (List.range n5).filter lle5
  if avisos5 != [55] || (sal5.getD 55 HEnv.empty).bvs 8 "dato" != 0x4B#8 then
    IO.println s!"  FALLO: avisos en {avisos5}"; return 1
  IO.println "  bien: los dos pulsos se descartaron y la trama buena llego en el tic 55: 'K' 0x4B"
  -- Una trama con el bit de parada roto: no tiene que avisar.
  let lineaMala := List.replicate 2 true ++ trama 0x4B#8 true ++ List.replicate 10 true
  let salMala := correrReceptor lineaMala
  if salMala.any (·.bits "llego") then
    IO.println "  FALLO: aviso un byte de una trama con la parada rota"; return 1
  IO.println "  bien: una trama con el bit de parada en 0 se descarta, no avisa nada"
  -- El limite: un pulso de 3 tics ya no se distingue de un bit de arranque.
  let lineaTres := List.replicate 2 true ++ [false, false, false] ++ List.replicate 45 true
  let salTres := correrReceptor lineaTres
  let avisosTres := (List.range lineaTres.length).filter fun i => (salTres.getD i HEnv.empty).bits "llego"
  IO.println s!"  limite: un pulso de 3 tics ya pasa por arranque. Avisa en el tic {avisosTres} el byte 0x{hex2 ((salTres.getD 41 HEnv.empty).bvs 8 "dato")}"
  if avisosTres != [41] || (salTres.getD 41 HEnv.empty).bvs 8 "dato" != 0xFF#8 then
    IO.println "  FALLO: no era lo esperado (un aviso en el tic 41 con 0xFF)"; return 1

  IO.println "== S6. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  escribir (dir / "EnlaceSerie.sv") (Backend.Verilog.emitDesign disenioEnlace)
  escribir (dir / "EnlaceSerie.fir") (Backend.FIRRTL.emitDesign disenioEnlace)
  escribir (dir / "EnlaceSerie.vcd") (Sim.VCD.dumpVCD disenioEnlace entradas)
  -- La traza de Lean, para compararla despues con el Verilog simulado.
  -- Cada linea: enviar dato listo linea llego recibido.
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut traza := ""
  for ((e, d), s) in estimuloHola.zip salidas do
    traza := traza ++ s!"{bit e} {hex2 d} {bit (s.bits "listo")} {bit (s.bits "linea")} {bit (s.bits "llego")} {hex2 (s.bvs 8 "recibido")}\n"
  escribir (dir / "traza_hola_lean.txt") traza
  -- Pedidos para Z3. El transmisor de lambda-hdl, con sus propias afirmaciones,
  -- igual que lo prueba el repo (16 tics, e induccion de 1 paso).
  escribirSMT (dir / "UARTTx_bmc.smt2") (Backend.SMT2.emitBMC transmisor 16)
  escribirSMT (dir / "UARTTx_induccion.smt2") (Backend.SMT2.emitKInductionStep transmisor 1)
  -- Nuestro receptor, con las suyas.
  escribirSMT (dir / "ReceptorSerie_bmc.smt2") (Backend.SMT2.emitBMC receptor 16)
  escribirSMT (dir / "ReceptorSerie_induccion.smt2") (Backend.SMT2.emitKInductionStep receptor 1)
  escribirSMT (dir / "ReceptorSerie_llega.smt2")
    (Backend.SMT2.emitCoverBMC receptor "llega_un_byte" 44)
  -- El enlace completo: "si llega algo, es lo que se mando". 90 tics: entran
  -- dos tramas seguidas.
  escribirSMT (dir / "EnlaceSerie_bmc.smt2") (Backend.SMT2.emitDesignBMC disenioEnlace 90)
  escribirSMT (dir / "EnlaceSerie_llega.smt2")
    (Backend.SMT2.emitDesignCoverBMC disenioEnlace "llega_un_byte" 45)
  -- Control negativo: el mismo pedido para el enlace con el receptor roto. Z3
  -- tiene que encontrar el error; si no lo encuentra, el chequeo no sirve.
  escribirSMT (dir / "EnlaceRoto_bmc.smt2") (Backend.SMT2.emitDesignBMC disenioRoto 90)
  -- El paso de induccion para el enlace. Z3 responde `sat`: la induccion de un
  -- paso no alcanza para "llega lo que se mando". Para siempre lo demuestra Lean.
  escribirSMT (dir / "EnlaceSerie_induccion.smt2")
    (Backend.SMT2.emitDesignKInductionStep disenioEnlace 1)
  return 0

def main : IO UInt32 := generarSerie
