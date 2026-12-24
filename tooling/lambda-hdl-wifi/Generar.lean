import Wifi.Circuitos
import Wifi.Ejemplos
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa `generar`. Usa los circuitos de la trama WiFi (`Wifi/Circuitos.lean`):

1. los pasa por el chequeador estatico de lambda-hdl,
2. lista sus reglas y prueba que dos reglas nunca pisan el mismo registro,
3. manda una trama de ejemplo, simulada en Lean, y muestra lo que va por el aire,
4. prueba otras semillas, otros largos y los ejemplos de la norma,
5. le mete ruido,
6. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3, la
   forma de onda y la traza de la simulacion.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL Wifi

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Un pedido para Z3 que lambda-hdl se nego a generar empieza con "; ERROR". -/
def escribirSMT (ruta : System.FilePath) (texto : String) : IO Unit := do
  if (texto.splitOn "; ERROR").length > 1 then
    throw <| IO.userError s!"lambda-hdl no pudo generar {ruta}"
  escribir ruta texto

/-- Un byte en dos cifras hexadecimales. -/
def hex2 (b : BitVec 8) : String :=
  let cifras := "0123456789ABCDEF".toList
  String.ofList [cifras.getD (b.toNat / 16) '?', cifras.getD (b.toNat % 16) '?']

/-- Un numero alineado a la derecha en `ancho` lugares. -/
def alinear (n ancho : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (ancho - s.length) ' ') ++ s

/-- Un texto completado con espacios hasta `ancho` lugares. -/
def rellenar (s : String) (ancho : Nat) : String :=
  s ++ String.ofList (List.replicate (ancho - s.length) ' ')

/-- "1 regla", "8 reglas". -/
def cuantos (n : Nat) (uno : String) : String :=
  if n == 1 then s!"1 {uno}" else s!"{n} {uno}s"

/-- Junta bits de a 8. El primero de cada grupo es el de menos peso, que es
    como viajan en WiFi. -/
def aBytes (bits : List Bool) : List (BitVec 8) :=
  (List.range ((bits.length + 7) / 8)).map fun k =>
    BitVec.ofNat 8 ((List.range 8).foldl
      (fun acc i => if bits.getD (8 * k + i) false then acc + 2 ^ i else acc) 0)

/-- Una tira de bits escrita como bytes en hexadecimal. -/
def hex (bits : List Bool) : String := " ".intercalate ((aBytes bits).map hex2)

/-- Una tira de bits escrita con ceros y unos, cada uno en una columna de
    cuatro lugares (para que quede debajo del numero de su tic). -/
def cifras (bits : List Bool) : String :=
  "".intercalate (bits.map fun b => if b then "   1" else "   0")

/-! ## Como se le pide una trama a la caja -/

/-- Lo que entra a la caja en un tic. -/
def entradaCaja (e : Entrada) : HEnv :=
  (((HEnv.empty.setBit "enviar" e.enviar).setBV "semilla" e.semilla).setBit "dato"
    e.dato).setBit "ruido" e.ruido

/-- Una trama pedida en el tic `t`: ahi se levanta `enviar` y se lee la
    semilla; los bits van uno por tic desde el tic `t + 17`; `enviar` baja en
    el tic `t + 17 + (cantidad de bits)`. -/
structure Pedido where
  t : Nat
  semilla : BitVec 7
  bits : List Bool

/-- El tic en que el receptor tiene que avisar que la trama termino. -/
def Pedido.fin (p : Pedido) : Nat := p.t + 17 + p.bits.length + 32

/-- La historia tic por tic: los pedidos, y los tics en que hay ruido. -/
def historia (pedidos : List Pedido) (ruido : List Nat) (total : Nat) : List Entrada :=
  (List.range total).map fun i =>
    match pedidos.find? fun p => decide (p.t ≤ i ∧ i < p.t + 17 + p.bits.length) with
    | some p =>
      { enviar := true, semilla := if i == p.t then p.semilla else 0#7,
        dato := if p.t + 17 ≤ i then p.bits.getD (i - p.t - 17) false else false,
        ruido := ruido.contains i }
    | none => { enviar := false, semilla := 0#7, dato := false, ruido := ruido.contains i }

/-- Una corrida: lo que entro y lo que salio, tic por tic. -/
structure Corrida where
  entradas : List Entrada
  salidas : List HEnv

/-- Simula el diseno con esa historia (semantica de referencia de lambda-hdl). -/
def correrCaja (d : HDesign) (h : List Entrada) : Corrida :=
  { entradas := h, salidas := runDesign d (h.map entradaCaja) }

/-- El valor de una salida de un bit en el tic `i`. -/
def Corrida.bit (c : Corrida) (nombre : String) (i : Nat) : Bool :=
  (c.salidas.getD i HEnv.empty).bits nombre

/-- Los tics en que una salida vale 1. -/
def Corrida.tics (c : Corrida) (nombre : String) : List Nat :=
  (List.range c.salidas.length).filter (c.bit nombre)

/-- Los bits que entrego el receptor, en orden. -/
def Corrida.entregados (c : Corrida) : List Bool := (c.tics "sale").map (c.bit "recibido")

/-- Los bits que fueron por el aire, en orden. -/
def Corrida.aire (c : Corrida) : List Bool := (c.tics "aire_activo").map (c.bit "aire_bit")

/-- Los tics del `a` al `b`, los dos incluidos. -/
def desdeHasta (a b : Nat) : List Nat := (List.range (b + 1 - a)).map (· + a)

/-- El control de una tira de bits, como los 32 bits que van por el aire.
    Calculado con las funciones de `Especificacion.lean`, sin simular nada. -/
def controlDe (bits : List Bool) : List Bool :=
  (List.range 32).map fun i => bitFcs (crcHasta (fun k => bits.getD k false) bits.length) i

/-- Los bits de una lista de bytes, el de menos peso primero. -/
def bitsDeBytes (bytes : List (BitVec 8)) : List Bool :=
  (List.range (8 * bytes.length)).map (bitsDe bytes)

/-- Lo que tiene que ir por el aire para una trama: los 16 ceros del arranque,
    la trama y su control, todo dado vuelta segun la secuencia de la semilla.
    Calculado aparte, con `secuencia`. -/
def aireEsperado (sem : BitVec 7) (bits : List Bool) : List Bool :=
  let claro := List.replicate 16 false ++ bits ++ controlDe bits
  (List.range claro.length).map fun j => claro.getD j false != secuencia sem j

/-- El resultado de mandar una sola trama. -/
structure Resultado where
  entregados : List Bool
  avisos : List Nat
  buena : Bool
  mala : Bool
  fin : Nat

/-- Manda una trama pedida en el tic 2 y mira que salio. -/
def mandar (bits : List Bool) (sem : BitVec 7) (ruido : List Nat)
    (d : HDesign := disenioTrama) : Resultado :=
  let p : Pedido := { t := 2, semilla := sem, bits := bits }
  let c := correrCaja d (historia [p] ruido (p.fin + 4))
  { entregados := c.entregados, avisos := c.tics "termino", buena := c.bit "buena" p.fin,
    mala := c.bit "mala" p.fin, fin := p.fin }

/-- Aviso una sola vez, en el tic justo, y la dio por buena. -/
def Resultado.esBuena (r : Resultado) : Bool := r.avisos == [r.fin] && r.buena && !r.mala

/-- Aviso una sola vez, en el tic justo, y la dio por mala. -/
def Resultado.esMala (r : Resultado) : Bool := r.avisos == [r.fin] && r.mala && !r.buena

/-- Los tics que ensucia el ruido, a partir de un numero: si el bit `k` de `m`
    esta en 1 (con `k` menor que `cuantos`), entra el tic `desde + k`. Sirve
    para recorrer todas las combinaciones de ruido en un tramo. -/
def ticsDe (m cuantos desde : Nat) : List Nat :=
  (List.range cuantos).filterMap fun k => if m.testBit k then some (desde + k) else none

/-- En cuantos lugares difieren dos tiras de bits del mismo largo. -/
def diferencias (a b : List Bool) : Nat :=
  ((a.zip b).filter fun (x, y) => x != y).length + (a.length - b.length) + (b.length - a.length)

/-! ## La trama de ejemplo -/

/-- Los 80 bits del ACK. -/
def bitsAck : List Bool := bitsDeBytes ack

/-- La semilla de la historia principal: 1011101, la misma que usa el ejemplo
    del anexo de la norma. -/
def semillaEjemplo : BitVec 7 := 0x5D#7

/-! ## El receptor roto a proposito -/

/-- El mismo receptor con un error a proposito: al desmezclar mira el bit 3 de
    su registro en vez del bit 4. Es un error real y comun: equivocarse por
    uno al copiar de donde se toma. -/
def receptorRoto : HModule :=
  { receptor with
    outputs := receptor.outputs.map fun o =>
      if o.name == "claro" then
        { name := "claro", ty := .bit,
          expr := HExpr.bXor (.ref .bit "llega")
            (HExpr.bXor (bitEnE (.ref (.bv 7) "mezcla") 6) (bitEnE (.ref (.bv 7) "mezcla") 2)) }
      else o }

/-- La caja con el receptor roto adentro. -/
def disenioRoto : HDesign :=
  { top := "TramaWifi", modules := [caja, emisor, receptorRoto, verificador] }

/-! ## Una pata con nombre reservado, para ver que dice el chequeador -/

open LambdaHDL.Builder in
/-- Un circuito de prueba con una pata llamada `bit`, que es una palabra
    reservada de Verilog. Asi se llamaba al principio la pata por donde el
    emisor saca el bit mezclado. -/
def pataReservada : HModule := buildModule "PataReservada" do
  let b ← inputBit "bit"
  output "sale" b

/-! ## Dos reglas nunca escriben el mismo registro a la vez -/

/-- Los nombres que miran las guardas de las reglas de un modulo, con su tipo.
    Se sacan del propio modulo con `freeRefs`, de lambda-hdl. -/
def loQueMiran (m : HModule) : List (String × HType) :=
  (m.rules.flatMap fun r => r.guard.freeRefs).eraseDups

/-- Todas las formas de llenar esos nombres. `none` si alguno no es un bit ni
    un vector de bits. -/
def todosLosCasos : List (String × HType) → Option (List HEnv)
  | [] => some [HEnv.empty]
  | (nombre, .bit) :: resto =>
    (todosLosCasos resto).map fun l =>
      l.flatMap fun e => [e.setBit nombre false, e.setBit nombre true]
  | (nombre, .bv w) :: resto =>
    (todosLosCasos resto).map fun l =>
      l.flatMap fun e => (List.range (2 ^ w)).map fun v => e.setBV nombre (BitVec.ofNat w v)
  | _ => none

/-- En cuantos de esos casos valen a la vez dos reglas que escriben el mismo
    registro. -/
def choques (m : HModule) (casos : List HEnv) : Nat :=
  (casos.filter fun env =>
    let escritos := (m.rules.filter fun r => r.guard.eval env).flatMap (·.targets)
    escritos.eraseDups.length != escritos.length).length

/-! ## El programa -/

def generarWifi : IO UInt32 := do
  IO.println "== S1. Chequeo estatico (Check.checkDesign) =="
  for (nombre, d) in [("nuestro emisor (EmisorWifi)", disenioEmisor),
                      ("nuestro receptor (ReceptorWifi)", disenioReceptor),
                      ("el verificador de lambda-hdl (FoldChecker1x32)", disenioVerificador),
                      ("el aparato completo (TramaWifi)", disenioTrama)] do
    match Check.checkDesign d with
    | .ok () => IO.println s!"  bien: {nombre} pasa el chequeador"
    | .error e => IO.println s!"  FALLO en {nombre}: {e}"; return 1
  match Check.checkDesign { top := "PataReservada", modules := [pataReservada] } with
  | .ok () => IO.println "  FALLO: el chequeador acepto una pata llamada 'bit'"; return 1
  | .error e =>
    IO.println "  roto a proposito: un circuito de prueba con una pata llamada 'bit', que"
    IO.println "        es una palabra reservada de Verilog. El chequeador lo rechaza y"
    IO.println "        avisa:"
    IO.println s!"        {e}"

  IO.println "== S2. Reglas =="
  let mut casosTotales := 0
  for m in [emisor, receptor, verificador, caja] do
    IO.println s!"  {m.name}: {cuantos m.regs.length "registro"}, {cuantos m.rules.length "regla"}"
    for r in m.rules do
      IO.println s!"    regla {r.name}: escribe {r.targets}"
    IO.println (Schedule.reportSchedule m)
    let miran := loQueMiran m
    match todosLosCasos miran with
    | none => IO.println s!"  FALLO: una guarda de {m.name} mira algo que no es un bit"; return 1
    | some casos =>
      let n := choques m casos
      if n != 0 then
        IO.println s!"  FALLO: en {n} casos dos reglas de {m.name} escriben el mismo registro"
        return 1
      IO.println s!"    sus guardas miran {miran.map (·.1)}: {casos.length} casos, ningun choque"
      casosTotales := casosTotales + casos.length
  IO.println "  Como leer el analisis de lambda-hdl: mira las reglas de a pares. 'C'"
  IO.println "  cuenta los pares que escriben algun registro en comun, y tambien los"
  IO.println "  pares en que cada regla lee un registro que la otra escribe. Lo segundo"
  IO.println "  no cambia lo que hace el circuito: todas las reglas leen los valores de"
  IO.println "  antes del tic. El analisis no mira cuando vale cada regla. Si dos que"
  IO.println "  escriben el mismo registro valen a la vez, gana la que esta escrita"
  IO.println "  despues."
  IO.println s!"  bien: eso no pasa nunca. Probados los {casosTotales} casos (todo lo que"
  IO.println "  pueden ver las guardas de cada modulo): nunca valen a la vez dos reglas"
  IO.println "  que escriban el mismo registro."

  let pedido : Pedido := { t := 2, semilla := semillaEjemplo, bits := bitsAck }
  let total := pedido.fin + 4
  IO.println s!"== S3. Simulacion en Lean (runDesign): se manda una trama, {total} tics =="
  IO.println "  La trama: un aviso de 'recibido' (ACK) de WiFi, 10 bytes:"
  IO.println s!"    {hex bitsAck}"
  IO.println "  La historia: 2 tics sin pedir nada; en el tic 2 se pide enviar, con la"
  IO.println "  semilla 1011101; desde el tic 19 se dan los 80 bits, uno por tic; en el"
  IO.println "  tic 99 se deja de pedir. Sin ruido."
  let hist := historia [pedido] [] total
  let c := correrCaja disenioTrama hist
  let aire := c.aire
  let claro := List.replicate 16 false ++ bitsAck ++ controlDe bitsAck
  let entregados := c.entregados
  IO.println ""
  IO.println "  Lo que viaja, por partes (en hexadecimal, de a 8 bits):"
  IO.println "    parte      tics        lo que se quiere mandar         lo que va por el aire"
  for (nombre, desde, largo) in [("arranque", 0, 16), ("trama", 16, 80), ("control", 96, 32)] do
    let tics := s!"{alinear (3 + desde) 3} a {alinear (3 + desde + largo - 1) 3}"
    IO.println s!"    {rellenar nombre 9}  {tics}   {rellenar (hex ((claro.drop desde).take largo)) 30}  {hex ((aire.drop desde).take largo)}"
  IO.println s!"  Lo que entrego el receptor (tics 19 a 130):"
  IO.println s!"    trama    {hex (entregados.take 80)}"
  IO.println s!"    control  {hex (entregados.drop 80)}"
  IO.println ""
  IO.println "  El primer byte de la trama, D4, bit por bit. Viaja primero el bit de"
  IO.println "  menos peso. 'en el aire' es 'en claro' dado vuelta donde la secuencia"
  IO.println "  vale 1; el receptor lo da vuelta otra vez y recupera el original."
  IO.println s!"    tic         {"".intercalate ((desdeHasta 19 26).map fun i => alinear i 4)}"
  IO.println s!"    en claro    {cifras ((claro.drop 16).take 8)}"
  IO.println s!"    secuencia   {cifras ((List.range 8).map fun k => secuencia semillaEjemplo (16 + k))}"
  IO.println s!"    en el aire  {cifras ((aire.drop 16).take 8)}"
  IO.println s!"    recibido    {cifras (entregados.take 8)}"
  IO.println ""
  if c.tics "aire_activo" != desdeHasta 3 130 then
    IO.println s!"  FALLO: hubo senal en los tics {c.tics "aire_activo"}"; return 1
  IO.println "  bien: hay senal en el aire del tic 3 al 130: 16 + 80 + 32 = 128 bits"
  if aire != aireEsperado semillaEjemplo bitsAck then
    IO.println "  FALLO: lo que va por el aire no es lo esperado"; return 1
  IO.println "  bien: por el aire va lo que se quiere mandar, dado vuelta segun la"
  IO.println "        secuencia de la semilla (calculado aparte, sin simular)"
  if c.tics "pide" != desdeHasta 19 99 then
    IO.println s!"  FALLO: el emisor pidio bits en los tics {c.tics "pide"}"; return 1
  IO.println "  bien: el emisor pidio un bit por tic del 19 al 99 (los 80 de la trama y"
  IO.println "        el tic en que se le deja de pedir)"
  if c.tics "sale" != desdeHasta 19 130 then
    IO.println s!"  FALLO: el receptor entrego bits en los tics {c.tics "sale"}"; return 1
  IO.println "  bien: el receptor entrego 112 bits, del tic 19 al 130"
  if entregados.take 80 != bitsAck then
    IO.println "  FALLO: no llego lo que se mando"; return 1
  IO.println "  bien: la trama llego igual a como se mando"
  let controlAire := entregados.drop 80
  let comoNumero := (List.range 32).foldl
    (fun acc i => if controlAire.getD i false then acc + 2 ^ i else acc) 0
  if BitVec.ofNat 32 comoNumero != fcsDe ack || fcsDe ack != 0x4BF2EA71#32 then
    IO.println "  FALLO: el control no es el de esa trama"; return 1
  IO.println s!"  bien: el control que armo el emisor es {hex controlAire}, el de esa trama"
  IO.println "        (es el numero 0x4BF2EA71, empezando por su byte de menos peso)"
  if c.tics "termino" != [131] || !c.bit "buena" 131 || c.bit "mala" 131 then
    IO.println s!"  FALLO: avisos en {c.tics "termino"}"; return 1
  IO.println "  bien: el receptor aviso que termino en el tic 131, y solo ahi, con"
  IO.println "        'buena' en 1 y 'mala' en 0"
  -- Las reglas en Lean puro tienen que dar lo mismo que el circuito.
  let es (i : Nat) : Entrada := hist.getD i nada
  let distintos := (List.range total).filter fun i =>
    pideEn es i != c.bit "pide" i || activoEn es i != c.bit "aire_activo" i ||
    aireEn es i != c.bit "aire_bit" i || saleEn es i != c.bit "sale" i ||
    recibidoEn es i != c.bit "recibido" i || terminoEn es i != c.bit "termino" i
  if !distintos.isEmpty then
    IO.println s!"  FALLO: las reglas y el circuito difieren en los tics {distintos}"; return 1
  IO.println s!"  bien: las reglas de Lean puro y el circuito dan lo mismo en los {total} tics"

  IO.println "== S4. Otras semillas, otros largos y los ejemplos de la norma =="
  -- a) Las 128 semillas.
  let mut bien := 0
  for n in List.range 128 do
    let r := mandar bitsAck (BitVec.ofNat 7 n) []
    if r.esBuena && r.entregados == bitsAck ++ controlDe bitsAck then bien := bien + 1
  if bien != 128 then
    IO.println s!"  FALLO: solo con {bien} de 128 semillas llego bien"; return 1
  IO.println "  bien: 128 de 128 semillas. La misma trama, mezclada de 128 formas, llega"
  IO.println "        igual y se da por buena. (Con la semilla 0 no se mezcla nada; la"
  IO.println "        norma pide usar una distinta de 0.)"
  -- b) La secuencia de la norma, sacada del circuito.
  let ceros := List.replicate 111 false
  let cU := correrCaja disenioTrama
    (historia [{ t := 2, semilla := 0x7F#7, bits := ceros }] [] 200)
  let sec := cU.aire.take 127
  IO.println "  La secuencia del mezclador con la semilla 1111111. Sale del circuito"
  IO.println "  mandando ceros: los 16 del arranque y 111 mas (un cero dado vuelta donde"
  IO.println "  la secuencia vale 1 es la secuencia misma). Son 127 bits:"
  for k in List.range 4 do
    IO.println s!"    {" ".intercalate ((List.range 4).map fun g => String.ofList (((sec.drop (32 * k + 8 * g)).take 8).map fun b => if b then '1' else '0'))}"
  if sec.map (fun b => if b then 1 else 0) != secuenciaDeLaNorma then
    IO.println "  FALLO: no es la secuencia que escribe la norma"; return 1
  IO.println "  bien: es, bit por bit, la secuencia de 127 bits que escribe la norma"
  -- c) El mensaje de ejemplo de la norma.
  let bitsNorma := bitsDeBytes mensajeDeLaNorma
  let rN := mandar bitsNorma semillaEjemplo []
  let controlNorma := rN.entregados.drop bitsNorma.length
  IO.println s!"  El mensaje de ejemplo del anexo de la norma: {mensajeDeLaNorma.length} bytes. Se manda con su"
  IO.println s!"  misma semilla, 1011101. El control que arma el emisor: {hex controlNorma}"
  if !rN.esBuena || rN.entregados.take bitsNorma.length != bitsNorma ||
      aBytes controlNorma != [0x67#8, 0x33#8, 0x21#8, 0xB6#8] then
    IO.println "  FALLO: no dio el control que trae la norma"; return 1
  IO.println "  bien: es el que trae la norma para ese mensaje (67 33 21 B6), y el"
  IO.println "        receptor lo da por bueno"
  -- d) Tramas de todos los largos, tambien los que no son multiplo de 8.
  let fuente := bitsDeBytes mensajeDeLaNorma
  let mut largosBien := 0
  for n in List.range 41 do
    let bits := (fuente.drop 190).take n
    let r := mandar bits semillaEjemplo []
    if r.esBuena && r.entregados == bits ++ controlDe bits then largosBien := largosBien + 1
  if largosBien != 41 then
    IO.println s!"  FALLO: solo {largosBien} de 41 largos llegaron bien"; return 1
  IO.println "  bien: 41 de 41 largos. Tramas de 0, 1, 2, ... hasta 40 bits llegan igual"
  IO.println "        y se dan por buenas. El largo no tiene que ser multiplo de 8."
  -- e) Dos tramas pegadas: la segunda se pide en el tic en que termina la primera.
  let p1 : Pedido := { t := 2, semilla := semillaEjemplo, bits := bitsAck }
  let p2 : Pedido := { t := p1.fin, semilla := 0x7F#7, bits := (fuente.drop 192).take 37 }
  let cD := correrCaja disenioTrama (historia [p1, p2] [] (p2.fin + 4))
  if cD.tics "termino" != [p1.fin, p2.fin] || cD.tics "buena" != [p1.fin, p2.fin] ||
      !(cD.tics "mala").isEmpty ||
      cD.entregados != p1.bits ++ controlDe p1.bits ++ p2.bits ++ controlDe p2.bits then
    IO.println "  FALLO: dos tramas pegadas no llegaron bien"; return 1
  IO.println s!"  bien: dos tramas pegadas. La segunda (37 bits, otra semilla) se pide en"
  IO.println s!"        el tic {p1.fin}, el mismo en que termina la primera. Las dos llegan"
  IO.println s!"        igual y se dan por buenas, en los tics {p1.fin} y {p2.fin}."

  IO.println "== S5. Ruido en el aire =="
  IO.println "  La misma trama del ACK. El ruido da vuelta el bit que va por el aire en"
  IO.println "  los tics que se le indiquen."
  let limpio := bitsAck ++ controlDe bitsAck
  -- a) Un bit cambiado, en cada lugar de la trama y de su control.
  let mut malas := 0
  for k in List.range 112 do
    let r := mandar bitsAck semillaEjemplo [19 + k]
    if r.esMala && diferencias r.entregados limpio == 1 && r.entregados.getD k false != limpio.getD k false then
      malas := malas + 1
  if malas != 112 then
    IO.println s!"  FALLO: solo {malas} de 112 se dieron por malas"; return 1
  IO.println "  bien: un bit cambiado, probado en cada uno de los 112 lugares (80 de la"
  IO.println "        trama y 32 del control): 112 de 112 se dan por malas. Al receptor"
  IO.println "        le llega cambiado ese bit y ningun otro."
  -- b) Ruido en los 9 bits reservados del arranque: todas las combinaciones.
  --    El numero `m` dice cuales se ensucian: el bit `k` de `m` es el tic 10 + k.
  let mut reservados := 0
  for m in List.range 512 do
    let r := mandar bitsAck semillaEjemplo (ticsDe m 9 10)
    if r.esBuena && r.entregados == limpio then reservados := reservados + 1
  if reservados != 512 then
    IO.println s!"  FALLO: solo {reservados} de 512"; return 1
  IO.println "  bien: ruido en los 9 bits reservados del arranque (tics 10 a 18),"
  IO.println "        probadas las 512 combinaciones: 512 de 512 llegan igual y se dan"
  IO.println "        por buenas. Esos bits no llevan nada. Esto ademas esta"
  IO.println "        demostrado: los teoremas no le piden nada al ruido en esos tics."
  -- c) Ruido en los 7 bits con que el receptor arma la semilla: todas las
  --    formas de ensuciarlos (de a uno, de a dos, ... los siete a la vez).
  let mut semillas := 0
  for m in List.range 128 do
    if m != 0 then
      let r := mandar bitsAck semillaEjemplo (ticsDe m 7 3)
      if r.esMala && r.entregados != limpio then semillas := semillas + 1
  IO.println "  ruido en los 7 bits con que el receptor arma la semilla (tics 3 a 9),"
  IO.println "        probadas las 127 formas de ensuciarlos (de a uno, de a dos, hasta"
  IO.println s!"        los siete a la vez): {semillas} de 127 se dan por malas. El receptor"
  IO.println "        arma mal la semilla y desmezcla todo mal. Esto no lo cubre ningun"
  IO.println "        teorema: se ve aca, en la simulacion, con esta trama."
  if semillas != 127 then
    IO.println "  FALLO: se esperaban 127 de 127"; return 1
  -- d) Dos bits cambiados, todos los pares.
  IO.println "  (ahora se prueban todos los pares de bits cambiados: son 6216 envios y"
  IO.println "  tarda cerca de un minuto)"
  (← IO.getStdout).flush
  let mut pares := 0
  let mut paresMalas := 0
  for i in List.range 112 do
    for j in List.range 112 do
      if i < j then
        pares := pares + 1
        if (mandar bitsAck semillaEjemplo [19 + i, 19 + j]).esMala then
          paresMalas := paresMalas + 1
  IO.println s!"  dos bits cambiados, probados todos los pares de lugares: {paresMalas} de {pares} se"
  IO.println "        dan por malas. Tampoco lo cubre un teorema nuestro: es una"
  IO.println "        propiedad conocida de este control, vista aca para esta trama."
  if paresMalas != pares then
    IO.println "  FALLO: algun par no se noto"; return 1
  -- e) El limite: un cambio que el control no puede notar.
  let lugares := [0, 6, 9, 10, 16, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32]
  let rL := mandar bitsAck semillaEjemplo (lugares.map (· + 19 + 8))
  IO.println s!"  limite: {lugares.length} bits cambiados en lugares elegidos a proposito (dentro de"
  IO.println s!"        33 bits seguidos). Llegan {diferencias rL.entregados limpio} bits distintos y el receptor la da por"
  IO.println s!"        {if rL.buena then "BUENA" else "mala"}. Ningun control de 32 bits puede notar todos los cambios:"
  IO.println "        este cambio es justo un multiplo del polinomio del control."
  if !rL.esBuena || diferencias rL.entregados limpio != 15 then
    IO.println "  FALLO: no era lo esperado (15 bits distintos y 'buena')"; return 1
  -- f) Roto a proposito: el receptor.
  let rR := mandar bitsAck semillaEjemplo [] disenioRoto
  IO.println s!"  roto a proposito: con un receptor que desmezcla mirando un bit"
  IO.println s!"        equivocado, sin ruido, llegan {diferencias rR.entregados limpio} bits distintos y la trama se da"
  IO.println s!"        por {if rR.mala then "mala" else "BUENA"}."
  if !rR.esMala then
    IO.println "  FALLO: el receptor roto no se nota"; return 1

  IO.println "== S6. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  escribir (dir / "TramaWifi.sv") (Backend.Verilog.emitDesign disenioTrama)
  escribir (dir / "TramaWifi.fir") (Backend.FIRRTL.emitDesign disenioTrama)
  -- La historia para la forma de onda y para la traza: el ACK dos veces. La
  -- primera sin ruido; la segunda, pegada, con otra semilla y un bit cambiado.
  let q1 : Pedido := { t := 2, semilla := semillaEjemplo, bits := bitsAck }
  let q2 : Pedido := { t := q1.fin, semilla := 0x7F#7, bits := bitsAck }
  let histT := historia [q1, q2] [q2.t + 17 + 40] (q2.fin + 4)
  let cT := correrCaja disenioTrama histT
  if cT.tics "buena" != [q1.fin] || cT.tics "mala" != [q2.fin] then
    IO.println "  FALLO: la historia de la traza no dio una buena y una mala"; return 1
  IO.println s!"  La historia de la forma de onda y de la traza: el ACK dos veces, {histT.length} tics."
  IO.println s!"  La primera sin ruido (buena en el tic {q1.fin}); la segunda, pegada, con un"
  IO.println s!"  bit cambiado en el tic {q2.t + 17 + 40} (mala en el tic {q2.fin})."
  escribir (dir / "TramaWifi.vcd") (Sim.VCD.dumpVCD disenioTrama (histT.map entradaCaja))
  -- La traza de Lean, para compararla despues con el Verilog simulado. Cada
  -- linea: enviar semilla dato ruido | pide aire_activo aire_bit sale recibido
  -- termino buena mala.
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut traza := ""
  for (e, s) in histT.zip cT.salidas do
    traza := traza ++ s!"{bit e.enviar} {hex2 (e.semilla.zeroExtend 8)} {bit e.dato} {bit e.ruido} {bit (s.bits "pide")} {bit (s.bits "aire_activo")} {bit (s.bits "aire_bit")} {bit (s.bits "sale")} {bit (s.bits "recibido")} {bit (s.bits "termino")} {bit (s.bits "buena")} {bit (s.bits "mala")}\n"
  escribir (dir / "traza_tramas_lean.txt") traza
  -- Pedidos para Z3. Nuestro emisor, con sus afirmaciones.
  escribirSMT (dir / "EmisorWifi_bmc.smt2") (Backend.SMT2.emitBMC emisor 56)
  escribirSMT (dir / "EmisorWifi_induccion.smt2") (Backend.SMT2.emitKInductionStep emisor 1)
  escribirSMT (dir / "EmisorWifi_termina.smt2")
    (Backend.SMT2.emitCoverBMC emisor "termina_una_trama" 52)
  -- Nuestro receptor, con las suyas.
  escribirSMT (dir / "ReceptorWifi_bmc.smt2") (Backend.SMT2.emitBMC receptor 24)
  escribirSMT (dir / "ReceptorWifi_induccion.smt2") (Backend.SMT2.emitKInductionStep receptor 1)
  escribirSMT (dir / "ReceptorWifi_llega.smt2")
    (Backend.SMT2.emitCoverBMC receptor "llega_a_la_trama" 20)
  -- El aparato completo. 52 tics: entra una trama de hasta 2 bits con su
  -- arranque y su control (17 + 2 + 32 tics, y uno mas para el veredicto).
  escribirSMT (dir / "TramaWifi_bmc.smt2") (Backend.SMT2.emitDesignBMC disenioTrama 52)
  escribirSMT (dir / "TramaWifi_buena.smt2")
    (Backend.SMT2.emitDesignCoverBMC disenioTrama "llega_una_buena" 52)
  escribirSMT (dir / "TramaWifi_mala.smt2")
    (Backend.SMT2.emitDesignCoverBMC disenioTrama "llega_una_mala" 52)
  -- Roto a proposito: el mismo pedido para la caja con el receptor roto. Z3
  -- tiene que encontrar el error; si no lo encuentra, el chequeo no sirve.
  escribirSMT (dir / "TramaRota_bmc.smt2") (Backend.SMT2.emitDesignBMC disenioRoto 24)
  -- El paso de induccion para la caja. Z3 responde `sat`: la induccion de un
  -- paso no alcanza. Para cualquier largo lo demuestra Lean.
  escribirSMT (dir / "TramaWifi_induccion.smt2")
    (Backend.SMT2.emitDesignKInductionStep disenioTrama 1)
  return 0

def main : IO UInt32 := generarWifi
