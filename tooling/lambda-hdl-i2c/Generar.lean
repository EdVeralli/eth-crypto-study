import I2C.Circuitos
import I2C.Plano
import LambdaHDL.Core.Schedule
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.SMT2
import LambdaHDL.Sim.VCD

/-!
Programa `generar`. Usa los circuitos del bus I2C (`I2C/Circuitos.lean`):

1. los pasa por el chequeador estatico de lambda-hdl, y le da tres cajas mal
   armadas para ver que las rechaza,
2. lista las reglas y revisa que nunca choquen,
3. simula tres conversaciones y dibuja los dos cables,
4. escribe y lee los 256 bytes posibles, y llama a las 128 direcciones,
5. prueba el periferico solo contra otro controlador, armado a mano,
6. escribe en `salida/` el SystemVerilog, el FIRRTL, los pedidos para Z3, la
   forma de onda y la traza de la simulacion.

Para Z3 usa ademas el bus escrito en un solo modulo (`I2C/Plano.lean`), porque
lambda-hdl no arma pedidos para una caja cuyas dos piezas se alimentan entre si.

Si algo falla, termina con codigo distinto de cero.
-/

open LambdaHDL I2C

def escribir (ruta : System.FilePath) (texto : String) : IO Unit := do
  IO.FS.writeFile ruta texto
  IO.println s!"  escrito {ruta} ({texto.length} caracteres)"

/-- Un pedido para Z3 que lambda-hdl se nego a generar empieza con "; ERROR". -/
def escribirSMT (ruta : System.FilePath) (texto : String) : IO Unit := do
  if (texto.splitOn "; ERROR").length > 1 then
    throw <| IO.userError s!"lambda-hdl no pudo generar {ruta}"
  escribir ruta texto

/-- Lo que entra al bus en un tic. -/
def entradaBus (p : Pedido) : HEnv :=
  (((HEnv.empty.setBit "pedir" p.pedir).setBit "leer" p.leer).setBV "direccion" p.direccion).setBV
    "dato" p.dato

/-- Un byte en dos cifras hexadecimales. -/
def hex2 (b : BitVec 8) : String :=
  let cifras := "0123456789ABCDEF".toList
  String.ofList [cifras.getD (b.toNat / 16) '?', cifras.getD (b.toNat % 16) '?']

/-- Una direccion (7 bits) en dos cifras hexadecimales. -/
def hexDir (a : BitVec 7) : String := hex2 (BitVec.ofNat 8 a.toNat)

/-- Un numero alineado a la derecha en `ancho` lugares. -/
def alinear (n ancho : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (ancho - s.length) ' ') ++ s

/-- Un texto completado con espacios hasta `ancho` lugares. -/
def rellenar (s : String) (ancho : Nat) : String :=
  s ++ String.ofList (List.replicate (ancho - s.length) ' ')

/-- Saca los espacios del final de una linea. -/
def sinEspaciosAlFinal (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == ' ')).reverse

/-- "1 regla", "8 reglas". -/
def cuantos (n : Nat) (uno : String) : String :=
  if n == 1 then s!"1 {uno}" else s!"{n} {uno}s"

/-- `#` donde vale 1, `.` donde vale 0. -/
def marca (b : Bool) : Char := if b then '#' else '.'

def siNo (b : Bool) : String := if b then "si" else "no"

/-- Dibuja varias filas entre los tics `desde` y `hasta`, con la regla arriba:
    un renglon con el numero de tic cada diez columnas, escrito desde su
    columna, y otro con la unidad de cada tic. -/
def dibujar (desde hasta : Nat) (filas : List (String × (Nat → Char))) : IO Unit := do
  let tics := (List.range (hasta - desde)).map (· + desde)
  let etiqueta (s : String) : String := "    " ++ rellenar s 10
  let numeros : String := tics.foldl (init := "") fun r i =>
    if i % 10 == 0 then rellenar r (i - desde) ++ toString i else r
  IO.println (etiqueta "tic" ++ numeros)
  IO.println (etiqueta "" ++ String.ofList (tics.map fun i => Char.ofNat (48 + i % 10)))
  for (nombre, f) in filas do
    IO.println (sinEspaciosAlFinal (etiqueta nombre ++ String.ofList (tics.map f)))

/-! ## Tres cajas mal armadas, para ver que el chequeador las rechaza -/

/-- La caja con un nombre mal escrito: al controlador le entra un cable de
    datos que nombra una salida que no existe (`u_p_sda_sulta`). -/
def busMalEscrito : HModule :=
  { bus with submods := bus.submods.map fun s =>
      { s with inWires := s.inWires.map fun w =>
          if w.portName == "sda_in" && s.instName == "u_c" then
            { portName := "sda_in", ty := .bit,
              expr := .bAnd (.ref .bit "u_c_sda_suelta") (.ref .bit "u_p_sda_sulta") }
          else w } }

/-- La caja sin conectarle el reloj al periferico. -/
def busSinReloj : HModule :=
  { bus with submods := bus.submods.map fun s =>
      { s with inWires := s.inWires.filter fun w => !(w.portName == "scl") } }

/-- Un periferico apurado: lo que saca por `sda_suelta` depende de lo que ve en
    el cable en ese mismo tic. Puesto en la caja arma un lazo: el cable depende
    de lo que saca el periferico, y lo que saca depende del cable. -/
def perifericoApurado : HModule :=
  { periferico with outputs := periferico.outputs.map fun o =>
      if o.name == "sda_suelta" then
        { name := "sda_suelta", ty := .bit,
          expr := .bAnd (.ref .bit "sda_r") (.ref .bit "sda_in") }
      else o }

/-! ## Dos reglas nunca escriben el mismo registro a la vez -/

/-- En cuantos de los `n` casos hay dos reglas de `m` que valen a la vez y
    escriben el mismo registro. `caso k` arma el contenido de los registros y
    las entradas del caso numero `k`. -/
def choques (m : HModule) (n : Nat) (caso : Nat → HEnv) : Nat := Id.run do
  let mut c := 0
  for k in [0:n] do
    let e := caso k
    let escritos := (m.rules.filter fun r => r.guard.eval e).flatMap (·.targets)
    if escritos.eraseDups.length != escritos.length then c := c + 1
  return c

/-- Todo lo que miran las guardas del controlador: 11 bits, 2048 casos. -/
def casoControlador (n : Nat) : HEnv :=
  HEnv.empty
    |>.setBit "pedir" (n.testBit 0)
    |>.setBit "ocupado" (n.testBit 1)
    |>.setBit "leyendo" (n.testBit 2)
    |>.setBit "contesto_r" (n.testBit 3)
    |>.setBV "cuenta" (BitVec.ofNat 2 (n >>> 4))
    |>.setBV "indice" (BitVec.ofNat 5 (n >>> 6))

/-- Todo lo que miran las guardas del periferico: 19 bits, 524288 casos. -/
def casoPeriferico (n : Nat) : HEnv :=
  HEnv.empty
    |>.setBit "scl" (n.testBit 0)
    |>.setBit "sda_in" (n.testBit 1)
    |>.setBit "scl_antes" (n.testBit 2)
    |>.setBit "sda_antes" (n.testBit 3)
    |>.setBV "fase" (BitVec.ofNat 3 (n >>> 4))
    |>.setBV "cuenta" (BitVec.ofNat 4 (n >>> 7))
    |>.setBV "armado" (BitVec.ofNat 8 (n >>> 11))

/-! ## La historia: tres conversaciones -/

/-- Los tres pedidos de la historia: en que tic se hace cada uno, el pedido y
    como se lo cuenta. -/
def historia : List (Nat × Pedido × String) := [
  (2, { pedir := true, leer := false, direccion := 0x50#7, dato := 0xA7#8 },
    "escribir 0xA7 en la direccion 0x50"),
  (84, { pedir := true, leer := true, direccion := 0x50#7, dato := 0#8 },
    "leer de la direccion 0x50"),
  (166, { pedir := true, leer := false, direccion := 0x21#7, dato := 0xFF#8 },
    "escribir 0xFF en la direccion 0x21") ]

def totalTics : Nat := 216

/-- Lo que se le pide al bus en el tic `i`. -/
def pedidoEn (i : Nat) : Pedido :=
  match historia.find? (·.1 == i) with
  | some (_, p, _) => p
  | none => nada

/-- Lo que tiene que pasar con cada pedido de la historia segun el modelo de
    cuatro renglones (`modelo`): el byte guardado antes, la respuesta y el
    byte guardado despues. No se simula nada. -/
def esperado : List (BitVec 8 × Respuesta × BitVec 8) := Id.run do
  let mut g := 0#8
  let mut out := []
  for (_, p, _) in historia do
    let (r, g') := modelo g p
    out := out ++ [(g, r, g')]
    g := g'
  return out

/-- Lo que tiene que haber en los dos cables en el tic `i` (reloj, dato),
    calculado con `relojEn` y `datoEn`, sin simular nada. -/
def cablesEsperados (i : Nat) : Bool × Bool := Id.run do
  let mut v := (true, true)
  for ((t, p, _), (g, _, _)) in historia.zip esperado do
    if t < i ∧ i ≤ t + duracion p then
      let k := i - t - 1
      v := (relojEn k, datoEn (mensajeDe p g) (duracion p) k)
  return v

/-- La letra que dice que parte de la conversacion hay en el cable de datos.
    Va en la primera de las cuatro columnas de cada parte, para la
    conversacion que se tomo en el tic `t` y dura `dur` tics: A = arranque,
    6 a 0 = los bits de la direccion, L = el sentido, R = respuesta,
    7 a 0 = los bits del dato, P = parada. El cable de datos cambia un tic
    despues de que baja el reloj; por eso cada parte empieza un tic despues
    que el lugar del controlador. -/
def letraDeLugar (t dur i : Nat) : Char :=
  if i ≤ t + 1 ∨ i > t + dur then ' '
  else
    let k := i - t - 1
    if (k - 1) % 4 != 0 then ' '
    else
      -- Si nadie contesto, despues de la respuesta viene la parada.
      let j0 := (k - 1) / 4
      let j := if dur == demoraSinRespuesta ∧ j0 == 10 then 19 else j0
      if j == 0 then 'A'
      else if j ≤ 7 then Char.ofNat (48 + 7 - j)
      else if j == 8 then 'L'
      else if j == 9 ∨ j == 18 then 'R'
      else if j ≤ 17 then Char.ofNat (48 + 17 - j)
      else 'P'

/-- La fila de letras para toda la historia. -/
def letraEn (i : Nat) : Char := Id.run do
  let mut c := ' '
  for (t, p, _) in historia do
    let l := letraDeLugar t (duracion p) i
    if l != ' ' then c := l
  return c

/-! ## Un analizador logico de juguete -/

/-- Mira los dos cables tic por tic, como un aparato de medicion enganchado al
    bus, y escribe lo que ve. No sabe nada de los circuitos: solo conoce las
    reglas de I2C.

    `S` es un arranque y `P` una parada. Cada byte va en hexadecimal, seguido
    de `a` si lo contestaron (el noveno bit vino en 0) o `n` si no (vino en 1). -/
def analizar (cables : List (Bool × Bool)) : String := Id.run do
  let mut sclAntes := true
  let mut sdaAntes := true
  let mut dentro := false
  let mut bits : List Bool := []
  let mut out := ""
  for (scl, sda) in cables do
    if sclAntes && scl then
      if sdaAntes && !sda then
        -- El dato baja con el reloj alto: arranque.
        out := out ++ (if out.isEmpty then "S" else " S")
        dentro := true
        bits := []
      else if !sdaAntes && sda then
        -- El dato sube con el reloj alto: parada.
        out := out ++ " P"
        dentro := false
        bits := []
    else if !sclAntes && scl && dentro then
      -- Sube el reloj: se lee un bit.
      bits := bits ++ [sda]
      if bits.length == 9 then
        let byte := (bits.take 8).foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0
        out := out ++ s!" {hex2 (BitVec.ofNat 8 byte)}" ++ (if bits.getD 8 true then "n" else "a")
        bits := []
    sclAntes := scl
    sdaAntes := sda
  return out

/-- Lo que tiene que escribir el analizador para un pedido, si el periferico
    tiene guardado `g`: el arranque, el primer byte (la direccion corrida un
    lugar, con el sentido abajo), y el resto si contestan. -/
def textoEsperado (p : Pedido) (g : BitVec 8) : String :=
  let cabeza := hex2 (p.direccion ++ unBit p.leer)
  if p.direccion == direccionPropia then
    if p.leer then s!"S {cabeza}a {hex2 g}n P" else s!"S {cabeza}a {hex2 p.dato}a P"
  else s!"S {cabeza}n P"

/-! ## El periferico roto, para el control negativo -/

/-- El mismo periferico con un error a proposito: despues de contestar a su
    direccion **no suelta el cable de datos**. Es un error conocido en I2C:
    el cable queda trabado en 0, y lo que el controlador quiere escribir no
    llega. -/
def perifericoRoto : HModule :=
  { periferico with
    rules := periferico.rules.map fun r =>
      if r.name == "empezar_a_recibir" then
        { r with updates := [
            .setReg "fase" (.bv 3) (.litBV (3#3)),
            .setReg "cuenta" (.bv 4) (.litBV (0#4)),
            .setReg "armado" (.bv 8) (.litBV (0#8)) ] }
      else r }

/-- El bus con el periferico roto adentro. -/
def disenioRoto : HDesign :=
  { top := "BusI2C", modules := [bus, controlador, perifericoRoto] }

/-- El bus roto escrito en un solo modulo, para Z3. -/
def busRotoPlano : HModule := aplanar disenioRoto.findModule bus "BusRoto"

/-- El mismo modulo con una sola de sus afirmaciones. Sirve para preguntarle a
    Z3 por esa sola, que le cuesta menos que todas juntas. -/
def conUnaSola (m : HModule) (nombre : String) : HModule :=
  { m with asserts := m.asserts.filter fun a => a.name == nombre }

/-- El bus en un solo modulo con una cosa mas que tiene que poder pasar: que
    termine una lectura contestada que devuelve un byte distinto de 0. El
    periferico se enciende con un 0 guardado, asi que para leer otra cosa
    alguien tuvo que escribirla antes. Es el control de la pregunta de 170
    tics: muestra que en ese plazo entran de verdad una escritura y una
    lectura. Los nombres son los del modulo plano (`u_c_...` es una salida del
    controlador). -/
def busPlanoQueLee : HModule :=
  { conUnaSola busPlano "se_lee_lo_escrito" with
    covers := [{
      name := "lee_algo_escrito"
      cond := .bAnd
        (.bAnd (.bAnd (.ref .bit "u_c_termino") (.ref .bit "u_c_contesto"))
          (.ref .bit "era_lectura"))
        (.bNot (.bvEq (.ref (.bv 8) "u_c_leido") (.litBV (0#8))))
      msg := "el bus llega a leer un byte que antes se escribio" }] }

/-- La primera linea de un texto. -/
def primeraLinea (s : String) : String := (s.splitOn "\n").headD ""

/-- Corre un diseno del bus con los pedidos `ps i`, `n` tics. -/
def correrBus (d : HDesign) (n : Nat) (ps : Nat → Pedido) : List HEnv :=
  runDesign d ((List.range n).map fun i => entradaBus (ps i))

/-! ## El periferico solo, contra otro controlador armado a mano -/

/-- Lo que pone en los cables la punta armada a mano, tic por tic: el reloj, y
    si suelta el cable de datos (`true`) o tira (`false`). -/
abbrev Mano := List (Bool × Bool)

def reposoM (n : Nat) : Mano := List.replicate n (true, true)

/-- Arranque: el dato baja con el reloj alto, y despues baja el reloj. -/
def arranqueM : Mano := [(true, true), (true, false), (false, false)]

/-- Un bit: `largo` tics con el reloj bajo y `largo` con el reloj alto. El
    dato se pone en el mismo tic en que baja el reloj. -/
def bitM (largo : Nat) (b : Bool) : Mano :=
  List.replicate largo (false, b) ++ List.replicate largo (true, b)

/-- Los 8 bits de un byte, primero el mas pesado. -/
def byteM (largo : Nat) (x : BitVec 8) : Mano :=
  (List.range 8).flatMap fun j => bitM largo (x.getLsbD (7 - j))

/-- Un lugar en que la mano suelta el cable: para que conteste el otro, o para
    leer lo que el otro manda. -/
def sueltaM (largo : Nat) : Mano := bitM largo true

/-- Parada: con el reloj alto, el dato sube. -/
def paradaM : Mano := [(false, false), (true, false), (true, true), (true, true)]

/-- Un arranque repetido, en medio de lo que sea: suelta el dato con el reloj
    bajo, sube el reloj y baja el dato. -/
def otroArranqueM : Mano := [(false, true), (true, true), (true, false), (false, false)]

/-- Corre el periferico solo contra la mano. Devuelve lo que hubo en los dos
    cables tic por tic (reloj, dato), en cuantos tics el periferico tiro del
    cable, y el byte que quedo guardado. -/
def contraMano (mano : Mano) : List (Bool × Bool) × Nat × BitVec 8 := Id.run do
  let mut st := initDesignState disenioPeriferico
  let mut cables := []
  let mut tirones := 0
  for (scl, sueltaMano) in mano do
    -- Lo que saca el periferico depende solo de sus registros, asi que se lo
    -- puede mirar antes de darle el tic.
    let sueltaP := (stepDesign disenioPeriferico st HEnv.empty).2.bits "sda_suelta"
    let sda := sueltaMano && sueltaP
    st := (stepDesign disenioPeriferico st ((HEnv.empty.setBit "scl" scl).setBit "sda_in" sda)).1
    cables := cables ++ [(scl, sda)]
    if !sueltaP then tirones := tirones + 1
  let guardado := (stepDesign disenioPeriferico st HEnv.empty).2.bvs 8 "guardado"
  return (cables, tirones, guardado)

def generarI2C : IO UInt32 := do
  IO.println "== S1. Chequeo estatico (Check.checkDesign) =="
  for (nombre, d) in [("el controlador (ControladorI2C)", disenioControlador),
                      ("el periferico (PerifericoI2C)", disenioPeriferico),
                      ("el bus completo (BusI2C)", disenioBus)] do
    match Check.checkDesign d with
    | .ok () => IO.println s!"  bien: {nombre} pasa el chequeador"
    | .error e => IO.println s!"  FALLO en {nombre}: {e}"; return 1
  IO.println "  Tres cajas mal armadas a proposito. El chequeador las tiene que rechazar:"
  for (nombre, d) in [
      ("un nombre mal escrito en el cable de datos",
        ({ top := "BusI2C", modules := [busMalEscrito, controlador, periferico] } : HDesign)),
      ("el reloj del periferico sin conectar",
        { top := "BusI2C", modules := [busSinReloj, controlador, periferico] }),
      ("un periferico que contesta en el mismo tic en que mira el cable (un lazo)",
        { top := "BusI2C", modules := [bus, controlador, perifericoApurado] })] do
    match Check.checkDesign d with
    | .ok () => IO.println s!"  FALLO: el chequeador acepto la caja con {nombre}"; return 1
    | .error e =>
      IO.println s!"  bien: rechaza {nombre}."
      IO.println s!"        Dice: {e}"

  IO.println "== S2. Reglas =="
  for m in [controlador, periferico, bus] do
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
  let choquesC := choques controlador 2048 casoControlador
  let choquesP := choques periferico 524288 casoPeriferico
  if choquesC != 0 || choquesP != 0 then
    IO.println "  FALLO: hay casos con dos reglas que valen a la vez y escriben el mismo"
    IO.println s!"         registro: {choquesC} en el controlador, {choquesP} en el periferico"
    return 1
  IO.println "  bien: aca eso no pasa nunca. Probados todos los casos de lo que miran las"
  IO.println "  guardas (2048 en el controlador, 524288 en el periferico): nunca valen a"
  IO.println "  la vez dos reglas que escriban el mismo registro."

  IO.println s!"== S3. Simulacion en Lean (runDesign): tres conversaciones, {totalTics} tics =="
  IO.println "  La historia:"
  for (t, _, que) in historia do
    IO.println s!"    en el tic {alinear t 3} se pide {que}"
  IO.println "  En la direccion 0x50 esta el periferico. En la 0x21 no hay nadie."
  let salidas := correrBus disenioBus totalTics pedidoEn
  let sal (i : Nat) : HEnv := salidas.getD i HEnv.empty
  let listo (i : Nat) : Bool := (sal i).bits "listo"
  let termino (i : Nat) : Bool := (sal i).bits "termino"
  let contesto (i : Nat) : Bool := (sal i).bits "contesto"
  let leido (i : Nat) : BitVec 8 := (sal i).bvs 8 "leido"
  let scl (i : Nat) : Bool := (sal i).bits "scl"
  let sda (i : Nat) : Bool := (sal i).bits "sda"
  let sueltaC (i : Nat) : Bool := (sal i).bits "suelta_c"
  let sueltaP (i : Nat) : Bool := (sal i).bits "suelta_p"
  let guardado (i : Nat) : BitVec 8 := (sal i).bvs 8 "guardado"
  -- Quien tira del cable de datos a 0: el controlador (c), el periferico (p),
  -- nadie (-) o los dos (X: en este bus no pasa nunca, y mas abajo se comprueba).
  let tira (i : Nat) : Char :=
    match sueltaC i, sueltaP i with
    | false, false => 'X'
    | false, true => 'c'
    | true, false => 'p'
    | true, true => '-'
  let filas : List (String × (Nat → Char)) := [
    ("parte", letraEn), ("scl", fun i => marca (scl i)), ("sda", fun i => marca (sda i)),
    ("tira", tira)]
  IO.println ""
  IO.println "  Los dibujos: una columna por tic. En scl y sda, '#' = 1 y '.' = 0."
  IO.println "    parte  que se esta diciendo. Cada letra vale para su columna y las"
  IO.println "           tres que siguen: A = arranque, 6 a 0 = los bits de la"
  IO.println "           direccion, L = el sentido (0 escribir, 1 leer), R = respuesta,"
  IO.println "           7 a 0 = los bits del dato, P = parada"
  IO.println "    scl    el cable de reloj"
  IO.println "    sda    el cable de datos. Se lo lee con el reloj en '#'"
  IO.println "    tira   quien tira del cable de datos a 0: c = el controlador,"
  IO.println "           p = el periferico, - = nadie (ahi sda queda en '#')"
  IO.println ""
  IO.println "  a) La escritura, primera mitad: el arranque, la direccion 0x50 (en bits,"
  IO.println "     1010000), el sentido (0 = escribir) y la respuesta del periferico."
  dibujar 0 47 filas
  IO.println ""
  IO.println "  b) La escritura, segunda mitad: el dato 0xA7 (10100111), la segunda"
  IO.println "     respuesta y la parada. Al final empieza la lectura."
  dibujar 42 89 filas
  IO.println ""
  IO.println "  c) La lectura, segunda mitad: ahora el dato lo pone el periferico (mirar"
  IO.println "     la fila tira). Despues, el controlador no tira en la respuesta: es su"
  IO.println "     forma de avisar que no quiere mas."
  dibujar 120 167 filas
  IO.println ""
  IO.println "  d) El llamado a la direccion 0x21 (0100001), donde no hay nadie: en la"
  IO.println "     respuesta el cable queda en 1 y el controlador corta con la parada."
  dibujar 165 213 filas
  IO.println ""

  let tics := List.range totalTics
  let tomaReal := tics.filter fun i => (pedidoEn i).pedir && listo i
  let terminaReal := tics.filter termino
  IO.println "  Las tres conversaciones:"
  IO.println "    que se pide                          lo toma  avisa  contesto  leido  guardado"
  for (((_, p, que), t), f) in (historia.zip tomaReal).zip terminaReal do
    let lei := if p.leer && contesto f then s!"0x{hex2 (leido f)}" else "  - "
    IO.println (s!"    {rellenar que 36}  {alinear t 4}   {alinear f 4}     {siNo (contesto f)}" ++
      s!"     {lei}    0x{hex2 (guardado (f + 1))}")
  let tomaEsperada := historia.map (·.1)
  let terminaEsperada := historia.map fun (t, p, _) => t + duracion p
  if tomaReal != tomaEsperada then
    IO.println s!"  FALLO: el controlador tomo en {tomaReal}, se esperaba {tomaEsperada}"; return 1
  IO.println s!"  bien: el controlador tomo los pedidos en los tics esperados, {tomaEsperada}"
  if terminaReal != terminaEsperada then
    IO.println s!"  FALLO: el controlador aviso en {terminaReal}, no en {terminaEsperada}"; return 1
  IO.println s!"  bien: aviso que termino 80, 80 y 44 tics despues, {terminaEsperada}"
  for ((f, (_, r, g)), (_, p, que)) in (terminaReal.zip esperado).zip historia do
    let bien := contesto f == r.contesto && (!(p.leer && r.contesto) || leido f == r.leido) &&
      guardado (f + 1) == g
    if !bien then
      IO.println s!"  FALLO: '{que}' no dio lo que dice el modelo"; return 1
  IO.println "  bien: lo que contesto, lo que leyo y lo que quedo guardado es lo que dice"
  IO.println "        el modelo de cuatro renglones (una variable de un byte)"
  let cablesMal := tics.filter fun i => (scl i, sda i) != cablesEsperados i
  if !cablesMal.isEmpty then
    IO.println s!"  FALLO: los cables no coinciden con lo esperado en los tics {cablesMal}"
    return 1
  IO.println s!"  bien: en los {totalTics} tics los dos cables coinciden con lo calculado aparte"
  IO.println "        (relojEn y datoEn, las funciones de las que hablan los teoremas)"
  let dosTiran := tics.filter fun i => !sueltaC i && !sueltaP i
  if !dosTiran.isEmpty then
    IO.println s!"  FALLO: las dos puntas tiran a la vez en los tics {dosTiran}"; return 1
  IO.println "  bien: en ningun tic las dos puntas tiran del cable de datos a la vez"
  -- Una segunda opinion: un analizador que solo mira los dos cables.
  let visto := analizar (tics.map fun i => (scl i, sda i))
  let textos := (historia.zip esperado).map fun ((_, p, _), (g, _, _)) => textoEsperado p g
  IO.println s!"  Lo que ve un analizador logico enganchado a los dos cables:"
  IO.println s!"        {visto}"
  IO.println "        (S = arranque, P = parada, a = contestaron, n = no contestaron;"
  IO.println "         el primer byte de cada conversacion es la direccion corrida un"
  IO.println "         lugar, con el sentido abajo: 0x50 escribir = A0, 0x50 leer = A1)"
  if visto != " ".intercalate textos then
    IO.println s!"  FALLO: se esperaba {" ".intercalate textos}"; return 1
  IO.println "  bien: es lo que manda I2C para esos tres pedidos"
  -- Las reglas en Lean puro tienen que dar lo mismo que el circuito.
  let distintos := tics.filter fun i =>
    let s := correr pedidoEn i
    Controlador.listo s.c != listo i || Controlador.termino s.c != termino i ||
      s.c.contesto != contesto i || s.c.entrante != leido i || sclDe s != scl i ||
      sdaDe s != sda i || s.c.sda != sueltaC i || s.p.sda != sueltaP i ||
      s.p.guardado != guardado i
  if !distintos.isEmpty then
    IO.println s!"  FALLO: las reglas y el circuito difieren en los tics {distintos}"; return 1
  IO.println s!"  bien: las reglas de Lean puro y el circuito dan lo mismo en los {totalTics} tics"
  -- El bus escrito en un solo modulo (el que revisa Z3) tiene que dar lo mismo.
  match Check.checkDesign disenioPlano with
  | .ok () => pure ()
  | .error e =>
    IO.println s!"  FALLO: el bus en un solo modulo no pasa el chequeador: {e}"; return 1
  let salidasPlano := correrBus disenioPlano totalTics pedidoEn
  let nombresBit := ["listo", "termino", "contesto", "scl", "sda", "suelta_c", "suelta_p"]
  let iguales (a b : HEnv) : Bool :=
    nombresBit.all (fun n => a.bits n == b.bits n) && a.bvs 8 "leido" == b.bvs 8 "leido" &&
      a.bvs 8 "guardado" == b.bvs 8 "guardado"
  let distintosPlano := tics.filter fun i => !iguales (sal i) (salidasPlano.getD i HEnv.empty)
  if !distintosPlano.isEmpty then
    IO.println s!"  FALLO: el bus en un solo modulo difiere en los tics {distintosPlano}"; return 1
  IO.println s!"  bien: el bus escrito en un solo modulo (BusPlano, el que va a revisar Z3) pasa"
  IO.println s!"        el chequeador y da las mismas 9 salidas que la caja en los {totalTics} tics"

  IO.println "== S4. Los 256 bytes y las 128 direcciones, por el bus completo =="
  -- Cada byte: se lo escribe en el tic 1 y se lo lee en el tic 83.
  let escribirYLeer (b : BitVec 8) (i : Nat) : Pedido :=
    if i == 1 then { pedir := true, leer := false, direccion := direccionPropia, dato := b }
    else if i == 83 then { pedir := true, leer := true, direccion := direccionPropia, dato := 0#8 }
    else nada
  let mut bien := 0
  let mut bienPlano := 0
  for n in List.range 256 do
    let b := BitVec.ofNat 8 n
    let outs := correrBus disenioBus 166 (escribirYLeer b)
    let o (i : Nat) : HEnv := outs.getD i HEnv.empty
    let avisos := (List.range 166).filter fun i => (o i).bits "termino"
    if avisos == [81, 163] && (o 81).bits "contesto" && (o 163).bits "contesto" &&
        (o 163).bvs 8 "leido" == b && (o 165).bvs 8 "guardado" == b then
      bien := bien + 1
    -- El bus en un solo modulo, con los mismos pedidos.
    let outsPlano := correrBus disenioPlano 166 (escribirYLeer b)
    if (List.range 166).all fun i => iguales (o i) (outsPlano.getD i HEnv.empty) then
      bienPlano := bienPlano + 1
  if bien != 256 then
    IO.println s!"  FALLO: solo {bien} de 256 bytes volvieron bien"; return 1
  IO.println "  bien: 256 de 256. Cada byte, escrito en el tic 1 y leido en el tic 83,"
  IO.println "        vuelve igual en el tic 163. El controlador no avisa en ningun otro tic"
  IO.println "        que el 81 y el 163."
  if bienPlano != 256 then
    IO.println s!"  FALLO: el bus en un solo modulo dio lo mismo solo en {bienPlano} de 256"
    return 1
  IO.println "  bien: en las 256 corridas el bus escrito en un solo modulo da lo mismo que"
  IO.println "        la caja, tic por tic (166 tics cada una)."
  -- Cada direccion: se le escribe 0x3C.
  let mut contestaron : List Nat := []
  let mut bienDir := 0
  for n in List.range 128 do
    let a := BitVec.ofNat 7 n
    let outs := correrBus disenioBus 86 fun i =>
      if i == 1 then { pedir := true, leer := false, direccion := a, dato := 0x3C#8 } else nada
    let o (i : Nat) : HEnv := outs.getD i HEnv.empty
    let avisos := (List.range 86).filter fun i => (o i).bits "termino"
    let esperadoAviso := if a == direccionPropia then [81] else [45]
    let contesta := avisos.any fun i => (o i).bits "contesto"
    if contesta then contestaron := contestaron ++ [n]
    if avisos == esperadoAviso && contesta == (a == direccionPropia) &&
        (o 85).bvs 8 "guardado" == (if a == direccionPropia then 0x3C#8 else 0#8) then
      bienDir := bienDir + 1
  if bienDir != 128 || contestaron != [0x50] then
    IO.println s!"  FALLO: direcciones bien {bienDir} de 128; contestaron {contestaron}"; return 1
  IO.println "  bien: de las 128 direcciones posibles, el periferico contesta en una sola,"
  IO.println "        la 0x50 (80). En las otras 127 nadie contesta, el controlador corta a"
  IO.println "        los 44 tics y el byte guardado no cambia."
  -- El periferico roto, para ver que la comparacion detecta un error.
  let outsRoto := correrBus disenioRoto 86 fun i =>
    if i == 1 then { pedir := true, leer := false, direccion := direccionPropia, dato := 0xA7#8 }
    else nada
  let oR (i : Nat) : HEnv := outsRoto.getD i HEnv.empty
  let choquesRoto := (List.range 86).filter fun i =>
    !(oR i).bits "suelta_c" && !(oR i).bits "suelta_p"
  IO.println "  control: con el periferico roto (no suelta el cable despues de contestar), se"
  IO.println (s!"        escribe 0xA7 y queda guardado 0x{hex2 ((oR 85).bvs 8 "guardado")}. " ++
    s!"Las dos puntas tiran a la vez en {choquesRoto.length} tics.")
  if (oR 85).bvs 8 "guardado" == 0xA7#8 || choquesRoto.isEmpty then
    IO.println "  FALLO: el periferico roto no se nota"; return 1

  IO.println "== S5. El periferico solo, contra otro controlador armado a mano =="
  IO.println "  Aca no esta nuestro controlador. Los dos cables los maneja una senal"
  IO.println "  escrita a mano, con otro ritmo: cambia el dato en el mismo tic en que baja"
  IO.println "  el reloj, y hace cosas que nuestro controlador nunca hace."
  -- Cuantos tics dura cada mitad de un bit (reloj bajo, reloj alto). Con 2,
  -- un bit dura 4 tics, como en nuestro controlador.
  let normal := 2
  -- a) Una conversacion cortada y despues una escritura buena.
  let manoA := reposoM 2 ++ arranqueM ++ bitM normal true ++ bitM normal false ++
    bitM normal true ++ bitM normal false ++ paradaM ++ reposoM 2 ++ arranqueM ++
    byteM normal 0xA0#8 ++ sueltaM normal ++ byteM normal 0x3C#8 ++ sueltaM normal ++
    paradaM ++ reposoM 2
  let (cablesA, _, guardadoA) := contraMano manoA
  IO.println s!"  a) Una conversacion cortada por la mitad (arranque, 4 bits y parada) y"
  IO.println s!"     despues una escritura buena de 0x3C. El analizador ve: {analizar cablesA}"
  if analizar cablesA != "S P S A0a 3Ca P" || guardadoA != 0x3C#8 then
    IO.println "  FALLO: se esperaba 'S P S A0a 3Ca P' y 0x3C guardado"; return 1
  IO.println "     bien: la cortada no produce nada y la buena queda guardada (0x3C)"
  -- b) Un arranque repetido en medio de un dato.
  let manoB := reposoM 2 ++ arranqueM ++ byteM normal 0xA0#8 ++ sueltaM normal ++
    bitM normal false ++ bitM normal false ++ bitM normal false ++ bitM normal true ++
    bitM normal false ++ otroArranqueM ++ byteM normal 0xA0#8 ++ sueltaM normal ++
    byteM normal 0x5A#8 ++ sueltaM normal ++ paradaM ++ reposoM 2
  let (cablesB, _, guardadoB) := contraMano manoB
  IO.println s!"  b) Un arranque nuevo en medio de un dato, sin parada antes. El analizador"
  IO.println s!"     ve: {analizar cablesB}"
  if analizar cablesB != "S A0a S A0a 5Aa P" || guardadoB != 0x5A#8 then
    IO.println "  FALLO: se esperaba 'S A0a S A0a 5Aa P' y 0x5A guardado"; return 1
  IO.println "     bien: descarta el dato que venia a medias y guarda el de la segunda (0x5A)"
  -- c) Un controlador tres veces mas lento: escribe y despues lee.
  let lento := 6
  let manoC := reposoM 2 ++ arranqueM ++ byteM lento 0xA0#8 ++ sueltaM lento ++
    byteM lento 0x99#8 ++ sueltaM lento ++ paradaM ++ reposoM 3 ++ arranqueM ++
    byteM lento 0xA1#8 ++ sueltaM lento ++
    (List.range 8).flatMap (fun _ => sueltaM lento) ++ sueltaM lento ++ paradaM ++ reposoM 2
  let (cablesC, _, guardadoC) := contraMano manoC
  IO.println s!"  c) Un controlador tres veces mas lento (12 tics por bit en vez de 4)"
  IO.println s!"     escribe 0x99 y despues lo lee. El analizador ve: {analizar cablesC}"
  if analizar cablesC != "S A0a 99a P S A1a 99n P" || guardadoC != 0x99#8 then
    IO.println "  FALLO: se esperaba 'S A0a 99a P S A1a 99n P' y 0x99 guardado"; return 1
  IO.println "     bien: anda igual. El periferico no cuenta tics: sigue al cable de reloj."
  -- d) Lo llaman por otra direccion: no tiene que tocar el cable.
  let manoD := reposoM 2 ++ arranqueM ++ byteM normal 0x42#8 ++ sueltaM normal ++
    byteM normal 0xFF#8 ++ sueltaM normal ++ paradaM ++ reposoM 2
  let (cablesD, tironesD, guardadoD) := contraMano manoD
  IO.println s!"  d) Una escritura de 0xFF a otra direccion (0x21). El analizador ve:"
  IO.println s!"     {analizar cablesD}"
  if analizar cablesD != "S 42n FFn P" || tironesD != 0 || guardadoD != 0#8 then
    IO.println "  FALLO: se esperaba 'S 42n FFn P', ningun tiron y nada guardado"; return 1
  IO.println "     bien: no tira del cable en ningun tic y no guarda nada"

  IO.println "== S6. Archivos generados =="
  let dir : System.FilePath := "salida"
  IO.FS.createDirAll dir
  let entradas := tics.map fun i => entradaBus (pedidoEn i)
  escribir (dir / "BusI2C.sv") (Backend.Verilog.emitDesign disenioBus)
  escribir (dir / "BusI2C.fir") (Backend.FIRRTL.emitDesign disenioBus)
  escribir (dir / "BusI2C.vcd") (Sim.VCD.dumpVCD disenioBus entradas)
  -- La traza de Lean, para compararla despues con el Verilog simulado. Cada
  -- linea: pedir leer direccion dato | listo termino contesto leido scl sda
  -- suelta_c suelta_p guardado.
  let bit (b : Bool) : String := if b then "1" else "0"
  let mut traza := ""
  for i in tics do
    let p := pedidoEn i
    traza := traza ++ s!"{bit p.pedir} {bit p.leer} {hexDir p.direccion} {hex2 p.dato} " ++
      s!"{bit (listo i)} {bit (termino i)} {bit (contesto i)} {hex2 (leido i)} " ++
      s!"{bit (scl i)} {bit (sda i)} {bit (sueltaC i)} {bit (sueltaP i)} {hex2 (guardado i)}\n"
  escribir (dir / "traza_lean.txt") traza
  -- Pedidos para Z3. Cada circuito solo, con sus afirmaciones: hasta cierto
  -- tic (bmc) y el paso de induccion, que las extiende a "para siempre".
  escribirSMT (dir / "ControladorI2C_bmc.smt2") (Backend.SMT2.emitBMC controlador 50)
  escribirSMT (dir / "ControladorI2C_induccion.smt2")
    (Backend.SMT2.emitKInductionStep controlador 1)
  escribirSMT (dir / "ControladorI2C_termina.smt2")
    (Backend.SMT2.emitCoverBMC controlador "termina" 46)
  escribirSMT (dir / "PerifericoI2C_bmc.smt2") (Backend.SMT2.emitBMC periferico 40)
  escribirSMT (dir / "PerifericoI2C_induccion.smt2")
    (Backend.SMT2.emitKInductionStep periferico 1)
  escribirSMT (dir / "PerifericoI2C_guarda.smt2")
    (Backend.SMT2.emitCoverBMC periferico "guarda_un_dato" 40)
  -- El bus completo. Primero, lo que pasa al pedirle a lambda-hdl el pedido
  -- para la caja con sus dos piezas.
  let pedidoCaja := Backend.SMT2.emitDesignBMC disenioBus 3
  if (primeraLinea pedidoCaja).startsWith "; ERROR" then
    IO.println "  observado: lambda-hdl no arma el pedido para Z3 de la caja con sus dos piezas"
    IO.println "        (emitDesignBMC). Ordena las piezas enteras y, como cada una necesita"
    IO.println "        lo que saca la otra, lo toma por un lazo. Su respuesta:"
    IO.println s!"        {primeraLinea pedidoCaja}"
    IO.println "        Por eso los pedidos del bus completo se arman con el bus escrito en"
    IO.println "        un solo modulo (BusPlano), que en S3 y S4 dio lo mismo que la caja."
    IO.println "        No hay tal lazo: lo que saca cada punta depende solo de sus"
    IO.println "        registros. El chequeador (S1), el simulador y los generadores de"
    IO.println "        Verilog y FIRRTL de lambda-hdl aceptan la misma caja."
  else
    IO.println "  observado: esta version de lambda-hdl SI arma el pedido de la caja con sus"
    IO.println "        dos piezas (emitDesignBMC). Igual se usa el bus en un solo modulo."
  -- Los otros cinco generadores de lambda-hdl para disenos con piezas adentro.
  let pedidoExiste := Backend.SMT2.emitDesignCoverBMC disenioBus "termina_una_lectura" 3
  let otros : List (String × String) := [
    ("emitDesignKInductionStep", Backend.SMT2.emitDesignKInductionStep disenioBus 1),
    ("emitDesignCoverBMC", pedidoExiste),
    ("emitDesignTraceEquivCheck",
      Backend.SMT2.emitDesignTraceEquivCheck disenioBus (entradas.take 2) (salidas.take 2)),
    ("emitCompositionalBMC", Backend.SMT2.emitCompositionalBMC disenioBus 3),
    ("emitCompositionalKInduction", Backend.SMT2.emitCompositionalKInduction disenioBus 1)]
  IO.println "  observado: los otros cinco generadores de lambda-hdl para disenos con piezas"
  IO.println "        adentro tampoco arman el pedido de la caja. Lo que responde cada uno:"
  for (nombre, pedido) in otros do
    let linea := primeraLinea pedido
    if linea == primeraLinea pedidoCaja then
      IO.println s!"          {nombre}: el mismo error"
    else if linea.startsWith "; ERROR" then
      IO.println s!"          {nombre}:"
      IO.println s!"            {linea}"
    else
      IO.println s!"          {nombre}: SI arma el pedido"
  -- Un detalle de ese rechazo, para la revision de lambda-hdl. El pedido
  -- rechazado se guarda tal cual, para pasarselo a Z3 despues y ver que
  -- responde. Es el unico archivo de salida/ que trae "; ERROR": los demas
  -- pasan por `escribirSMT`, que no deja escribir uno asi.
  if (primeraLinea pedidoExiste).startsWith "; ERROR" &&
      (pedidoExiste.splitOn "(assert true)").length > 1 then
    IO.println "  observado: el pedido rechazado queda reducido a '(assert true)', y a eso Z3"
    IO.println "        responde 'sat'. En un pedido de \"nunca pasa\", 'sat' es una alarma: esta"
    IO.println "        bien. Pero emitDesignCoverBMC arma pedidos de \"existe un caso\", donde"
    IO.println "        'sat' es la respuesta buena: mirando solo a Z3 parece que el caso se"
    IO.println "        alcanza. Su comentario dice que al rechazar da 'unsat'."
    IO.println "        Ese pedido rechazado se guarda tal cual, para pasarselo a Z3 y ver"
    IO.println "        la respuesta. Es el unico archivo de salida/ que trae '; ERROR'."
    escribir (dir / "BusI2C_rechazado.smt2") pedidoExiste
  -- El pedido que compara el modulo plano, tal como lo ve Z3, contra lo que
  -- dio la caja en la simulacion de Lean. Si Z3 responde `unsat`, no hay
  -- ninguna diferencia en los 216 tics.
  escribirSMT (dir / "BusPlano_traza.smt2")
    (Backend.SMT2.emitTraceEquivCheck busPlano entradas salidas)
  -- Las diez afirmaciones juntas ("habla uno solo", "se lee lo escrito" y las
  -- ocho de las dos puntas), en 90 tics: entra una conversacion entera.
  escribirSMT (dir / "BusPlano_bmc.smt2") (Backend.SMT2.emitBMC busPlano 90)
  -- "Se lee lo escrito" sola, en 170 tics: entran una escritura y una lectura
  -- seguidas. Con las diez juntas, a 170 tics Z3 tarda unos minutos.
  escribirSMT (dir / "BusPlano_se_lee.smt2")
    (Backend.SMT2.emitBMC (conUnaSola busPlano "se_lee_lo_escrito") 170)
  -- El control de esa pregunta: en 170 tics el bus llega a leer un byte
  -- distinto de 0, o sea, uno que se escribio antes. Z3 tiene que dar `sat`.
  match Check.checkDesign { top := "BusPlano", modules := [busPlanoQueLee] } with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"el modulo del control no pasa el chequeador: {e}"
  escribirSMT (dir / "BusPlano_lee_escrito.smt2")
    (Backend.SMT2.emitCoverBMC busPlanoQueLee "lee_algo_escrito" 170)
  escribirSMT (dir / "BusPlano_lectura.smt2")
    (Backend.SMT2.emitCoverBMC busPlano "termina_una_lectura" 84)
  -- Control negativo: el mismo pedido para el bus con el periferico roto. Z3
  -- tiene que encontrar el error; si no lo encuentra, el chequeo no sirve.
  escribirSMT (dir / "BusRoto_bmc.smt2") (Backend.SMT2.emitBMC busRotoPlano 60)
  -- El paso de induccion para el bus. Z3 responde `sat`: la induccion de un
  -- paso no alcanza para el bus completo. Para siempre lo demuestra Lean.
  escribirSMT (dir / "BusPlano_induccion.smt2")
    (Backend.SMT2.emitKInductionStep busPlano 1)
  return 0

def main : IO UInt32 := generarI2C
