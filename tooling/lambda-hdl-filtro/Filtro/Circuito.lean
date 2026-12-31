import Filtro.Mediana
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check
import LambdaHDL.Core.Pipeline
import LambdaHDL.Core.AutoPipeline

/-!
# El filtro, como circuito: la version simple y la version en etapas

Los dos circuitos tienen lo mismo por fuera: una entrada `dato`, de 8 bits
(una lectura por tic), y una salida `salida`, de 8 bits.

Los dos empiezan igual: **la ventana**, tres registros (`m0`, `m1`, `m2`) con
las tres ultimas lecturas.

**El filtro simple** hace las tres comparaciones de la mediana una detras de
la otra, dentro de un mismo tic, y guarda el resultado en `sal`. Es facil de
leer. Pero el tic no puede durar menos que lo que tardan las tres
comparaciones en fila: eso le pone un techo a la velocidad del reloj.

**El filtro en etapas** es el mismo calculo, partido en tres tics, con una
comparacion por tic. Entre una etapa y la siguiente hay registros que guardan
lo que se lleva calculado. Ahora en un tic hay que esperar una sola
comparacion: el reloj puede ir mas rapido. El precio: mas registros, y la
respuesta sale 2 tics despues.

Lo delicado de partir en etapas: los valores que no se usan en una etapa
tienen que **esperar** un tic en un registro, para llegar a la etapa
siguiente junto con los demas. Si uno no espera, se mezclan lecturas de tics
distintos. Para esas esperas se usa una pieza de lambda-hdl que no habiamos
usado: `Pipeline.delayMatch`.

Tambien esta el calculo de la mediana solo, sin memoria (`nucleo`), para
darselo a otra pieza nueva de lambda-hdl, `AutoPipeline.autoPipelineModule`,
que decide sola donde van los registros.
-/

namespace Filtro

open LambdaHDL LambdaHDL.Builder
open scoped LambdaHDL.HExpr

/-- "La menor de dos", como piezas de circuito: un comparador (`bvUlt`, menor
    sin signo) y un selector (`mux`). -/
def eMenor (a b : HExpr (.bv 8)) : HExpr (.bv 8) := .mux (.bvUlt a b) a b

/-- "La mayor de dos": el mismo comparador, con el selector al reves. -/
def eMayor (a b : HExpr (.bv 8)) : HExpr (.bv 8) := .mux (.bvUlt a b) b a

/-- Los tres registros de la ventana, para leerlos. -/
structure Ventana where
  m0 : HExpr (.bv 8)
  m1 : HExpr (.bv 8)
  m2 : HExpr (.bv 8)

/-- **La ventana.** En cada tic entra la lectura nueva en `m0`, y las otras
    dos se corren un lugar. Es igual en todos los filtros. -/
def laVentana (dato : HExpr (.bv 8)) : ModuleM Ventana := do
  let m0 ← reg (ty := .bv 8) "m0" (0#8)
  let m1 ← reg (ty := .bv 8) "m1" (0#8)
  let m2 ← reg (ty := .bv 8) "m2" (0#8)
  alwaysRule "correr_ventana" do
    m0 <== dato
    m1 <== m0.val
    m2 <== m1.val
  return { m0 := m0.val, m1 := m1.val, m2 := m2.val }

/-- **El filtro simple.** Las tres comparaciones de la mediana, en fila,
    dentro de un mismo tic. Con `espera` en 0 es el filtro simple tal cual.
    Con `espera` en 2 la salida se demora 2 tics mas: sirve para compararlo
    tic a tic con el filtro en etapas. -/
def cuerpoSimple (espera : Nat) : ModuleM Unit := do
  let dato ← inputBV "dato" 8
  let v ← laVentana dato
  let sal ← reg (ty := .bv 8) "sal" (0#8)
  alwaysRule "calcular" do
    sal <== eMayor (eMenor v.m0 v.m1) (eMenor (eMayor v.m0 v.m1) v.m2)
  let salida ← Pipeline.delayMatch "espera_sal" espera sal.val
  output "salida" salida

/-- **El filtro en etapas.** El mismo calculo, una comparacion por tic.

    `esperaDeLaTercera` dice cuantos tics espera la tercera lectura mientras
    se ordenan las otras dos. Lo correcto es 1. Con 0 queda el filtro roto a
    proposito: la tercera lectura llega a la etapa 2 un tic antes que las
    otras, y se mezclan lecturas de tics distintos. -/
def cuerpoEnEtapas (esperaDeLaTercera : Nat) : ModuleM Unit := do
  let dato ← inputBV "dato" 8
  let v ← laVentana dato
  -- Etapa 1: ordenar las dos primeras. La tercera espera.
  let lo1 ← reg (ty := .bv 8) "lo1" (0#8)
  let hi1 ← reg (ty := .bv 8) "hi1" (0#8)
  alwaysRule "etapa1" do
    lo1 <== eMenor v.m0 v.m1
    hi1 <== eMayor v.m0 v.m1
  let c1 ← Pipeline.delayMatch "espera_c" esperaDeLaTercera v.m2
  -- Etapa 2: la menor entre la mayor de la etapa 1 y la tercera.
  -- La menor de la etapa 1 espera.
  let mid2 ← reg (ty := .bv 8) "mid2" (0#8)
  alwaysRule "etapa2" do
    mid2 <== eMenor hi1.val c1
  let lo2 ← Pipeline.delayMatch "espera_lo" 1 lo1.val
  -- Etapa 3: la mayor entre las dos que quedaron. Es la mediana.
  let sal ← reg (ty := .bv 8) "sal" (0#8)
  alwaysRule "etapa3" do
    sal <== eMayor lo2 mid2.val
  output "salida" sal.val

/-- El filtro simple: lo que se escribe primero, sin pensar en la velocidad. -/
def filtroSimple : HModule := buildModule "FiltroSimple" (cuerpoSimple 0)

/-- El filtro simple con la salida demorada 2 tics. Solo para comparar. -/
def filtroSimpleConEspera : HModule := buildModule "FiltroSimpleConEspera" (cuerpoSimple 2)

/-- **El filtro en etapas**: el refactor para ganar velocidad. -/
def filtroEnEtapas : HModule := buildModule "FiltroEnEtapas" (cuerpoEnEtapas 1)

/-- El filtro en etapas, roto a proposito: la tercera lectura no espera. -/
def filtroRoto : HModule := buildModule "FiltroRoto" (cuerpoEnEtapas 0)

/-- **El calculo de la mediana solo, sin memoria**: tres entradas, cuatro
    cables internos y una salida. Es lo que se le da a la pieza automatica de
    lambda-hdl para que ponga los registros. -/
def nucleo : HModule := buildModule "NucleoMediana" do
  let a ← inputBV "a" 8
  let b ← inputBV "b" 8
  let c ← inputBV "c" 8
  let lo ← wire "lo" (eMenor a b)
  let hi ← wire "hi" (eMayor a b)
  let mid ← wire "mid" (eMenor hi c)
  let med ← wire "med" (eMayor lo mid)
  output "mediana" med

/-- Cuanta profundidad se le deja a cada etapa cuando lambda-hdl parte solo
    el calculo. Con la cuenta de lambda-hdl, una comparacion de 8 bits con su
    selector mide 2. Con 3 entra una sola por etapa. -/
def profundidadPorEtapa : Nat := 3

/-- **Lo que arma lambda-hdl solo**: el calculo partido en etapas, y cuantos
    tics de demora le quedaron. -/
def nucleoPartido : HModule × Nat :=
  AutoPipeline.autoPipelineModule profundidadPorEtapa nucleo

/-- **El filtro armado con la pieza automatica**: la misma ventana, adentro
    el calculo que partio lambda-hdl solo, y el registro `sal` al final. Por
    fuera es igual a los otros filtros. -/
def filtroAutomatico : HModule := buildModule "FiltroAutomatico" do
  let dato ← inputBV "dato" 8
  let v ← laVentana dato
  let n ← submod "nucleo" nucleoPartido.1
    [SubInputWire.bind nucleoPartido.1 "a" v.m0,
     SubInputWire.bind nucleoPartido.1 "b" v.m1,
     SubInputWire.bind nucleoPartido.1 "c" v.m2]
  let sal ← reg (ty := .bv 8) "sal" (0#8)
  alwaysRule "guardar" do
    sal <== n.outChecked nucleoPartido.1 "mediana" (.bv 8)
  output "salida" sal.val

/-- Un circuito, envuelto como diseno completo (un solo modulo). -/
def disenioDe (m : HModule) : HDesign := { top := m.name, modules := [m] }

/-- El filtro automatico tiene dos modulos: el filtro y, adentro, el calculo
    partido. -/
def disenioAutomatico : HDesign :=
  { top := "FiltroAutomatico", modules := [filtroAutomatico, nucleoPartido.1] }

/-! ## Circuitos de comparacion, para preguntarle a Z3

Cada uno lleva adentro dos filtros enteros, con la misma entrada, y una
afirmacion: "en todos los tics sacan lo mismo". No son parte del filtro: son
la pregunta.
-/

/-- **La comparacion principal**: el filtro simple con 2 tics de espera
    contra el filtro en etapas. -/
def comparacion : HModule := buildModule "Comparacion" do
  let dato ← inputBV "dato" 8
  let simple ← submod "simple" filtroSimpleConEspera
    [SubInputWire.bind filtroSimpleConEspera "dato" dato]
  let etapas ← submod "etapas" filtroEnEtapas [SubInputWire.bind filtroEnEtapas "dato" dato]
  let delSimple := simple.outChecked filtroSimpleConEspera "salida" (.bv 8)
  let deEtapas := etapas.outChecked filtroEnEtapas "salida" (.bv 8)
  assertProp "misma_salida" (.bvEq delSimple deEtapas)
    "el filtro en etapas saco distinto que el simple"
  -- Lo que tiene que poder pasar: que salga algo. Sin esto, "sacan lo mismo"
  -- podria valer porque los dos sacan siempre cero.
  coverProp "sale_algo" (~~~(.bvEq deEtapas (.litBV (0#8))))
    "llega a salir algo distinto de cero"
  output "iguales" (.bvEq delSimple deEtapas)

/-- El control: el filtro simple con espera contra el filtro roto. Z3 tiene
    que encontrar lecturas con las que sacan distinto. -/
def comparacionRota : HModule := buildModule "ComparacionRota" do
  let dato ← inputBV "dato" 8
  let simple ← submod "simple" filtroSimpleConEspera
    [SubInputWire.bind filtroSimpleConEspera "dato" dato]
  let roto ← submod "roto" filtroRoto [SubInputWire.bind filtroRoto "dato" dato]
  let delSimple := simple.outChecked filtroSimpleConEspera "salida" (.bv 8)
  let delRoto := roto.outChecked filtroRoto "salida" (.bv 8)
  assertProp "misma_salida" (.bvEq delSimple delRoto)
    "el filtro roto saco distinto que el simple"
  output "iguales" (.bvEq delSimple delRoto)

/-- El filtro en etapas hecho a mano contra el que armo lambda-hdl solo. -/
def comparacionAutomatica : HModule := buildModule "ComparacionAutomatica" do
  let dato ← inputBV "dato" 8
  let etapas ← submod "etapas" filtroEnEtapas [SubInputWire.bind filtroEnEtapas "dato" dato]
  let auto ← submod "automatico" filtroAutomatico
    [SubInputWire.bind filtroAutomatico "dato" dato]
  let deEtapas := etapas.outChecked filtroEnEtapas "salida" (.bv 8)
  let delAuto := auto.outChecked filtroAutomatico "salida" (.bv 8)
  assertProp "misma_salida" (.bvEq deEtapas delAuto)
    "el filtro automatico saco distinto que el hecho a mano"
  output "iguales" (.bvEq deEtapas delAuto)

def disenioComparacion : HDesign :=
  { top := "Comparacion", modules := [comparacion, filtroSimpleConEspera, filtroEnEtapas] }

def disenioComparacionRota : HDesign :=
  { top := "ComparacionRota", modules := [comparacionRota, filtroSimpleConEspera, filtroRoto] }

def disenioComparacionAutomatica : HDesign :=
  { top := "ComparacionAutomatica",
    modules := [comparacionAutomatica, filtroEnEtapas, filtroAutomatico, nucleoPartido.1] }

end Filtro
