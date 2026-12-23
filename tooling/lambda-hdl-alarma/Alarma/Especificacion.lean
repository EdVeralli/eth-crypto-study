/-!
# La alarma de gas: las reglas, escritas como funciones comunes de Lean

Esto **no es un circuito**. Es la vara contra la que se mide el circuito: que
tiene que pasar en cada ciclo de reloj, dicho de la forma mas directa posible.

El aparato: un sensor de gas (por ejemplo un MQ135, usando la pata digital
del modulo, que dice "hay gas" o "no hay gas"), un boton y una luz (un LED).

Las reglas:

1. Al encender, el sensor esta frio y miente. Durante `calentamiento` ciclos
   no se le hace caso.
2. La luz se prende cuando el sensor dice "gas" tres ciclos seguidos
   (`avisosPrevios` mas uno). Un aviso mas corto se toma como ruido.
3. Una vez prendida, la luz no se apaga sola, aunque el gas se vaya.
4. El boton la apaga, salvo que en ese momento haya gas sostenido.

Los numeros son chicos a proposito, para poder ver toda la historia en pocos
ciclos. En un aparato real dependen del reloj y de la hoja de datos del sensor.
-/

namespace Alarma

/-- Cuantos ciclos se espera a que el sensor caliente. -/
def calentamiento : BitVec 4 := 8#4

/-- Cuantos avisos de gas seguidos hacen falta **antes** del que prende la luz.
    Con 2, la luz se prende en el tercer ciclo seguido con gas. -/
def avisosPrevios : BitVec 2 := 2#2

/-- Lo que el aparato recuerda de un ciclo al siguiente. -/
structure Estado where
  /-- Ciclos que lleva esperando a que el sensor caliente. Se queda en `calentamiento`. -/
  espera : BitVec 4
  /-- Cuantos ciclos seguidos lleva el sensor diciendo "gas". Se queda en `avisosPrevios`. -/
  seguidas : BitVec 2
  /-- Si la luz esta prendida. -/
  alarma : Bool
  deriving DecidableEq, Repr

/-- Lo que entra en cada ciclo. -/
structure Entrada where
  /-- El sensor dice "hay gas". -/
  gas : Bool
  /-- El boton esta apretado. -/
  boton : Bool
  deriving DecidableEq, Repr

/-- Al encender: sin esperar nada todavia, sin avisos y con la luz apagada. -/
def inicial : Estado := { espera := 0#4, seguidas := 0#2, alarma := false }

/-- El sensor ya calento. -/
def Estado.listo (s : Estado) : Bool := !(s.espera.ult calentamiento)

/-- El sensor ya aviso las veces previas que hacen falta. -/
def Estado.sostenido (s : Estado) : Bool := !(s.seguidas.ult avisosPrevios)

/-- En este ciclo hay gas sostenido: toca prender la luz. -/
def dispara (s : Estado) (e : Entrada) : Bool := s.listo && e.gas && s.sostenido

/-- **Un ciclo del aparato.** -/
def siguiente (s : Estado) (e : Entrada) : Estado where
  espera := if s.listo then s.espera else s.espera + 1#4
  seguidas :=
    if !e.gas then 0#2
    else if s.listo && !s.sostenido then s.seguidas + 1#2
    else s.seguidas
  alarma :=
    if dispara s e then true
    else if e.boton then false
    else s.alarma

/-- El estado despues de `n` ciclos, dadas las entradas de cada ciclo. -/
def correr (entradas : Nat → Entrada) : Nat → Estado
  | 0 => inicial
  | n + 1 => siguiente (correr entradas n) (entradas n)

end Alarma
