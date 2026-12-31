/-!
# La mediana de tres lecturas

Un sensor entrega una lectura por tic del reloj: un numero de 0 a 255. Cada
tanto una lectura sale mal: un pico que no tiene nada que ver con las de al
lado.

El filtro mira las tres ultimas lecturas y saca **la del medio**: ni la mas
chica ni la mas grande. Si una de las tres es un pico, la del medio es una de
las otras dos, y el pico no sale.

Ejemplo: entran 20, 21 y 200. La del medio es 21. El 200 no sale.

Este archivo es Lean comun. Aca no hay circuitos: es la vara contra la que se
miden los circuitos de `Circuito.lean`.
-/

namespace Filtro

/-- Una lectura del sensor: un numero de 8 bits, de 0 a 255. -/
abbrev Lectura := BitVec 8

/-- La menor de dos lecturas. -/
def menor (a b : Lectura) : Lectura := if a < b then a else b

/-- La mayor de dos lecturas. -/
def mayor (a b : Lectura) : Lectura := if a < b then b else a

/-- **La mediana de tres lecturas: la del medio.** Se arma con tres
    comparaciones, una detras de la otra:

    1. se ordenan las dos primeras: queda una menor y una mayor;
    2. se toma la menor entre esa mayor y la tercera;
    3. se toma la mayor entre la menor del paso 1 y lo que dio el paso 2.

    Con 20, 21 y 200: el paso 1 da menor 20 y mayor 21; el paso 2, la menor
    entre 21 y 200, da 21; el paso 3, la mayor entre 20 y 21, da 21. -/
def mediana (a b c : Lectura) : Lectura :=
  mayor (menor a b) (menor (mayor a b) c)

/-- Tres lecturas juntas: lo que mira el filtro. -/
abbrev Tres := Lectura × Lectura × Lectura

/-- La mediana de una terna. -/
def medianaDe (v : Tres) : Lectura := mediana v.1 v.2.1 v.2.2

/-- **La ventana** al empezar el tic `n`: las tres ultimas lecturas que
    entraron, la mas nueva primero. Las que todavia no entraron valen 0.

    `xs k` es la lectura que entra en el tic `k`. -/
def ventana (xs : Nat → Lectura) : Nat → Tres
  | 0 => (0, 0, 0)
  | n + 1 => (xs n, (ventana xs n).1, (ventana xs n).2.1)

/-- **Lo que tiene que salir del filtro** en el tic `n`: la mediana de la
    ventana del tic anterior. En el tic 0 todavia no paso nada: sale 0. -/
def debeSalir (xs : Nat → Lectura) : Nat → Lectura
  | 0 => 0
  | n + 1 => medianaDe (ventana xs n)

/-- "`a` esta entre `piso` y `techo`", contando los dos bordes. -/
def entre (piso techo a : Lectura) : Prop := piso ≤ a ∧ a ≤ techo

/-- "Al menos dos de las tres cumplen `p`." -/
def dosDeTres (p : Lectura → Prop) (a b c : Lectura) : Prop :=
  (p a ∧ p b) ∨ (p a ∧ p c) ∨ (p b ∧ p c)

end Filtro
