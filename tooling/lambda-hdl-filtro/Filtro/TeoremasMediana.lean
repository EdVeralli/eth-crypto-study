import Filtro.Mediana

/-!
# Lo que cumple la mediana

Antes de hablar de circuitos, lo que cumple la cuenta en si. Son tres cosas:

1. **Es la del medio.** Lo que sale es una de las tres lecturas, y esta en el
   medio: al menos dos de las tres son menores o iguales, y al menos dos son
   mayores o iguales. No importa en que orden lleguen.
2. **Un pico no sale.** Si dos de las tres lecturas estan entre un piso y un
   techo, lo que sale esta entre ese piso y ese techo, valga lo que valga la
   tercera. Para esto sirve el filtro.
3. **Si las tres van en subida o en bajada, sale la del medio en el tiempo.**
   Parece poca cosa, pero explica por que el filtro roto a proposito pasa
   algunas pruebas (ver `TeoremasCircuito.lean`).

Valen para cualquier lectura de 8 bits. No son casos: son demostraciones.
-/

namespace Filtro

/-- Separa todos los casos de "cual es menor que cual" y cierra cada uno con
    aritmetica. Alcanza para todo lo de este archivo. -/
macro "por_casos_de_orden" : tactic =>
  `(tactic| (simp only [mediana, menor, mayor, entre, dosDeTres] at *
             repeat' split
             all_goals bv_omega))

/-- La menor de dos es una de las dos, y no supera a ninguna. -/
theorem menor_le (a b : Lectura) : menor a b ≤ a ∧ menor a b ≤ b := by
  por_casos_de_orden

/-- La mayor de dos no queda debajo de ninguna. -/
theorem le_mayor (a b : Lectura) : a ≤ mayor a b ∧ b ≤ mayor a b := by
  por_casos_de_orden

/-- **Lo que sale es una de las tres lecturas.** El filtro no inventa
    numeros. -/
theorem mediana_es_una_de_las_tres (a b c : Lectura) :
    mediana a b c = a ∨ mediana a b c = b ∨ mediana a b c = c := by
  simp only [mediana, menor, mayor]
  repeat' split
  all_goals simp

/-- **Es la del medio**: al menos dos de las tres son menores o iguales a lo
    que sale, y al menos dos son mayores o iguales. -/
theorem mediana_es_la_del_medio (a b c : Lectura) :
    dosDeTres (· ≤ mediana a b c) a b c ∧ dosDeTres (mediana a b c ≤ ·) a b c := by
  por_casos_de_orden

/-- No importa el orden de las dos primeras. -/
theorem mediana_cambiando_las_dos_primeras (a b c : Lectura) :
    mediana a b c = mediana b a c := by
  por_casos_de_orden

/-- No importa el orden de las dos ultimas. -/
theorem mediana_cambiando_las_dos_ultimas (a b c : Lectura) :
    mediana a b c = mediana a c b := by
  por_casos_de_orden

/-- Da lo mismo leer las tres de la mas vieja a la mas nueva o al reves. -/
theorem mediana_al_reves (a b c : Lectura) : mediana a b c = mediana c b a := by
  por_casos_de_orden

/-- **Un pico no sale.** Si dos de las tres lecturas estan entre `piso` y
    `techo`, lo que sale tambien, valga lo que valga la tercera. -/
theorem un_pico_no_sale (piso techo a b c : Lectura)
    (h : dosDeTres (entre piso techo) a b c) : entre piso techo (mediana a b c) := by
  por_casos_de_orden

/-- Si las tres van en subida, sale la del medio en el tiempo. -/
theorem mediana_en_subida (a b c : Lectura) (h1 : a ≤ b) (h2 : b ≤ c) :
    mediana a b c = b := by
  por_casos_de_orden

/-- Si las tres van en bajada, tambien. -/
theorem mediana_en_bajada (a b c : Lectura) (h1 : c ≤ b) (h2 : b ≤ a) :
    mediana a b c = b := by
  por_casos_de_orden

/-- Tres lecturas iguales: sale esa. -/
theorem mediana_de_iguales (a : Lectura) : mediana a a a = a := by
  por_casos_de_orden

/-! ## La ventana, con numeros de tic

Dos cuentas sobre que hay en la ventana y que tiene que salir, para poder
decir los teoremas del circuito con numeros de tic.
-/

/-- Desde el tic 3 la ventana tiene las tres ultimas lecturas que entraron:
    al empezar el tic `n + 3`, las de los tics `n + 2`, `n + 1` y `n`. -/
theorem ventana_llena (xs : Nat → Lectura) (n : Nat) :
    ventana xs (n + 3) = (xs (n + 2), xs (n + 1), xs n) := rfl

/-- **Lo que tiene que salir**, con numeros de tic: en el tic `n + 4`, la
    mediana de las lecturas de los tics `n`, `n + 1` y `n + 2`. -/
theorem debeSalir_eq (xs : Nat → Lectura) (n : Nat) :
    debeSalir xs (n + 4) = mediana (xs n) (xs (n + 1)) (xs (n + 2)) := by
  show mediana (xs (n + 2)) (xs (n + 1)) (xs n) = _
  exact mediana_al_reves _ _ _

/-- En los dos primeros tics no hay nada que sacar: sale 0. -/
theorem debeSalir_al_arrancar (xs : Nat → Lectura) :
    debeSalir xs 0 = 0 ∧ debeSalir xs 1 = 0 := by
  constructor
  · rfl
  · show mediana 0 0 0 = 0
    exact mediana_de_iguales 0

end Filtro
