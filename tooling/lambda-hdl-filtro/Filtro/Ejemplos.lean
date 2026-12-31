import Filtro.TeoremasCircuito

/-!
# Casos con numeros

Los teoremas de `TeoremasMediana.lean` y `TeoremasCircuito.lean` valen para
cualquier lectura. Aca estan los mismos hechos con numeros concretos, para
poder leerlos de un vistazo. Tambien son teoremas: Lean hace la cuenta.

Los de las listas hablan del circuito simulado (`runDesign`), no de la cuenta
pura: pasan por `simular_el_simple`, `simular_en_etapas` y `simular_el_roto`.
-/

namespace Filtro

/-- La cuenta del encabezado: de 20, 21 y 200, la del medio es 21. -/
theorem la_del_medio_de_20_21_200 : mediana 20 21 200 = 21 := by decide

/-- El pico puede estar en cualquiera de los tres lugares: no sale. -/
theorem el_pico_en_cualquier_lugar :
    mediana 200 20 21 = 21 ∧ mediana 20 200 21 = 21 ∧ mediana 20 21 200 = 21 := by decide

/-- Una lectura caida a 0 entre dos buenas tampoco sale. -/
theorem una_caida_tampoco_sale : mediana 24 0 25 = 24 := by decide

/-- Un cambio de verdad si pasa: si la lectura salta de 20 a 80 y se queda,
    con dos lecturas en 80 ya sale 80. -/
theorem un_cambio_de_verdad_pasa : mediana 20 80 80 = 80 := by decide

/-- **El limite del filtro**: dos picos seguidos si salen. La mediana de tres
    tapa una lectura mala, no dos. -/
theorem dos_picos_seguidos_salen : mediana 21 200 200 = 200 := by decide

/-- Diez lecturas que suben de a poco, con un pico de 200 en el tic 2. -/
def lecturasDeEjemplo : List Lectura := [20, 21, 200, 22, 23, 24, 25, 26, 27, 28]

/-- El filtro simple, simulado: el 200 no sale. -/
theorem ejemplo_simple :
    salidas filtroSimple lecturasDeEjemplo = [0, 0, 0, 20, 21, 22, 23, 23, 24, 25] := by
  rw [simular_el_simple]
  decide

/-- El filtro en etapas, simulado: lo mismo, 2 tics despues. -/
theorem ejemplo_en_etapas :
    salidas filtroEnEtapas lecturasDeEjemplo = [0, 0, 0, 0, 0, 20, 21, 22, 23, 23] := by
  rw [simular_en_etapas]
  decide

/-- El filtro roto, simulado: el 200 sale, en el tic 7. -/
theorem ejemplo_roto :
    salidas filtroRoto lecturasDeEjemplo = [0, 0, 0, 0, 0, 20, 21, 200, 22, 23] := by
  rw [simular_el_roto]
  decide

/-- Una rampa: diez lecturas que suben de a 10. -/
def rampa : List Lectura := [10, 20, 30, 40, 50, 60, 70, 80, 90, 100]

/-- **Con la rampa, el filtro roto y el bueno sacan lo mismo.** Quien pruebe
    el filtro solo con una rampa no descubre el error. -/
theorem con_la_rampa_el_roto_no_se_nota :
    salidas filtroRoto rampa = salidas filtroEnEtapas rampa := by
  rw [simular_el_roto, simular_en_etapas]
  decide

end Filtro
