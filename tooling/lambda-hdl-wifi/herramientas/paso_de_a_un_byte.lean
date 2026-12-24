import Wifi.Circuitos

/-!
# Una prueba para la revision de lambda-hdl (no es parte de la demo)

El verificador de lambda-hdl pide una condicion para poder usar su teorema:
que el circuito de la cuenta calcule lo mismo que la funcion de Lean. La
llama `StepImpl`.

Con el paso de a un bit, que es el que usa la demo, Lean lo acepta "por
definicion" (`rfl`). Esta en `Wifi/Circuitos.lean`, teorema `pasoCrcE_impl`.

Aca se prueba lo mismo con pasos mas largos: dos bits por tic y un byte por
tic. Con dos, `rfl` alcanza. Con un byte (ocho pasos de un bit, uno tras
otro), `rfl` ya no alcanza: Lean se queda sin el tiempo que da por defecto.

Tiene salida, y esta al final: demostrarlo un paso por vez. Asi sale en pocas
lineas, y no solo para un byte: para datos de cualquier ancho. Como muestra,
al final esta tambien el de cuatro bytes por tic (32 pasos).

Este archivo NO compila entero, a proposito: el teorema `de_a_un_byte` da
error. Lo que viene despues de ese teorema si pasa. No forma parte de la
biblioteca ni del programa. Se corre con:

    lake env lean herramientas/paso_de_a_un_byte.lean
-/

open LambdaHDL Wifi

/-- `k` pasos del control seguidos, con los bits 0 a `k - 1` de un dato de
    `w` bits. -/
def pasosCrc {w : Nat} (k : Nat) (a : BitVec 32) (d : BitVec w) : BitVec 32 :=
  (List.range k).foldl (fun acc i => pasoCrc acc (BitVec.extractLsb' i 1 d == 1#1)) a

/-- Lo mismo, como circuito. -/
def pasosCrcE {w : Nat} (k : Nat) (a : HExpr (.bv 32)) (d : HExpr (.bv w)) : HExpr (.bv 32) :=
  (List.range k).foldl (fun acc i => pasoCrcB acc (.bvEq (.bvSlice d i 1) (.litBV (1#1)))) a

/-- Dos bits por tic: Lean lo acepta por definicion. -/
theorem de_a_dos_bits : LambdaHDL.Streaming.StepImpl (w := 8) (pasosCrcE 2) (pasosCrc 2) :=
  fun _ _ _ => rfl

/-- Un byte por tic: la misma linea ya no alcanza. -/
theorem de_a_un_byte : LambdaHDL.Streaming.StepImpl (w := 8) (pasosCrcE 8) (pasosCrc 8) :=
  fun _ _ _ => rfl

/-! ## Lo mismo, un paso por vez

Con `rfl` se le pide a Lean que desarme los ocho pasos de una sola vez. Aca
se demuestra para una tira de pasos cualquiera: un paso solo sale por
definicion, y el resto lo hace la induccion sobre la tira. La idea salio de
la revision de esta demo (24 dic 2026). -/

/-- Una tira de pasos del circuito calcula lo mismo que la misma tira de
    pasos de la funcion de Lean. -/
theorem pasos_uno_por_uno {w : Nat} (l : List Nat) (env : HEnv) (a : HExpr (.bv 32))
    (d : HExpr (.bv w)) :
    (l.foldl (fun acc i => pasoCrcB acc (.bvEq (.bvSlice d i 1) (.litBV (1#1)))) a).eval env =
      l.foldl (fun acc i => pasoCrc acc (BitVec.extractLsb' i 1 (d.eval env) == 1#1))
        (a.eval env) := by
  induction l generalizing a with
  | nil => rfl
  | cons i resto ih =>
    have un_paso : (pasoCrcB a (.bvEq (.bvSlice d i 1) (.litBV (1#1)))).eval env =
        pasoCrc (a.eval env) (BitVec.extractLsb' i 1 (d.eval env) == 1#1) := rfl
    simp only [List.foldl_cons]
    rw [← un_paso]
    exact ih _

/-- La condicion del verificador, para datos de cualquier ancho y cualquier
    cantidad de pasos por tic. -/
theorem de_a_varios_bits (w k : Nat) :
    LambdaHDL.Streaming.StepImpl (w := w) (pasosCrcE k) (pasosCrc k) := by
  intro env a d
  exact pasos_uno_por_uno (List.range k) env a d

/-- Un byte por tic, ahora si. -/
theorem un_byte_paso_por_paso :
    LambdaHDL.Streaming.StepImpl (w := 8) (pasosCrcE 8) (pasosCrc 8) :=
  de_a_varios_bits 8 8

/-- Y cuatro bytes por tic (32 pasos), con la misma demostracion. -/
theorem cuatro_bytes_paso_por_paso :
    LambdaHDL.Streaming.StepImpl (w := 32) (pasosCrcE 32) (pasosCrc 32) :=
  de_a_varios_bits 32 32

#print axioms un_byte_paso_por_paso
#print axioms cuatro_bytes_paso_por_paso
