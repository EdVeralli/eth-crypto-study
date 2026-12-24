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
otro), Lean se queda sin el tiempo que da por defecto.

Este archivo NO compila entero, a proposito: el ultimo teorema da error. No
forma parte de la biblioteca ni del programa. Se corre con:

    lake env lean herramientas/paso_de_a_un_byte.lean
-/

open LambdaHDL Wifi

/-- `k` pasos del control seguidos, con los bits 0 a `k - 1` de un byte. -/
def pasosCrc (k : Nat) (a : BitVec 32) (d : BitVec 8) : BitVec 32 :=
  (List.range k).foldl (fun acc i => pasoCrc acc (BitVec.extractLsb' i 1 d == 1#1)) a

/-- Lo mismo, como circuito. -/
def pasosCrcE (k : Nat) (a : HExpr (.bv 32)) (d : HExpr (.bv 8)) : HExpr (.bv 32) :=
  (List.range k).foldl (fun acc i => pasoCrcB acc (.bvEq (.bvSlice d i 1) (.litBV (1#1)))) a

/-- Dos bits por tic: Lean lo acepta por definicion. -/
theorem de_a_dos_bits : LambdaHDL.Streaming.StepImpl (pasosCrcE 2) (pasosCrc 2) :=
  fun _ _ _ => rfl

/-- Un byte por tic: la misma linea ya no alcanza. -/
theorem de_a_un_byte : LambdaHDL.Streaming.StepImpl (pasosCrcE 8) (pasosCrc 8) :=
  fun _ _ _ => rfl
