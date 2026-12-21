import LambdaHDL.Core.Builder
import LambdaHDL.Core.Check

/-!
# La funcion de mezcla `G` de BLAKE2s, como circuito

Un circuito sin memoria: entran seis palabras de 32 bits y salen cuatro. No
tiene registros ni reglas; es pura logica entre la entrada y la salida. Son
ocho cables intermedios, uno por cada linea de `G` en el RFC 7693.

BLAKE2s es el hash que usan hoy las firmas de ethlambda (lo dice su
`crates/common/crypto/src/signature.rs`, revision `db13562`).
-/

namespace Ejemplo.Blake2s

open LambdaHDL LambdaHDL.Builder

/-- Girar 16 bits a la derecha: es solo recablear, no gasta compuertas. Los 16
    bits de abajo pasan arriba y los de arriba pasan abajo. -/
def girar16 (x : HExpr (.bv 32)) : HExpr (.bv 32) :=
  (.bvCat (.bvSlice x 0 16) (.bvSlice x 16 16) : HExpr (.bv (16 + 16)))

def girar12 (x : HExpr (.bv 32)) : HExpr (.bv 32) :=
  (.bvCat (.bvSlice x 0 12) (.bvSlice x 12 20) : HExpr (.bv (12 + 20)))

def girar8 (x : HExpr (.bv 32)) : HExpr (.bv 32) :=
  (.bvCat (.bvSlice x 0 8) (.bvSlice x 8 24) : HExpr (.bv (8 + 24)))

def girar7 (x : HExpr (.bv 32)) : HExpr (.bv 32) :=
  (.bvCat (.bvSlice x 0 7) (.bvSlice x 7 25) : HExpr (.bv (7 + 25)))

/-- El circuito. -/
def mezclaG : HModule := buildModule "Blake2sG" do
  let a ← inputBV "a" 32
  let b ← inputBV "b" 32
  let c ← inputBV "c" 32
  let d ← inputBV "d" 32
  let x ← inputBV "x" 32
  let y ← inputBV "y" 32
  let a1 ← wire "a1" (a + b + x)
  let d1 ← wire "d1" (girar16 (d ^^^ a1))
  let c1 ← wire "c1" (c + d1)
  let b1 ← wire "b1" (girar12 (b ^^^ c1))
  let a2 ← wire "a2" (a1 + b1 + y)
  let d2 ← wire "d2" (girar8 (d1 ^^^ a2))
  let c2 ← wire "c2" (c1 + d2)
  let b2 ← wire "b2" (girar7 (b1 ^^^ c2))
  output "a_o" a2
  output "b_o" b2
  output "c_o" c2
  output "d_o" d2

def disenioG : HDesign := { top := "Blake2sG", modules := [mezclaG] }

end Ejemplo.Blake2s
