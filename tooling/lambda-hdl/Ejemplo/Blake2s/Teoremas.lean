import Ejemplo.Blake2s.Especificacion
import Ejemplo.Blake2s.Circuito
import LambdaHDL.Proofs.Support
import LambdaHDL.Tactics.BitBlast

/-!
# El circuito calcula `G`

Un solo resultado importante: para **cualquier** entrada, las cuatro salidas
del circuito son exactamente las cuatro palabras que da la funcion `G` de la
especificacion. Son 2^192 entradas posibles; no se pueden probar una por una.

Alcance, igual que en el contador: habla del circuito segun Lean
(`stepModule`). Que el Verilog generado haga lo mismo no esta demostrado.
-/

namespace Ejemplo.Blake2s

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support LambdaHDL.DAG

/-- El chequeador estatico acepta el diseno. -/
theorem pasa_el_chequeador : Check.checkDesign disenioG = .ok () := rfl

/-! ## Girar es recablear

Los cuatro giros del circuito (cortar la palabra en dos y pegarla al reves)
dan lo mismo que el giro del RFC (dos corrimientos y un "o"). -/

theorem girar16_eval (env : HEnv) (x : HExpr (.bv 32)) :
    (girar16 x).eval env = girar (x.eval env) 16 := by
  simp only [girar16, HExpr.eval, girar]
  generalize x.eval env = v
  bv_bits

theorem girar12_eval (env : HEnv) (x : HExpr (.bv 32)) :
    (girar12 x).eval env = girar (x.eval env) 12 := by
  simp only [girar12, HExpr.eval, girar]
  generalize x.eval env = v
  bv_bits

theorem girar8_eval (env : HEnv) (x : HExpr (.bv 32)) :
    (girar8 x).eval env = girar (x.eval env) 8 := by
  simp only [girar8, HExpr.eval, girar]
  generalize x.eval env = v
  bv_bits

theorem girar7_eval (env : HEnv) (x : HExpr (.bv 32)) :
    (girar7 x).eval env = girar (x.eval env) 7 := by
  simp only [girar7, HExpr.eval, girar]
  generalize x.eval env = v
  bv_bits

/-! ## Lo que arma el constructor -/

theorem entradas_eq : mezclaG.inputs =
    [{ name := "a", ty := .bv 32 }, { name := "b", ty := .bv 32 },
     { name := "c", ty := .bv 32 }, { name := "d", ty := .bv 32 },
     { name := "x", ty := .bv 32 }, { name := "y", ty := .bv 32 }] := rfl

theorem cables_eq : mezclaG.wires =
    [{ name := "a1", ty := .bv 32
       expr := .bvAdd (.bvAdd (.ref (.bv 32) "a") (.ref (.bv 32) "b")) (.ref (.bv 32) "x") },
     { name := "d1", ty := .bv 32
       expr := girar16 (.bvXor (.ref (.bv 32) "d") (.ref (.bv 32) "a1")) },
     { name := "c1", ty := .bv 32
       expr := .bvAdd (.ref (.bv 32) "c") (.ref (.bv 32) "d1") },
     { name := "b1", ty := .bv 32
       expr := girar12 (.bvXor (.ref (.bv 32) "b") (.ref (.bv 32) "c1")) },
     { name := "a2", ty := .bv 32
       expr := .bvAdd (.bvAdd (.ref (.bv 32) "a1") (.ref (.bv 32) "b1")) (.ref (.bv 32) "y") },
     { name := "d2", ty := .bv 32
       expr := girar8 (.bvXor (.ref (.bv 32) "d1") (.ref (.bv 32) "a2")) },
     { name := "c2", ty := .bv 32
       expr := .bvAdd (.ref (.bv 32) "c1") (.ref (.bv 32) "d2") },
     { name := "b2", ty := .bv 32
       expr := girar7 (.bvXor (.ref (.bv 32) "b1") (.ref (.bv 32) "c2")) }] := rfl

theorem salidas_eq : mezclaG.outputs =
    [{ name := "a_o", ty := .bv 32, expr := .ref (.bv 32) "a2" },
     { name := "b_o", ty := .bv 32, expr := .ref (.bv 32) "b2" },
     { name := "c_o", ty := .bv 32, expr := .ref (.bv 32) "c2" },
     { name := "d_o", ty := .bv 32, expr := .ref (.bv 32) "d2" }] := rfl

/-- Las cuatro salidas del circuito, juntas. -/
def salidasDe (o : HEnv) : Palabra × Palabra × Palabra × Palabra :=
  (o.bvs 32 "a_o", o.bvs 32 "b_o", o.bvs 32 "c_o", o.bvs 32 "d_o")

/-- **El circuito calcula `G`.** Para cualquier estado y cualquier entrada. -/
theorem circuito_calcula_G (fuel : Nat) (lookupMod : String → Option HModule)
    (st : ModState) (inEnv : HEnv) :
    salidasDe (stepModule fuel lookupMod mezclaG st inEnv).2 =
      G (inEnv.bvs 32 "a") (inEnv.bvs 32 "b") (inEnv.bvs 32 "c")
        (inEnv.bvs 32 "d") (inEnv.bvs 32 "x") (inEnv.bvs 32 "y") := by
  obtain ⟨hout, _⟩ := stepModule_flat fuel lookupMod mezclaG ⟨rfl, rfl⟩ st inEnv
  rw [hout]
  simp [salidasDe, readEnvOf, env0Of, entradas_eq, cables_eq, salidas_eq, outFold,
    evalWires, HExpr.eval, HEnv.setVal, HEnv.setBV, HEnv.lookup, HEnv.empty,
    girar16_eval, girar12_eval, girar8_eval, girar7_eval, G]

/-! ## Del circuito al hash completo -/

/-- Las seis entradas del circuito, armadas a partir de seis palabras. -/
def entradaDe (a b c d x y : Palabra) : HEnv :=
  (((((HEnv.empty.setBV "a" a).setBV "b" b).setBV "c" c).setBV "d" d).setBV "x" x).setBV "y" y

/-- La mezcla que hace el circuito: se le dan las seis palabras, se corre un
    ciclo de `stepModule` y se leen las cuatro salidas. -/
def mezclaDelCircuito : Mezcla := fun a b c d x y =>
  salidasDe (stepModule 0 (fun _ => none) mezclaG ModState.empty (entradaDe a b c d x y)).2

/-- Como funcion, el circuito ES `G`. -/
theorem mezclaDelCircuito_eq : mezclaDelCircuito = G := by
  funext a b c d x y
  unfold mezclaDelCircuito
  rw [circuito_calcula_G]
  simp [entradaDe, HEnv.setBV]

/-- La especificacion da el valor oficial de BLAKE2s para "abc" (RFC 7693,
    apendice B). Lo calcula el nucleo de Lean. -/
theorem abc_oficial :
    hash G "abc".toUTF8 =
      "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982" := by
  decide +kernel

/-- Y el valor conocido para el mensaje vacio. -/
theorem vacio_oficial :
    hash G "".toUTF8 =
      "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9" := by
  decide +kernel

/-- **BLAKE2s armado con el circuito da el hash oficial de "abc".**
    Junta las dos mitades: el circuito es `G`, y con `G` sale el valor oficial. -/
theorem abc_con_el_circuito :
    hash mezclaDelCircuito "abc".toUTF8 =
      "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982" := by
  rw [mezclaDelCircuito_eq]
  exact abc_oficial

end Ejemplo.Blake2s
