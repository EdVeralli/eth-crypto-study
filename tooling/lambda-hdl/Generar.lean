import Generacion.Contador
import Generacion.Blake2s

/-!
Programa `generar`: corre los dos generadores, primero el contador y despues
la mezcla de BLAKE2s. Si algo falla, termina con codigo distinto de cero.
-/

def main : IO UInt32 := do
  IO.println "#### Contador"
  let r ← generarContador
  if r != 0 then return r
  IO.println ""
  IO.println "#### BLAKE2s: la funcion de mezcla G"
  generarBlake2s
