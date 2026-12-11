/-
El ejemplo minimo, por el modelo en Lean de la especificacion
(NyxFoundation/formal-leanSpec).

Un validador, la misma raiz pendiente dos veces, votos [true, false] y
ninguna attestation. Imprime cuantas raices pendientes quedan y sus votos.

Lo corre reproducir.sh, adentro del repositorio del modelo:

    lake env lean --run Ejemplo.lean
-/
import LeanSpec.Forks.Lstar.StateTransition
open LeanSpec LeanSpec.Forks.Lstar

def raiz : Root := ⟨⟨Array.replicate 32 1⟩, by simp [ByteArray.size]⟩

def estado : State := { (default : State) with
  validators := #[default]
  justificationsRoots := #[raiz, raiz]
  justificationsValidators := #[true, false] }

def main : IO Unit :=
  match State.processAttestations estado [] with
  | .ok final =>
    let votos := ", ".intercalate
      (final.justificationsValidators.toList.map fun v => if v then "true" else "false")
    IO.println s!"raices={final.justificationsRoots.size} votos=[{votos}]"
  | .error _ => IO.println "rechazo"
