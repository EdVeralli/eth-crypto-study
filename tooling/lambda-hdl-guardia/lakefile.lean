import Lake
open Lake DSL

-- La guardia usa lambda-hdl como biblioteca, sin copiar su codigo.
-- La revision esta fijada: es la que revisamos (6 dic 2026).
package «guardia-lambda-hdl» where

require «lambda-hdl» from git
  "https://github.com/lambdaclass/lambda-hdl.git" @ "f262f06b1e4b72da9b754c8a0638c773076da16f"

-- La regla, el circuito y las demostraciones.
@[default_target]
lean_lib Guardia where
  roots := #[`Guardia]

-- Simula los pedidos en Lean y escribe los archivos de salida/.
lean_exe generar where
  root := `Generar
