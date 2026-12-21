import Lake
open Lake DSL

-- El ejemplo usa lambda-hdl como biblioteca, sin copiar su codigo.
-- La revision esta fijada: es la que revisamos (6 dic 2026).
package «ejemplo-lambda-hdl» where

require «lambda-hdl» from git
  "https://github.com/lambdaclass/lambda-hdl.git" @ "f262f06b1e4b72da9b754c8a0638c773076da16f"

@[default_target]
lean_lib Ejemplo where
  roots := #[`Ejemplo]

lean_exe generar where
  root := `Generar
