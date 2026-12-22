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

-- Los generadores: simulan en Lean y escriben los archivos de salida/.
lean_lib Generacion where
  globs := #[.submodules `Generacion]

-- Los dos circuitos.
lean_exe generar where
  root := `Generar

-- Solo la mezcla de BLAKE2s. Es el que usa el recorrido en Docker.
lean_exe generar_blake2s where
  root := `GenerarBlake2s
