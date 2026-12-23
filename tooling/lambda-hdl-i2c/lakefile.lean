import Lake
open Lake DSL

-- El bus I2C usa lambda-hdl como biblioteca, sin copiar su codigo.
-- La revision esta fijada: es la que revisamos (6 dic 2026).
package «i2c-lambda-hdl» where

require «lambda-hdl» from git
  "https://github.com/lambdaclass/lambda-hdl.git" @ "f262f06b1e4b72da9b754c8a0638c773076da16f"

-- Las reglas, los circuitos y las demostraciones.
@[default_target]
lean_lib I2C where
  roots := #[`I2C]

-- Simula el bus en Lean y escribe los archivos de salida/.
lean_exe generar where
  root := `Generar
