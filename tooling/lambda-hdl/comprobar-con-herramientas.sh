#!/usr/bin/env bash
# Opcional. Despues de correr.sh, comprueba los archivos de salida/ con
# herramientas que no son Lean: Z3, firtool (CIRCT) e Icarus Verilog.
# Corren dentro de Docker; la primera vez arma una imagen de unos 500 MB.
set -euo pipefail
cd "$(dirname "$0")"

if [ ! -f salida/traza_lean.txt ] || [ ! -f salida/traza_g_lean.txt ]; then
  echo "Falta salida/. Corre primero: bash correr.sh" >&2
  exit 1
fi

docker build -q -t lambda-hdl-herramientas herramientas > /dev/null
docker run --rm -v "$PWD":/trabajo lambda-hdl-herramientas bash herramientas/comprobar.sh
