#!/usr/bin/env bash
# Corre los casos de la comparacion contra ethlambda por el modelo en Lean de
# la especificacion, y compara. Ver teoremas/Oraculo.lean.
#
# Antes hay que tener:
#   - el build de Lean hecho (regenerar.sh), que baja y compila el modelo;
#   - el archivo de casos, que sale de correr la comparacion con la variable
#     VOLCAR_CASOS (ver ../mini-stf-diferencial/README.md).
#
# Se corre ADENTRO del contenedor. Desde tooling/hax-lean, afuera:
#
#     docker run --rm --platform linux/amd64 \
#       -v "$PWD:/hax" -v hax-elan:/root/.elan \
#       hax-lean bash /hax/mini-stf/oraculo.sh \
#       /hax/mini-stf-diferencial/salida/casos.txt
#
# Sale con error si hay una diferencia que no esta entre las esperadas.
set -euo pipefail
casos="$(realpath "$1")"
python=""
if [ $# -ge 2 ]; then python="$(realpath "$2")"; fi
cd "$(dirname "$0")"
cp teoremas/Oraculo.lean proofs/lean/Oraculo.lean
cd proofs/lean
# shellcheck disable=SC2086
lake env lean --run Oraculo.lean "$casos" $python
