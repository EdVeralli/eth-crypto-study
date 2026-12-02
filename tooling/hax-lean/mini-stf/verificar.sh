#!/usr/bin/env bash
# Una sola operacion: los tests de Rust, la extraccion a Lean, el build de
# Lean y el chequeo de la base de confianza. Si algo falla, corta y devuelve
# distinto de cero. Es exactamente lo que corre el CI
# (.github/workflows/mini-stf.yml), y sirve igual a mano.
#
# Se corre ADENTRO del contenedor, desde /work:
#     bash verificar.sh
#
# No hace nada que no hagan `cargo test` y `regenerar.sh`; los junta para
# que "esta todo bien" sea un solo comando y un solo codigo de salida.
set -euo pipefail

cd "$(dirname "$0")"

echo "=== A. tests de Rust ==="
cargo test

echo "=== B. extraccion, build de Lean y chequeo de axiomas ==="
# `regenerar.sh` corta si la extraccion falla, si `lake build` falla, si el
# modelo de la especificacion no es el del commit fijado, o si la base de
# confianza no es la de axiomas-esperados.txt (un axioma nuevo, un resultado
# que cambia de que depende, uno que falta o sobra, o un `sorryAx`).
bash regenerar.sh

echo "=== verificado ==="
