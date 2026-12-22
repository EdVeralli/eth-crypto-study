#!/usr/bin/env bash
# Sin Docker: solo la parte de Lean. Compila los ejemplos (pruebas incluidas),
# lista los axiomas de cada teorema, simula los circuitos y genera los
# archivos en salida/. Hace falta elan (trae Lean) y red la primera vez.
# El recorrido completo, con Z3, firtool e Icarus, es ./correr-en-docker.sh.
set -euo pipefail
cd "$(dirname "$0")"

echo "### Compilar (Lean revisa todas las pruebas)"
lake build

echo
echo "### Axiomas de los que depende cada teorema"
lake env lean Auditoria/Contador.lean
lake env lean Auditoria/Blake2s.lean

echo
echo "### Simular y generar"
lake exe generar
