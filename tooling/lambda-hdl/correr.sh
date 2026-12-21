#!/usr/bin/env bash
# Un solo comando: compila el ejemplo con Lean (pruebas incluidas), lista los
# axiomas de cada teorema, simula el circuito y genera los archivos en salida/.
# Hace falta elan (trae Lean) y red la primera vez. Nada mas.
set -euo pipefail
cd "$(dirname "$0")"

echo "### Compilar (Lean revisa todas las pruebas)"
lake build

echo
echo "### Axiomas de los que depende cada teorema"
lake env lean Auditoria.lean

echo
echo "### Simular y generar"
lake exe generar
