#!/usr/bin/env bash
# Sin Docker: solo la parte de Lean. Compila la guardia (demostraciones
# incluidas), lista los axiomas de cada teorema, simula los pedidos y genera
# los archivos en salida/. Hace falta elan (trae Lean) y red la primera vez.
# El recorrido completo, con las demas herramientas, es ./correr-en-docker.sh.
set -euo pipefail
cd "$(dirname "$0")"

echo "### Compilar (Lean revisa todas las demostraciones)"
lake build

echo
echo "### Axiomas de los que depende cada teorema"
lake env lean Auditoria.lean

echo
echo "### Simular los pedidos y generar los archivos"
lake exe generar
