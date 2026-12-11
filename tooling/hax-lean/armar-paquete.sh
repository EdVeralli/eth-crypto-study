#!/usr/bin/env bash
# Arma la imagen "todo adentro" (Dockerfile.paquete). Se corre AFUERA del
# contenedor, desde un clon del repositorio.
#
#     cd tooling/hax-lean
#     bash armar-paquete.sh
#
# Variables, todas opcionales:
#   DOCKER   como se llama a Docker. Por ejemplo: DOCKER="sudo docker"
#   IMAGEN   nombre de la imagen de herramientas. Por defecto, hax-lean
#   PAQUETE  nombre de la imagen que se arma. Por defecto, mini-stf-todo
set -euo pipefail
cd "$(dirname "$0")"

DOCKER="${DOCKER:-docker}"
IMAGEN="${IMAGEN:-hax-lean}"
PAQUETE="${PAQUETE:-mini-stf-todo}"

if ! $DOCKER image inspect "$IMAGEN" > /dev/null 2>&1; then
  $DOCKER build --platform linux/amd64 -t "$IMAGEN" .
fi
$DOCKER build --platform linux/amd64 --build-arg "BASE=$IMAGEN" \
  -f Dockerfile.paquete -t "$PAQUETE" .
echo "lista: $PAQUETE"
echo "para ejecutarla: $DOCKER run --rm --platform linux/amd64 $PAQUETE"
