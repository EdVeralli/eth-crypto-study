#!/usr/bin/env bash
# El comando unico. Arma la imagen de Docker y corre adentro el recorrido del
# filtro de ruido, que explica cada paso.
#   bash correr-en-docker.sh
# Hace falta Docker y red. Nada mas: Lean y las herramientas van en la imagen.
set -euo pipefail
cd "$(dirname "$0")"

IMAGEN=lambda-hdl-filtro

echo "=============================================================================="
echo " ANTES DE EMPEZAR: armar la imagen de Docker"
echo "=============================================================================="
echo " Que:    una imagen Debian con Lean, Z3, firtool, Icarus Verilog, Yosys y"
echo "         nextpnr, y una copia de esta carpeta adentro, en /trabajo."
echo " Como:   docker build --platform linux/amd64 -t $IMAGEN ."
echo " Donde:  en esta maquina. La receta es el archivo Dockerfile de esta carpeta."
echo " Nota:   la primera vez tarda unos minutos. La imagen ocupa de 4 a 5 GB,"
echo "         segun como la mida el Docker de cada maquina."
echo "         Si ya esta la imagen de la guardia (lambda-hdl-guardia), la de la"
echo "         demo serie, la del bus I2C o la de WiFi, comparte casi todo con"
echo "         ellas. Lo nuevo es nextpnr, que ocupa unos 250 MB."
echo "         Lo mas pesado es bajar Lean, unos 530 MB. Si esa descarga se"
echo "         frena mas de un minuto, se corta sola y sigue desde donde quedo."
echo "         Las veces siguientes reusa lo ya armado."
echo
docker build --platform linux/amd64 -t "$IMAGEN" .

echo
echo "=============================================================================="
echo " AHORA: correr el recorrido dentro del contenedor"
echo "=============================================================================="
echo " Como:   docker run --rm --platform linux/amd64 $IMAGEN"
echo " Donde:  dentro del contenedor. Nada se escribe en esta maquina; al terminar,"
echo "         el contenedor se borra solo (--rm)."
echo " Guion:  herramientas/recorrido.sh"
echo
docker run --rm --platform linux/amd64 "$IMAGEN"
