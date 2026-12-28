#!/usr/bin/env bash
# El comando unico. Arma la imagen de Docker y corre adentro el recorrido de
# la alarma de gas, que explica cada paso.
#   bash correr-en-docker.sh
# Hace falta Docker y red. Nada mas: Lean y las herramientas van en la imagen.
set -euo pipefail
cd "$(dirname "$0")"

IMAGEN=lambda-hdl-alarma

echo "=============================================================================="
echo " ANTES DE EMPEZAR: armar la imagen de Docker"
echo "=============================================================================="
echo " Que:    una imagen Debian con Lean, Z3, firtool, Icarus Verilog y Yosys, y"
echo "         una copia de esta carpeta adentro, en /trabajo."
echo " Como:   docker build --platform linux/amd64 -t $IMAGEN ."
echo " Donde:  en esta maquina. La receta es el archivo Dockerfile de esta carpeta."
echo " Nota:   la primera vez tarda unos minutos. La imagen ocupa unos 3,8 GB;"
echo "         el numero cambia segun como la mida el Docker de cada maquina."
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
