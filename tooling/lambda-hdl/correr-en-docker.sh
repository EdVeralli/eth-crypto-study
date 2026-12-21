#!/usr/bin/env bash
# El comando unico. Arma la imagen de Docker y corre adentro el recorrido
# completo de los dos ejemplos, explicando cada paso.
# Hace falta Docker y red. Nada mas: Lean y las herramientas van en la imagen.
set -euo pipefail
cd "$(dirname "$0")"

IMAGEN=lambda-hdl-ejemplos

echo "=============================================================================="
echo " ANTES DE EMPEZAR: armar la imagen de Docker"
echo "=============================================================================="
echo " Que:    una imagen Debian con Lean, Z3, firtool e Icarus Verilog, y una"
echo "         copia de esta carpeta adentro, en /trabajo."
echo " Como:   docker build --platform linux/amd64 -t $IMAGEN ."
echo " Donde:  en esta maquina. La receta es el archivo Dockerfile de esta carpeta."
echo " Nota:   la primera vez baja cerca de 1 GB y tarda unos minutos."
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
