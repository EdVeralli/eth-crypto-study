#!/usr/bin/env bash
# El comando unico. Arma la imagen de Docker y corre adentro el recorrido
# del ejemplo de BLAKE2s, explicando cada paso.
# Con el argumento 'contador' corre, en cambio, la comprobacion del contador.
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
echo " Nota:   la primera vez tarda unos minutos. La imagen ocupa unos 3,5 GB;"
echo "         el numero cambia segun como la mida el Docker de cada maquina."
echo "         Lo mas pesado es bajar Lean, unos 530 MB. Si esa descarga se"
echo "         frena mas de un minuto, se corta sola y sigue desde donde quedo."
echo "         Las veces siguientes reusa lo ya armado."
echo
docker build --platform linux/amd64 -t "$IMAGEN" .

if [ "${1:-}" = "contador" ]; then
  echo
  docker run --rm --platform linux/amd64 "$IMAGEN" bash herramientas/comprobar-contador.sh
  exit $?
fi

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
