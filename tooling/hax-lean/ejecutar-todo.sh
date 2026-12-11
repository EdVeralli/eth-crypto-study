#!/usr/bin/env bash
# Un solo comando para comprobar todo lo que se entrega de mini-stf, sin
# pasos a mano. Se corre AFUERA del contenedor, desde un clon del
# repositorio. Lo unico que pide es Docker y red.
#
#     cd tooling/hax-lean
#     bash ejecutar-todo.sh                    corre los siete pasos
#     bash ejecutar-todo.sh verificar copia    corre solo esos
#
# Los pasos, en orden:
#
#   imagen       construye la imagen del Dockerfile, si no esta
#   verificar    mini-stf/verificar.sh: los tests de Rust, la traduccion a
#                Lean, el build de Lean y el chequeo de axiomas
#   diferencial  mini-stf-diferencial/correr.sh: mini-stf contra el crate
#                de ethlambda, sobre las mismas entradas
#   python       esos mismos casos, por la especificacion en Python
#   modelo       esos mismos casos, por el modelo en Lean de la
#                especificacion
#   ejemplo      el ejemplo minimo de la raiz pendiente repetida
#   copia        mini-stf/chequear-copia.sh: los siete archivos copiados de
#                ethlambda siguen siendo los mismos
#
# Cada paso es un comando que ya existia y esta documentado en su README.
# Este script no agrega ningun chequeo: los corre en orden, mira el codigo
# de salida de cada uno, guarda su salida completa en salida/<paso>.log y
# arma el resumen, que tambien queda en salida/resumen.txt.
#
# Sale con 0 solo si todos los pasos pedidos terminaron bien. Si un paso
# falla, los que dependen de el no se corren; los demas si.
#
# Variables, todas opcionales:
#   DOCKER     como se llama a Docker. Por ejemplo: DOCKER="sudo docker"
#   IMAGEN     nombre de la imagen. Por defecto, hax-lean
#   VOLUMENES  prefijo para los volumenes de Docker, para no mezclarlos con
#              otros. Por defecto, ninguno
#
#   DENTRO     DENTRO=1 corre cada paso aca mismo, sin levantar
#              contenedores. Es como lo usa la imagen "todo adentro"
#              (Dockerfile.paquete), donde este script ya esta adentro de
#              un contenedor con las herramientas. Ahi no se usa DOCKER.
#
# Las mediciones de costo (mini-stf-diferencial/medir.sh) no entran: dan
# tiempos, no un si o un no.
set -uo pipefail   # sin -e a proposito: un paso que falla no corta el script

cd "$(dirname "$0")"
AQUI="$PWD"

DOCKER="${DOCKER:-docker}"
IMAGEN="${IMAGEN:-hax-lean}"
V="${VOLUMENES:-}"
PLATAFORMA="--platform linux/amd64"
UV=ghcr.io/astral-sh/uv:python3.12-bookworm-slim
CASOS=/hax/mini-stf-diferencial/salida/casos.txt
PYTHON=/hax/mini-stf-diferencial/salida/python.txt

TODOS="imagen verificar diferencial python modelo ejemplo copia"
PEDIDOS="${*:-$TODOS}"

for p in $PEDIDOS; do
  case " $TODOS " in
    *" $p "*) ;;
    *) echo "paso desconocido: $p" >&2
       echo "los pasos son: $TODOS" >&2
       exit 2 ;;
  esac
done

# --- los pasos ---------------------------------------------------------------

DENTRO="${DENTRO:-}"
if [ "$DENTRO" = 1 ]; then
  CASOS="$AQUI/mini-stf-diferencial/salida/casos.txt"
  PYTHON="$AQUI/mini-stf-diferencial/salida/python.txt"
  export SPEC_DIR="${SPEC_DIR:-/spec}"
  mkdir -p "$SPEC_DIR"
fi

paso_imagen() {
  if [ "$DENTRO" = 1 ]; then
    echo "se corre adentro de la imagen"
  elif $DOCKER image inspect "$IMAGEN" > /dev/null 2>&1; then
    echo "la imagen $IMAGEN ya esta"
  else
    $DOCKER build $PLATAFORMA -t "$IMAGEN" .
  fi
}

paso_verificar() {
  if [ "$DENTRO" = 1 ]; then
    (cd "$AQUI/mini-stf" && bash verificar.sh); return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI/mini-stf:/work" \
    -v "${V}hax-cargo:/root/.cargo/registry" \
    -v "${V}hax-cache:/root/.cache/hax" \
    -v "${V}hax-elan:/root/.elan" \
    "$IMAGEN" bash -c 'cd /work && bash verificar.sh'
}

paso_diferencial() {
  if [ "$DENTRO" = 1 ]; then
    CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/target}" VOLCAR_CASOS="$CASOS" \
      bash "$AQUI/mini-stf-diferencial/correr.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax" \
    -v "${V}dif-target:/target" -e CARGO_TARGET_DIR=/target \
    -e VOLCAR_CASOS="$CASOS" \
    -v "${V}dif-cargo-registry:/root/.cargo/registry" \
    -v "${V}dif-cargo-git:/root/.cargo/git" \
    -v "${V}dif-rustup:/root/.rustup" \
    "$IMAGEN" bash /hax/mini-stf-diferencial/correr.sh
}

paso_python() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf-diferencial/python.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax" -v "${V}spec-python:/spec" \
    "$UV" bash /hax/mini-stf-diferencial/python.sh
}

paso_modelo() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf/oraculo.sh" "$CASOS" "$PYTHON"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax" -v "${V}hax-elan:/root/.elan" \
    "$IMAGEN" bash /hax/mini-stf/oraculo.sh "$CASOS" "$PYTHON"
}

paso_ejemplo() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf-diferencial/raiz-repetida/reproducir.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax:ro" -v "${V}raiz-repetida:/spec" \
    "$UV" bash /hax/mini-stf-diferencial/raiz-repetida/reproducir.sh
}

paso_copia() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf/chequear-copia.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI/mini-stf:/work:ro" \
    "$IMAGEN" bash /work/chequear-copia.sh
}

# De que depende cada paso. Un paso se saltea solo si uno de estos fallo o
# se salteo en esta misma corrida.
depende_de() {
  case "$1" in
    verificar|diferencial|copia) echo "imagen" ;;
    python) echo "diferencial" ;;
    modelo) echo "verificar diferencial python" ;;
    *) echo "" ;;
  esac
}

# El renglon de cada paso en el resumen: lo que el propio paso informa.
dato() {
  local log="salida/$1.log"
  case "$1" in
    imagen) tail -1 "$log" | cut -c1-60 ;;
    verificar)
      local t b a
      t=$(grep -a -m1 'test result:' "$log" | sed 's/.*ok\. \([0-9]*\) passed.*/\1 tests/')
      b=$(grep -a -m1 'Build completed' "$log" | sed 's/.*(\(.*\))\./\1/')
      a=$(grep -a -m1 'chequeo de axiomas:' "$log" | sed 's/.*(\([^,]*, [^,]*\),.*/\1/')
      echo "$t; $b; $a" ;;
    diferencial)
      grep -a -m1 'test result:' "$log" | sed 's/test result: ok\. //; s/; 0 measured.*//' ;;
    python) grep -a 'diferencias no esperadas:' "$log" | tail -1 ;;
    modelo)
      echo "contra ethlambda, $(grep -a -m1 'diferencias no esperadas:' "$log");" \
           "contra el Python, $(grep -a '^diferencias:' "$log" | tail -1)" ;;
    ejemplo|copia) tail -1 "$log" ;;
  esac
}

# --- correrlos ---------------------------------------------------------------

mkdir -p salida
: > salida/resumen.txt
fallo=0

for p in $PEDIDOS; do
  falta=""
  for d in $(depende_de "$p"); do
    e="estado_$d"
    case "${!e:-}" in
      FALLO|SALTEADO) falta="$d" ;;
    esac
  done
  if [ -n "$falta" ]; then
    eval "estado_$p=SALTEADO"
    fallo=1
    printf '%-12s %-9s %s\n' "$p" "SALTEADO" "depende de $falta" | tee -a salida/resumen.txt
    continue
  fi

  echo "=== $p ===  (la salida completa va a salida/$p.log)"
  inicio=$(date +%s)
  "paso_$p" > "salida/$p.log" 2>&1
  codigo=$?
  seg=$(( $(date +%s) - inicio ))
  duracion="$(( seg / 60 )) min $(( seg % 60 )) s"
  if [ "$codigo" = 0 ]; then
    eval "estado_$p=ok"
    printf '%-12s %-9s %s  [%s]\n' "$p" "ok" "$(dato "$p")" "$duracion" | tee -a salida/resumen.txt
  else
    eval "estado_$p=FALLO"
    fallo=1
    printf '%-12s %-9s %s  [%s]\n' "$p" "FALLO" "codigo $codigo; ver salida/$p.log" "$duracion" | tee -a salida/resumen.txt
    if [ "$DENTRO" = 1 ]; then
      # Adentro de la imagen el log se va con el contenedor: se muestra el final.
      echo "--- las ultimas 40 lineas de salida/$p.log ---"
      tail -40 "salida/$p.log"
      echo "--- fin de salida/$p.log ---"
    fi
  fi
done

echo
echo "=== resumen ==="
cat salida/resumen.txt
if [ "$fallo" = 0 ]; then
  echo "TODO BIEN" | tee -a salida/resumen.txt
  exit 0
fi
echo "HAY PASOS QUE FALLARON O NO SE CORRIERON" | tee -a salida/resumen.txt
exit 1
