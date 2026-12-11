#!/usr/bin/env bash
# Corre los casos de la comparacion por la especificacion en Python (leanSpec)
# y compara con ethlambda. Deja en salida/python.txt lo que dio el Python, para
# el oraculo en Lean (../mini-stf/oraculo.sh). Ver python/correr_spec.py.
#
# Antes hay que tener el archivo de casos, que sale de correr la comparacion
# con la variable VOLCAR_CASOS (ver README.md).
#
# Se corre ADENTRO de un contenedor con Python 3.12 y uv. Desde
# tooling/hax-lean, afuera:
#
#     docker run --rm --platform linux/amd64 \
#       -v "$PWD:/hax" -v spec-python:/spec \
#       ghcr.io/astral-sh/uv:python3.12-bookworm-slim \
#       bash /hax/mini-stf-diferencial/python.sh
#
# Necesita red la primera vez: baja leanSpec en el commit de abajo y sus
# dependencias, menos la biblioteca de firmas (ver python/correr_spec.py).
set -euo pipefail

# leanSpec al 30 jul 2026: la fecha del modelo en Lean que usa mini-stf. El
# repositorio se archivo el 29 nov 2026; despues de este commit la transicion
# de estado no cambio.
COMMIT=cce7955660b0d1983d4d104ef2f1cf7a839f4149
SPEC="${SPEC_DIR:-/spec}"
FUENTE="$SPEC/leanSpec-$COMMIT"

cd "$(dirname "$0")"

if [ ! -d "$FUENTE" ]; then
  python - "$COMMIT" "$SPEC" <<'PYFIN'
import io, sys, tarfile, urllib.request
commit, destino = sys.argv[1], sys.argv[2]
url = f"https://github.com/leanEthereum/leanSpec/archive/{commit}.tar.gz"
with urllib.request.urlopen(url) as r:
    tarfile.open(fileobj=io.BytesIO(r.read()), mode="r:gz").extractall(destino, filter="data")
PYFIN
fi

if [ ! -x "$SPEC/venv/bin/python" ]; then
  (cd "$FUENTE" && uv export --frozen --no-dev --no-emit-project --no-hashes \
    | grep -v '^lean-multisig-py' > "$SPEC/requisitos.txt")
  uv venv -q "$SPEC/venv"
  uv pip install -q --python "$SPEC/venv/bin/python" -r "$SPEC/requisitos.txt"
fi

# raiz-repetida/reproducir.sh usa este script solo para dejar listo el Python.
if [ "${SOLO_PREPARAR:-}" = 1 ]; then
  echo "$FUENTE"
  exit 0
fi

PYTHONPATH="$FUENTE/src" "$SPEC/venv/bin/python" python/correr_spec.py \
  salida/casos.txt salida/python.txt
