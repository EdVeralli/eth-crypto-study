#!/usr/bin/env bash
# Reproduce la diferencia entre la especificacion en Python (leanSpec) y su
# modelo en Lean (NyxFoundation/formal-leanSpec) cuando el estado trae una
# raiz pendiente repetida. Corre el mismo ejemplo por los dos: ejemplo.py y
# Ejemplo.lean, que estan al lado.
#
# No usa nada de mini-stf ni de ethlambda: baja las dos especificaciones en
# los commits de abajo, el compilador de Lean que fija el modelo, y corre.
#
# Se corre ADENTRO de un contenedor con Python 3.12 y uv. Desde
# tooling/hax-lean, afuera:
#
#     docker run --rm --platform linux/amd64 \
#       -v "$PWD:/hax:ro" -v raiz-repetida:/spec \
#       ghcr.io/astral-sh/uv:python3.12-bookworm-slim \
#       bash /hax/mini-stf-diferencial/raiz-repetida/reproducir.sh
#
# El repositorio se monta de solo lectura: todo lo que baja y compila queda
# en el volumen raiz-repetida. Necesita red la primera vez.
#
# Sale con 0 si da lo documentado (el Python deja una raiz, el modelo dos) y
# con 1 si da otra cosa, por ejemplo si se corre contra un modelo corregido.
set -euo pipefail

# El modelo en Lean, en el commit que usa mini-stf (30 jul 2026).
MODELO=ba7284513031eac5c66bfb8221d27b6154cf240b
SPEC="${SPEC_DIR:-/spec}"
FUENTE_LEAN="$SPEC/formal-leanSpec-$MODELO"

cd "$(dirname "$0")"
AQUI="$PWD"

# --- 1. el Python: lo deja listo ../python.sh, en su commit ------------------
FUENTE_PY="$(SOLO_PREPARAR=1 SPEC_DIR="$SPEC" bash ../python.sh | tail -1)"

# --- 2. el modelo en Lean y su compilador ------------------------------------
if [ ! -d "$FUENTE_LEAN" ]; then
  python - "$MODELO" "$SPEC" <<'PYFIN'
import io, sys, tarfile, urllib.request
commit, destino = sys.argv[1], sys.argv[2]
url = f"https://github.com/NyxFoundation/formal-leanSpec/archive/{commit}.tar.gz"
with urllib.request.urlopen(url) as r:
    tarfile.open(fileobj=io.BytesIO(r.read()), mode="r:gz").extractall(destino, filter="data")
PYFIN
fi

export ELAN_HOME="$SPEC/elan"
export PATH="$ELAN_HOME/bin:$PATH"
if [ ! -x "$ELAN_HOME/bin/lake" ]; then
  python - "$(uname -m)" "$SPEC" <<'PYFIN'
import io, sys, tarfile, urllib.request
maquina, destino = sys.argv[1], sys.argv[2]
url = ("https://github.com/leanprover/elan/releases/latest/download/"
       f"elan-{maquina}-unknown-linux-gnu.tar.gz")
with urllib.request.urlopen(url) as r:
    tarfile.open(fileobj=io.BytesIO(r.read()), mode="r:gz").extractall(destino, filter="data")
PYFIN
  "$SPEC/elan-init" -y --no-modify-path --default-toolchain none > /dev/null
fi

# El compilador es el de lean-toolchain del modelo; elan lo baja solo.
(cd "$FUENTE_LEAN" && lake build LeanSpec.Forks.Lstar.StateTransition > "$SPEC/build.log" 2>&1) \
  || { cat "$SPEC/build.log"; exit 2; }

# --- 3. el mismo ejemplo por los dos -----------------------------------------
py="$(PYTHONPATH="$FUENTE_PY/src" "$SPEC/venv/bin/python" "$AQUI/ejemplo.py")"
lean="$(cd "$FUENTE_LEAN" && lake env lean --run "$AQUI/Ejemplo.lean")"

echo "Estado de entrada: 1 validador, la misma raiz pendiente dos veces,"
echo "votos [true, false]. Se llama a process_attestations sin attestations."
echo
echo "  leanSpec en Python  ($(basename "$FUENTE_PY" | cut -c10-16)):  $py"
echo "  modelo en Lean      ($(echo "$MODELO" | cut -c1-7)):  $lean"
echo

if [ "$py" = "raices=1 votos=[false]" ] && [ "$lean" = "raices=2 votos=[true, true]" ]; then
  echo "Reproducido: el Python junta la raiz repetida y el modelo en Lean no."
  exit 0
fi
if [ "$py" = "$lean" ]; then
  echo "No se reproduce: los dos dan lo mismo."
else
  echo "Dan distinto, pero no es lo documentado."
fi
exit 1
