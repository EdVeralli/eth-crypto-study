#!/usr/bin/env bash
# Arma en ./ethlambda el codigo de ethlambda contra el que se compara:
# el commit base de su `main`, con el parche de parche/ aplicado.
#
# Por que asi: las correcciones que ethlambda hizo despues de la revision
# (dic 2026) llegaron como un archivo .patch, no como un commit publicado.
# No hay un hash de ellos al que apuntar. Lo que si se puede fijar es el
# commit sobre el que se hizo el parche y el parche mismo, byte por byte.
#
# Lo llaman correr.sh y medir.sh antes de compilar. Se puede correr solo:
#
#     bash ethlambda-con-parche.sh
#
# Necesita red y git. Si ./ethlambda ya esta armado con este mismo commit
# y este mismo parche, no hace nada. Si algo no coincide, lo rearma.
#
# Chequea tres cosas, y corta si alguna falla:
#   - que el parche sea el esperado (su SHA-256);
#   - que aplique limpio sobre el commit base;
#   - que los dos archivos de la transicion de estado queden con el
#     SHA-256 anotado como `parchado` en ../mini-stf/copia-esperada.txt.
set -euo pipefail
cd "$(dirname "$0")"

BASE=db135626264b9af5c491c178ad051dbf500c5de8
PARCHE=parche/lean-stf-checkpoint-hardening.patch
PARCHE_SHA=82320f55aad9385b9e831df6746599686096b39910a34d2ac3031e1c9fb99dc4
REPO=https://github.com/lambdaclass/ethlambda
DESTINO=ethlambda
MARCA="$DESTINO/.armado"
ESPERADA=../mini-stf/copia-esperada.txt

if command -v sha256sum > /dev/null; then
  suma() { sha256sum "$1" | cut -c1-64; }
else
  suma() { shasum -a 256 "$1" | cut -c1-64; }
fi

if [ "$(suma "$PARCHE")" != "$PARCHE_SHA" ]; then
  echo "el parche no es el esperado: $PARCHE" >&2
  exit 1
fi

revisar() {  # los archivos parchados tienen el hash anotado
  local mal=0 clase hash ruta
  while read -r clase hash ruta; do
    [ "$clase" = parchado ] || continue
    if [ "$(suma "$DESTINO/$ruta")" != "$hash" ]; then
      echo "MAL  $ruta: con el parche no tiene el hash anotado" >&2
      mal=1
    fi
  done < "$ESPERADA"
  return $mal
}

if [ -f "$MARCA" ] && [ "$(cat "$MARCA")" = "$BASE $PARCHE_SHA" ] && revisar 2> /dev/null; then
  echo "ethlambda: ${BASE:0:7} con el parche, ya armado"
  exit 0
fi

rm -rf "$DESTINO"
mkdir "$DESTINO"
git -C "$DESTINO" init -q
git -C "$DESTINO" remote add origin "$REPO"
git -C "$DESTINO" fetch -q --depth 1 origin "$BASE"
git -C "$DESTINO" -c advice.detachedHead=false checkout -q FETCH_HEAD
if [ "$(git -C "$DESTINO" rev-parse HEAD)" != "$BASE" ]; then
  echo "lo que se bajo no es el commit $BASE" >&2
  exit 1
fi
git -C "$DESTINO" apply --check "../$PARCHE"
git -C "$DESTINO" apply "../$PARCHE"
revisar
echo "$BASE $PARCHE_SHA" > "$MARCA"
echo "ethlambda: ${BASE:0:7} con el parche, armado en $DESTINO/"
