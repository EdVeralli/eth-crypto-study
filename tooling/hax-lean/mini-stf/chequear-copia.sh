#!/usr/bin/env bash
# Chequea que los siete archivos de ethlambda de los que sale este crate
# sigan siendo los que se copiaron. Lo esperado esta en copia-esperada.txt.
#
#     bash chequear-copia.sh            compara contra main
#     bash chequear-copia.sh <ref>      compara contra otro commit o rama
#
# Hace dos cosas por archivo:
#   1. lo baja en el commit fijado y ve que tenga el hash anotado;
#   2. lo baja en <ref> y ve que sea el mismo, o una version ya revisada.
#
# Desde dic 2026 dos de los siete (lib.rs y justified_slots_ops.rs de
# state_transition) no se copian tal como estan en el commit fijado, sino
# con el parche de ../mini-stf-diferencial/parche/ aplicado. Esa version no
# esta publicada, asi que no se puede bajar: la arma y la comprueba
# ../mini-stf-diferencial/ethlambda-con-parche.sh, contra los renglones
# `parchado` de copia-esperada.txt. Aca se sigue mirando lo publicado: si
# ethlambda cambia uno de esos dos en su rama, hay que saberlo igual.
#
# Sale con 0 si los siete estan iguales o revisados, con 1 si alguno cambio
# y no esta revisado (o si un hash anotado esta mal), y con 2 si no pudo
# bajar algo.
#
# Necesita red, curl y sha256sum o shasum. Corre adentro o afuera del
# contenedor. No entra en verificar.sh a proposito: depende de la red y de
# lo que ethlambda haga en su rama, y verificar.sh tiene que dar lo mismo
# sobre el mismo commit.
set -euo pipefail

cd "$(dirname "$0")"

FIJADO=db135626264b9af5c491c178ad051dbf500c5de8
REF="${1:-main}"
BASE=https://raw.githubusercontent.com/lambdaclass/ethlambda

if command -v sha256sum > /dev/null; then
  suma() { sha256sum | cut -c1-64; }
else
  suma() { shasum -a 256 | cut -c1-64; }
fi

bajar() {  # bajar <commit o rama> <ruta>: imprime el SHA-256 del archivo
  curl -sS -f --retry 3 "$BASE/$1/$2" | suma
}

echo "ethlambda: fijado en ${FIJADO:0:7}, comparado contra $REF"
mal=0
while read -r clase hash ruta; do
  [ "$clase" = fijado ] || continue
  en_fijado=$(bajar "$FIJADO" "$ruta") \
    || { echo "no se pudo bajar $ruta en ${FIJADO:0:7}" >&2; exit 2; }
  if [ "$en_fijado" != "$hash" ]; then
    echo "MAL       $ruta: en ${FIJADO:0:7} no tiene el hash anotado"
    mal=1
    continue
  fi
  en_ref=$(bajar "$REF" "$ruta") \
    || { echo "no se pudo bajar $ruta en $REF" >&2; exit 2; }
  if [ "$en_ref" = "$hash" ]; then
    echo "igual     $ruta"
  elif grep -q "^revisado $en_ref $ruta\$" copia-esperada.txt; then
    echo "revisado  $ruta (cambio, y el cambio ya se miro)"
  else
    echo "CAMBIO    $ruta ($en_ref)"
    mal=1
  fi
done < copia-esperada.txt

if [ "$mal" != 0 ]; then
  cat >&2 <<'AVISO'

Hay algo sin revisar.
- Si cambio lib.rs o justified_slots_ops.rs de state_transition: las cifras
  de la propuesta estan viejas y el diff contra el original hay que rehacerlo.
- Si cambio uno de common/types: mirar si cambio una definicion que
  src/tipos.rs copia. Si no cambio, anotar el hash nuevo como `revisado` en
  copia-esperada.txt, con una linea que diga que cambio.
AVISO
  exit 1
fi
echo "los siete estan iguales o revisados"
