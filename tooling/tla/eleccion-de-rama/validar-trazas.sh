#!/usr/bin/env bash
# Compara el modelo con corridas del codigo real de ethlambda.
# Uso: bash validar-trazas.sh actual|prudente [archivo]
#   actual:   el codigo como esta, contra el modelo con Poda = "actual"
#   prudente: con poda-prudente.patch, contra el modelo con Poda = "prudente"
#   archivo:  salida guardada de generar-trazas.sh; sin el, se generan ahora
#             (compila ethlambda en Docker: la primera vez tarda)
# 1. El modelo tiene que aceptar todas las trazas.
# 2. Controles: el modelo con un error puesto a proposito tiene que rechazar
#    alguna. Si no rechazara ninguna, las trazas no estarian probando nada.
set -euo pipefail
aqui="$(cd "$(dirname "$0")" && pwd)"
poda="${1:?falta decir actual o prudente}"
[ "$poda" = actual ] && otra=prudente || otra=actual
dir="$HOME/.cache/tla/trazas-$$"
mkdir -p "$dir"; trap 'rm -rf "$dir"' EXIT
archivo="${2:-$dir/salida.txt}"
[ -n "${2:-}" ] || bash "$aqui/generar-trazas.sh" "$poda" > "$archivo" ||
  { tail -40 "$archivo"; echo "MAL: no se pudieron generar las trazas"; exit 1; }
grep '^RESUMEN ' "$archivo" || { tail -40 "$archivo"; echo "MAL: la corrida no termino"; exit 1; }
cuantas="$(grep -c '^TRAZA ' "$archivo")"
esperados="$(sed -n 's/^RESUMEN .* estados=\([0-9]*\) .*/\1/p' "$archivo")"

cp "$aqui/EleccionDeRama.tla" "$aqui/TrazaEleccionDeRama.tla" "$dir/"
{ echo "---- MODULE Trazas ----"; echo "Trazas == <<"
  awk '/^TRAZA /{sub(/^TRAZA /, ""); printf "%s%s", (k++ ? ",\n" : ""), $0} END {print ""}' "$archivo"
  echo ">>"; echo "===="; } > "$dir/Trazas.tla"

# correr nombre Poda Falla Desempate Memoria: deja la salida de TLC en
# $dir/nombre.log
correr() {
  sed -e "s/Poda = .*/Poda = \"$2\"/" -e "s/Falla = .*/Falla = \"$3\"/" \
      -e "s/Desempate = .*/Desempate = \"$4\"/" -e "s/Memoria = .*/Memoria = $5/" \
      "$aqui/traza.cfg" > "$dir/$1.cfg"
  MODELO="$dir" bash "$aqui/correr.sh" "$1.cfg" > "$dir/$1.log" 2>&1 || true
}
rechazadas() {
  { grep -oE '<<"RECHAZADA", [0-9]+, [0-9]+>>' "$dir/$1.log" || true; } | sort -u | wc -l | tr -d ' '
}
# Con un error puesto a proposito, el modelo tambien puede seguir al codigo y
# romper una de sus reglas: TLC se detiene ahi.
regla_rota() {
  sed -nE 's/^Error: Invariant ([A-Za-z]+) is violated.*/\1/p' "$dir/$1.log" | head -1
}

mal=0
correr modelo "$poda" ninguna mayor TRUE
estados="$(sed -nE 's/^[0-9]+ states generated, ([0-9]+) distinct states found.*/\1/p' "$dir/modelo.log" | tail -1)"
if grep -q 'No error has been found' "$dir/modelo.log" &&
   [ "$(rechazadas modelo)" = 0 ] && [ "$estados" = "$esperados" ]; then
  echo "ok   el modelo acepta las $cuantas trazas ($estados estados, todos los eventos)"
else
  echo "MAL  el modelo no acepta todas: rechaza $(rechazadas modelo) de $cuantas"
  grep -E 'RECHAZADA|^Error' "$dir/modelo.log" | sort -u | head -20
  [ -z "${GUARDAR:-}" ] || cp -R "$dir" "$GUARDAR"
  mal=1
fi

control() {
  correr "$1" "$2" "$3" "$4" "$5"
  local k r; k="$(rechazadas "$1")"; r="$(regla_rota "$1")"
  if [ -n "$r" ]; then echo "ok   control $1: rompe la regla $r"
  elif [ "$k" -gt 0 ]; then echo "ok   control $1: rechaza $k de $cuantas"
  else echo "MAL  control $1: no rechaza ninguna"; tail -5 "$dir/$1.log"; mal=1; fi
}
control finalizado-maximo "$poda" finalizadoMaximo mayor TRUE
control justificado-ultimo "$poda" justificadoUltimo mayor TRUE
control parte-del-finalizado "$poda" parteDelFinalizado mayor TRUE
control poda-de-mas "$poda" podaDeMas mayor TRUE
control sin-oblongos "$poda" sinOblongos mayor TRUE
control desempate-menor "$poda" ninguna menor TRUE
control poda-$otra "$otra" ninguna mayor TRUE
# El modelo como estaba antes de comparar con trazas: sin la memoria del nodo.
control sin-memoria "$poda" ninguna mayor FALSE
[ -z "${GUARDAR:-}" ] || cp -R "$dir" "$GUARDAR"
exit $mal
