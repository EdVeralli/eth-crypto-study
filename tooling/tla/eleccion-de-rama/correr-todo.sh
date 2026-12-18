#!/usr/bin/env bash
# Corre todas las configuraciones y compara con el resultado esperado.
# "cumple": TLC agota los estados sin encontrar nada.
# Un nombre de regla: TLC tiene que encontrar que esa regla se rompe.
set -uo pipefail
cd "$(dirname "$0")"
mal=0
probar() {
  local salida obtenido
  salida="$(bash correr.sh "configs/$1.cfg" 2>&1)"
  if grep -q 'No error has been found' <<<"$salida"; then obtenido=cumple
  else obtenido="$(sed -nE 's/^Error: (Invariant|Action property) ([A-Za-z]+) is violated.*/\2/p' <<<"$salida" | head -1)"
  fi
  if [ "$obtenido" = "$2" ]; then echo "ok   $1: $2"
  else echo "MAL  $1: esperaba $2, dio ${obtenido:-un error}"; tail -5 <<<"$salida"; mal=1; fi
}
[ "$(ls configs/*.cfg | wc -l)" -eq "$(grep -c '^probar ' "$0")" ] ||
  { echo "MAL  hay configuraciones sin correr"; mal=1; }
probar 1-reglas cumple
probar 1-reglas-menor cumple
probar 2-finalizado-baja FinalizadoNoBaja
probar 3-estado-borrado FinalizadoConEstado
probar 4-poda-prudente cumple
probar 4-poda-prudente-menor cumple
probar 5-memoria cumple
probar 5-memoria-poda-prudente cumple
probar bifurcacion-reglas cumple
probar bifurcacion-poda-prudente cumple
probar cambio-de-justificado-existe HistoriaInalcanzable
probar cambio-de-justificado-reglas cumple
probar cambio-de-justificado-poda-prudente FinalizadoConEstado
probar control-finalizado-maximo FinalizadoEnRamaDeCabeza
probar control-justificado-ultimo JustificadoNoBaja
probar control-parte-del-finalizado CabezaDesciendeDeJustificado
probar control-poda-de-mas JustificadoSigueVivo
exit $mal
