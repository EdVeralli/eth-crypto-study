#!/usr/bin/env bash
# Corre TLC dentro de Docker. Uso: bash correr.sh configs/1-reglas.cfg [opciones de TLC]
set -euo pipefail
aqui="$(cd "$(dirname "$0")" && pwd)"
VERSION=1.8.0
HUELLA=b6cd3c359d6b9f5ee8af6699fb8e0e87606cbbff644954fbe79fd8f4b68da6f7
JAVA=eclipse-temurin@sha256:29a28010cbba870b62ada5c495c258393aef8476c9ba886059de4901024bbd6b
dir="$HOME/.cache/tla"; jar="tla2tools-$VERSION.jar"
mkdir -p "$dir"
[ -f "$dir/$jar" ] || curl -fsSL -o "$dir/$jar" \
  "https://github.com/tlaplus/tlaplus/releases/download/v$VERSION/tla2tools.jar"
obtenida="$(shasum -a 256 "$dir/$jar" | cut -d' ' -f1)"
[ "$obtenida" = "$HUELLA" ] || { echo "la huella de $jar no coincide" >&2; exit 3; }
cfg="$1"; shift
# MODELO: otra carpeta con los .tla y la configuracion (validar-trazas.sh).
modelo="${MODELO:-$aqui}"
# Cada configuracion nombra su modulo en SPECIFICATION: Spec<Modulo>.
modulo="$(sed -n 's/^SPECIFICATION Spec//p' "$modelo/$cfg")"
modulo="${modulo:-EleccionDeRama}"
exec docker run --rm --network none -v "$modelo":/modelo:ro -v "$dir":/tla:ro \
  --tmpfs /tmp -w /modelo "$JAVA" \
  java -XX:+UseParallelGC -XX:MaxRAMPercentage=70 -cp "/tla/$jar" tlc2.TLC \
  -workers auto -deadlock -metadir /tmp/tlc -config "$cfg" "$@" "$modulo.tla"
