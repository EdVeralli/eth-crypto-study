#!/usr/bin/env bash
# Corre trazas.rs contra el codigo real de ethlambda, en Docker, y deja por
# la salida las lineas TRAZA y RESUMEN. Uso: bash generar-trazas.sh actual|prudente
#   actual:   el codigo tal cual esta en COMMIT
#   prudente: con poda-prudente.patch aplicado
# Variables: TRAZAS (cuantas historias, 100) y TURNOS (largo de cada una, 12).
# No sube ni cambia nada en el repo de ethlambda.
set -euo pipefail
aqui="$(cd "$(dirname "$0")" && pwd)"
COMMIT="${COMMIT:-a1a6bd30c73c05f312473336352ab7b74eafe3b4}"
poda="${1:?falta decir actual o prudente}"
docker run --rm -v "$aqui":/prueba:ro -v tla-eth-fuente:/fuente \
  -v tla-eth-target:/target -v tla-eth-cargo:/usr/local/cargo/registry \
  -e CARGO_TARGET_DIR=/target -e COMMIT="$COMMIT" -e PODA="$poda" \
  -e TRAZAS="${TRAZAS:-100}" -e TURNOS="${TURNOS:-12}" \
  rust:1.97.1-bookworm bash -euc '
    apt-get update -qq >/dev/null
    apt-get install -y -qq clang libclang-dev cmake protobuf-compiler >/dev/null 2>&1
    cd /fuente
    [ -d .git ] || git init -q .
    git remote get-url origin >/dev/null 2>&1 ||
      git remote add origin https://github.com/lambdaclass/ethlambda
    git fetch -q --depth 1 origin "$COMMIT"
    git checkout -q -f "$COMMIT"
    if [ "$PODA" = prudente ]; then git apply /prueba/poda-prudente.patch; fi
    cat /prueba/trazas.rs >> crates/blockchain/src/store.rs
    cargo test --locked -q -p ethlambda-blockchain --lib trazas_del_nodo -- --nocapture 2>&1 |
      grep -vE "^ +[0-9]+: |^ +at "'
