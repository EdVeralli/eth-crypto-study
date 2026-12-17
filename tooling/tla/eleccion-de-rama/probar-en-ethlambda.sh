#!/usr/bin/env bash
# Corre finalidad_baja.rs contra el codigo real de ethlambda, en Docker.
# No necesita Rust instalado. La primera vez compila sus dependencias.
# Solo baja el repo de ethlambda: no sube ni cambia nada alla.
set -euo pipefail
aqui="$(cd "$(dirname "$0")" && pwd)"
COMMIT="${COMMIT:-a1a6bd30c73c05f312473336352ab7b74eafe3b4}"
docker run --rm -v "$aqui":/prueba:ro -v tla-eth-fuente:/fuente \
  -v tla-eth-target:/target -v tla-eth-cargo:/usr/local/cargo/registry \
  -e CARGO_TARGET_DIR=/target -e COMMIT="$COMMIT" rust:1.97.1-bookworm bash -euc '
    apt-get update -qq >/dev/null
    apt-get install -y -qq clang libclang-dev cmake protobuf-compiler >/dev/null 2>&1
    cd /fuente
    [ -d .git ] || git init -q .
    git remote get-url origin >/dev/null 2>&1 ||
      git remote add origin https://github.com/lambdaclass/ethlambda
    git fetch -q --depth 1 origin "$COMMIT"
    git checkout -q -f "$COMMIT"
    cat /prueba/finalidad_baja.rs >> crates/blockchain/src/store.rs
    cargo test --locked -p ethlambda-blockchain --lib finalidad_baja -- --nocapture'
