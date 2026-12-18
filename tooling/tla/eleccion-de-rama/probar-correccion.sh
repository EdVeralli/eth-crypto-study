#!/usr/bin/env bash
# Aplica poda-prudente.patch a una copia de ethlambda, en Docker, y prueba:
#   1. la regresion sin la correccion: tiene que fallar
#   2. la regresion con la correccion: tiene que pasar
#   3. con "todo": las pruebas que ya tienen los crates que toca el cambio
#   4. cuantos estados guarda cada forma de podar
#   5. el caso que la correccion no cubre (cambio_de_justificado.rs): pasa si el nodo,
#      con la correccion puesta, igual pierde el estado del finalizado
# No sube ni cambia nada en el repo de ethlambda.
set -euo pipefail
aqui="$(cd "$(dirname "$0")" && pwd)"
COMMIT="${COMMIT:-a1a6bd30c73c05f312473336352ab7b74eafe3b4}"
docker run --rm -v "$aqui":/prueba:ro -v tla-eth-fuente:/fuente \
  -v tla-eth-target:/target -v tla-eth-cargo:/usr/local/cargo/registry \
  -e CARGO_TARGET_DIR=/target -e COMMIT="$COMMIT" -e MODO="${1:-}" \
  rust:1.97.1-bookworm bash -euc '
    apt-get update -qq >/dev/null
    apt-get install -y -qq clang libclang-dev cmake protobuf-compiler >/dev/null 2>&1
    cd /fuente
    [ -d .git ] || git init -q .
    git remote get-url origin >/dev/null 2>&1 ||
      git remote add origin https://github.com/lambdaclass/ethlambda
    git fetch -q --depth 1 origin "$COMMIT"
    git checkout -q -f "$COMMIT"
    R=a_reorg_that_lowers_finality_keeps_the_finalized_state_on_disk
    probar() { cargo test --locked -q -p ethlambda-blockchain --lib "$@" -- --nocapture; }

    echo "== 1. regresion sin la correccion"
    git apply --include="crates/blockchain/*" /prueba/poda-prudente.patch
    if probar $R >/tmp/1 2>&1; then echo "MAL: paso, y tenia que fallar"; exit 1; fi
    grep -q "AnchorStateLost" /tmp/1 || { cat /tmp/1; echo "MAL: fallo por otra cosa"; exit 1; }
    echo "ok: falla con AnchorStateLost"

    echo "== 2. regresion con la correccion"
    git checkout -q -f "$COMMIT"
    git apply /prueba/poda-prudente.patch
    probar $R >/tmp/2 2>&1 || { cat /tmp/2; echo "MAL: fallo con la correccion"; exit 1; }
    grep "test result" /tmp/2

    if [ "$MODO" = todo ]; then
      echo "== 3. pruebas existentes"
      rustup component add rustfmt clippy >/dev/null 2>&1
      cargo fmt --all -- --check && echo "formato ok"
      cargo clippy --locked -q -p ethlambda-storage -p ethlambda-blockchain --lib --tests -- -D warnings && echo "clippy ok"
      cargo test --locked -q --no-fail-fast -p ethlambda-storage -p ethlambda-blockchain --lib >/tmp/4 2>&1 ||
        { tail -60 /tmp/4; echo "MAL: fallaron pruebas existentes"; exit 1; }
      grep "test result" /tmp/4
    fi

    echo "== 4. retencion"
    cat /prueba/retencion.rs >> crates/blockchain/src/store.rs
    probar retencion_segun_la_poda 2>&1 | grep -E "poda|test result|error|panicked"

    echo "== 5. el caso que la correccion no cubre"
    cat /prueba/cambio_de_justificado.rs >> crates/blockchain/src/store.rs
    probar la_poda_prudente_no_cubre_el_cambio_de_justificado >/tmp/5 2>&1 ||
      { grep -vE "^ +[0-9]+: |^ +at " /tmp/5 | tail -40; echo "MAL: no se reprodujo"; exit 1; }
    grep -E "^antes|^despues|^al reiniciar|test result" /tmp/5'
