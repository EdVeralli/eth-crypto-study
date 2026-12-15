#!/usr/bin/env bash
# Mide el costo de las dos versiones sobre entradas adversarias.
#
# Se corre ADENTRO del contenedor, con los mismos volumenes que correr.sh:
#
#     docker run --rm --platform linux/amd64 \
#       -v "$PWD:/hax" \
#       -v dif-target:/target -e CARGO_TARGET_DIR=/target \
#       -v dif-cargo-registry:/root/.cargo/registry \
#       -v dif-cargo-git:/root/.cargo/git \
#       -v dif-rustup:/root/.rustup \
#       hax-lean bash /hax/mini-stf-diferencial/medir.sh
#
# Compila con optimizacion, que es otra compilacion entera del crate de
# ethlambda: la primera vez tarda. Con COSTO_MAXIMO=1 adelante de `bash` mide
# tambien el tamano maximo de la lista de raices pendientes, que tarda mas.
set -euo pipefail
cd "$(dirname "$0")"
bash ethlambda-con-parche.sh
cargo test --release --locked -- --ignored --nocapture --test-threads=1 costo::
