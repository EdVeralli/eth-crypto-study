#!/usr/bin/env bash
# Corre la comparacion contra el crate de ethlambda.
#
# Se corre ADENTRO del contenedor. Desde tooling/hax-lean, afuera:
#
#     docker run --rm --platform linux/amd64 \
#       -v "$PWD:/hax" \
#       -v dif-target:/target -e CARGO_TARGET_DIR=/target \
#       -v dif-cargo-registry:/root/.cargo/registry \
#       -v dif-cargo-git:/root/.cargo/git \
#       -v dif-rustup:/root/.rustup \
#       hax-lean bash /hax/mini-stf-diferencial/correr.sh
#
# Necesita red la primera vez: baja el compilador que fija ethlambda (1.97.1),
# el repo de ethlambda en db13562, le aplica el parche de parche/
# (ethlambda-con-parche.sh) y baja sus dependencias. Esa primera compilacion
# tarda unos diez minutos y ocupa varios GB; los volumenes hacen que las
# siguientes tarden segundos.
#
# Con -e VOLCAR_CASOS=/hax/mini-stf-diferencial/salida/casos.txt deja cada caso
# comparado en ese archivo, para correrlos despues por la especificacion en
# Python (python.sh) y por el modelo en Lean (../mini-stf/oraculo.sh).
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p salida
bash ethlambda-con-parche.sh
cargo test --locked -- --nocapture
