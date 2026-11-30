#!/usr/bin/env bash
# Regenera la traduccion a Lean desde cero, la compila y chequea que la base
# de confianza sea la esperada.
#
# Se corre ADENTRO del contenedor, desde /work:
#     bash regenerar.sh
#
# Tres cosas que hay que saber:
#
# 1. Los dos `--opaque` de fmt son imprescindibles. Sin ellos, cada
#    `#[derive(Debug)]` rompe con "[Error] Unreachable". No se puede sacar
#    el derive: `.expect()` lo necesita.
#
# 2. El tercer `--opaque` es el hash, y es a proposito. El `hash_tree_root`
#    de este crate es un sustituto. Con el `--opaque` no se traduce: del lado
#    de Lean queda declarado, sin definicion, en supuestos/FunsExternal.lean.
#    Asi ningun teorema puede depender de lo que el sustituto calcula.
#
# 3. hax siembra los archivos de `Assumptions/` UNA vez desde sus templates
#    y despues no los toca, pero una extraccion fallida los borra. Las
#    copias buenas viven en `supuestos/` y `teoremas/`, que si se commitean.
#    Por eso se vuelven a copiar aca en cada corrida.
set -euo pipefail

cd "$(dirname "$0")"

echo "=== 1. extraccion ==="
cargo hax into lean \
  --charon-args="--opaque '{impl core::fmt::Debug for _}' \
                 --opaque '{impl core::fmt::Display for _}' \
                 --opaque '{impl mini_stf::tipos::HashTreeRoot for _}'"

echo "=== 2. restaurar lo escrito a mano ==="
cp supuestos/TypesExternal.lean supuestos/FunsExternal.lean \
   proofs/lean/MiniStf/Assumptions/
cp supuestos/RevisarAxiomas.lean proofs/lean/
cp teoremas/ProofObligations.lean proofs/lean/MiniStf/Verification/

echo "=== 3. compilar ==="
# El log se guarda porque de ahi sale el chequeo del paso 4. Con `pipefail`,
# si `lake build` falla el script corta aca.
(cd proofs/lean && lake build 2>&1 | tee build.log)

echo "=== 4. chequear la base de confianza ==="
# Falla si aparece un axioma que no estaba, si un resultado cambia de que
# depende, o si falta o sobra alguno. Lo esperado esta en axiomas-esperados.txt.
bash chequear-axiomas.sh proofs/lean/build.log

echo "=== listo ==="
