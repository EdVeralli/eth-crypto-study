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

echo "=== 1b. Charon y Aeneas son los esperados ==="
# hax los baja segun su version y chequea lo que baja. Aca se chequea ademas
# que sean los binarios con los que esta medido y demostrado todo: si no lo
# son, se corta antes de compilar nada.
grep -v '^#' herramientas-esperadas.txt \
  | (cd "$HOME/.cache/hax/tools" && sha256sum -c --quiet --strict -) || {
  echo "Charon o Aeneas no son los de herramientas-esperadas.txt" >&2
  exit 1
}

echo "=== 2. restaurar lo escrito a mano ==="
cp supuestos/TypesExternal.lean supuestos/FunsExternal.lean \
   proofs/lean/MiniStf/Assumptions/
cp supuestos/RevisarAxiomas.lean proofs/lean/
cp teoremas/ProofObligations.lean teoremas/ContraLeanSpec.lean \
   proofs/lean/MiniStf/Verification/
# Los modulos de `ProofObligations`. Se borra la carpeta antes de copiarla
# para que no quede un modulo viejo que ya no esta en `teoremas/`.
rm -rf proofs/lean/MiniStf/Verification/ProofObligations
cp -R teoremas/ProofObligations proofs/lean/MiniStf/Verification/

echo "=== 2b. el modelo de la especificacion ==="
# teoremas/ContraLeanSpec.lean compara lo traducido con el modelo en Lean de
# leanSpec (NyxFoundation/formal-leanSpec). hax no sabe de el: se agrega aca
# al proyecto Lean, fijado a un commit. Ese proyecto no tiene dependencias y
# compila sin tocarlo con el Lean de este paquete.
LEANSPEC_REV=ba7284513031eac5c66bfb8221d27b6154cf240b
if ! grep -q '^name = "LeanSpec"' proofs/lean/lakefile.toml; then
  cat >> proofs/lean/lakefile.toml <<FIN

[[require]]
name = "LeanSpec"
git = "https://github.com/NyxFoundation/formal-leanSpec"
rev = "$LEANSPEC_REV"
FIN
fi
# Sobre un checkout limpio no hay manifest y `lake build` lo arma entero.
# Si ya habia uno, `lake build` no le agrega dependencias: hay que pedirlo, y
# se pide solo esa. La variable evita que Mathlib baje su cache de nuevo.
if [ -f proofs/lean/lake-manifest.json ] \
   && ! grep -q '"name": "LeanSpec"' proofs/lean/lake-manifest.json; then
  (cd proofs/lean && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update LeanSpec)
fi

echo "=== 3. compilar ==="
# El log se guarda porque de ahi sale el chequeo del paso 4. Con `pipefail`,
# si `lake build` falla el script corta aca.
# `ContraLeanSpec` se pide por nombre: el modulo raiz que genera hax no lo
# importa, asi que `lake build` a secas no lo compilaria.
(cd proofs/lean && lake build MiniStf MiniStf.Verification.ContraLeanSpec 2>&1 \
   | tee build.log)
# El modelo tiene que ser el del commit fijado, no otro.
grep -q "\"rev\": \"$LEANSPEC_REV\"" proofs/lean/lake-manifest.json || {
  echo "el manifest no fija formal-leanSpec en $LEANSPEC_REV" >&2
  exit 1
}

echo "=== 4. chequear la base de confianza ==="
# Falla si aparece un axioma que no estaba, si un resultado cambia de que
# depende, o si falta o sobra alguno. Lo esperado esta en axiomas-esperados.txt.
bash chequear-axiomas.sh proofs/lean/build.log

echo "=== listo ==="
