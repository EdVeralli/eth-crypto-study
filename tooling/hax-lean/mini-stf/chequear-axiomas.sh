#!/usr/bin/env bash
# Frena el build si cambia la base de confianza.
#
#     bash chequear-axiomas.sh build.log            compara y falla si difiere
#     bash chequear-axiomas.sh --fijar build.log    reescribe lo esperado
#
# `build.log` es la salida de `lake build`, que trae un `#print axioms` por
# cada resultado de teoremas/ProofObligations.lean. `regenerar.sh` lo corre
# solo, al final. Es shell y awk porque adentro del contenedor no hay python.
#
# Falla si:
#   - algun teorema usa `sorryAx`, o el build aviso de un `sorry`;
#   - el log no trae un resultado por cada `#print axioms` del archivo;
#   - un resultado sale dos veces;
#   - el archivo de teoremas declara algo con el nombre de un modulo extraido
#     (ver "nombres tapados" mas abajo);
#   - lo que sale no es IGUAL a axiomas-esperados.txt: un axioma que no
#     estaba, un teorema que cambio de que depende, un teorema que falta o
#     sobra, o una declaracion `axiom` u `opaque` nueva en supuestos/ o
#     teoremas/. Un `opaque` no es un axioma y `#print axioms` no lo
#     muestra; se lista igual, para que agregar uno quede a la vista.
#
# Cambiar la base de confianza a proposito es correr `--fijar` y commitear
# axiomas-esperados.txt: queda a la vista en el diff del commit.
set -euo pipefail
export LC_ALL=C

modo=chequear
if [ "${1:-}" = "--fijar" ]; then
  modo=fijar
  shift
fi
if [ $# -ne 1 ] || [ ! -f "$1" ]; then
  echo "uso: bash chequear-axiomas.sh [--fijar] build.log" >&2
  exit 2
fi
LOG="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"

cd "$(dirname "$0")"
ESPERADO=axiomas-esperados.txt
# `ProofObligations.lean` es el indice, con los `#print axioms`; los teoremas
# estan en los modulos de `teoremas/ProofObligations/`.
TEOREMAS="teoremas/ProofObligations.lean teoremas/ProofObligations/*.lean teoremas/ContraLeanSpec.lean"

falla() {
  echo "" >&2
  echo "CHEQUEO DE AXIOMAS: FALLA" >&2
  echo "  $*" >&2
  exit 1
}

T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT

# --- 1. sorry ---------------------------------------------------------------
if grep -q "sorryAx" "$LOG"; then
  falla "hay sorryAx: algun teorema quedo sin demostrar"
fi
if grep -q "declaration uses .sorry." "$LOG"; then
  falla "el build aviso de una declaracion con sorry"
fi

# --- 2. un renglon por teorema, con sus axiomas ordenados --------------------
awk -v q="'" '
  function cerrar(   n, i, j, t, a, s) {
    sub(/\].*$/, "", lista)
    gsub(/[ \t]+/, "", lista)
    n = split(lista, a, ",")
    for (i = 2; i <= n; i++) {
      t = a[i]; j = i - 1
      while (j >= 1 && (a[j] "") > (t "")) { a[j + 1] = a[j]; j-- }
      a[j + 1] = t
    }
    s = ""
    for (i = 1; i <= n; i++)
      if (a[i] != "") s = s (s == "" ? "" : ", ") a[i]
    print nombre ": " s
    abierto = 0
  }
  function nombre_de(antes,   n, partes) {
    n = split(antes, partes, q)
    return partes[n - 1]
  }
  BEGIN { M = " depends on axioms: ["; N = " does not depend on any axioms" }
  {
    if (abierto) {
      lista = lista $0
    } else {
      p = index($0, M)
      if (p > 0) {
        nombre = nombre_de(substr($0, 1, p - 1))
        lista = substr($0, p + length(M))
        abierto = 1
      } else {
        p = index($0, N)
        if (p > 0) print nombre_de(substr($0, 1, p - 1)) ": "
        next
      }
    }
    if (index(lista, "]") > 0) cerrar()
  }
' "$LOG" > "$T/teoremas"

n_log=$(wc -l < "$T/teoremas" | tr -d ' ')
n_archivo=$(cat $TEOREMAS | grep -c "^#print axioms " || true)
if [ "$n_log" -ne "$n_archivo" ]; then
  falla "los archivos de teoremas tienen $n_archivo \`#print axioms\` y el log trae $n_log resultados"
fi

repetidos=$(cut -d: -f1 "$T/teoremas" | sort | uniq -d)
if [ -n "$repetidos" ]; then
  falla "resultados repetidos: $(echo $repetidos)"
fi

# --- 3. nombres tapados -------------------------------------------------------
# Los teoremas nombran las funciones traducidas como `stf.state_transition`,
# con `open mini_stf`. Si el archivo de teoremas declarara algo llamado
# `stf.algo` (o abriera un `namespace stf`), un teorema podria estar hablando
# de esa declaracion y no de la funcion traducida, y `#print axioms` no lo
# notaria. Aca se prohibe: ninguna declaracion ni namespace del archivo
# puede empezar con el nombre de un modulo del crate.
# Lo mismo con el modelo de la especificacion: nada puede llamarse `LeanSpec`.
modulos="mini_stf|LeanSpec"
for f in src/*.rs; do
  m=$(basename "$f" .rs)
  [ "$m" = "lib" ] || modulos="$modulos|$m"
done
tapados=$(grep -n -E "^[[:space:]]*((private|protected|noncomputable|partial|unsafe|local|scoped)[[:space:]]+|@\[[^]]*\][[:space:]]*)*(def|abbrev|theorem|lemma|instance|structure|inductive|class|axiom|opaque|namespace|notation|macro|syntax)[[:space:]]+(_root_\.)?($modulos)(\.|[[:space:]]|\$)" $TEOREMAS || true)
if [ -n "$tapados" ]; then
  echo "$tapados" >&2
  falla "el archivo de teoremas declara nombres de un modulo extraido"
fi

# --- 4. lo que deberia salir --------------------------------------------------
cut -d: -f2- "$T/teoremas" | tr ',' '\n' | sed 's/^ *//' | grep -v '^$' | sort -u > "$T/permitidos"

: > "$T/declarados"
for f in supuestos/*.lean teoremas/*.lean teoremas/ProofObligations/*.lean; do
  { grep -E "^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+|@\[[^]]*\][[:space:]]*)*axiom[[:space:]]" "$f" || true; } \
    | sed -E 's/^.*axiom[[:space:]]+//; s/[[:space:]:({].*$//' \
    | sed "s|^|$f: |" >> "$T/declarados"
done

: > "$T/opacos"
for f in supuestos/*.lean teoremas/*.lean teoremas/ProofObligations/*.lean; do
  { grep -E "^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+|@\[[^]]*\][[:space:]]*)*opaque[[:space:]]" "$f" || true; } \
    | sed -E 's/^.*opaque[[:space:]]+//; s/[[:space:]:({].*$//' \
    | sed "s|^|$f: |" >> "$T/opacos"
done

{
  echo "# Base de confianza esperada."
  echo "#"
  echo "# La escribe \`bash chequear-axiomas.sh --fijar build.log\` y la compara"
  echo "# \`bash chequear-axiomas.sh build.log\`, que corre al final de regenerar.sh."
  echo "# No se edita a mano. Que es cada axioma esta en axiomas.txt."
  echo ""
  echo "== AXIOMAS QUE PUEDE USAR UN TEOREMA ($(wc -l < "$T/permitidos" | tr -d ' ')) =="
  cat "$T/permitidos"
  echo ""
  echo "== DECLARACIONES axiom ESCRITAS A MANO ($(wc -l < "$T/declarados" | tr -d ' ')) =="
  cat "$T/declarados"
  echo ""
  echo "== DECLARACIONES opaque ESCRITAS A MANO ($(wc -l < "$T/opacos" | tr -d ' ')) =="
  cat "$T/opacos"
  echo ""
  echo "== RESULTADOS, CADA UNO CON SUS AXIOMAS ($n_log) =="
  cat "$T/teoremas"
} > "$T/generado"

if [ "$modo" = "fijar" ]; then
  cp "$T/generado" "$ESPERADO"
  echo "chequeo de axiomas: $ESPERADO reescrito ($n_log resultados, $(wc -l < "$T/permitidos" | tr -d ' ') axiomas)"
  exit 0
fi

if [ ! -f "$ESPERADO" ]; then
  falla "no existe $ESPERADO (se crea con --fijar)"
fi
if ! diff -u "$ESPERADO" "$T/generado" > "$T/diff"; then
  cat "$T/diff" >&2
  falla "la base de confianza no es la esperada (renglones con - se esperaban, con + salieron)"
fi

echo "chequeo de axiomas: ok ($n_log resultados, $(wc -l < "$T/permitidos" | tr -d ' ') axiomas, ninguno fuera de lo esperado)"
