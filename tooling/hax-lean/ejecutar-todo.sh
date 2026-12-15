#!/usr/bin/env bash
# Un solo comando para comprobar todo lo que se entrega de mini-stf, sin
# pasos a mano. Se corre AFUERA del contenedor, desde un clon del
# repositorio. Lo unico que pide es Docker y red.
#
#     cd tooling/hax-lean
#     bash ejecutar-todo.sh                    corre los siete pasos
#     bash ejecutar-todo.sh verificar copia    corre solo esos
#
# Los pasos, en orden:
#
#   imagen       construye la imagen del Dockerfile, si no esta
#   verificar    mini-stf/verificar.sh: los tests de Rust, la traduccion a
#                Lean, el build de Lean y el chequeo de axiomas
#   diferencial  mini-stf-diferencial/correr.sh: mini-stf contra el crate
#                de ethlambda, sobre las mismas entradas
#   python       esos mismos casos, por la especificacion en Python
#   modelo       esos mismos casos, por el modelo en Lean de la
#                especificacion
#   ejemplo      el ejemplo minimo de la raiz pendiente repetida
#   copia        mini-stf/chequear-copia.sh: los siete archivos copiados de
#                ethlambda siguen siendo los mismos
#
# Cada paso es un comando que ya existia y esta documentado en su README.
# Este script no agrega ningun chequeo: los corre en orden, mira el codigo
# de salida de cada uno, guarda su salida completa en salida/<paso>.log y
# arma el resumen, que tambien queda en salida/resumen.txt.
#
# Sale con 0 solo si todos los pasos pedidos terminaron bien. Si un paso
# falla, los que dependen de el no se corren; los demas si.
#
# Variables, todas opcionales:
#   DOCKER     como se llama a Docker. Por ejemplo: DOCKER="sudo docker"
#   IMAGEN     nombre de la imagen. Por defecto, hax-lean
#   VOLUMENES  prefijo para los volumenes de Docker, para no mezclarlos con
#              otros. Por defecto, ninguno
#
#   CARGO_BUILD_JOBS  cuantos trabajos de compilacion de Rust corren a la
#              vez. Por defecto, los que decida cargo. Con poca memoria
#              el paso diferencial puede caerse compilando una dependencia
#              de ethlambda ("Killed signal terminated program cc1plus"):
#              CARGO_BUILD_JOBS=1 lo evita, y tarda mas
#   VERBOSO    VERBOSO=1 muestra en pantalla la salida completa de cada
#              paso, sin filtrar. Son decenas de miles de renglones
#   DENTRO     DENTRO=1 corre cada paso aca mismo, sin levantar
#              contenedores. Es como lo usa la imagen "todo adentro"
#              (Dockerfile.paquete), donde este script ya esta adentro de
#              un contenedor con las herramientas. Ahi no se usa DOCKER.
#
# Las mediciones de costo (mini-stf-diferencial/medir.sh) no entran: dan
# tiempos, no un si o un no.
set -uo pipefail   # sin -e a proposito: un paso que falla no corta el script

cd "$(dirname "$0")"
AQUI="$PWD"

DOCKER="${DOCKER:-docker}"
IMAGEN="${IMAGEN:-hax-lean}"
V="${VOLUMENES:-}"
PLATAFORMA="--platform linux/amd64"
UV=ghcr.io/astral-sh/uv:python3.12-bookworm-slim
CASOS=/hax/mini-stf-diferencial/salida/casos.txt
PYTHON=/hax/mini-stf-diferencial/salida/python.txt

# Se le pasa a los contenedores que compilan Rust, si viene puesta.
JOBS=""
if [ -n "${CARGO_BUILD_JOBS:-}" ]; then JOBS="-e CARGO_BUILD_JOBS=$CARGO_BUILD_JOBS"; fi

TODOS="imagen verificar diferencial python modelo ejemplo copia"
PEDIDOS="${*:-$TODOS}"

for p in $PEDIDOS; do
  case " $TODOS " in
    *" $p "*) ;;
    *) echo "paso desconocido: $p" >&2
       echo "los pasos son: $TODOS" >&2
       exit 2 ;;
  esac
done

# --- los pasos ---------------------------------------------------------------

DENTRO="${DENTRO:-}"
if [ "$DENTRO" = 1 ]; then
  CASOS="$AQUI/mini-stf-diferencial/salida/casos.txt"
  PYTHON="$AQUI/mini-stf-diferencial/salida/python.txt"
  export SPEC_DIR="${SPEC_DIR:-/spec}"
  mkdir -p "$SPEC_DIR"
fi

paso_imagen() {
  if [ "$DENTRO" = 1 ]; then
    echo "se corre adentro de la imagen"
  elif $DOCKER image inspect "$IMAGEN" > /dev/null 2>&1; then
    echo "la imagen $IMAGEN ya esta"
  else
    $DOCKER build $PLATAFORMA -t "$IMAGEN" .
  fi
}

paso_verificar() {
  if [ "$DENTRO" = 1 ]; then
    (cd "$AQUI/mini-stf" && bash verificar.sh); return
  fi
  $DOCKER run --rm $PLATAFORMA $JOBS \
    -v "$AQUI/mini-stf:/work" \
    -v "${V}hax-cargo:/root/.cargo/registry" \
    -v "${V}hax-cache:/root/.cache/hax" \
    -v "${V}hax-elan:/root/.elan" \
    "$IMAGEN" bash -c 'cd /work && bash verificar.sh'
}

paso_diferencial() {
  if [ "$DENTRO" = 1 ]; then
    CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/target}" VOLCAR_CASOS="$CASOS" \
      bash "$AQUI/mini-stf-diferencial/correr.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA $JOBS \
    -v "$AQUI:/hax" \
    -v "${V}dif-target:/target" -e CARGO_TARGET_DIR=/target \
    -e VOLCAR_CASOS="$CASOS" \
    -v "${V}dif-cargo-registry:/root/.cargo/registry" \
    -v "${V}dif-cargo-git:/root/.cargo/git" \
    -v "${V}dif-rustup:/root/.rustup" \
    "$IMAGEN" bash /hax/mini-stf-diferencial/correr.sh
}

paso_python() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf-diferencial/python.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax" -v "${V}spec-python:/spec" \
    "$UV" bash /hax/mini-stf-diferencial/python.sh
}

paso_modelo() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf/oraculo.sh" "$CASOS" "$PYTHON"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax" -v "${V}hax-elan:/root/.elan" \
    "$IMAGEN" bash /hax/mini-stf/oraculo.sh "$CASOS" "$PYTHON"
}

paso_ejemplo() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf-diferencial/raiz-repetida/reproducir.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI:/hax:ro" -v "${V}raiz-repetida:/spec" \
    "$UV" bash /hax/mini-stf-diferencial/raiz-repetida/reproducir.sh
}

paso_copia() {
  if [ "$DENTRO" = 1 ]; then
    bash "$AQUI/mini-stf/chequear-copia.sh"; return
  fi
  $DOCKER run --rm $PLATAFORMA \
    -v "$AQUI/mini-stf:/work:ro" \
    "$IMAGEN" bash /work/chequear-copia.sh
}

# De que depende cada paso. Un paso se saltea solo si uno de estos fallo o
# se salteo en esta misma corrida.
depende_de() {
  case "$1" in
    verificar|diferencial|copia) echo "imagen" ;;
    python) echo "diferencial" ;;
    modelo) echo "verificar diferencial python" ;;
    *) echo "" ;;
  esac
}

# El renglon de cada paso en el resumen: lo que el propio paso informa.
dato() {
  local log="salida/$1.log"
  case "$1" in
    imagen) tail -1 "$log" | cut -c1-60 ;;
    verificar)
      local t b a
      t=$(grep -a -m1 'test result:' "$log" | sed 's/.*ok\. \([0-9]*\) passed.*/\1 tests/')
      b=$(grep -a -m1 'Build completed' "$log" | sed 's/.*(\(.*\))\./\1/')
      a=$(grep -a -m1 'chequeo de axiomas:' "$log" | sed 's/.*(\([^,]*, [^,]*\),.*/\1/')
      echo "$t; $b; $a" ;;
    diferencial)
      grep -a -m1 'test result:' "$log" | sed 's/test result: ok\. //; s/; 0 measured.*//' ;;
    python) grep -a 'diferencias no esperadas:' "$log" | tail -1 ;;
    modelo)
      echo "contra ethlambda, $(grep -a -m1 'diferencias no esperadas:' "$log");" \
           "contra el Python, $(grep -a '^diferencias:' "$log" | tail -1)" ;;
    ejemplo|copia) tail -1 "$log" ;;
  esac
}

# Que hace cada paso y para que, dicho antes de correrlo.
explicar() {
  case "$1" in
    imagen) cat <<'FIN'
  Que hace:  arma la imagen de Docker con las herramientas (Rust, hax,
             Charon, Aeneas, Lean), si todavia no esta.
  Para que:  todos los pasos que siguen corren adentro de esa imagen, con
             versiones fijas, para que den lo mismo en cualquier maquina.
  Tarda:     nada si ya esta; unos 8 minutos si hay que armarla.
FIN
    ;;
    verificar) cat <<'FIN'
  Que hace:  A. corre los 30 tests del Rust de mini-stf;
             B. traduce ese Rust a Lean (hax + Charon + Aeneas);
             C. compila el Lean: ahi Lean revisa, una por una, las
                demostraciones escritas a mano sobre el codigo traducido;
             D. comprueba de que axiomas depende cada resultado, contra
                la lista esperada.
  Para que:  es el nucleo de lo que se entrega. Si termina bien, Lean
             acepto los 329 resultados y ninguno se apoya en un axioma
             que no este declarado.
  Tarda:     unos 15 a 30 minutos la primera vez. Casi todo es bajar
             Mathlib ya compilada (varios GB) y compilar los teoremas,
             que son catorce modulos: se ve cuando termina cada uno, y el
             mas largo tarda unos dos minutos.
FIN
    ;;
    diferencial) cat <<'FIN'
  Que hace:  baja el crate real de ethlambda (commit db13562), le aplica
             el parche que mandaron en dic 2026 (esta en
             mini-stf-diferencial/parche/) y corre las mismas entradas
             por ese crate y por mini-stf: 26.144 casos (estado +
             bloque), validos, invalidos y mal formados.
  Para que:  mini-stf es una copia adaptada del codigo de ethlambda. Esto
             comprueba, ejecutando, que la copia hace lo mismo que el
             original: acepta y rechaza los mismos casos y deja el mismo
             estado.
  Tarda:     unos 10 minutos la primera vez: compila ethlambda y sus
             dependencias. Los tests en si tardan un minuto y medio.
FIN
    ;;
    python) cat <<'FIN'
  Que hace:  corre esos mismos 26.144 casos por la especificacion
             original en Python (leanSpec) y compara con ethlambda.
  Para que:  ver que ethlambda hace lo que dice la especificacion. Cada
             renglon de la tabla es: cuantos casos, que hizo ethlambda,
             que hizo el Python.
  Tarda:     medio minuto.
FIN
    ;;
    modelo) cat <<'FIN'
  Que hace:  corre esos mismos casos por la especificacion escrita en
             Lean (formal-leanSpec, de Nyx) y compara, primero contra
             ethlambda y despues contra el Python.
  Para que:  los teoremas de mini-stf se apoyan en ese modelo en Lean.
             Esto comprueba, ejecutando, si el modelo hace lo mismo que
             el Python. Coinciden salvo en 44 casos, que estan
             documentados: estados con una raiz pendiente repetida.
  Tarda:     unos 3 minutos.
FIN
    ;;
    ejemplo) cat <<'FIN'
  Que hace:  corre un ejemplo minimo (un validador, la misma raiz
             pendiente dos veces) por el Python y por el modelo en Lean,
             bajados de sus propios repositorios.
  Para que:  mostrar, sin usar nada de mini-stf ni de ethlambda, la
             diferencia entre los dos: el Python junta la raiz repetida
             y el modelo en Lean no. Que la diferencia aparezca es el
             resultado esperado.
  Tarda:     unos 2 minutos.
FIN
    ;;
    copia) cat <<'FIN'
  Que hace:  baja de GitHub los siete archivos de ethlambda de los que se
             copio mini-stf y los compara con los del commit fijado.
  Para que:  avisar si ethlambda cambio esos archivos despues de la
             copia. Si cambiaron, lo demostrado vale para la version
             copiada y no necesariamente para la nueva.
  Tarda:     unos segundos.
FIN
    ;;
  esac
}

# Lo que se muestra en pantalla de la salida de un paso mientras corre: los
# titulos, los resultados y, de lo repetitivo, un renglon cada tanto. La
# salida entera queda siempre en salida/<paso>.log.
mostrar() {
  if [ "${VERBOSO:-}" = 1 ]; then
    cat
    return
  fi
  local l n=0 c=0
  while IFS= read -r l; do
    case "$l" in
      *"depends on axioms"*) ;;
      "✔ ["*|"ℹ ["*|"⚠ ["*)
        n=$((n + 1))
        case "$l" in
          *MiniStf*|*LeanSpec*|*Oraculo*) printf '    %s\n' "${l:0:110}" ;;
          *) [ $((n % 150)) = 0 ] && printf '    %s\n' "${l:0:110}" ;;
        esac ;;
      *" Compiling "*|*" Downloaded "*|*" Downloading "*)
        c=$((c + 1))
        case "$l" in
          *mini-stf*|*ethlambda*) printf '    %s\n' "${l:0:110}" ;;
          *) [ $((c % 40)) = 1 ] && printf '    %s  (y siguen)\n' "${l:0:90}" ;;
        esac ;;
      "=== "*|"--- "*|"== "*|"running "*" tests"|"test "*" ... "*|"test result:"*|\
      *"Build completed"*|"chequeo de"*|"casos:"*|*"iferencias"*|[0-9]*"	"*|\
      "Estado de entrada"*|"votos ["*|"  leanSpec"*|"  modelo en Lean"*|\
      "Reproducido"*|"No se reproduce"*|"Dan distinto"*|\
      "ethlambda: fijado"*|"igual "*|"revisado "*|"CAMBIO"*|"MAL"*|"los siete"*|\
      "info: "*|*" Finished "*|*" Running "*|*"error"*|"✖"*|"la imagen "*|"se corre "*|\
      "#"[0-9]*" DONE"*|"#"[0-9]*" ["*)
        printf '    %s\n' "${l:0:150}" ;;
    esac
  done
}

# Mientras un paso corre, avisa cada dos minutos que sigue vivo.
latido() {
  local m=0 s=""
  # Al cortarlo se lleva a su `sleep`: si no, el `sleep` queda vivo con la
  # salida abierta y demora a quien este leyendo de un pipe.
  trap 'kill "$s" 2> /dev/null; exit 0' TERM
  while :; do
    sleep 120 &
    s=$!
    wait "$s"
    m=$((m + 2))
    echo "    ... sigue corriendo (van $m min)"
  done
}

# --- correrlos ---------------------------------------------------------------

total=0
for p in $PEDIDOS; do total=$((total + 1)); done
echo "Comprobacion de mini-stf: $total pasos, uno atras del otro."
echo "De cada paso se dice que hace y para que, y se muestra lo principal"
echo "de su salida mientras corre. La salida entera queda en salida/<paso>.log."
echo "Al final hay un resumen con un renglon por paso."
numero=0

mkdir -p salida
: > salida/resumen.txt
fallo=0

for p in $PEDIDOS; do
  falta=""
  for d in $(depende_de "$p"); do
    e="estado_$d"
    case "${!e:-}" in
      FALLO|SALTEADO) falta="$d" ;;
    esac
  done
  if [ -n "$falta" ]; then
    numero=$((numero + 1))
    eval "estado_$p=SALTEADO"
    fallo=1
    printf '%-12s %-9s %s\n' "$p" "SALTEADO" "depende de $falta" | tee -a salida/resumen.txt
    continue
  fi

  numero=$((numero + 1))
  echo
  echo "=============================================================================="
  echo "=== paso $numero de $total: $p   (la salida completa va a salida/$p.log)"
  echo "=============================================================================="
  explicar "$p"
  echo "  Corriendo:"
  inicio=$(date +%s)
  latido &
  vivo=$!
  "paso_$p" 2>&1 | tee "salida/$p.log" | mostrar
  codigo=${PIPESTATUS[0]}
  kill "$vivo" 2> /dev/null
  wait "$vivo" 2> /dev/null
  echo "  Resultado:"
  seg=$(( $(date +%s) - inicio ))
  duracion="$(( seg / 60 )) min $(( seg % 60 )) s"
  if [ "$codigo" = 0 ]; then
    eval "estado_$p=ok"
    printf '%-12s %-9s %s  [%s]\n' "$p" "ok" "$(dato "$p")" "$duracion" | tee -a salida/resumen.txt
  else
    eval "estado_$p=FALLO"
    fallo=1
    printf '%-12s %-9s %s  [%s]\n' "$p" "FALLO" "codigo $codigo; ver salida/$p.log" "$duracion" | tee -a salida/resumen.txt
    if grep -a -q 'Killed signal\|signal: 9' "salida/$p.log"; then
      echo "  Pista: al compilador lo mataron, casi seguro por falta de memoria."
      echo "         No es un test que falla. Probar de nuevo con CARGO_BUILD_JOBS=1"
      if [ "$DENTRO" = 1 ]; then
        echo "         (docker run --rm -e CARGO_BUILD_JOBS=1 ...)."
      else
        echo "         (CARGO_BUILD_JOBS=1 bash ejecutar-todo.sh)."
      fi
    fi
    if [ "$DENTRO" = 1 ]; then
      # Adentro de la imagen el log se va con el contenedor: se muestra el final.
      echo "--- las ultimas 40 lineas de salida/$p.log ---"
      tail -40 "salida/$p.log"
      echo "--- fin de salida/$p.log ---"
    fi
  fi
done

echo
echo "=== resumen ==="
cat salida/resumen.txt
if [ "$fallo" = 0 ]; then
  echo "TODO BIEN" | tee -a salida/resumen.txt
  exit 0
fi
echo "HAY PASOS QUE FALLARON O NO SE CORRIERON" | tee -a salida/resumen.txt
exit 1
