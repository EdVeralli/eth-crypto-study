#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre el filtro de ruido de punta a punta, en su version simple y en su
# version en etapas, y va contando, en cada paso, que se ejecuta, con que
# comando y sobre que archivos.
set -u -o pipefail
cd /trabajo

TOTAL=14
paso=0
fallas=0
inicio=$(date +%s)

raya() { echo "=============================================================================="; }

titulo() { # titulo <texto>
  paso=$((paso + 1))
  echo; echo; raya
  echo " PASO $paso de $TOTAL: $1"
  raya
}

que()   { echo " Que:    $1"; shift; for l in "$@"; do echo "         $l"; done; }
donde() { echo " Donde:  $1"; shift; for l in "$@"; do echo "         $l"; done; }
nota()  { echo " Nota:   $1"; shift; for l in "$@"; do echo "         $l"; done; }

correr() { # correr <comando>: lo muestra y lo ejecuta
  echo; echo " \$ $1"
  if ! bash -c "$1" 2>&1 | sed -u 's/^/   | /'; then
    echo "   FALLO el comando de arriba."; fallas=$((fallas + 1))
  fi
}

pedir_a_z3() { # pedir_a_z3 <archivo.smt2> <respuesta esperada> <que significa>...
  local archivo="$1" esperado="$2" r t0
  shift 2
  echo; echo " \$ z3 salida/$archivo"
  t0=$(date +%s)
  r=$(timeout 300 z3 "salida/$archivo" 2>&1 | head -n 1)
  echo "   | ${r:-(sin respuesta)}      [tardo $(( $(date +%s) - t0 )) s]"
  if [ "$r" = "$esperado" ]; then
    echo "   BIEN: se esperaba '$esperado'. $1"
  else
    echo "   FALLO: se esperaba '$esperado'. $1"; fallas=$((fallas + 1))
  fi
  shift
  for l in "$@"; do echo "         $l"; done
}

simular() { # simular <nombre> <archivos para iverilog>...
  local nombre="$1" s
  shift
  echo; echo " \$ iverilog -g2012 -s banco_filtro -o /tmp/$nombre.vvp $*"
  if ! iverilog -g2012 -s banco_filtro -o "/tmp/$nombre.vvp" "$@" 2>&1 | sed 's/^/   | /'; then
    echo "   FALLO: iverilog no pudo compilar."; fallas=$((fallas + 1)); return
  fi
  echo " \$ vvp -n /tmp/$nombre.vvp"
  s=$(vvp -n "/tmp/$nombre.vvp" 2>&1)
  echo "$s" | sed 's/^/   | /'
  if ! echo "$s" | grep -q "^RESULTADO: BIEN"; then
    echo "   FALLO: la simulacion no coincide con Lean."; fallas=$((fallas + 1))
  fi
}

# El comparador de Verilog que trae lambda-hdl. Lo baja lake en el paso 4.
LEC=.lake/packages/lambda-hdl/scripts/lec.py
# Argumentos de mas para el comparador. Vacio, salvo al comparar contra piezas.
LEC_EXTRA=""
# El evaluador de variantes que trae lambda-hdl. Tambien lo baja lake.
EVAL=.lake/packages/lambda-hdl/scripts/eval_design.py
# Como se comporta cada pieza del chip iCE40, segun Yosys.
MODELOS=/usr/share/yosys/ice40/cells_sim.v

evaluar() { # evaluar <true|false> <variante.sv> [--con-medida] <que significa>...
  local esperado="$1" variante="$2" medida="--skip-pnr " mostrar='"verified_pass"|"result"' s r t0
  shift 2
  if [ "$1" = "--con-medida" ]; then
    medida=""; mostrar="$mostrar|\"pnr_ok\"|\"nextpnr_ecp5\""; shift
  fi
  echo; echo " \$ python3 -I $EVAL Filtro --gen-dir /tmp/evaluador --sv $variante --allow-no-z3 $medida| grep ..."
  t0=$(date +%s)
  s=$(timeout 600 python3 -I "$EVAL" Filtro --gen-dir /tmp/evaluador --sv "$variante" --allow-no-z3 $medida 2>&1)
  echo "$s" | grep -E "$mostrar" | sed 's/^ *//; s/ (unbounded[^"]*//; s/ (log: [^"]*//; s/^/   | /'
  r=$(echo "$s" | sed -n 's/.*"verified_pass": \([a-z]*\).*/\1/p' | head -n 1)
  echo "   [tardo $(( $(date +%s) - t0 )) s]"
  if [ "$r" = "$esperado" ]; then
    echo "   BIEN: se esperaba 'verified_pass: $esperado'. $1"
  else
    echo "   FALLO: se esperaba 'verified_pass: $esperado' y dio '${r:-nada}'. $1"; fallas=$((fallas + 1))
  fi
  shift
  for l in "$@"; do echo "         $l"; done
}

comparar() { # comparar <modulo> <PROVED|FAIL> <patron.sv> <probado.sv> <que significa>...
  local modulo="$1" esperado="$2" patron="$3" probado="$4" s r t0
  shift 4
  echo; echo " \$ python3 -I $LEC $modulo $patron $probado ${LEC_EXTRA:+$LEC_EXTRA }--workdir /tmp/lec"
  t0=$(date +%s)
  s=$(timeout 300 python3 -I "$LEC" "$modulo" "$patron" "$probado" $LEC_EXTRA --workdir /tmp/lec 2>&1)
  echo "$s" | sed 's/^ *//; s/^/   | /'
  r=$(echo "$s" | sed -n 's/.*\[LEC \([A-Z]*\)\].*/\1/p' | tail -n 1)
  echo "   [tardo $(( $(date +%s) - t0 )) s]"
  if [ "$r" = "$esperado" ]; then
    echo "   BIEN: se esperaba '$esperado'. $1"
  else
    echo "   FALLO: se esperaba '$esperado' y dio '${r:-nada}'. $1"; fallas=$((fallas + 1))
  fi
  shift
  for l in "$@"; do echo "         $l"; done
}

mutar() { # mutar <original> <copia> <expresion de sed>
  # Hace la copia con un error a proposito y muestra el renglon cambiado.
  echo; echo " \$ sed '$3' $1 > $2"
  sed "$3" "$1" > "$2"
  if cmp -s "$1" "$2"; then
    echo "   FALLO: el cambio a proposito no cambio nada."; fallas=$((fallas + 1))
  else
    diff "$1" "$2" | grep '^[<>]' | sed 's/^< */antes:   /; s/^> */despues: /' | cut -c1-150 | sed 's/^/   | /'
  fi
}

copiar_con_otro_nombre() { # copiar_con_otro_nombre <original> <copia> <nombre viejo> <nombre nuevo>
  echo; echo " \$ sed 's/^module $3 /module $4 /' $1 > $2"
  sed "s/^module $3 /module $4 /" "$1" > "$2"
  if ! grep -q "^module $4 " "$2"; then
    echo "   FALLO: no quedo ningun modulo llamado $4."; fallas=$((fallas + 1))
  else
    echo "   | modulos de $2: $(grep '^module' "$2" | sed 's/^module \([A-Za-z0-9_]*\).*/\1/' | tr '\n' ' ')"
  fi
}

flipflops_de() { awk '/SB_DFF/ {n += $2} END {print n + 0}' "/tmp/medida/$1.piezas.txt" 2>/dev/null; }
piezas_de()    { awk '/Number of cells/ {print $NF}' "/tmp/medida/$1.piezas.txt" 2>/dev/null; }

a_piezas() { # a_piezas <modulo>: Yosys lo traduce a las piezas del chip
  correr "yosys -q -p 'read_verilog -sv salida/$1.sv; synth_ice40 -top $1 -json /tmp/medida/$1.json; write_verilog -noattr /tmp/medida/$1_piezas.v; tee -o /tmp/medida/$1.piezas.txt stat' && sed -n '/Number of cells/,\$p' /tmp/medida/$1.piezas.txt | grep ."
}

SEMILLAS="1 2 3 4 5"

medir() { # medir <modulo>: nextpnr lo acomoda en el chip, una vez por semilla
  local m="$1" semilla linea mhz
  : > "/tmp/medida/$m.mhz"
  for semilla in $SEMILLAS; do
    echo " \$ nextpnr-ice40 --hx8k --package ct256 --json /tmp/medida/$m.json --freq 50 --seed $semilla -q -l /tmp/medida/$m.$semilla.log"
    if ! nextpnr-ice40 --hx8k --package ct256 --json "/tmp/medida/$m.json" --freq 50 --seed "$semilla" -q -l "/tmp/medida/$m.$semilla.log" > /dev/null 2>&1; then
      echo "   FALLO: nextpnr no pudo acomodar $m."; fallas=$((fallas + 1)); continue
    fi
    linea=$(grep "Max frequency for clock" "/tmp/medida/$m.$semilla.log" | tail -n 1 | sed 's/^Info: //')
    mhz=$(echo "$linea" | sed -n 's/.*: \([0-9.]*\) MHz.*/\1/p')
    echo "   | ${linea:-(sin dato)}"
    if [ -n "$mhz" ]; then
      echo "$mhz" >> "/tmp/medida/$m.mhz"
    else
      echo "   FALLO: nextpnr no informo la velocidad de $m."; fallas=$((fallas + 1))
    fi
  done
}

minimo() { sort -g "/tmp/medida/$1.mhz" 2>/dev/null | head -n 1; }
maximo() { sort -g "/tmp/medida/$1.mhz" 2>/dev/null | tail -n 1; }

raya
echo " lambda-hdl: un filtro de ruido, y el mismo filtro rehecho para ir mas rapido"
raya
cat <<'TEXTO'
 Para que sirve esto: mostrar un caso donde lo que se gana con lambda-hdl
 es VELOCIDAD. lambda-hdl es un lenguaje para describir circuitos
 digitales, escrito dentro de Lean 4.

 El circuito. Un sensor entrega una lectura por tic del reloj: un numero
 de 0 a 255. Cada tanto una lectura sale mal (ruido). El filtro mira las
 tres ultimas lecturas y saca LA DEL MEDIO: ni la mas chica ni la mas
 grande.

   entran:  20, 21, 200, 22, 23            (el 200 es ruido)
   de 20, 21 y 200, la del medio es 21
   de 21, 200 y 22, la del medio es 22
   de 200, 22 y 23, la del medio es 23
   salen:   21, 22, 23                     (el 200 no sale)

 El cambio. El mismo filtro se arma de dos maneras:

   SIMPLE:     [ventana] -> C C C -> [sal]
   EN ETAPAS:  [ventana] -> C -> [r] -> C -> [r] -> C -> [sal]

   C es una comparacion. Los corchetes son registros: guardan un valor de
   un tic al siguiente. La ventana son las tres ultimas lecturas.

 En un tic, la senal tiene que atravesar todo lo que hay entre un registro
 y el siguiente. En el filtro simple son tres comparaciones en fila. En el
 filtro en etapas, una sola. Por eso el tic del filtro en etapas puede
 durar menos: el reloj puede ir mas rapido y entran mas lecturas por
 segundo. Rehacer un circuito por dentro sin cambiar lo que hace se llama
 "refactor".

 Lo que no puede cambiar es lo que sale. El filtro en etapas tiene que
 sacar exactamente lo mismo que el simple, 2 tics despues. Eso no se
 prueba con ejemplos. Se DEMUESTRA, para cualquier tira de lecturas, de
 cualquier largo.

 Donde esta el riesgo. Al partir en etapas, los valores que una etapa no
 usa tienen que ESPERAR un tic en un registro, para llegar a la etapa
 siguiente junto con los demas. Si uno no espera, se mezclan lecturas de
 tics distintos. Es un error facil de cometer y dificil de ver. Aca hay un
 filtro roto a proposito con ese error, para ver quien lo descubre.

 Lo que se usa de lambda-hdl POR PRIMERA VEZ en estas demos:
   - Pipeline.delayMatch: arma los registros de espera.
   - Pipeline.Pipe4Spec y su teorema pipe4_refines_spec: la descripcion
     de una "tuberia" de etapas, y la prueba de que saca lo mismo, mas
     tarde.
   - AutoPipeline.autoPipelineModule: parte un calculo en etapas SOLA.
   - Estimate.reportPPA: estima la velocidad sin salir de Lean.
   - scripts/eval_design.py: el evaluador de variantes. Se le da un
     circuito de referencia y una variante, y dice si la variante se
     comporta igual.
   - El modo del comparador de Verilog que compara contra las piezas de
     un chip (--cand-cells).
 Y una herramienta de afuera que tampoco se habia usado: nextpnr, que
 mide la velocidad para un chip concreto.

 Por que no aparece el sensor:
   lambda-hdl describe la parte LOGICA de un circuito. Las lecturas llegan
   ya hechas numero. El sensor y el conversor que las produce no estan
   modelados. La lista completa de lo que queda afuera esta al final.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl-filtro del repo. Cada paso dice que se
 ejecuta ("Que"), sobre que archivos ("Donde") y muestra el comando con un
 signo $ adelante. Las lineas que empiezan con "|" son la salida real del
 comando.
TEXTO

titulo "Con que herramientas se corre"
que "Mostrar las versiones instaladas en la imagen. Para que sirve cada una:" \
    "  Lean     el lenguaje donde esta escrito todo. Revisa las" \
    "           demostraciones y corre la simulacion. lake es su armador." \
    "  Z3       un demostrador automatico. Busca un caso que rompa una regla." \
    "  firtool  traduce el circuito a Verilog por un segundo camino." \
    "  iverilog (Icarus Verilog) simula el Verilog, como si fuera el chip." \
    "  Yosys    lee Verilog. Aca hace dos trabajos: armar la comparacion de" \
    "           dos Verilog, y traducir un Verilog a las piezas de un chip." \
    "  ABC      un demostrador para circuitos. Viene con Yosys. Demuestra" \
    "           que dos Verilog sacan siempre lo mismo." \
    "  nextpnr  LA NUEVA. Toma las piezas que eligio Yosys y las acomoda" \
    "           dentro de un chip concreto: decide donde va cada una y por" \
    "           donde pasan los cables. Con eso calcula cuanto tarda la" \
    "           senal en el camino mas largo entre dos registros. De ahi" \
    "           sale la velocidad maxima del reloj." \
    "  Python   vuelve a hacer la cuenta por su cuenta." \
    "Verilog es el formato en que se entregan los circuitos digitales: lo" \
    "leen las herramientas de fabricacion y las de placas programables."
donde "Las instalo el Dockerfile. Lean esta en /opt/lean, firtool en" \
      "/opt/firtool y Z3 en /opt/z3."
correr "cat lean-toolchain"
correr "lean --version"
correr "lake --version"
correr "z3 --version"
correr "firtool --version | grep -i 'firtool\|circt' | sed 's/^ *//'"
correr "iverilog -V 2>/dev/null | head -n 1"
correr "yosys -V"
correr "nextpnr-ice40 --version 2>&1 | head -n 1"
correr "python3 --version"

titulo "Que version de lambda-hdl se usa"
que "El circuito usa lambda-hdl como biblioteca, sin copiar su codigo." \
    "La revision esta fijada: es la que revisamos (commit f262f06, 6 dic 2026)."
donde "lakefile.lean (lo que pedimos) y lake-manifest.json (lo que quedo fijado)."
correr "grep -n -A1 'require' lakefile.lean"
correr "grep -n '\"url\"\|\"rev\"' lake-manifest.json"

titulo "La cuenta y los dos circuitos, tal como estan escritos"
que "Mostrar tres cosas:" \
    "a) La cuenta, como funciones comunes de Lean: la del medio de tres" \
    "   lecturas. No es un circuito; es la vara contra la que se miden." \
    "b) El filtro simple: la ventana y las tres comparaciones en una regla." \
    "c) El filtro en etapas: la misma cuenta, repartida en tres reglas, con" \
    "   los registros de espera."
donde "Filtro/Mediana.lean y Filtro/Circuito.lean."
correr "sed -n '/^def menor/,/^  mayor (menor a b)/p' Filtro/Mediana.lean"
correr "sed -n '/^def laVentana/,/^  return/p' Filtro/Circuito.lean"
correr "sed -n '/^def cuerpoSimple/,/^  output \"salida\" salida/p' Filtro/Circuito.lean"
correr "sed -n '/^def cuerpoEnEtapas/,/^  output \"salida\" sal.val/p' Filtro/Circuito.lean"
nota "En el circuito: 'inputBV' es una entrada de varios bits, 'reg' un" \
     "registro, 'alwaysRule' una regla que corre en todos los tics, '<==' es" \
     "'guardar en el registro' y 'output' una salida. 'eMenor' y 'eMayor' son" \
     "un comparador con su selector." \
     "'Pipeline.delayMatch nombre N senal' es la pieza nueva: arma N" \
     "registros en fila y devuelve la senal N tics despues. Con N en 0 no" \
     "arma nada y devuelve la senal tal cual." \
     "El filtro bueno es 'cuerpoEnEtapas 1'. El roto a proposito es" \
     "'cuerpoEnEtapas 0': la tercera lectura no espera. Es cambiar un 1 por" \
     "un 0."

titulo "Compilar: Lean revisa todas las demostraciones"
que "lake baja lambda-hdl de GitHub en la revision fijada y compila." \
    "Compilar un archivo de teoremas ES revisar sus demostraciones: si una" \
    "estuviera mal, este paso falla. No hay otra etapa de 'verificar'."
donde "Lo bajado y lo compilado queda en /trabajo/.lake (dentro del contenedor)." \
      "Los teoremas estan en Filtro/TeoremasMediana.lean (sobre la cuenta)," \
      "Filtro/TeoremasCircuito.lean (sobre los circuitos) y" \
      "Filtro/Ejemplos.lean (casos con numeros)."
nota "Tarda cerca de un minuto. Cada linea 'Built' es un archivo revisado."
correr "lake build"
cat <<'TEXTO'

 Los teoremas principales que acaba de revisar. Hablan de las salidas de
 los circuitos y valen para cualquier tira de lecturas, de cualquier largo:

   mantiene_el_comportamiento
                             EL PRINCIPAL. El filtro en etapas saca en el
                             tic t+2 lo mismo que el filtro simple en el
                             tic t.
   tic_a_tic                 lo mismo, dicho de otra forma: en cada tic
                             saca lo mismo que el simple con 2 tics de
                             espera.
   el_simple_saca_la_mediana el filtro simple saca la del medio de tres
                             lecturas seguidas.
   un_pico_no_sale_del_filtro
                             si de tres lecturas seguidas dos estan entre
                             un piso y un techo, lo que sale tambien. La
                             tercera puede valer cualquier cosa.
   paso_etapas               un tic del circuito en etapas es un tic de la
                             "tuberia" que describe lambda-hdl (Pipe4Spec).
   sigue_a_la_tuberia        de un tic a todos. Es el paso que lambda-hdl
                             no trae. Con el, su teorema
                             pipe4_refines_spec alcanza a este circuito.
   la_pieza_automatica_mantiene_el_comportamiento
                             el calculo que partio lambda-hdl solo saca, 2
                             tics despues, lo mismo que el calculo sin
                             partir.
   el_roto_no_filtra         el filtro roto devuelve las lecturas tal cual,
                             5 tics despues.
   en_subida_el_roto_no_se_nota
                             y con lecturas que suben parejo (o que bajan)
                             saca lo mismo que el bueno: una prueba con
                             una rampa no lo descubre.
   simular_en_etapas         simular el circuito con una lista de lecturas
                             da lo que dice la cuenta, sea cual sea la
                             lista.

 En Filtro/Ejemplos.lean estan los mismos hechos con numeros. Entre ellos
 el limite del filtro: dos lecturas malas seguidas SI salen
 (dos_picos_seguidos_salen). La del medio de tres tapa una, no dos.
TEXTO

titulo "De que axiomas depende cada teorema"
que "Pedirle a Lean la lista de axiomas que usa cada demostracion. Sirve" \
    "para ver que no haya trampa. Lo normal es propext, Classical.choice y" \
    "Quot.sound. No tiene que aparecer sorryAx (prueba sin terminar) ni" \
    "Lean.ofReduceBool (confiar en el compilador en lugar del nucleo)." \
    "Los dos ultimos son teoremas de lambda-hdl: el de la tuberia, que se" \
    "usa aca, y el de una fila de registros de espera."
donde "Auditoria.lean: una linea '#print axioms' por teorema."
correr "lake env lean Auditoria.lean"
if lake env lean Auditoria.lean 2>&1 | grep -q "sorryAx\|ofReduceBool"; then
  echo "   FALLO: aparece un axioma que no deberia."; fallas=$((fallas + 1))
else
  echo "   BIEN: no aparece sorryAx ni Lean.ofReduceBool."
fi

titulo "Simular los filtros en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Hace ocho cosas (G1 a G8):" \
    "pasa el chequeo estatico de lambda-hdl, lista las reglas, les da a los" \
    "filtros una historia de 17 tics, sigue 2000 tics mas, prueba el filtro" \
    "roto, muestra lo que armo sola la pieza automatica de lambda-hdl," \
    "muestra la estimacion de velocidad de lambda-hdl y escribe los archivos." \
    "Usa la semantica de referencia de lambda-hdl, la misma sobre la que" \
    "hablan los teoremas."
donde "El programa es Generar.lean. Escribe en /trabajo/salida. Antes se" \
      "vacia esa carpeta, para que todo lo que quede ahi sea recien generado."
nota "En G3 sale la historia: una fila por tic. Entra un 200 y despues un" \
     "0: mirar que no aparecen en las columnas 'simple' ni 'en etapas', y si" \
     "en la columna 'roto'. La columna 'en etapas' es la 'simple' corrida 2" \
     "filas hacia abajo." \
     "En G5 se ve con que pruebas se nota el filtro roto y con cuales no." \
     "En G6, los registros que puso sola la pieza automatica." \
     "En G7, la estimacion de lambda-hdl: 7 niveles contra 3."
correr "rm -rf salida && mkdir salida"
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog generado por lambda-hdl para los dos filtros. Es lo" \
    "que se le da a una herramienta de fabricacion o de placas programables." \
    "Cada regla quedo dentro del bloque 'always_ff', que se ejecuta en cada" \
    "tic del reloj." \
    "En el filtro simple, toda la cuenta es UN renglon, el que empieza con" \
    "'sal <='. Es muy largo: aca se muestra partido. Adentro tiene las tres" \
    "comparaciones, una dentro de la otra." \
    "En el filtro en etapas son renglones cortos, con una comparacion ('<')" \
    "cada uno: lo1 y hi1 comparten la misma, despues mid2 y despues sal."
donde "salida/FiltroSimple.sv y salida/FiltroEnEtapas.sv. Las formas de onda" \
      "de la historia quedaron en salida/FiltroSimple.vcd y" \
      "salida/FiltroEnEtapas.vcd (se abren con GTKWave)."
correr "sed -n '/always_ff/,\$p' salida/FiltroSimple.sv | fold -s -w 100"
correr "cat salida/FiltroEnEtapas.sv"
nota "'espera_c_d0' y 'espera_lo_d0' son los registros de espera. No estan" \
     "escritos en Circuito.lean: los armo Pipeline.delayMatch, con esos" \
     "nombres."

titulo "Z3 revisa las preguntas que arma lambda-hdl (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. lambda-hdl le arma, a partir del" \
    "circuito, preguntas del tipo 'existe algun caso donde...?'" \
    "  unsat = no existe ninguno." \
    "  sat   = existe: encontro un caso." \
    "Las entradas quedan libres: Z3 mira todas las lecturas posibles, no" \
    "casos sueltos." \
    "Para preguntar por DOS filtros a la vez se arma un circuito de" \
    "comparacion: adentro van los dos, con la misma entrada, y una" \
    "afirmacion: 'en este tic sacan lo mismo'. Un circuito adentro de otro" \
    "(submod) y las preguntas para disenos con partes ya se usaron en las" \
    "demos serie, I2C y WiFi. Lo nuevo es para que: comparar dos versiones" \
    "de un mismo circuito."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6." \
      "Los circuitos de comparacion estan al final de Filtro/Circuito.lean."
correr "sed -n '/^def comparacion /,/^  output \"iguales\"/p' Filtro/Circuito.lean"
echo; echo " -- a) El filtro en etapas contra el simple con 2 tics de espera --"
pedir_a_z3 Comparacion_bmc.smt2 unsat \
  "En 12 tics desde el encendido, con cualquier lectura en cada" \
  "tic, los dos sacan siempre lo mismo."
pedir_a_z3 Comparacion_induccion.smt2 unsat \
  "Paso de induccion: si sacaron lo mismo 6 tics seguidos," \
  "arrancando con cualquier cosa en los registros, en el siguiente" \
  "tambien. Con el anterior, sacan lo mismo para siempre." \
  "Es lo mismo que demostro Lean (tic_a_tic), por otro camino."
pedir_a_z3 Comparacion_induccion_corta.smt2 sat \
  "Para ver por que 6. Con 5 tics de historia Z3 encuentra un caso." \
  "No es un error del filtro: es un contenido de los registros que" \
  "nunca puede darse desde el encendido. Hacen falta 6 tics para que" \
  "todo lo que habia en los registros termine de salir: 3 de la" \
  "ventana y 3 de las etapas."
pedir_a_z3 Comparacion_sale_algo.smt2 sat \
  "Llega a salir algo distinto de cero: 'sacan lo mismo' no vale" \
  "porque los dos saquen siempre cero."
echo; echo " -- b) Control: el filtro roto a proposito --"
pedir_a_z3 ComparacionRota_bmc.smt2 sat \
  "Z3 encuentra lecturas con las que el filtro roto saca distinto" \
  "que el bueno."
echo
echo " El caso que encontro. Se le pide a Z3 que diga las lecturas que eligio,"
echo " y un programa aparte, en Python, rehace la cuenta con esas lecturas:"
correr "z3 salida/ComparacionRota_bmc.smt2 | python3 -I herramientas/caso_de_z3.py"
echo; echo " -- c) El filtro en etapas hecho a mano contra el que armo lambda-hdl solo --"
pedir_a_z3 ComparacionAutomatica_bmc.smt2 unsat \
  "En 12 tics desde el encendido sacan siempre lo mismo."
pedir_a_z3 ComparacionAutomatica_induccion.smt2 unsat \
  "Paso de induccion, con 6 tics. Con el anterior: el filtro armado" \
  "con la pieza automatica saca siempre lo mismo que el hecho a mano." \
  "Aca Z3 cubre algo que Lean no: Lean demostro la pieza automatica" \
  "sola, no el filtro entero armado con ella."

titulo "firtool, simulacion del Verilog y una cuenta aparte en Python"
que "Tres cosas, todas con herramientas que no son Lean:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "   Uno de los tres es el filtro automatico, que tiene un modulo adentro" \
    "   de otro." \
    "b) Icarus Verilog simula los cuatro filtros (simple, en etapas," \
    "   automatico y roto) con las mismas lecturas que uso Lean, tic por" \
    "   tic, y compara las salidas. Dos veces: con el Verilog directo y con" \
    "   el de firtool." \
    "c) Python vuelve a hacer la cuenta de otra manera: ordena las tres" \
    "   lecturas y se queda con la del medio. Despues busca las lecturas" \
    "   sueltas y mira que ninguna haya salido."
donde "Entradas: los .fir y los .sv de salida/. Banco de prueba:" \
      "herramientas/banco_filtro.sv. Lo que dio Lean, contra lo que se" \
      "compara: salida/traza_filtro_lean.txt. La cuenta en Python:" \
      "herramientas/mediana_con_python.py."
nota "Esto son casos, no una demostracion: los 2017 tics de la corrida." \
     "528 lecturas son de 128 o mas: si el Verilog comparara con signo, aca" \
     "se notaria."
echo; echo " -- a) firtool --"
for m in FiltroSimple FiltroEnEtapas FiltroAutomatico; do
  correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/$m.fir -o salida/${m}_firtool.sv && echo escrito salida/${m}_firtool.sv"
done
echo; echo " -- b) Verilog directo --"
simular filtro_directo herramientas/banco_filtro.sv salida/FiltroSimple.sv salida/FiltroEnEtapas.sv salida/FiltroAutomatico.sv salida/FiltroRoto.sv
echo; echo " -- b) Verilog de firtool (el filtro roto no pasa por firtool) --"
simular filtro_firtool herramientas/banco_filtro.sv salida/FiltroSimple_firtool.sv salida/FiltroEnEtapas_firtool.sv salida/FiltroAutomatico_firtool.sv salida/FiltroRoto.sv
echo; echo " -- c) La cuenta, otra vez, en Python --"
correr "python3 herramientas/mediana_con_python.py"

titulo "El comparador de lambda-hdl: el Verilog generado contra uno escrito a mano"
que "Hasta aca, lo demostrado habla del circuito segun Lean. Lo que se" \
    "fabricaria es el Verilog. Este paso achica esa distancia." \
    "Se escribio el filtro simple a mano, directo en Verilog, sin" \
    "lambda-hdl, y con la cuenta hecha de otra manera. Y se DEMUESTRA que" \
    "el Verilog generado saca siempre lo mismo. Se usa el comparador que" \
    "trae lambda-hdl. Hace dos cosas:" \
    "  1. Con Yosys arma un circuito 'comparador': los dos Verilog adentro," \
    "     con las mismas entradas, y una salida que se enciende si en algun" \
    "     tic sacan distinto." \
    "  2. Le pide a ABC que demuestre que esa salida no se enciende nunca." \
    "No son casos: es despues de un reset, con cualquier lectura en cada" \
    "tic, para siempre."
donde "herramientas/filtro_a_mano.sv (el escrito a mano) contra los .sv de" \
      "salida/. El comparador: $LEC" \
      "(lo bajo lake en el paso 4, con el resto de lambda-hdl)."
nota "'[LEC PROVED]' = demostrado: sacan siempre lo mismo." \
     "'[LEC FAIL]'   = encontro un caso donde sacan distinto." \
     "En su mensaje, 'unbounded' es 'sin limite de tics', y 'reset at cycle" \
     "0, then all inputs free' es 'un tic de reset y despues cualquier" \
     "entrada'." \
     "El comparador pide que los dos modulos se llamen igual. Por eso antes" \
     "de cada comparacion se hace una copia con el nombre cambiado, y nada" \
     "mas."
correr "sed -n '/^module FiltroAMano /,\$p' herramientas/filtro_a_mano.sv"
echo; echo " -- a) El filtro simple: el escrito a mano (patron) contra el generado --"
copiar_con_otro_nombre herramientas/filtro_a_mano.sv /tmp/a_mano_simple.sv FiltroAMano FiltroSimple
comparar FiltroSimple PROVED /tmp/a_mano_simple.sv salida/FiltroSimple.sv \
  "El filtro simple generado saca siempre lo mismo que el escrito" \
  "a mano."
echo; echo " -- b) EL REFACTOR: el escrito a mano con 2 tics de espera contra el filtro en etapas --"
copiar_con_otro_nombre herramientas/filtro_a_mano.sv /tmp/a_mano_con_espera.sv FiltroAManoConEspera FiltroEnEtapas
comparar FiltroEnEtapas PROVED /tmp/a_mano_con_espera.sv salida/FiltroEnEtapas.sv \
  "El filtro en etapas generado saca siempre lo mismo que el filtro" \
  "simple escrito a mano, 2 tics despues. Es el teorema principal," \
  "esta vez sobre el Verilog y sin Lean."
echo; echo " -- c) Lo mismo, contra el simple con espera que genero lambda-hdl --"
copiar_con_otro_nombre salida/FiltroSimpleConEspera.sv /tmp/simple_con_espera.sv FiltroSimpleConEspera FiltroEnEtapas
comparar FiltroEnEtapas PROVED /tmp/simple_con_espera.sv salida/FiltroEnEtapas.sv \
  "Es la misma comparacion que hizo Z3 en el paso 8, ahora sobre" \
  "el Verilog."
echo; echo " -- d) Control: el filtro roto a proposito --"
copiar_con_otro_nombre salida/FiltroRoto.sv /tmp/roto.sv FiltroRoto FiltroEnEtapas
comparar FiltroEnEtapas FAIL /tmp/a_mano_con_espera.sv /tmp/roto.sv \
  "El comparador nota el registro que falta: encuentra un caso" \
  "donde sacan distinto, a pocos tics del reset ('counterexample')."
echo; echo " -- e) Control: una copia del filtro en etapas con un error a proposito --"
echo " En la etapa 2 se da vuelta el selector: elige la mayor donde va la menor."
mutar salida/FiltroEnEtapas.sv /tmp/FiltroMutado.sv 's/? (hi1) : (espera_c_d0)/? (espera_c_d0) : (hi1)/'
comparar FiltroEnEtapas FAIL /tmp/a_mano_con_espera.sv /tmp/FiltroMutado.sv \
  "El comparador nota el cambio."
echo; echo " -- f) El filtro en etapas hecho a mano contra el que armo lambda-hdl solo --"
copiar_con_otro_nombre salida/FiltroAutomatico.sv /tmp/automatico.sv FiltroAutomatico FiltroEnEtapas
comparar FiltroEnEtapas PROVED salida/FiltroEnEtapas.sv /tmp/automatico.sv \
  "El filtro armado con la pieza automatica saca siempre lo mismo" \
  "que el hecho a mano."
echo; echo " -- g) Los generados contra los que salen por firtool --"
comparar FiltroSimple PROVED salida/FiltroSimple.sv salida/FiltroSimple_firtool.sv \
  "Filtro simple: los dos caminos al Verilog sacan siempre lo mismo."
comparar FiltroEnEtapas PROVED salida/FiltroEnEtapas.sv salida/FiltroEnEtapas_firtool.sv \
  "Filtro en etapas: lo mismo."
comparar FiltroAutomatico PROVED salida/FiltroAutomatico.sv salida/FiltroAutomatico_firtool.sv \
  "Filtro automatico, con un modulo adentro de otro: lo mismo."

titulo "El evaluador de lambda-hdl: una variante contra su referencia"
que "lambda-hdl trae un guion para decidir si una VARIANTE de un circuito" \
    "se puede usar en lugar del circuito de REFERENCIA. En lambda-hdl se usa" \
    "para probar variantes que propone una IA. Aca la variante es nuestro" \
    "filtro en etapas. Revisa dos cosas:" \
    "  1. Que la variante saque siempre lo mismo que la referencia (con el" \
    "     comparador del paso 10)." \
    "  2. Que siga sacando lo mismo despues de traducirla a las piezas de un" \
    "     chip. La traduce con Yosys, para un chip ECP5 de Lattice, y compara" \
    "     esas piezas contra la referencia." \
    "Contesta con una ficha. El renglon que importa es 'verified_pass':" \
    "true es 'aprobada' y false es 'rechazada'." \
    "La referencia es el filtro simple con 2 tics de espera."
donde "El evaluador: $EVAL" \
      "(lo bajo lake en el paso 4). Trabaja en /tmp/evaluador. Busca la" \
      "referencia en un archivo que se llame como el modulo. Por eso se" \
      "hacen copias donde el modulo se llama 'Filtro' en todas: Filtro.sv es" \
      "la referencia y variante_*.sv son las variantes."
nota "De la ficha se muestran tres renglones. 'verified_pass' es el" \
     "veredicto. El primer 'result' es la comparacion de los dos Verilog. El" \
     "segundo, la de la referencia contra las piezas de la variante (el" \
     "archivo que termina en _eval_ecp5_gates.v)." \
     "'--allow-no-z3': el evaluador tambien sabe pasarle preguntas a Z3, pero" \
     "las busca con los nombres que usa lambda-hdl. Las de esta demo ya se" \
     "respondieron en el paso 8." \
     "'--skip-pnr': que no mida la velocidad. Mas abajo se ve por que."
mkdir -p /tmp/evaluador
copiar_con_otro_nombre salida/FiltroSimpleConEspera.sv /tmp/evaluador/Filtro.sv FiltroSimpleConEspera Filtro
copiar_con_otro_nombre salida/FiltroEnEtapas.sv /tmp/evaluador/variante_en_etapas.sv FiltroEnEtapas Filtro
copiar_con_otro_nombre salida/FiltroRoto.sv /tmp/evaluador/variante_rota.sv FiltroRoto Filtro
copiar_con_otro_nombre salida/FiltroAutomatico.sv /tmp/evaluador/variante_automatica.sv FiltroAutomatico Filtro
echo; echo " -- a) La variante: el filtro en etapas --"
evaluar true /tmp/evaluador/variante_en_etapas.sv \
  "El evaluador de lambda-hdl aprueba el" \
  "filtro en etapas como reemplazo del simple con espera: sacan" \
  "siempre lo mismo, tambien ya hecho piezas de un chip ECP5."
echo; echo " -- b) Control: el filtro roto como variante --"
evaluar false /tmp/evaluador/variante_rota.sv \
  "Lo rechaza. Sin este control," \
  "'aprobada' no diria nada."
echo; echo " -- c) La variante que armo lambda-hdl solo --"
evaluar true /tmp/evaluador/variante_automatica.sv \
  "Tambien aprueba el filtro armado con la" \
  "pieza automatica."
echo; echo " -- d) Y si se le pide que mida la velocidad --"
if command -v nextpnr-ecp5 > /dev/null 2>&1; then
  echo " Esta maquina tiene nextpnr-ecp5. Este punto muestra que pasa cuando"
  echo " falta, asi que aca se saltea."
else
  evaluar false /tmp/evaluador/variante_en_etapas.sv --con-medida \
    "Para medir usa nextpnr-ecp5, el" \
    "nextpnr para chips ECP5. Debian no lo trae, y esta imagen es" \
    "Debian. El evaluador no aprueba lo que no pudo medir, y esta bien" \
    "que sea asi. Las comparaciones siguen dando PROVED: lo que falta" \
    "es solo la medida. Por eso la medida de los pasos que siguen se" \
    "hace con el nextpnr para chips iCE40, que Debian si trae."
fi

titulo "Pasar a piezas de un chip: el costo, y que siguen sacando lo mismo (Yosys)"
que "Hasta aca los circuitos son descripciones. Para que existan hay que" \
    "armarlos con piezas fisicas. Eso hace Yosys en su trabajo de siempre:" \
    "lee el Verilog y lo traduce a las piezas de un chip concreto." \
    "Aca se le pide para un iCE40 de Lattice, un chip programable chico y" \
    "barato. Las piezas que usa:" \
    "  SB_DFF...  un flip-flop: guarda un bit. Son los registros." \
    "  SB_LUT4    una compuerta programable de hasta 4 entradas." \
    "  SB_CARRY   una ayuda para comparar numeros: 8 por cada comparacion" \
    "             de 8 bits." \
    "Sirve para dos cosas. Una: ver cuanto cuesta el cambio, cuantas piezas" \
    "de mas lleva el filtro en etapas. La otra: lo que se mide en el paso" \
    "siguiente son estas piezas, no el Verilog. Antes de medir se demuestra" \
    "que las piezas sacan siempre lo mismo que el Verilog."
donde "Entradas: salida/FiltroSimple.sv, salida/FiltroEnEtapas.sv y" \
      "salida/FiltroAutomatico.sv. Lo que arma Yosys queda en /tmp/medida," \
      "para el paso siguiente: un .json para nextpnr y el mismo circuito" \
      "escrito en Verilog (_piezas.v). No se escribe nada en salida/."
mkdir -p /tmp/medida
echo; echo " -- El filtro simple --"
a_piezas FiltroSimple
echo; echo " -- El filtro en etapas --"
a_piezas FiltroEnEtapas
echo; echo " -- El filtro armado con la pieza automatica --"
a_piezas FiltroAutomatico
ff_s=$(flipflops_de FiltroSimple); ff_e=$(flipflops_de FiltroEnEtapas); ff_a=$(flipflops_de FiltroAutomatico)
pz_s=$(piezas_de FiltroSimple); pz_e=$(piezas_de FiltroEnEtapas); pz_a=$(piezas_de FiltroAutomatico)
echo
if [ "$ff_s" = "32" ] && [ "$ff_e" = "72" ]; then
  echo "   BIEN: 32 flip-flops en el filtro simple y 72 en el de etapas. Son los"
  echo "         bits de memoria que conto Lean en G2. El cambio cuesta 40"
  echo "         flip-flops: cinco registros de 8 bits."
else
  echo "   FALLO: se esperaban 32 y 72 flip-flops, y hay $ff_s y $ff_e."; fallas=$((fallas + 1))
fi
if [ -n "$pz_s" ] && [ -n "$pz_e" ] && [ "$pz_s" -lt "$pz_e" ]; then
  echo "   BIEN: en total, $pz_s piezas contra $pz_e. Las comparaciones son las mismas"
  echo "         (los mismos SB_CARRY en los dos: 8 por cada comparacion de 8"
  echo "         bits). Lo que se agrega son registros."
else
  echo "   FALLO: se esperaba que el simple ocupara menos ($pz_s contra $pz_e)."; fallas=$((fallas + 1))
fi
if [ "$ff_a" = "72" ] && [ "$pz_a" = "$pz_e" ]; then
  echo "   BIEN: el filtro armado con la pieza automatica ocupa lo mismo que el"
  echo "         hecho a mano: $pz_a piezas, 72 flip-flops."
else
  echo "   FALLO: se esperaba que el automatico ocupara lo mismo que el hecho a mano"
  echo "          ($pz_a piezas y $ff_a flip-flops contra $pz_e y 72)."; fallas=$((fallas + 1))
fi

echo; echo " -- Las piezas sacan lo mismo que el Verilog (el comparador de lambda-hdl) --"
cat <<'TEXTO'
 El comparador de lambda-hdl tiene un modo para esto (--cand-cells): se le
 dice como se comporta cada pieza y compara el circuito de piezas contra
 el Verilog. lambda-hdl lo usa asi antes de medir sus propios circuitos,
 para chips ECP5 (su 'make pnr'). Aca se usa para el iCE40.
 Como se comporta cada pieza lo dicen los modelos que trae Yosys. Se le
 pasan solo los de las piezas que aparecen, con el encabezado del archivo.
 Con el archivo entero tambien anda, pero cada comparacion tarda mas de
 un minuto en lugar de un segundo (probado aparte).
TEXTO
piezas_que_aparecen=$(grep -oh '^  SB_[A-Z0-9_]*' /tmp/medida/*_piezas.v 2>/dev/null | sort -u | tr -d ' ' | tr '\n' ' ')
echo; echo " Piezas que aparecen en los tres circuitos: ${piezas_que_aparecen:-ninguna}"
echo " \$ (de $MODELOS se copian el encabezado y los modelos de esas piezas a /tmp/medida/celdas.v)"
awk '/^module / {exit} {print}' "$MODELOS" > /tmp/medida/celdas.v 2>/dev/null
for pieza in $piezas_que_aparecen; do
  awk -v c="$pieza" '$0 ~ "^module " c "[ (]" {p=1} p {print} p && /^endmodule/ {p=0}' "$MODELOS" >> /tmp/medida/celdas.v
done
modelos_copiados=$(grep -c '^module ' /tmp/medida/celdas.v 2>/dev/null)
echo "   | modelos copiados: $(grep '^module ' /tmp/medida/celdas.v 2>/dev/null | sed 's/^module \([A-Za-z0-9_]*\).*/\1/' | tr '\n' ' ')"
if [ -z "$piezas_que_aparecen" ] || [ "$modelos_copiados" != "$(echo $piezas_que_aparecen | wc -w | tr -d ' ')" ]; then
  echo "   FALLO: no se encontro el modelo de alguna pieza."; fallas=$((fallas + 1))
fi
LEC_EXTRA="--cand-cells /tmp/medida/celdas.v"
comparar FiltroSimple PROVED salida/FiltroSimple.sv /tmp/medida/FiltroSimple_piezas.v \
  "Las piezas del filtro simple sacan siempre lo mismo que" \
  "su Verilog."
comparar FiltroEnEtapas PROVED salida/FiltroEnEtapas.sv /tmp/medida/FiltroEnEtapas_piezas.v \
  "Las del filtro en etapas, lo mismo."
comparar FiltroAutomatico PROVED salida/FiltroAutomatico.sv /tmp/medida/FiltroAutomatico_piezas.v \
  "Las del filtro automatico, lo mismo."
echo; echo " -- Control: una compuerta cambiada a proposito --"
correr "python3 -I herramientas/cambiar_una_compuerta.py /tmp/medida/FiltroEnEtapas_piezas.v /tmp/medida/FiltroEnEtapas_cambiada.v"
comparar FiltroEnEtapas FAIL salida/FiltroEnEtapas.sv /tmp/medida/FiltroEnEtapas_cambiada.v \
  "El comparador nota una sola compuerta cambiada, entre" \
  "todas las del circuito."
echo; echo " -- De punta a punta: las piezas del filtro en etapas contra el filtro simple con espera --"
comparar FiltroEnEtapas PROVED /tmp/simple_con_espera.sv /tmp/medida/FiltroEnEtapas_piezas.v \
  "Lo que se va a medir, las piezas del filtro en etapas," \
  "saca siempre lo mismo que el filtro simple, 2 tics despues."
LEC_EXTRA=""

titulo "LA MEDIDA: que tan rapido puede ir cada filtro (nextpnr)"
que "Es el paso que justifica el cambio. nextpnr toma las piezas del paso" \
    "anterior y las acomoda dentro del chip: decide donde va cada una y por" \
    "donde pasan los cables. Despues mide el camino mas lento entre dos" \
    "registros. El tic no puede durar menos que eso. De ahi sale la" \
    "velocidad maxima del reloj, en MHz: millones de tics por segundo." \
    "Como entra una lectura por tic, son millones de lecturas por segundo." \
    "No hace falta tener el chip: nextpnr trae adentro sus tiempos."
donde "Entradas: los .json que dejo Yosys en /tmp/medida. El chip es un" \
      "iCE40 HX8K de Lattice, en su encapsulado ct256."
nota "nextpnr acomoda las piezas con algo de azar. La 'semilla' (--seed) es" \
     "el numero con que arranca ese azar. Cada filtro se acomoda 5 veces," \
     "con 5 semillas: el resultado cambia un poco de una a otra, y asi se ve" \
     "cuanto." \
     "'--freq 50' es la velocidad que se le pide: 50 MHz. Los tres filtros la" \
     "pasan ('PASS at 50.00 MHz'). El numero que importa es el de adelante:" \
     "la maxima que da cada uno. Probado aparte: pedirle 250 MHz da los" \
     "mismos numeros." \
     "'clock\$SB_IO_IN_\$glb_clk' es el nombre que nextpnr le pone al reloj." \
     "No se le dijo que patas del chip usar: las elige solo." \
     "Los MHz pueden cambiar un poco con otra version de las herramientas." \
     "Lo que se revisa es la proporcion, no el numero exacto." \
     "lambda-hdl mide sus propios circuitos de la misma manera, con el" \
     "nextpnr para chips ECP5 (su 'make pnr'). Ese no esta en Debian: se vio" \
     "en el paso 11. Por eso aca el chip es un iCE40."
echo; echo " -- El filtro simple --"
medir FiltroSimple
echo; echo " -- El filtro en etapas --"
medir FiltroEnEtapas
echo; echo " -- El filtro armado con la pieza automatica --"
medir FiltroAutomatico
min_s=$(minimo FiltroSimple); max_s=$(maximo FiltroSimple)
min_e=$(minimo FiltroEnEtapas); max_e=$(maximo FiltroEnEtapas)
min_a=$(minimo FiltroAutomatico); max_a=$(maximo FiltroAutomatico)
medidas=$(cat /tmp/medida/FiltroSimple.mhz /tmp/medida/FiltroEnEtapas.mhz /tmp/medida/FiltroAutomatico.mhz 2>/dev/null | wc -l | tr -d ' ')
echo
echo " Resultado, en MHz (millones de lecturas por segundo), de 5 acomodos:"
echo "   filtro simple                 de ${min_s:-?} a ${max_s:-?}"
echo "   filtro en etapas, a mano      de ${min_e:-?} a ${max_e:-?}"
echo "   filtro en etapas, automatico  de ${min_a:-?} a ${max_a:-?}"
echo
medida_bien=no
if [ "$medidas" = "15" ] && awk -v e="$min_e" -v a="$min_a" -v s="$max_s" 'BEGIN { exit !(e > 1.5 * s && a > 1.5 * s) }'; then
  veces=$(awk -v e="$min_e" -v a="$min_a" -v s="$max_s" 'BEGIN { m = (e < a) ? e : a; printf "%.1f", m / s }')
  medida_bien=si
  echo "   BIEN: el filtro en etapas puede ir mucho mas rapido que el simple."
  echo "         Comparando el peor acomodo de etapas con el mejor del simple:"
  echo "         $veces veces mas rapido. (Se pide al menos 1.5 veces.)"
  echo "         El hecho a mano y el automatico tienen la misma cantidad de"
  echo "         piezas de cada clase y sacan siempre lo mismo (paso 10). Que den"
  echo "         distinto muestra cuanto se mueve esta medida de un acomodo a"
  echo "         otro: el hecho a mano solo ya va de $min_e a $max_e."
else
  echo "   FALLO: se esperaban 15 medidas ($medidas) y que el filtro en etapas"
  echo "          fuera al menos 1.5 veces mas rapido que el simple."; fallas=$((fallas + 1))
fi
echo
echo " De donde sale la diferencia. Para el acomodo de la semilla 1, nextpnr"
echo " dice cuanto tarda el camino mas lento entre dos registros. 'logic' es lo"
echo " que tarda la senal en atravesar las compuertas; 'routing', lo que tarda"
echo " en los cables que las unen. La suma es lo minimo que puede durar un tic:"
correr "grep -H -m1 'ns logic' /tmp/medida/FiltroSimple.1.log /tmp/medida/FiltroEnEtapas.1.log /tmp/medida/FiltroAutomatico.1.log | sed 's/^.tmp.medida.//; s/.1.log:Info: */: /'"
echo "   En el filtro simple la senal atraviesa las tres comparaciones. En los"
echo "   de etapas, una sola. No llega a ser 3 veces mas rapido: en cada tramo"
echo "   hay un costo fijo, el de los cables y el de los propios registros."
lc_s=$(sed -n 's/.*ICESTORM_LC: *\([0-9]*\)\/.*/\1/p' /tmp/medida/FiltroSimple.1.log 2>/dev/null | head -n 1)
lc_e=$(sed -n 's/.*ICESTORM_LC: *\([0-9]*\)\/.*/\1/p' /tmp/medida/FiltroEnEtapas.1.log 2>/dev/null | head -n 1)
echo
echo " Y cuanto lugar ocupan ya acomodados. El chip tiene 7680 celdas ('LC')."
echo " En una celda entran una compuerta y un flip-flop juntos ('LUT4 and DFF'):"
correr "grep -H 'LCs used as LUT4 and DFF\|LCs used as DFF only\|ICESTORM_LC: *[0-9]*/' /tmp/medida/FiltroSimple.1.log /tmp/medida/FiltroEnEtapas.1.log | sed 's/^.tmp.medida.//; s/.1.log:Info:[[:space:]]*/: /'"
if [ -n "$lc_s" ] && [ -n "$lc_e" ] && [ "$lc_s" -lt "$lc_e" ]; then
  echo "   BIEN: $lc_s celdas el filtro simple y $lc_e el de etapas, de 7680. Son"
  echo "         $((lc_e - lc_s)) celdas mas para 40 flip-flops mas: buena parte de los"
  echo "         nuevos quedo en la misma celda que la compuerta que los calcula."
else
  echo "   FALLO: no se pudo leer cuantas celdas ocupa cada filtro."; fallas=$((fallas + 1))
fi

titulo "Lo generado aca es igual a lo que esta en el repo"
que "Comparar los archivos recien generados con los que estan versionados" \
    "en salida/. Si son iguales, lo que se lee en GitHub es lo que sale de" \
    "correr esto."
donde "/trabajo/salida (recien generado) contra /salida-del-repo (la copia" \
      "que guardo el Dockerfile antes de correr nada)."
iguales=0
for f in /salida-del-repo/*; do
  n=$(basename "$f")
  echo; echo " \$ diff /salida-del-repo/$n salida/$n"
  if diff "/salida-del-repo/$n" "salida/$n" > /tmp/diferencias.txt 2>&1; then
    echo "   BIEN: iguales."; iguales=$((iguales + 1))
  else
    sed 's/^/   | /' /tmp/diferencias.txt | head -n 20
    echo "   FALLO: hay diferencias."; fallas=$((fallas + 1))
  fi
done
echo; echo " $iguales archivos iguales a los del repo."
if [ "$iguales" -lt 21 ] && [ "$fallas" -eq 0 ]; then
  echo "   FALLO: se esperaban 21 archivos."; fallas=$((fallas + 1))
fi

echo; echo; raya
echo " RESUMEN"
raya
echo " Tiempo dentro del contenedor: $(( $(date +%s) - inicio )) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para cualquier tira de lecturas, de
 cualquier largo):
   - El filtro en etapas saca en el tic t+2 lo mismo que el filtro simple
     en el tic t. Los dos primeros tics saca 0.
   - El filtro simple saca la del medio de tres lecturas seguidas. Y la
     del medio es siempre una de las tres: no se inventan numeros.
   - Si de tres lecturas seguidas dos estan entre un piso y un techo, lo
     que sale tambien: una lectura mala suelta no sale.
   - Un tic del circuito en etapas es un tic de la tuberia que describe
     lambda-hdl. Con eso, su teorema alcanza al circuito.
   - El calculo que partio lambda-hdl solo saca, 2 tics despues, lo mismo
     que el calculo sin partir.
   - El filtro roto devuelve las lecturas tal cual, 5 tics despues. Y con
     lecturas que suben o bajan parejo saca lo mismo que el bueno.
   - Simular cualquiera de los tres con una lista de lecturas da lo que
     dice la cuenta, sea cual sea la lista.

 Que quedo DEMOSTRADO por herramientas de afuera (para toda entrada; no
 son casos, pero tampoco es Lean):
   - Z3, con las preguntas que arma lambda-hdl para disenos con partes:
     el filtro en etapas saca siempre lo mismo que el simple con 2 tics de
     espera, y que el filtro armado con la pieza automatica. Y encuentra
     lecturas con las que el filtro roto saca distinto.
   - El comparador de lambda-hdl (Yosys y ABC), sobre el Verilog: el
     filtro simple generado saca siempre lo mismo que uno escrito a mano.
     El filtro en etapas generado, lo mismo que el escrito a mano con 2
     tics de espera, y lo mismo que el automatico. Tambien los que salen
     por firtool. Y nota el filtro roto y un selector dado vuelta.
   - El evaluador de variantes de lambda-hdl: aprueba el filtro en etapas
     y el automatico como reemplazo del simple con espera, tambien hechos
     piezas de un chip ECP5. Y rechaza el filtro roto.
   - El comparador, contra las piezas del chip iCE40: las piezas de cada
     filtro sacan siempre lo mismo que su Verilog. Las del filtro en
     etapas, lo mismo que el filtro simple con espera. Y nota una sola
     compuerta cambiada.
TEXTO
echo
echo " Que quedo MEDIDO (paso 13: Yosys y nextpnr, para un chip iCE40 HX8K):"
if [ "$medida_bien" = "si" ]; then
  echo "   - Filtro simple: de $min_s a $max_s MHz. Filtro en etapas: de $min_e a"
  echo "     $max_e MHz hecho a mano y de $min_a a $max_a MHz el automatico."
  echo "     Son millones de lecturas por segundo."
  echo "   - En el peor de los casos medidos, $veces veces mas rapido."
else
  echo "   - La medida no salio como se esperaba: ver el paso 13."
fi
cat <<'TEXTO'
   - El costo: 40 flip-flops mas (de 32 a 72), y la respuesta sale 2 tics
     despues.

 Que quedo COMPROBADO CON CASOS:
   - El Verilog simulado coincide con Lean en los 2017 tics, en los cuatro
     filtros, por los dos caminos al Verilog.
   - Python, con la cuenta hecha de otra manera, da lo mismo en los 2017
     tics. En las ventanas con una lectura suelta, la suelta no salio.
   - El caso que encontro Z3 contra el filtro roto es de verdad: Python lo
     rehace aparte.
   - firtool acepta el FIRRTL, tambien el de un modulo adentro de otro.

 Que se uso de lambda-hdl POR PRIMERA VEZ en estas demos:
   - Core/Pipeline.lean: delayMatch (arma los registros de espera),
     Pipe4Spec y pipe4_refines_spec (la tuberia de etapas y su teorema).
   - Core/AutoPipeline.lean: autoPipelineModule (parte un calculo en
     etapas sola). De ese archivo solo se habia usado una funcion de
     apoyo, en la demo I2C.
   - Core/Estimate.lean: reportPPA y estimateModule (estiman niveles de
     compuertas y velocidad).
   - scripts/eval_design.py: el evaluador de variantes (paso 11), sin su
     medida de velocidad.
   - scripts/lec.py con --cand-cells: el comparador, contra las piezas de
     un chip (paso 12).
   - outChecked: leer la salida de un circuito de adentro, con el chequeo
     de que esa pata existe.
 Piezas ya conocidas, usadas para algo nuevo:
   - submod y las preguntas para Z3 de disenos con partes (emitDesignBMC,
     emitDesignKInductionStep, emitDesignCoverBMC): comparar dos versiones
     de un mismo circuito.
   - El comparador de Verilog (scripts/lec.py): con dos circuitos que
     tienen los registros en lugares distintos.
 De afuera de lambda-hdl, por primera vez: nextpnr, para medir velocidad.
 Y de lo ya usado en las otras demos: el lenguaje (entradas, registros,
 cables, reglas, salidas, assertProp, coverProp), la semantica de
 referencia (stepModule, runDesign), los lemas de un tic
 (stepModule_plain y stepModule_flat), el chequeador estatico, el
 analisis de reglas y los generadores de Verilog, FIRRTL y forma de onda.

 Que se vio al usarlo (para la revision):
   - lambda-hdl trae la descripcion de la tuberia (Pipe4Spec) con su
     teorema, y trae las piezas que arman los registros (delayMatch,
     buildPipe4Module). No trae el teorema que una las dos cosas: que el
     circuito armado cumple la descripcion. En su ejemplo
     (Examples/Showcase.lean) el teorema habla de la descripcion, y el
     circuito se arma aparte. Aca ese paso esta escrito (paso_etapas y
     sigue_a_la_tuberia).
   - Fuera de Pipeline.lean, delayMatch no se usa en ningun archivo de
     lambda-hdl. Aca anduvo bien: los registros que arma salen en el
     Verilog con sus nombres (espera_c_d0), y Lean los evalua solo.
   - delayMatch con 0 tics devuelve la senal tal cual, sin registro (lo
     dice su comentario). El filtro roto es eso: un 0 donde iba un 1.
     Pasa el chequeador estatico, que no mira si las ramas llegan con la
     misma demora. Su hoja de ruta anota ese chequeo como pendiente
     (docs/ROADMAP.md, fila "Pipelines"). Aca lo descubren los teoremas,
     Z3, el comparador y el evaluador.
   - autoPipelineModule eligio los mismos cortes que hicimos a mano: los
     mismos cinco registros. Su teorema (autoPipe_retiming_sound) pide
     hipotesis que todavia no salen del modulo generado: lo dicen su
     README y su hoja de ruta. Aca, para este modulo, se demostro directo
     y sin hipotesis. Un detalle: para leer en Lean lo que genero no
     alcanza un 'rfl' comun, porque lo arma con bucles. Hubo que usar
     'with_unfolding_all rfl'.
   - Del filtro ENTERO armado con esa pieza no hay teorema en Lean. Lleva
     un modulo adentro de otro, y los lemas de un tic que trae lambda-hdl
     son para modulos sin partes adentro (limite 8 de la revision
     general). Lo cubren Z3, el comparador y el evaluador.
   - Estimate dice 7 niveles contra 3, y el doble de MHz. nextpnr midio
     algo mas del doble. La proporcion se parece. Los MHz que escribe (250
     y 500) son para otra familia de chips, y los da como aproximados.
   - El evaluador de variantes anduvo tal cual, con el Yosys 0.23 de
     Debian, en pocos segundos por variante. Tres cosas a saber. Pide que
     la referencia y la variante tengan el mismo nombre de modulo, y que
     el archivo de la referencia se llame igual. Compara tic a tic: para
     un cambio que demora la salida, la referencia tiene que llevar la
     misma demora (por eso el filtro simple con espera). Y su medida de
     velocidad necesita nextpnr-ecp5, que Debian no trae: sin esa
     herramienta rechaza todo, que es lo prudente.
   - El camino de lambda-hdl para medir sus circuitos ('make pnr') es:
     pasar a piezas, demostrar que las piezas sacan lo mismo que el
     Verilog, medir con nextpnr, y comprobar que el comparador rechaza un
     circuito de piezas con compuertas cambiadas. Aca se siguio ese
     camino, para otro chip (iCE40 en lugar de ECP5) y con las
     herramientas de Debian en lugar de las de Nix.
   - El modo --cand-cells del comparador acepta 'ecp5' o un archivo con
     los modelos de las piezas. Con el archivo de modelos de iCE40 que
     trae Yosys anduvo, pero lento: 93 segundos la comparacion del filtro
     simple. Con solo los modelos de las piezas que aparecen tarda 1
     segundo.
   - Las preguntas para disenos con partes anduvieron tal cual. La
     induccion necesita 6 tics de historia; con 5, Z3 da un caso que no
     puede pasar. No hay variante "con modelo" para disenos (para modulos
     sueltos si: emitBMCWithModel). Para ver el caso del filtro roto hubo
     que agregar un (get-value ...) al final, a mano.
   - El comparador de Verilog demostro que dos circuitos con los
     registros en lugares distintos sacan siempre lo mismo, en cerca de un
     segundo. Supone que todo arranca en cero (lo dice la hoja de ruta de
     lambda-hdl). Aca es asi.
   - firtool acepto el FIRRTL de un modulo adentro de otro, y el
     comparador lo dio por igual al Verilog directo.
   - Dejar como teorema que un diseno con partes pasa el chequeador pidio
     la misma vuelta que en la demo I2C (limite 22 de la revision
     general).
   - El filtro simple esta escrito sin cables intermedios. Por eso en su
     Verilog la cuenta sale en un solo renglon, con partes repetidas.
     Yosys lo arma igual con tres comparadores.
   - Sigue sin estar en lambda-hdl el lema que une su simulador con los
     teoremas (limite 16). Esta escrito aca (runDesign_eq_outN), como en
     las otras demos.

 Que NO es esto:
   - No esta el sensor ni el conversor: las lecturas llegan ya hechas
     numero.
   - Es la del medio de TRES. Tapa una lectura mala; dos seguidas pasan
     (esta dicho como teorema: dos_picos_seguidos_salen). Para mas hace
     falta una ventana mas larga.
   - La velocidad la midio una sola herramienta (nextpnr), para un solo
     chip (iCE40 HX8K), sin fijar las patas. Es una cuenta sobre el
     circuito ya acomodado: no se probo en una placa. Con otro chip u
     otra herramienta los MHz cambian.
   - No es la medida que trae lambda-hdl. La suya es para chips ECP5 y
     necesita herramientas que esta imagen no tiene. Aca se siguio el
     mismo camino con las que si estan.
   - No se midio consumo. Tampoco se armo el archivo que se graba en el
     chip.
   - Ir mas rapido tiene precio: 40 flip-flops mas, y la respuesta sale 2
     tics despues. Si lo que importa es que la respuesta llegue en pocos
     tics, puede convenir el filtro simple.
   - Las demostraciones de Lean hablan del circuito segun Lean. Que el
     Verilog generado haga lo mismo no esta demostrado en Lean. Lo que
     hay es lo de los pasos 9 a 12: simulacion, y comparaciones que
     demuestran herramientas de afuera, contra un Verilog escrito a mano
     y contra las piezas del chip.
   - Del filtro armado con la pieza automatica, entero, no hay teorema en
     Lean (si de la pieza sola).

 Mas detalle: README.md de esta carpeta.
TEXTO
echo
if [ "$fallas" -eq 0 ]; then
  echo " RESULTADO FINAL: TODO BIEN. Ningun paso fallo."
  exit 0
fi
echo " RESULTADO FINAL: HUBO $fallas FALLA(S). Buscar 'FALLO' mas arriba."
exit 1
