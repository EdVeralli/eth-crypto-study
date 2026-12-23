#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre el enlace serie de punta a punta y va contando, en cada paso, que
# se ejecuta, con que comando y sobre que archivos.
set -u -o pipefail
cd /trabajo

TOTAL=11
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
  echo "   | ${r:-(sin respuesta en 300 segundos)}      [tardo $(( $(date +%s) - t0 )) s]"
  if [ "$r" = "$esperado" ]; then
    echo "   BIEN: se esperaba '$esperado'. $1"
  else
    echo "   FALLO: se esperaba '$esperado'. $1"; fallas=$((fallas + 1))
  fi
  shift
  for l in "$@"; do echo "         $l"; done
}

simular() { # simular <archivo.sv> <nombre>
  local s
  echo; echo " \$ iverilog -g2012 -o /tmp/$2.vvp herramientas/banco_serie.sv salida/$1"
  if ! iverilog -g2012 -o "/tmp/$2.vvp" herramientas/banco_serie.sv "salida/$1" 2>&1 | sed 's/^/   | /'; then
    echo "   FALLO: iverilog no pudo compilar."; fallas=$((fallas + 1)); return
  fi
  echo " \$ vvp -n /tmp/$2.vvp"
  s=$(vvp -n "/tmp/$2.vvp" 2>&1)
  echo "$s" | sed 's/^/   | /'
  if ! echo "$s" | grep -q "^RESULTADO: BIEN"; then
    echo "   FALLO: la simulacion no coincide con Lean."; fallas=$((fallas + 1))
  fi
}

raya
echo " lambda-hdl: comunicacion serie. Un transmisor, un cable y un receptor"
raya
cat <<'TEXTO'
 Para que sirve esto: mostrar como se modela algo digital de verdad con
 lambda-hdl, un lenguaje para describir circuitos digitales escrito dentro
 de Lean 4. El ejemplo es la comunicacion serie (UART): la forma mas comun
 de mandar datos por un solo cable. Es, por ejemplo, la que usa un ESP para
 hablar con la computadora.
 De paso sirve para revisar lambda-hdl: al final se listan las piezas del
 repo que se usaron y lo que se vio al usarlas.

 Como viaja un byte por un solo cable:
   El cable (la "linea") lleva un bit por vez. En reposo vale 1.
   Para mandar un byte se manda una TRAMA de 10 bits, uno detras del otro:

     reposo | arranque | b0 b1 b2 b3 b4 b5 b6 b7 | parada | reposo
        1   |    0     |   los 8 bits del byte   |   1    |   1

   Los 8 bits van del menos pesado (b0) al mas pesado (b7).
   El 0 del arranque le avisa al receptor que empieza una trama. El 1 de la
   parada le sirve para comprobar que no perdio la cuenta.
   Un TIC es un golpe del reloj del circuito. (En la demo de la alarma lo
   llamamos "ciclo": es lo mismo.) Aca cada bit dura 4 tics en el cable, asi
   que una trama dura 40 tics.

 El aparato:

   enviar, dato --> +--------------+      linea       +------------+ --> llego
                    |  TRANSMISOR  |----------------->|  RECEPTOR  |
   listo <--------- | (lambda-hdl) |  (un solo bit)   | (nuestro)  | --> recibido
                    +--------------+                  +------------+
   \____________________ EnlaceSerie (la caja) ____________________/

 Que es de quien:
   - El TRANSMISOR es el que ya trae lambda-hdl. Se usa tal cual, sin
     cambiarle nada.
   - El RECEPTOR no existe en lambda-hdl. Lo escribimos nosotros, con las
     mismas piezas del lenguaje.
   - La CAJA que los conecta tambien es nuestra.

 La pregunta: lo que se manda, llega? Siempre? Con cualquier byte y con
 cualquier cantidad de bytes?

 Por que no aparecen voltajes ni cables de verdad:
   lambda-hdl describe solo la parte LOGICA de un circuito. Para el, el
   cable vale 0 o 1 en cada tic del reloj. No existe "3,3 voltios", ni el
   conector, ni el chip que adapta la senal para el USB. Eso es la parte
   ELECTRICA y se disena con otras herramientas.
   Tampoco hay dos aparatos de verdad: el transmisor y el receptor son dos
   circuitos en la misma simulacion y comparten un solo reloj. En la vida
   real cada punta tiene el suyo. Por eso el receptor no mira el cable en
   el borde de cada bit sino mas adentro, en el tercero de sus cuatro tics.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl-serie del repo. Cada paso dice que se ejecuta
 ("Que"), sobre que archivos ("Donde") y muestra el comando con un signo $
 adelante. Las lineas que empiezan con "|" son la salida real del comando.
TEXTO

titulo "Con que herramientas se corre"
que "Mostrar las versiones instaladas en la imagen. Para que sirve cada una:" \
    "  Lean     el lenguaje donde esta escrito todo. Revisa las" \
    "           demostraciones y corre la simulacion. lake es su armador." \
    "  Z3       un demostrador automatico. Busca un caso que rompa una regla." \
    "  firtool  traduce el circuito a Verilog por un segundo camino." \
    "  iverilog (Icarus Verilog) simula el Verilog, como si fuera el chip." \
    "  Yosys    traduce el Verilog a las piezas fisicas de un chip concreto." \
    "Verilog es el formato en que se entregan los circuitos digitales: lo" \
    "leen las herramientas de fabricacion y las de placas programables."
donde "Las instalo el Dockerfile. Lean esta en /opt/elan, firtool en" \
      "/opt/firtool y Z3 en /opt/z3."
nota "Hay dos Z3. El que se usa es el 5.4.1, la version que fija lambda-hdl." \
     "El otro, 4.8.12, es el que trae Debian. Quedo en /usr/bin/z3 para" \
     "mostrar, en el paso 8, que con ese los pedidos largos se traban."
correr "cat lean-toolchain"
correr "lean --version"
correr "lake --version"
correr "z3 --version"
correr "/usr/bin/z3 --version"
correr "firtool --version | grep -i 'firtool\|circt' | sed 's/^ *//'"
correr "iverilog -V 2>/dev/null | head -n 1"
correr "yosys -V"

titulo "Que version de lambda-hdl se usa"
que "Los circuitos usan lambda-hdl como biblioteca, sin copiar su codigo." \
    "La revision esta fijada: es la que revisamos (commit f262f06, 6 dic 2026)."
donde "lakefile.lean (lo que pedimos) y lake-manifest.json (lo que quedo fijado)."
correr "grep -n -A1 'require' lakefile.lean"
correr "grep -n '\"url\"\|\"rev\"' lake-manifest.json"

titulo "Compilar: Lean revisa todas las demostraciones"
que "lake baja lambda-hdl de GitHub en la revision fijada y compila." \
    "Compilar un archivo de teoremas ES revisar sus demostraciones: si una" \
    "estuviera mal, este paso falla. No hay otra etapa de 'verificar'."
donde "Lo bajado y lo compilado queda en /trabajo/.lake (dentro del contenedor)." \
      "Los teoremas estan en Serie/TeoremasReglas.lean (sobre las reglas)," \
      "Serie/TeoremasCircuito.lean (sobre los dos circuitos) y" \
      "Serie/TeoremasEnlace.lean (sobre el diseno completo)."
nota "Tarda un par de minutos. Cada linea 'Built' es un archivo revisado." \
     "Serie.TeoremasReglas tarda mas que el resto: ahi Lean recorre el viaje" \
     "completo de cada uno de los 256 bytes posibles."
correr "lake build"
cat <<'TEXTO'

 Los teoremas principales que acaba de revisar. Valen para cualquier byte,
 para cualquier cantidad de bytes y para cualquier forma de pedir los
 envios. No son casos de prueba.

   paso_tx, paso_rx          un tic de cada circuito es exactamente un paso
                             de sus reglas. paso_tx habla del transmisor de
                             lambda-hdl; paso_rx, de nuestro receptor.
   paso_enlace               un tic de la caja es un tic del transmisor y
                             uno del receptor, con el cable entre los dos.
   enlace_lo_tomado_llega    si el enlace toma un byte en el tic n, en el
                             tic n+40 avisa y muestra ese mismo byte.
   enlace_no_inventa         si avisa en el tic n, es porque en el tic n-40
                             tomo un byte, y es ese el que muestra.
   enlace_trama              en el cable va la trama correcta: el arranque,
                             los 8 bits del menos pesado al mas pesado y la
                             parada, 4 tics cada uno.
   enlace_recibidos_eq_tomados
                             EL PRINCIPAL. La tira de bytes que llego es la
                             tira de bytes que se mando: los mismos, en el
                             mismo orden, sin que falte ni sobre ninguno.
   circuito_ruido_corto      un pulso de ruido de 1 o 2 tics en el cable no
                             produce ningun aviso.
   simulacion_eq             la simulacion del paso 6 y estos teoremas
                             hablan del mismo circuito.
TEXTO

titulo "Las piezas, tal como estan escritas"
que "Mostrar cuatro cosas:" \
    "a) El transmisor de lambda-hdl, leido del repo recien bajado. Mirar sus" \
    "   'assertProp', que es lo que el repo le pide: que la linea este en 1" \
    "   cuando esta libre y que los contadores no se pasen. Ninguna dice que" \
    "   por el cable vaya el byte correcto. Eso lo demostramos aca (teorema" \
    "   enlace_trama)." \
    "b) Las reglas del receptor, como una funcion comun de Lean: dado como" \
    "   esta el receptor y que hay en el cable, dice como queda. No es un" \
    "   circuito; es la vara contra la que se mide." \
    "c) El circuito del receptor: cinco registros (su memoria) y ocho reglas" \
    "   del tipo 'cuando pasa tal cosa, cambia este registro'." \
    "d) La caja: el transmisor y el receptor adentro, unidos por la linea."
donde ".lake/packages/lambda-hdl/LambdaHDL/Protocols/Peripherals.lean (es de" \
      "lambda-hdl), Serie/Especificacion.lean y Serie/Circuitos.lean (nuestros)."
echo; echo " -- a) El transmisor de lambda-hdl --"
correr "sed -n '/^def uartTx (/,/output \"tx_out\"/p' .lake/packages/lambda-hdl/LambdaHDL/Protocols/Peripherals.lean"
echo; echo " -- b) Las reglas del receptor --"
correr "sed -n '/^def siguiente (s : Estado) (linea : Bool)/,/^end Receptor/p' Serie/Especificacion.lean"
echo; echo " -- c) El circuito del receptor --"
correr "sed -n '/^def receptor/,/^  coverProp/p' Serie/Circuitos.lean"
echo; echo " -- d) La caja --"
correr "sed -n '/^def enlace/,/^  coverProp/p' Serie/Circuitos.lean"
nota "En los circuitos: 'reg' es un registro, 'whenRule' una regla, 'output'" \
     "una salida y 'submodTyped' mete un circuito adentro de otro." \
     "'assertProp' declara lo que nunca debe pasar y 'coverProp' lo que" \
     "tiene que poder pasar; las usa Z3 en el paso 8."

titulo "De que axiomas depende cada teorema"
que "Pedirle a Lean la lista de axiomas que usa cada demostracion. Sirve" \
    "para ver que no haya trampa. Lo normal es propext, Classical.choice y" \
    "Quot.sound. No tiene que aparecer sorryAx (prueba sin terminar) ni" \
    "Lean.ofReduceBool (confiar en el compilador en lugar del nucleo)."
donde "Auditoria.lean: una linea '#print axioms' por teorema."
correr "lake env lean Auditoria.lean"
if lake env lean Auditoria.lean 2>&1 | grep -q "sorryAx\|ofReduceBool"; then
  echo "   FALLO: aparece un axioma que no deberia."; fallas=$((fallas + 1))
else
  echo "   BIEN: no aparece sorryAx ni Lean.ofReduceBool."
fi

titulo "Simular el envio en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Hace seis cosas:" \
    "  S1  pasa los tres circuitos por el chequeador estatico de lambda-hdl." \
    "  S2  lista las reglas y el analisis de reglas de lambda-hdl." \
    "  S3  manda el texto HOLA por el enlace y dibuja el cable." \
    "  S4  manda los 256 bytes posibles, de a uno." \
    "  S5  le mete ruido al receptor solo." \
    "  S6  escribe Verilog, FIRRTL, los pedidos para Z3, la forma de onda y" \
    "      la traza." \
    "Usa la semantica de referencia de lambda-hdl (runDesign), la misma" \
    "sobre la que hablan los teoremas."
donde "El programa es Generar.lean. Escribe en /trabajo/salida. Antes se" \
      "vacia esa carpeta, para que todo lo que quede ahi sea recien generado."
nota "En S3 sale un dibujo: una columna por tic del reloj, '#' = 1, '.' = 0." \
     "Mirar la fila 'linea': es el cable. Para la letra H (0x48, en bits" \
     "01001000) se ven el arranque en 0, los ocho bits empezando por el de" \
     "la derecha (0,0,0,1,0,0,1,0) y la parada en 1, cuatro tics cada uno." \
     "La fila 'llego' se levanta un solo tic, 40 tics despues de que el" \
     "transmisor tomo la letra." \
     "En S5 el receptor esta solo: la linea la inventamos nosotros."
correr "rm -rf salida && mkdir salida"
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog generado por lambda-hdl. Es lo que se le da a una" \
    "herramienta de fabricacion o de placas programables. El archivo trae" \
    "tres modulos: la caja (EnlaceSerie), el transmisor (UARTTx) y el" \
    "receptor (ReceptorSerie). Se muestran la caja y el receptor." \
    "Cada regla quedo como un 'if', y los registros estan dentro del bloque" \
    "'always_ff', que se ejecuta en cada tic del reloj."
donde "salida/EnlaceSerie.sv. La forma de onda del envio de HOLA quedo en" \
      "salida/EnlaceSerie.vcd (se abre con GTKWave)."
correr "grep -n '^module' salida/EnlaceSerie.sv"
correr "sed -n '/^module EnlaceSerie/,/^endmodule/p' salida/EnlaceSerie.sv"
correr "sed -n '/^module ReceptorSerie/,/^endmodule/p' salida/EnlaceSerie.sv"

titulo "Z3 revisa los pedidos (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. lambda-hdl le arma, a partir del" \
    "circuito, preguntas del tipo 'existe algun caso donde...?'" \
    "  unsat = no existe ninguno." \
    "  sat   = existe: encontro un caso." \
    "A Z3 no se le dan casos de prueba: las entradas quedan libres y el" \
    "busca entre todas las combinaciones posibles."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6."
echo; echo " -- a) El transmisor de lambda-hdl, con las tres afirmaciones que trae --"
pedir_a_z3 UARTTx_bmc.smt2 unsat "En 16 tics desde el arranque no se rompe ninguna:" \
  "la linea esta en 1 cuando esta libre y los contadores no se pasan."
pedir_a_z3 UARTTx_induccion.smt2 unsat "Paso de induccion: si valen en un tic, valen en el siguiente." \
  "Con el anterior, valen para siempre. Son los mismos dos pedidos que" \
  "corre lambda-hdl en sus propias pruebas."
echo; echo " -- b) Nuestro receptor, solo --"
pedir_a_z3 ReceptorSerie_bmc.smt2 unsat "En 16 tics, venga lo que venga por el cable, no cuenta" \
  "bits de mas ni avisa mientras esta recibiendo."
pedir_a_z3 ReceptorSerie_induccion.smt2 unsat "Paso de induccion de lo mismo: vale para siempre."
pedir_a_z3 ReceptorSerie_llega.smt2 sat "Existe una linea que lo hace avisar. Z3 la encuentra sola:" \
  "tiene que armar una trama entera, bit por bit."
echo; echo " -- c) El enlace completo --"
pedir_a_z3 EnlaceSerie_bmc.smt2 unsat "En 90 tics (entran dos tramas seguidas), pidan lo que pidan y" \
  "cuando lo pidan, cada vez que el enlace avisa muestra el byte que se" \
  "mando. Tampoco se rompe ninguna de las afirmaciones de adentro."
pedir_a_z3 EnlaceSerie_llega.smt2 sat "El aviso llega de verdad: lo anterior no vale 'de vacio'."
pedir_a_z3 EnlaceRoto_bmc.smt2 sat "Control negativo. Con el receptor roto a proposito (arma el" \
  "byte al reves), Z3 encuentra el error. La pregunta sirve."
echo; echo " -- d) Hasta donde llega Z3 --"
pedir_a_z3 EnlaceSerie_induccion.smt2 sat "Aca 'sat' no es un error del circuito." \
  "Es el paso de induccion para 'llega lo que se mando'. Z3 encuentra un" \
  "estado de partida, elegido libremente, desde el que se romperia. La" \
  "induccion de un paso no sabe si el circuito puede llegar a ese estado," \
  "asi que no alcanza: con Z3 esto queda revisado hasta 90 tics y no mas." \
  "Para siempre, y para cualquier cantidad de bytes, lo demuestra Lean" \
  "(paso 3)."

echo; echo " -- e) Un dato para la revision: la version de Z3 importa --"
nota "Los pedidos de arriba los respondio Z3 5.4.1 en segundos. Ahora se le" \
     "da el pedido del enlace al Z3 4.8.12, el que trae Debian, con un tope" \
     "de 15 segundos. Este paso tarda esos 15 segundos a proposito."
echo; echo " \$ timeout 15 /usr/bin/z3 salida/EnlaceSerie_bmc.smt2"
timeout 15 /usr/bin/z3 salida/EnlaceSerie_bmc.smt2 > /tmp/z3_viejo.txt 2>&1
codigo=$?
if [ "$codigo" -eq 124 ]; then
  echo "   | (sin respuesta: se corto a los 15 segundos)"
  echo "   COMO SE ESPERABA: el Z3 viejo no llega a responder. El nuevo, mas"
  echo "   arriba, respondio este mismo pedido en segundos."
else
  echo "   | $(head -n 1 /tmp/z3_viejo.txt)"
  echo "   Distinto de lo que vimos: aca el Z3 viejo si respondio. No es una falla."
fi
nota "lambda-hdl escribe cada pedido como definiciones anidadas" \
     "(define-fun): cada tic se define a partir del anterior. Ahora se" \
     "reescribe el mismo pedido como ecuaciones (declare-const + assert)," \
     "que dicen lo mismo, y se le da al mismo Z3 viejo."
correr "sed -E -f herramientas/a_ecuaciones.sed salida/EnlaceSerie_bmc.smt2 > /tmp/EnlaceSerie_bmc_ecuaciones.smt2 && echo \"definiciones anidadas: antes \$(grep -c '^(define-fun' salida/EnlaceSerie_bmc.smt2), despues \$(grep -c '^(define-fun' /tmp/EnlaceSerie_bmc_ecuaciones.smt2)\""
echo; echo " \$ timeout 120 /usr/bin/z3 /tmp/EnlaceSerie_bmc_ecuaciones.smt2"
t0=$(date +%s)
r=$(timeout 120 /usr/bin/z3 /tmp/EnlaceSerie_bmc_ecuaciones.smt2 2>&1 | head -n 1)
echo "   | ${r:-(sin respuesta en 120 segundos)}      [tardo $(( $(date +%s) - t0 )) s]"
if [ "$r" = "unsat" ]; then
  echo "   BIEN: se esperaba 'unsat'. Escrito como ecuaciones, el Z3 viejo lo resuelve."
  echo "         El problema no es el circuito ni la pregunta: es la forma en que"
  echo "         esta escrito el pedido, junto con la version de Z3."
else
  echo "   FALLO: se esperaba 'unsat'."; fallas=$((fallas + 1))
fi

titulo "firtool y simulacion del Verilog (herramientas que no son Lean)"
que "Dos cosas:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "b) Icarus Verilog simula los dos Verilog (el directo y el de firtool)" \
    "   mandando el mismo texto que uso Lean, y compara las salidas tic por" \
    "   tic: listo, linea, llego y recibido."
donde "Entradas: salida/EnlaceSerie.fir y salida/EnlaceSerie.sv. Banco de" \
      "prueba: herramientas/banco_serie.sv. Lo que dio Lean, contra lo que se" \
      "compara: salida/traza_hola_lean.txt."
nota "Esto son casos, no una demostracion: los 172 tics del envio de HOLA."
echo; echo " -- a) firtool --"
correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/EnlaceSerie.fir -o salida/EnlaceSerie_firtool.sv && echo escrito salida/EnlaceSerie_firtool.sv"
echo; echo " -- b) Verilog directo --"
simular EnlaceSerie.sv enlace_directo
echo; echo " -- b) Verilog de firtool --"
simular EnlaceSerie_firtool.sv enlace_firtool

titulo "Cuantas piezas ocuparia en un chip de verdad (Yosys)"
que "Hasta aca el circuito es una descripcion. Para que exista hay que" \
    "armarlo con piezas fisicas. Eso hace Yosys: un programa de codigo" \
    "abierto que lee el Verilog y lo traduce a las piezas de un chip" \
    "concreto. Sirve para saber si el circuito se puede fabricar y cuanto" \
    "lugar ocupa." \
    "Aca se le pide para un iCE40 de Lattice, un chip programable chico y" \
    "barato (de los que van en las placas FPGA). Las piezas que usa:" \
    "  SB_DFF...  un flip-flop: guarda un bit. Son los registros." \
    "  SB_LUT4    una compuerta programable de hasta 4 entradas." \
    "  SB_CARRY   una ayuda para sumar."
donde "Entrada: salida/EnlaceSerie.sv. No se escribe nada en salida/."
nota "Es solo el conteo de piezas. No se hizo el paso siguiente (ubicarlas" \
     "en el chip y armar el archivo que se graba en la placa), ni se midio" \
     "velocidad. Un iCE40 de los chicos, el HX1K, trae 1280 celdas."
correr "yosys -q -p 'read_verilog -sv -DSYNTHESIS salida/EnlaceSerie.sv; synth_ice40 -top EnlaceSerie; tee -o /tmp/piezas.txt stat' && sed -n '/Number of cells/,\$p' /tmp/piezas.txt"
flipflops=$(awk '/SB_DFF/ {n += $2} END {print n + 0}' /tmp/piezas.txt 2>/dev/null)
if [ "$flipflops" = "46" ]; then
  echo "   BIEN: 46 flip-flops. Los bits de memoria escritos son 55: 31 del"
  echo "         transmisor (1 + 10 + 4 + 16), 16 del receptor (1 + 2 + 4 + 8 + 1)"
  echo "         y 8 del registro testigo. Yosys saco 9 por su cuenta:"
  echo "         - los 8 del testigo 'anotado': solo sirve para comprobar, no"
  echo "           maneja ninguna salida;"
  echo "         - el bit mas alto del registro del transmisor: vale siempre 1."
else
  echo "   FALLO: se esperaban 46 flip-flops y hay $flipflops."; fallas=$((fallas + 1))
fi
nota "Para la revision: de los 30 flip-flops que quedan del transmisor, 16" \
     "son su contador de tics, que aca cuenta de 0 a 3. lambda-hdl lo" \
     "escribe siempre de 16 bits, para que alcance con relojes rapidos."

titulo "Lo generado aca es igual a lo que esta en el repo"
que "Comparar los archivos recien generados con los que estan versionados" \
    "en salida/. Si son iguales, lo que se lee en GitHub es lo que sale de" \
    "correr esto."
donde "/trabajo/salida (recien generado) contra /salida-del-repo (la copia" \
      "que guardo el Dockerfile antes de correr nada)."
iguales=0
for f in salida/*; do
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
if [ "$iguales" -lt 14 ] && [ "$fallas" -eq 0 ]; then
  echo "   FALLO: se esperaban 14 archivos."; fallas=$((fallas + 1))
fi

echo; echo; raya
echo " RESUMEN"
raya
echo " Tiempo dentro del contenedor: $(( $(date +%s) - inicio )) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para cualquier byte, cualquier cantidad de
 bytes y cualquier forma de pedir los envios):
   - Cada tic de cada circuito es un paso de las reglas escritas aparte.
     Vale para el transmisor de lambda-hdl y para nuestro receptor.
   - La caja que se convierte a Verilog hace lo mismo que los dos circuitos
     conectados por el cable.
   - Todo byte que el enlace toma, llega 40 tics despues, y llega igual.
   - El enlace no inventa: si avisa, es por un byte que tomo 40 tics antes.
   - En el cable va la trama correcta: arranque, los 8 bits del menos
     pesado al mas pesado, parada.
   - La tira de bytes que llega es la tira de bytes que se mando: los
     mismos, en orden, sin faltar ni sobrar.
   - Un pulso de ruido de 1 o 2 tics no produce ningun aviso.

 Que quedo COMPROBADO por herramientas de afuera (no es demostracion en Lean):
   - Z3 llega a lo mismo que Lean hasta 90 tics, con las entradas libres:
     revisa todas las combinaciones, no casos sueltos. Y encuentra el error
     en el receptor roto a proposito.
   - firtool acepta el FIRRTL.
   - El Verilog simulado coincide con Lean en los 172 tics del envio de
     HOLA, por los dos caminos.
   - Yosys lo arma con piezas de un chip iCE40: 46 flip-flops (el detalle
     esta en el paso 10).

 Que se uso de lambda-hdl (asi de paso queda revisado):
   - El lenguaje para escribir circuitos: registros, reglas con guarda,
     salidas, afirmaciones y un circuito adentro de otro (submodTyped).
   - Su transmisor serie (Protocols.Peripherals.uartTx), sin tocarlo.
   - Su semantica de referencia (stepModule, runDesign): sobre ella estan
     hechas las demostraciones y la simulacion.
   - Sus lemas para un tic de un modulo simple (Support, Streaming) y para
     desarmar un tic en etapas (StepCongr), y su tactica bv_cases.
   - Su chequeador estatico, su analisis de reglas y sus generadores de
     Verilog, FIRRTL, pedidos para Z3 y forma de onda.

 Que se vio al usarlo (para la revision):
   - lambda-hdl trae transmisor serie pero no receptor. El receptor de
     esta demo es nuevo.
   - Sobre su transmisor, el repo revisa que la linea descanse en 1 y que
     los contadores no se pasen. No trae ningun teorema que diga que manda
     el byte correcto. Aca queda demostrado (enlace_trama).
   - Sus teoremas de comportamiento son todos sobre modulos sin otros
     adentro. Para la caja, que tiene dos, no habia lemas: los que hicieron
     falta estan en Serie/TeoremasEnlace.lean.
   - No trae el lema que une la simulacion (runDesign) con la forma en que
     se escriben los teoremas (outN). Esta en el mismo archivo y vale para
     cualquier diseno (runDesign_eq_outN).
   - Su analisis de reglas cuenta 22 pares "en conflicto" en el receptor
     porque no mira las guardas. Probados todos los casos, nunca chocan.
   - Los pedidos para Z3 dependen de la version de Z3: con la 4.8.12 de
     Debian los largos se traban; con la 5.4.1 tardan segundos (paso 8).
   - El contador de tics del transmisor mide siempre 16 bits (paso 10).
   - I2C esta en otra demo: tooling/lambda-hdl-i2c. Su cable de datos lo
     manejan las dos puntas y lambda-hdl todavia no tiene patas de dos
     sentidos (lo anota como pendiente en su ROADMAP). Ahi se parte el
     cable en "lo que suelto" y "lo que veo".

 Que NO es esto:
   - No hay dos aparatos de verdad ni cable: es una simulacion, y los dos
     circuitos comparten un solo reloj.
   - No aparecen voltajes: lambda-hdl describe la logica, no la
     electricidad (esta explicado al principio).
   - Cada bit dura 4 tics para que el dibujo entre en pantalla. En un
     aparato real son cientos: depende del reloj y de la velocidad elegida.
     (lambda-hdl trae un ejemplo para una placa con 217 tics por bit.)
   - El receptor es el mas simple posible: una sola mirada por bit, sin
     paridad, y el aviso dura un tic. Un pulso de ruido de 3 tics lo engana.
   - No se probo en una placa.
   - Las demostraciones hablan del circuito segun Lean. Que el Verilog
     generado haga lo mismo esta comprobado con casos, no demostrado.

 Mas detalle: README.md de esta carpeta.
TEXTO
echo
if [ "$fallas" -eq 0 ]; then
  echo " RESULTADO FINAL: TODO BIEN. Ningun paso fallo."
  exit 0
fi
echo " RESULTADO FINAL: HUBO $fallas FALLA(S). Buscar 'FALLO' mas arriba."
exit 1
