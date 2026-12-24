#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre la trama WiFi de punta a punta y va contando, en cada paso, que se
# ejecuta, con que comando y sobre que archivos.
set -u -o pipefail
cd /trabajo

TOTAL=11
paso=0
fallas=0
inicio=$(date +%s)

# Donde queda lambda-hdl una vez que lake lo baja (paso 3).
LAMBDA=.lake/packages/lambda-hdl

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
  echo; echo " \$ iverilog -g2012 -s banco_wifi -o /tmp/$nombre.vvp $*"
  if ! iverilog -g2012 -s banco_wifi -o "/tmp/$nombre.vvp" "$@" 2>&1 | sed 's/^/   | /'; then
    echo "   FALLO: iverilog no pudo compilar."; fallas=$((fallas + 1)); return
  fi
  echo " \$ vvp -n /tmp/$nombre.vvp"
  s=$(vvp -n "/tmp/$nombre.vvp" 2>&1)
  echo "$s" | sed 's/^/   | /'
  if ! echo "$s" | grep -q "^RESULTADO: BIEN"; then
    echo "   FALLO: la simulacion no coincide con Lean."; fallas=$((fallas + 1))
  fi
}

raya
echo " lambda-hdl: una trama WiFi de punta a punta. Emisor, aire y receptor"
raya
cat <<'TEXTO'
 Para que sirve esto: mostrar como se modela algo digital de verdad con
 lambda-hdl, un lenguaje para describir circuitos digitales escrito dentro
 de Lean 4. El ejemplo es WiFi: lo que un aparato le hace a un paquete de
 datos antes de mandarlo por el aire, y lo que hace el que lo recibe para
 saber si llego bien.
 De paso sirve para revisar lambda-hdl: al final se listan las piezas del
 repo que se usaron y lo que se vio al usarlas.

 Que hace el WiFi con una trama:
   Una TRAMA es el paquete de datos que se manda de una vez. Antes de que
   salga al aire se le hacen dos cosas.
   1. Se le agrega un CONTROL de errores. Son 32 bits que se calculan con
      todos los bits de la trama y viajan al final. El que recibe repite
      la cuenta: si no le da, algun bit llego cambiado y la trama se tira.
      (La norma lo llama FCS. La cuenta es un CRC-32, la misma que usan
      Ethernet y los archivos zip.)
   2. Se MEZCLAN los bits. Cada bit se da vuelta o no segun una secuencia
      que parece al azar. Es para que no salgan tiras largas de ceros o de
      unos, que a la radio le hacen mal. La secuencia la produce un
      registro de 7 bits, el MEZCLADOR (en ingles, scrambler). Su valor de
      arranque es la SEMILLA, y cambia en cada trama.
   El que recibe tiene que desmezclar, y para eso necesita la semilla. No
   se la mandan aparte: la deduce. Antes de la trama viajan 16 bits en
   cero (aca, "el arranque"). Un cero mezclado deja a la vista el bit de
   la secuencia, asi que con los primeros 7 el receptor arma la semilla.

 Lo que sale al aire, en orden:

   arranque (16 ceros) | la trama (los bits que sean) | el control (32 bits)
   \___________________________ todo mezclado ___________________________/

   Un TIC es un golpe del reloj del circuito. Aca viaja un bit por tic.

 El aparato:

                 +--------+  el aire  +----------+    +-------------+
   enviar,    -->| EMISOR |---------->| RECEPTOR |--->| VERIFICADOR |-> buena
   semilla, dato +--------+     ^     +----------+    +-------------+   o mala
                                |
                              ruido
   \_______________________ TramaWifi (la caja) ________________________/

 Que es de quien:
   - El EMISOR y el RECEPTOR son nuestros, escritos con las piezas del
     lenguaje. lambda-hdl no trae nada de WiFi.
   - El VERIFICADOR es de lambda-hdl, sin tocar. Es una pieza generica: va
     haciendo una cuenta con cada dato que le llega y al final la compara
     con un valor esperado. Le pasamos la cuenta del control de errores.
     Trae su propio teorema, y lo usamos.
   - EL AIRE es un cable dentro de la caja, con una entrada "ruido". En el
     tic en que ruido vale 1, el bit llega dado vuelta.

 Las tres preguntas:
   1. Sin ruido, lo que llega es lo que se mando? Para cualquier trama, de
      cualquier largo y con cualquier semilla?
   2. Si el aire cambia un bit, el receptor se da cuenta? Sea cual sea?
   3. Las cuentas son las del WiFi de verdad? Dan los numeros de la norma?

 Por que no aparecen la radio ni la antena:
   lambda-hdl describe solo la parte LOGICA de un circuito. Para el, un
   cable vale 0 o 1 en cada tic del reloj.
   En un WiFi de verdad, despues de esta parte vienen otras que convierten
   los bits en ondas de radio, y al reves en el que recibe. Eso no esta
   modelado. Aca "el aire" es un cable, y el ruido solo puede dar vuelta
   bits: no se pierden ni aparecen bits de mas.
   Tampoco hay dos aparatos de verdad: el emisor y el receptor estan en la
   misma simulacion y comparten un solo reloj.
   La lista completa de lo que queda afuera esta al final.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl-wifi del repo. Cada paso dice que se ejecuta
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
    "  Python   aca hace una sola cosa: calcular el control de errores con" \
    "           zlib, una biblioteca conocida, para tener una segunda opinion." \
    "Verilog es el formato en que se entregan los circuitos digitales: lo" \
    "leen las herramientas de fabricacion y las de placas programables."
donde "Las instalo el Dockerfile. Lean esta en /opt/elan, firtool en" \
      "/opt/firtool y Z3 en /opt/z3."
nota "Z3 es el 5.4.1, la version que fija lambda-hdl. En la imagen hay otro," \
     "el 4.8.12 de Debian (/usr/bin/z3), porque la imagen comparte casi todo" \
     "con la de la demo serie, que lo usa para una comparacion. Aca no se usa."
correr "cat lean-toolchain"
correr "lean --version"
correr "lake --version"
correr "z3 --version"
correr "firtool --version | grep -i 'firtool\|circt' | sed 's/^ *//'"
correr "iverilog -V 2>/dev/null | head -n 1"
correr "yosys -V"
correr "python3 --version"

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
      "Los teoremas estan en cinco archivos de la carpeta Wifi/:" \
      "  TeoremasCrc.lean       sobre la cuenta del control de errores." \
      "  TeoremasReglas.lean    sobre las reglas, escritas en Lean puro." \
      "  TeoremasCircuito.lean  sobre el emisor y el receptor." \
      "  TeoremasCaja.lean      sobre la caja con las tres piezas adentro." \
      "  Ejemplos.lean          los numeros de la norma."
nota "Tarda un par de minutos. Cada linea 'Built' es un archivo revisado. La" \
     "mayor parte son los archivos de lambda-hdl."
correr "lake build"
cat <<'TEXTO'

 Los teoremas principales que acaba de revisar. Valen para cualquier trama,
 de cualquier largo, con cualquier semilla, y pidiendola en cualquier
 momento en que el emisor este libre. No son casos de prueba.

   paso_emisor, paso_receptor
        un tic de cada circuito es exactamente un paso de sus reglas,
        escritas aparte.
   paso_caja
        un tic de la caja es un tic de cada una de sus tres piezas, con el
        aire en el medio.
   trama_en_el_aire
        por el aire va, tic por tic, lo que manda WiFi: los 16 ceros del
        arranque, la trama y su control, todo dado vuelta segun la
        secuencia de la semilla.
   sin_ruido_llega_lo_mandado               RESPONDE LA PREGUNTA 1
        sin ruido, el receptor entrega cada bit de la trama igual a como
        entro al emisor, y en el mismo tic.
   trama_sin_ruido_es_buena                 RESPONDE LA PREGUNTA 1
        sin ruido, cuando la trama termina el aparato la da por buena.
   trama_con_un_bit_cambiado_es_mala        RESPONDE LA PREGUNTA 2
        si el ruido da vuelta un solo bit de la trama o de su control, el
        que sea, el aparato la da por mala.
   veredicto
        la pieza de lambda-hdl hace la cuenta del control sobre lo que
        entrega el receptor. Sale de su propio teorema, foldChecker_acc.
   aire_libre_al_terminar
        cuando avisa que termino, el emisor ya esta libre: se puede pedir
        otra trama en ese mismo tic, y para ella vale todo lo anterior.
   trama_entera_da_el_residuo, un_bit_cambiado_no_da_el_residuo
        las dos cuentas sobre el control en que se apoyan los de arriba.
   secuencia_de_la_norma, control_del_ack, control_del_mensaje_de_la_norma
        RESPONDEN LA PREGUNTA 3: las reglas dan los numeros que escribe la
        norma (se ven en el paso 6).
   simulacion_eq
        la simulacion del paso 6 y estos teoremas hablan del mismo circuito.

 Una condicion que llevan los de la caja: que el ruido no toque los 7
 primeros bits, los que el receptor usa para armar la semilla. Si los toca,
 el receptor desmezcla todo mal. Eso se ve en la simulacion (paso 6).
 Al ruido en los otros 9 bits del arranque no le piden nada: puede haber
 cualquiera.
TEXTO

titulo "Las piezas, tal como estan escritas"
que "Mostrar cinco cosas:" \
    "a) Las dos cuentas del WiFi, como funciones comunes de Lean: el" \
    "   mezclador y un paso del control de errores. Son pocas lineas." \
    "b) Las reglas del receptor, tambien como funcion de Lean: dado como" \
    "   esta y que llega por el aire, dice como queda. No es un circuito" \
    "   todavia. Es la vara contra la que se mide el circuito." \
    "c) El circuito del receptor: dos registros (su memoria) y cuatro" \
    "   reglas del tipo 'cuando pasa tal cosa, cambia este registro'." \
    "d) El verificador: como lo pedimos (dos lineas nuestras) y como esta" \
    "   escrito en lambda-hdl. Y un dato para la revision." \
    "e) La caja: las tres piezas adentro y el aire. Mirar la entrada" \
    "   'llega' del receptor: es el bit del emisor, dado vuelta si hay ruido." \
    "El emisor esta en los mismos dos archivos (cuatro registros y ocho" \
    "reglas). No se muestra para no alargar."
donde "Wifi/Especificacion.lean (las reglas) y Wifi/Circuitos.lean (los" \
      "circuitos) son nuestros. El verificador esta en lambda-hdl:" \
      "$LAMBDA/LambdaHDL/Protocols/Streaming.lean"
echo; echo " -- a) Las dos cuentas del WiFi --"
correr "sed -n '/^\/-- Lo que sale del mezclador/,/^def avanza /p' Wifi/Especificacion.lean"
correr "sed -n '/^\/-- Un paso del CRC-32/,/^  (a >>> 1)/p' Wifi/Especificacion.lean"
echo; echo " -- b) Las reglas del receptor --"
correr "sed -n '/^\/-- Como queda el receptor despues de un tic/,/^  else { s with cuenta/p' Wifi/Especificacion.lean"
echo; echo " -- c) El circuito del receptor --"
correr "sed -n '/^def receptor : HModule/,/^    \"el receptor llega/p' Wifi/Circuitos.lean"
echo; echo " -- d) El verificador: como lo pedimos --"
correr "sed -n '/^def verificador/,/pasoCrcE\$/p' Wifi/Circuitos.lean"
echo; echo " -- d) El verificador: como esta escrito en lambda-hdl --"
correr "sed -n '/^def foldChecker/,/updates := \[.setReg \"acc\" (.bv aw) (stepE/p' $LAMBDA/LambdaHDL/Protocols/Streaming.lean"
nota "Tiene un registro, 'acc', y dos reglas. 'clear' lo vuelve al valor" \
     "inicial. 'feed' le aplica la cuenta ('stepE') con el dato que entra." \
     "La salida 'ok' dice si 'acc' es igual a lo esperado. Su teorema," \
     "foldChecker_acc, dice: si en un tic se le da 'clear' y despues no, lo" \
     "que muestra es la cuenta hecha sobre todos los datos que entraron" \
     "desde entonces."
echo; echo " -- d) Un dato para la revision: el mismo verificador, de a un byte --"
nota "Esto no es parte de la demo. Para usar su teorema, lambda-hdl pide una" \
     "condicion: que el circuito de la cuenta calcule lo mismo que la funcion" \
     "de Lean (la llama StepImpl). Con nuestro paso de a un bit, Lean lo" \
     "acepta 'por definicion' (rfl), en una linea:"
correr "grep -n -A1 '^theorem pasoCrcE_impl' Wifi/Circuitos.lean"
nota "Probamos lo mismo con pasos mas largos. Con dos bits por tic, esa" \
     "linea alcanza. Con un byte por tic (ocho pasos, uno tras otro), Lean" \
     "se queda sin el tiempo que da por defecto:"
correr "grep -n -A1 '^theorem de_a_dos_bits\|^theorem de_a_un_byte :' herramientas/paso_de_a_un_byte.lean"
nota "Tiene salida: demostrarlo un paso por vez. Con 'rfl' se le pide a Lean" \
     "que desarme los ocho pasos de una sola vez. Aca se demuestra para una" \
     "tira de pasos cualquiera: un paso solo sale por definicion, y el resto" \
     "lo hace la induccion sobre la tira. Sale en pocas lineas, y no solo" \
     "para un byte: para datos de cualquier ancho. Como muestra, al final" \
     "esta tambien el de cuatro bytes por tic (32 pasos). La idea salio de" \
     "la revision de esta demo:"
correr "sed -n '/^theorem pasos_uno_por_uno/,\$p' herramientas/paso_de_a_un_byte.lean"
nota "Lo que sigue corre el archivo entero, y tarda medio minuto a proposito:" \
     "es lo que Lean espera antes de rendirse con 'de_a_un_byte'. El archivo" \
     "no es parte de la biblioteca: esta hecho para que ese teorema de error."
echo; echo " \$ lake env lean herramientas/paso_de_a_un_byte.lean"
lake env lean herramientas/paso_de_a_un_byte.lean > /tmp/de_a_un_byte.txt 2>&1
grep 'error\|depends on axioms' /tmp/de_a_un_byte.txt | sed 's/^/   | /'
del_byte=$(grep -n '^theorem de_a_un_byte :' herramientas/paso_de_a_un_byte.lean | cut -d: -f1)
del_error=$(grep -m 1 'error' /tmp/de_a_un_byte.txt | cut -d: -f2)
if [ "$(grep -c 'error' /tmp/de_a_un_byte.txt)" -eq 1 ] && grep -q 'timeout' /tmp/de_a_un_byte.txt \
   && [ "${del_error:-0}" -ge "$((del_byte - 1))" ] 2>/dev/null \
   && [ "${del_error:-0}" -le "$del_byte" ] 2>/dev/null \
   && grep -q "'un_byte_paso_por_paso' depends on axioms" /tmp/de_a_un_byte.txt \
   && grep -q "'cuatro_bytes_paso_por_paso' depends on axioms" /tmp/de_a_un_byte.txt \
   && ! grep -q 'sorryAx\|ofReduceBool' /tmp/de_a_un_byte.txt; then
  echo "   COMO SE ESPERABA: un solo error, en el teorema de a un byte hecho con"
  echo "         'rfl', y es por tiempo ('timeout'). El de dos bits paso. Y"
  echo "         demostrados un paso por vez pasaron los dos: el de a un byte y"
  echo "         el de cuatro bytes. Las dos ultimas lineas listan sus axiomas,"
  echo "         que son de los normales."
  echo "         El circuito de esta demo sigue de a un bit, que es como"
  echo "         trabajan el emisor y el receptor."
else
  echo "   Distinto de lo que vimos (un solo error, por tiempo, en el teorema de"
  echo "         a un byte hecho con 'rfl', y los otros dos demostrados). No es"
  echo "         una falla de la demo."
fi
echo; echo " -- e) La caja --"
correr "sed -n '/^def caja : HModule/,/^  coverProp \"llega_una_mala\"/p' Wifi/Circuitos.lean"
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
echo; echo " \$ lake env lean Auditoria.lean"
if lake env lean Auditoria.lean > /tmp/axiomas.txt 2>&1; then listado=si; else listado=no; fi
sed 's/^/   | /' /tmp/axiomas.txt
if [ "$listado" = no ]; then
  echo "   FALLO: no se pudo armar la lista de axiomas. Arriba esta el error."
  fallas=$((fallas + 1))
elif grep -q "sorryAx\|ofReduceBool" /tmp/axiomas.txt; then
  echo "   FALLO: aparece un axioma que no deberia."; fallas=$((fallas + 1))
elif [ "$(grep -c "depends on axioms" /tmp/axiomas.txt)" -ne 23 ]; then
  echo "   FALLO: se esperaban 23 teoremas en la lista."; fallas=$((fallas + 1))
else
  echo "   BIEN: estan los 23 teoremas y no aparece sorryAx ni Lean.ofReduceBool."
fi

titulo "Simular el envio en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Hace seis cosas:" \
    "  S1  el chequeador de lambda-hdl revisa los circuitos." \
    "  S2  lista las reglas de cada circuito y prueba que no se pisen." \
    "  S3  LO PRINCIPAL: manda una trama y muestra lo que viaja por el aire." \
    "  S4  prueba las 128 semillas, otros largos y los ejemplos de la norma." \
    "  S5  mete ruido: un bit cambiado, dos, y un caso que se le escapa." \
    "  S6  escribe Verilog, FIRRTL, la forma de onda y los pedidos para Z3." \
    "Usa la semantica de referencia de lambda-hdl (runDesign), la misma" \
    "sobre la que hablan los teoremas."
donde "El programa es Generar.lean. Escribe en /trabajo/salida. Antes se" \
      "vacia esa carpeta, para que todo lo que quede ahi sea recien generado."
nota "La trama del ejemplo es un ACK: el aviso de 'recibido' que un aparato" \
     "WiFi contesta cada vez que le llega bien una trama. Es de las mas" \
     "cortas que hay: 10 bytes, mas los 4 del control." \
     "S5 tarda cerca de un minuto: son casi 7000 envios simulados."
correr "rm -rf salida && mkdir salida"
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog generado por lambda-hdl. Es lo que se le da a una" \
    "herramienta de fabricacion o de placas programables. El archivo trae" \
    "cuatro modulos: la caja (TramaWifi), el emisor (EmisorWifi), el" \
    "receptor (ReceptorWifi) y el verificador de lambda-hdl" \
    "(FoldChecker1x32). Se muestran dos partes:" \
    "a) En la caja, como quedan conectadas las tres piezas. Mirar la linea" \
    "   '.llega(...)': es el aire. El signo '^' da vuelta el bit del emisor" \
    "   cuando 'ruido' vale 1. En '.expected(...)' esta el numero que tiene" \
    "   que dar la cuenta, 0xDEBB20E3, escrito en decimal." \
    "b) Dos reglas del receptor. Cada regla quedo como un 'if' dentro del" \
    "   bloque 'always_ff', que se ejecuta en cada tic del reloj."
donde "salida/TramaWifi.sv. La forma de onda de dos tramas seguidas quedo en" \
      "salida/TramaWifi.vcd (se abre con GTKWave)."
correr "grep -n '^module' salida/TramaWifi.sv"
echo; echo " -- a) Las tres piezas, conectadas --"
correr "sed -n '/^  EmisorWifi u_tx (/,/^  always_ff/p' salida/TramaWifi.sv | grep -v always_ff"
echo; echo " -- b) Dos reglas del receptor --"
correr "sed -n '/rule: soltar/,/rule: pasar_reservados/p' salida/TramaWifi.sv | grep -v 'rule: pasar_reservados'"

titulo "Z3 revisa los pedidos (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. lambda-hdl le arma, a partir del" \
    "circuito, preguntas del tipo 'existe algun caso donde...?'" \
    "  unsat = no existe ninguno." \
    "  sat   = existe: encontro un caso." \
    "A Z3 no se le dan casos de prueba: las entradas quedan libres y el" \
    "busca entre todas las combinaciones posibles."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6."
echo; echo " -- a) El emisor, solo --"
pedir_a_z3 EmisorWifi_bmc.smt2 unsat "En los primeros 56 tics desde que se enciende, le pidan lo que" \
  "le pidan y cuando se lo pidan: el arranque no pasa de 16 bits, y la" \
  "trama empieza justo despues del arranque."
pedir_a_z3 EmisorWifi_induccion.smt2 unsat "Paso de induccion: si vale en un tic, vale en el siguiente." \
  "Con el anterior, vale para siempre."
pedir_a_z3 EmisorWifi_termina.smt2 sat "Existe una forma de que llegue al ultimo bit del control de una" \
  "trama: lo anterior no vale 'de vacio'."
echo; echo " -- b) El receptor, solo --"
pedir_a_z3 ReceptorWifi_bmc.smt2 unsat "En 24 tics, llegue lo que llegue por el aire (aunque no sea" \
  "WiFi), el receptor no cuenta mas de 16 bits de arranque."
pedir_a_z3 ReceptorWifi_induccion.smt2 unsat "Paso de induccion de lo mismo: vale para siempre."
pedir_a_z3 ReceptorWifi_llega.smt2 sat "Existe una senal con la que llega a entregar un bit de la trama."

echo; echo " -- c) El aparato completo --"
nota "Este pedido lo arma lambda-hdl para la caja con sus tres piezas" \
     "adentro. Lleva las tres cosas que le pedimos al aparato (estan al" \
     "final de la caja, en el paso 4) y tambien las de cada pieza." \
     "Para decir 'no hubo ruido' y 'hubo un solo bit cambiado' la caja tiene" \
     "dos registros testigo, 'sucio' y 'golpes', que van anotando el ruido." \
     "'sucio' se prende con ruido en cualquiera de los 16 bits del arranque," \
     "no solo en los 7 de la semilla. O sea que a Z3 se le pide un poco menos" \
     "de lo que demuestra Lean: Z3 deja afuera todo envio con ruido en el" \
     "arranque; los teoremas de Lean, solo los que lo tienen en esos 7 bits."
pedir_a_z3 TramaWifi_bmc.smt2 unsat "En 52 tics, con cualquier semilla, cualquier trama y cualquier" \
  "ruido:" \
  "  - sin ruido, cada bit que entrega el receptor es el que se mando;" \
  "  - sin ruido, la trama se da por buena;" \
  "  - con un solo bit cambiado, de la trama o del control, se da por mala." \
  "En 52 tics entran tramas de hasta 2 bits: 16 tics de arranque, 32 del" \
  "control, y el tic del pedido y el del veredicto. Es poco, y abajo se" \
  "cuenta por que no se le pide mas."
pedir_a_z3 TramaWifi_buena.smt2 sat "En esos 52 tics el aparato llega a dar una trama por buena."
pedir_a_z3 TramaWifi_mala.smt2 sat "Y tambien llega a dar una por mala. Lo de arriba no vale 'de" \
  "vacio': Z3 arma solo el envio, y en el segundo caso tambien el ruido."
pedir_a_z3 TramaRota_bmc.smt2 sat "Roto a proposito. Con un receptor que desmezcla mirando un bit" \
  "equivocado, Z3 encuentra el error antes de los 24 tics. La pregunta" \
  "sirve."

echo; echo " -- d) Hasta donde llega Z3 --"
pedir_a_z3 TramaWifi_induccion.smt2 sat "Aca 'sat' no es un error del circuito." \
  "Es el paso de induccion para el aparato completo. Z3 encuentra un estado" \
  "de partida, elegido libremente, desde el que algo se romperia: por" \
  "ejemplo, el receptor con una semilla que el emisor nunca le mando. La" \
  "induccion de un paso no sabe si el circuito puede llegar a ese estado," \
  "asi que no alcanza."
nota "Por que solo 52 tics. La cuenta del control hace un 'o exclusivo'" \
     "tras otro, y para Z3 cada tic que se agrega multiplica el trabajo." \
     "Cuando lo medimos, en esta misma imagen: con 52 tics respondio en" \
     "unos 10 segundos; con 56, en casi 3 minutos; con 60, no respondio en" \
     "5 minutos." \
     "Una trama de verdad tiene cientos o miles de bits. Con Z3 el aparato" \
     "queda revisado para tramas de hasta 2 bits, y no mas. Para cualquier" \
     "largo lo demuestra Lean (paso 3)."

titulo "firtool, simulacion del Verilog y una cuenta aparte (no son Lean)"
que "Tres cosas:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "b) Icarus Verilog simula los dos Verilog (el directo y el de firtool)" \
    "   con las mismas entradas que uso Lean, y compara las 8 salidas tic" \
    "   por tic. Son dos tramas seguidas: la primera llega sin ruido y la" \
    "   segunda con un bit cambiado." \
    "c) Python calcula el control de errores con zlib, la biblioteca de" \
    "   compresion que trae. No sabe nada de Lean ni de lambda-hdl. Si da" \
    "   lo mismo que el circuito, el control es el CRC-32 de siempre."
donde "Entradas: salida/TramaWifi.fir y salida/TramaWifi.sv. Banco de prueba:" \
      "herramientas/banco_wifi.sv. La cuenta aparte:" \
      "herramientas/control_con_python.py. Lo que dio Lean, contra lo que se" \
      "compara: salida/traza_tramas_lean.txt."
nota "Esto son casos, no una demostracion: los 264 tics de las dos tramas" \
     "del paso 6."
echo; echo " -- a) firtool --"
correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/TramaWifi.fir -o salida/TramaWifi_firtool.sv && echo escrito salida/TramaWifi_firtool.sv"
echo; echo " -- b) Verilog directo --"
simular trama_directo herramientas/banco_wifi.sv salida/TramaWifi.sv
echo; echo " -- b) Verilog de firtool --"
simular trama_firtool herramientas/banco_wifi.sv salida/TramaWifi_firtool.sv
echo; echo " -- c) El control de errores, calculado aparte con zlib --"
echo; echo " \$ python3 herramientas/control_con_python.py"
s=$(python3 herramientas/control_con_python.py 2>&1)
echo "$s" | sed 's/^/   | /'
if ! echo "$s" | grep -q "^RESULTADO: BIEN"; then
  echo "   FALLO: zlib no da lo mismo que el circuito."; fallas=$((fallas + 1))
fi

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
donde "Entrada: salida/TramaWifi.sv. No se escribe nada en salida/."
nota "Es solo el conteo de piezas. No se hizo el paso siguiente (ubicarlas" \
     "en el chip y armar el archivo que se graba en la placa), ni se midio" \
     "velocidad. Un iCE40 de los chicos, el HX1K, trae 1280 celdas." \
     "En un aparato de verdad el emisor y el receptor no irian juntos: cada" \
     "uno va en un aparato distinto. Aca se cuenta la caja entera."
correr "yosys -q -p 'read_verilog -sv -DSYNTHESIS salida/TramaWifi.sv; synth_ice40 -top TramaWifi; tee -o /tmp/piezas.txt stat' && sed -n '/Number of cells/,\$p' /tmp/piezas.txt"
flipflops=$(awk '/SB_DFF/ {n += $2} END {print n + 0}' /tmp/piezas.txt 2>/dev/null)
if [ "$flipflops" = "92" ]; then
  echo "   BIEN: 92 flip-flops. Los bits de memoria escritos son 93: 46 del"
  echo "         emisor, 12 del receptor, 32 del verificador y 3 de los dos"
  echo "         registros testigo. Yosys cambio dos cosas por su cuenta:"
  echo "         - saco los 3 bits de los testigos: solo sirven para comprobar,"
  echo "           no manejan ninguna salida;"
  echo "         - guardo de otra forma la 'fase' del emisor. Escrita es un"
  echo "           numero de 2 bits. Yosys reconoce que es una lista de 4"
  echo "           estados y pasa a usar un flip-flop por estado. Son 2 mas."
  echo "         93 - 3 + 2 = 92."
  echo "         Los 64 flip-flops 'SB_DFFESS' son los que arrancan en 1: los"
  echo "         dos registros de 32 bits del control, el del emisor y el del"
  echo "         verificador, que empiezan con todos unos."
else
  echo "   FALLO: se esperaban 92 flip-flops y hay ${flipflops:-(no se pudo contar)}."; fallas=$((fallas + 1))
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
if [ "$iguales" -lt 16 ] && [ "$fallas" -eq 0 ]; then
  echo "   FALLO: se esperaban 16 archivos."; fallas=$((fallas + 1))
fi

echo; echo; raya
echo " RESUMEN"
raya
echo " Tiempo dentro del contenedor: $(( $(date +%s) - inicio )) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para cualquier trama, de cualquier largo,
 con cualquier semilla y pidiendola en cualquier momento):
   - Cada tic de cada circuito es un paso de las reglas escritas aparte.
   - La caja que se convierte a Verilog hace lo mismo que las tres piezas
     conectadas por el aire.
   - Por el aire va lo que manda WiFi: arranque, trama y control, mezclados
     con la secuencia de la semilla.
   - Pregunta 1: sin ruido, llega lo que se mando, bit por bit, y la trama
     se da por buena.
   - Pregunta 2: con un solo bit cambiado, de la trama o de su control, la
     trama se da por mala. Siempre.
   - Las preguntas 1 y 2 llevan una condicion: que el ruido no toque los 7
     bits con que el receptor arma la semilla. En los otros 9 bits del
     arranque puede haber cualquier ruido.
   - Pregunta 3: el mezclador da la secuencia de 127 bits que escribe la
     norma, y el control da los numeros conocidos: el del ACK, el del
     mensaje de ejemplo de la norma y el de la prueba clasica.
   - Al terminar una trama se puede mandar otra en el mismo tic.

 Que quedo COMPROBADO por herramientas de afuera (no es demostracion en Lean):
   - Z3, con las entradas libres: revisa todas las combinaciones, no casos
     sueltos. El emisor y el receptor, cada uno solo, cumplen lo suyo para
     siempre. El aparato completo cumple las tres cosas hasta 52 tics
     (tramas de hasta 2 bits), dejando afuera los envios con ruido en el
     arranque. Y encuentra el error en el receptor roto.
   - zlib, desde Python, calcula el mismo control que el circuito.
   - firtool acepta el FIRRTL.
   - El Verilog simulado coincide con Lean en los 264 tics de dos tramas
     seguidas, por los dos caminos.
   - Yosys lo arma con piezas de un chip iCE40: 92 flip-flops (el detalle
     esta en el paso 10).

 Que se VIO en la simulacion y no esta demostrado:
   - Ruido en los 7 bits con que el receptor arma la semilla: la trama se
     da por mala (las 127 formas de ensuciarlos, con esa trama).
   - Dos bits cambiados: se da por mala (los 6216 pares de esa trama).
   - Un cambio de 15 bits elegidos a proposito pasa por bueno. No es un
     error del circuito: ningun control de 32 bits puede notar todos los
     cambios. El WiFi de verdad tiene el mismo limite.

 Que se uso de lambda-hdl (asi de paso queda revisado):
   - El lenguaje para escribir circuitos: registros, reglas con guarda,
     salidas, afirmaciones y un circuito adentro de otro (submodTyped).
   - Su verificador generico (foldChecker) y el teorema que trae
     (foldChecker_acc), los dos sin tocar.
   - Su semantica de referencia (stepModule, runDesign): sobre ella estan
     hechas las demostraciones y la simulacion.
   - Sus lemas para un tic de un modulo simple (Streaming) y para desarmar
     un tic en etapas (StepCongr).
   - Su chequeador estatico, su analisis de reglas y sus generadores de
     Verilog, FIRRTL, pedidos para Z3 y forma de onda.
   - Su funcion para listar lo que lee una expresion (freeRefs).

 Que se vio al usarlo (para la revision):
   - lambda-hdl no trae nada de WiFi, ni un mezclador, ni un CRC. En su
     ROADMAP anota como pendiente un estudio con un CRC de a un bit y uno
     de a varios. Aca esta la cuenta de a un bit, con sus demostraciones.
     De la de a varios esta solo la condicion que pide el verificador, ya
     demostrada (punto d del paso 4): falta armar el circuito. Tampoco esta
     la interfaz de "listo/valido" (ready/valid) que ese estudio pide.
   - Su verificador generico sirvio tal cual. En sus ejemplos lo usa con
     una suma y con un hash simple. Aca hace un CRC-32 de verdad, y su
     teorema alcanzo sin cambios.
   - La condicion que pide ese teorema sale "por definicion" con un bit
     por tic, como en sus ejemplos, y tambien con dos. Con un byte por
     tic, asi no sale: Lean se queda sin tiempo. Demostrada un paso por
     vez, sale en pocas lineas y para datos de cualquier ancho (punto d
     del paso 4).
   - Aca sus generadores de pedidos para Z3 SI aceptan la caja con sus
     piezas adentro: las tres van en fila, y ninguna necesita lo que saca
     otra que este mas adelante. En la demo I2C, donde las dos piezas se
     alimentan entre si, los rechazaban.
   - Sus teoremas de comportamiento son todos sobre modulos sin otros
     adentro. Para la caja hubo que escribirlos (Wifi/TeoremasCaja.lean).
     Tampoco trae el lema que une su simulador con esos teoremas. Esta
     escrito aca, y vale para cualquier diseno (runDesign_eq_outN).
   - Su analisis de reglas cuenta pares "en conflicto" sin mirar las
     guardas: 14 de 28 en el emisor, 5 de 6 en el receptor, y 1 de 1 en
     su propio verificador. Probados todos los casos, nunca chocan (S2
     del paso 6). En su verificador se ve a simple vista: una regla pide
     'clear' y la otra pide que no haya 'clear'.
   - Su chequeador rechaza una pata llamada con una palabra reservada de
     Verilog, y el mensaje dice que hacer (S1 del paso 6).
   - El '===' para comparar sirve con numeros de varios bits. Para dos
     bits sueltos hay que escribir un 'o exclusivo' negado.
   - Las afirmaciones hablan de un solo tic. Para "no hubo ruido" y "hubo
     un solo bit cambiado" hicieron falta dos registros testigo.
   - Z3 no llega lejos con este circuito: cada tic que se agrega le
     multiplica el trabajo (paso 8). El resultado general necesita a Lean.

 Que NO es esto:
   - No hay radio: ni antena, ni modulacion, ni frecuencias. "El aire" es
     un cable, y el ruido solo puede dar vuelta bits.
   - Es la parte digital de WiFi mas cercana a los datos, y no toda.
     Faltan el preambulo y el encabezado que avisa el largo y la velocidad,
     el codigo que corrige errores, el entrelazado y los bits de cierre y
     de relleno.
   - No estan las reglas de la conversacion: escuchar antes de hablar,
     contestar "recibido", repetir si no contestan.
   - No hay dos aparatos de verdad: es una simulacion, y el emisor y el
     receptor comparten un solo reloj.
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
