#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre el bus I2C de punta a punta y va contando, en cada paso, que se
# ejecuta, con que comando y sobre que archivos.
set -u -o pipefail
cd /trabajo

TOTAL=11
paso=0
fallas=0
inicio=$(date +%s)

# La estrategia que se le indica a Z3 para los pedidos del bus completo:
# pasar todo a bits y buscar. Esta explicada en el paso de Z3.
DIRECTA='tactic.default_tactic=(then simplify bit-blast sat)'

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

informar() { # informar <respuesta> <segundos> <esperado> <que significa>...
  local r="$1" seg="$2" esperado="$3"
  shift 3
  echo "   | ${r:-(sin respuesta)}      [tardo $seg s]"
  if [ "$r" = "$esperado" ]; then
    echo "   BIEN: se esperaba '$esperado'. $1"
  else
    echo "   FALLO: se esperaba '$esperado'. $1"; fallas=$((fallas + 1))
  fi
  shift
  for l in "$@"; do echo "         $l"; done
}

pedir_a_z3() { # pedir_a_z3 <archivo.smt2> <respuesta esperada> <que significa>...
  local archivo="$1" r t0
  shift
  echo; echo " \$ z3 salida/$archivo"
  t0=$(date +%s)
  r=$(timeout 300 z3 "salida/$archivo" 2>&1 | head -n 1)
  informar "$r" "$(( $(date +%s) - t0 ))" "$@"
}

pedir_a_z3_bus() { # lo mismo para los pedidos del bus completo, con los dos ajustes
  local archivo="$1" r t0
  shift
  echo; echo " \$ sed -E -f herramientas/a_ecuaciones.sed salida/$archivo > /tmp/$archivo"
  sed -E -f herramientas/a_ecuaciones.sed "salida/$archivo" > "/tmp/$archivo"
  echo " \$ z3 '$DIRECTA' /tmp/$archivo"
  t0=$(date +%s)
  r=$(timeout 900 z3 "$DIRECTA" "/tmp/$archivo" 2>&1 | head -n 1)
  informar "$r" "$(( $(date +%s) - t0 ))" "$@"
}

simular() { # simular <nombre> <opciones y archivos para iverilog>...
  local nombre="$1" s
  shift
  echo; echo " \$ iverilog -g2012 -s banco_i2c -o /tmp/$nombre.vvp $*"
  if ! iverilog -g2012 -s banco_i2c -o "/tmp/$nombre.vvp" "$@" 2>&1 | sed 's/^/   | /'; then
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
echo " lambda-hdl: el bus I2C. Dos cables, un controlador y un periferico"
raya
cat <<'TEXTO'
 Para que sirve esto: mostrar como se modela algo digital de verdad con
 lambda-hdl, un lenguaje para describir circuitos digitales escrito dentro
 de Lean 4. El ejemplo es I2C: una forma muy usada de conectar un chip con
 sus sensores, memorias y pantallas, con solo dos cables. Es, por ejemplo,
 la que usa un ESP para hablar con un sensor.
 De paso sirve para revisar lambda-hdl: al final se listan las piezas del
 repo que se usaron y lo que se vio al usarlas.

 Como es I2C:
   Hay dos cables, y los comparten todos los aparatos conectados.
     SCL  el reloj. Marca el ritmo. Lo maneja el CONTROLADOR, el que manda.
     SDA  los datos, de a un bit. Por este cable hablan los dos, por turnos:
          a veces el controlador y a veces el PERIFERICO (el sensor, la
          memoria), que es el que responde.
   Cada periferico tiene una DIRECCION, un numero de 7 bits. El controlador
   nombra una direccion y solo contesta el periferico que la tiene.
   Para que dos aparatos puedan compartir el cable de datos, ninguno pone
   un 1 en el cable. Cada punta puede hacer solo dos cosas: TIRAR del cable
   a 0, o SOLTARLO. Si todas lo sueltan, el cable queda en 1. Si cualquiera
   tira, queda en 0.

 Una conversacion, parte por parte:

   arranque | direccion | sentido | respuesta | dato     | respuesta | parada
            | 7 bits    | 1 bit   | 1 bit     | 8 bits   | 1 bit     |

   - ARRANQUE: el dato baja mientras el reloj esta alto. Quiere decir
     "empieza una conversacion".
   - DIRECCION y SENTIDO: a quien le habla y para que. Sentido 0 es
     "te escribo un dato"; sentido 1 es "pasame tu dato".
   - RESPUESTA: el que venia hablando suelta el cable, y el que escuchaba
     tira a 0 para decir "recibido". Si nadie tira, el cable queda en 1:
     no hay nadie en esa direccion.
   - DATO: 8 bits, primero el mas pesado. En una escritura los pone el
     controlador. En una lectura los pone el periferico.
   - PARADA: el dato sube mientras el reloj esta alto. Fin.
   Fuera del arranque y la parada, el dato cambia solo con el reloj bajo y
   se lo mira con el reloj alto.

   Un TIC es un golpe del reloj del circuito. (En la demo de la alarma lo
   llamamos "ciclo": es lo mismo.) Aca cada una de las 20 partes de arriba
   (el arranque, cada bit, cada respuesta, la parada) dura 4 tics, asi que
   una conversacion completa dura 80 tics.

 El aparato:

   pedir, leer,       +-------------+      scl (el reloj)      +-------------+
   direccion, dato -->| CONTROLADOR |------------------------->| PERIFERICO  |
   listo, termino, <--|  (nuestro)  |<----- sda (los datos) -->|  (nuestro)  |
   contesto, leido    +-------------+                          +-------------+
   \_________________________ BusI2C (la caja) _________________________/

 Que es de quien:
   lambda-hdl no trae nada de I2C. Los dos circuitos y la caja que los
   conecta son nuestros, escritos con las piezas del lenguaje.
   El periferico es el mas simple que sirve: guarda UN byte. Si le escriben,
   lo guarda. Si lo leen, lo devuelve. Es una memoria de un solo casillero,
   en la direccion 0x50.

 La pregunta: visto desde afuera, el bus se comporta como una variable de un
 byte? Lo que se escribe, es lo que despues se lee? Siempre? Con cualquier
 dato y con cualquier cantidad de pedidos?

 Por que no aparecen voltajes, resistencias ni transistores:
   lambda-hdl describe solo la parte LOGICA de un circuito. Para el, un
   cable vale 0 o 1 en cada tic del reloj.
   En un bus I2C de verdad, cada punta tiene un transistor que tira del
   cable a 0, y hay una resistencia que lo lleva a 1 cuando todas lo
   sueltan. Aca todo eso se resume en una cuenta: el cable de datos vale 1
   solo si las dos puntas lo sueltan. De cuanto tiene que ser la
   resistencia, o cuanto tarda el cable en subir, es la parte ELECTRICA y
   se disena con otras herramientas.
   Por eso cada punta tiene dos patas para el cable de datos en lugar de
   una: "sda_suelta" (lo que hace: 1 lo suelta, 0 tira) y "sda_in" (lo que
   ve en el cable). La caja hace de cable.
   Tampoco hay dos aparatos de verdad: los dos circuitos estan en la misma
   simulacion y comparten un solo reloj.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl-i2c del repo. Cada paso dice que se ejecuta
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
donde "Las instalo el Dockerfile. Lean esta en /opt/lean, firtool en" \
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
      "Los teoremas estan en I2C/TeoremasReglas.lean (sobre las reglas)," \
      "I2C/TeoremasCircuito.lean (sobre cada circuito) y" \
      "I2C/TeoremasBus.lean (sobre la caja con los dos adentro)."
nota "Tarda un par de minutos. Cada linea 'Built' es un archivo revisado." \
     "Los dos que mas tardan son I2C.TeoremasCircuito, donde Lean compara" \
     "cada regla de cada circuito con su regla escrita aparte, y" \
     "I2C.TeoremasReglas, donde sigue las tres conversaciones tic por tic."
correr "lake build"
cat <<'TEXTO'

 Los teoremas principales que acaba de revisar. Valen para cualquier dato,
 cualquier direccion, cualquier cantidad de pedidos y cualquier forma de
 hacerlos. No son casos de prueba.

   paso_ctrl, paso_per       un tic de cada circuito es exactamente un paso
                             de sus reglas, escritas aparte.
   paso_bus                  un tic de la caja es un tic de cada punta, con
                             los dos cables entre las dos.
   bus_escritura_guarda      si el bus toma un pedido de escribir en la
                             direccion del periferico, 80 tics despues avisa,
                             dice que le contestaron, y ese dato quedo
                             guardado.
   bus_lectura_devuelve      si toma un pedido de leer, 80 tics despues avisa
                             y muestra el byte que el periferico tenia.
   bus_sin_respuesta         si llama a otra direccion, a los 44 tics avisa
                             que nadie contesto, y lo guardado no cambia.
   bus_lo_escrito_se_lee     si se escribe y despues se lee, sin otro pedido
                             en el medio, se lee lo que se escribio.
   bus_como_una_variable     EL PRINCIPAL. Para listas de pedidos de
                             cualquier largo, el bus contesta lo mismo que
                             una variable de un byte: un modelo de cuatro
                             renglones (se muestra en el paso 4).
   bus_habla_uno_solo        en ningun tic las dos puntas tiran del cable de
                             datos a la vez.
   bus_cables_en_conversacion, bus_cables_en_reposo
                             en los dos cables va exactamente lo que manda
                             I2C, tic por tic: arranque, direccion, sentido,
                             respuesta, dato, respuesta y parada. Y fuera de
                             una conversacion, los dos cables estan en 1.
   bus_aviso_fue_pedido      el bus no inventa: si avisa que termino, es
                             por un pedido que tomo 80 o 44 tics antes.
   simulacion_eq             la simulacion del paso 6 y estos teoremas
                             hablan del mismo circuito.
TEXTO

titulo "Las piezas, tal como estan escritas"
que "Mostrar cuatro cosas:" \
    "a) El modelo: lo que se espera del bus visto desde afuera. Son cuatro" \
    "   renglones. Es la vara contra la que se mide todo lo demas." \
    "b) Las reglas del periferico, como una funcion comun de Lean: dado como" \
    "   esta el periferico y que hay en los dos cables, dice como queda. No" \
    "   es un circuito todavia." \
    "c) El circuito del periferico: siete registros (su memoria) y doce" \
    "   reglas del tipo 'cuando pasa tal cosa, cambia este registro'." \
    "d) La caja: el controlador y el periferico adentro, unidos por los dos" \
    "   cables. Mirar el cable de datos: es el Y ('&&&') de lo que suelta" \
    "   cada punta, y vuelve a entrar a las dos por 'sda_in'." \
    "El controlador esta en los mismos dos archivos (diez registros y trece" \
    "reglas). No se muestra para no alargar."
donde "I2C/Especificacion.lean (las reglas y el modelo) e I2C/Circuitos.lean" \
      "(los circuitos). Todo es nuestro; lambda-hdl pone el lenguaje."
echo; echo " -- a) El modelo --"
correr "sed -n '/^\/-- \*\*El modelo/,/^  else ({ contesto := false/p' I2C/Especificacion.lean"
echo; echo " -- b) Las reglas del periferico --"
correr "sed -n '/^def siguiente (s : Estado) (scl sdaIn : Bool)/,/^end Periferico/p' I2C/Especificacion.lean"
echo; echo " -- c) El circuito del periferico --"
correr "sed -n '/^def periferico/,/^  coverProp/p' I2C/Circuitos.lean"
echo; echo " -- d) La caja --"
correr "sed -n '/^def bus : HModule/,/^    \"el bus llega/p' I2C/Circuitos.lean"
nota "En los circuitos: 'reg' es un registro, 'whenRule' una regla" \
     "('alwaysRule', una que vale en todos los tics), 'output' una salida y" \
     "'submodTyped' mete un circuito adentro de otro. 'assertProp' declara lo" \
     "que nunca debe pasar y 'coverProp' lo que tiene que poder pasar; las" \
     "usa Z3 en el paso 8."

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
elif [ "$(grep -c "depends on axioms" /tmp/axiomas.txt)" -ne 16 ]; then
  echo "   FALLO: se esperaban 16 teoremas en la lista."; fallas=$((fallas + 1))
else
  echo "   BIEN: estan los 16 teoremas y no aparece sorryAx ni Lean.ofReduceBool."
fi

titulo "Simular el bus en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Hace seis cosas:" \
    "  S1  el chequeador de lambda-hdl revisa los circuitos." \
    "  S2  lista las reglas de cada circuito." \
    "  S3  LO PRINCIPAL: tres conversaciones, con el dibujo de los cables." \
    "  S4  prueba los 256 bytes y las 128 direcciones posibles." \
    "  S5  deja al periferico solo, contra otro controlador." \
    "  S6  escribe Verilog, FIRRTL y los pedidos para Z3." \
    "Usa la semantica de referencia de lambda-hdl (runDesign), la misma" \
    "sobre la que hablan los teoremas."
donde "El programa es Generar.lean. Escribe en /trabajo/salida. Antes se" \
      "vacia esa carpeta, para que todo lo que quede ahi sea recien generado."
nota "Para leer los dibujos de S3: la fila 'tira' dice quien tira del cable" \
     "de datos. Donde tiene una letra, 'sda' esta en '.': el cable vale 0" \
     "cuando alguien tira, y 1 cuando lo sueltan todos."
correr "rm -rf salida && mkdir salida"
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog generado por lambda-hdl. Es lo que se le da a una" \
    "herramienta de fabricacion o de placas programables. El archivo trae" \
    "tres modulos: la caja (BusI2C), el controlador (ControladorI2C) y el" \
    "periferico (PerifericoI2C). Se muestran la caja entera y dos reglas" \
    "del periferico: cada regla quedo como un 'if' dentro del bloque" \
    "'always_ff', que se ejecuta en cada tic del reloj." \
    "En la caja, mirar las dos lineas '.sda_in(...)': es el cable de datos," \
    "el Y ('&') de lo que suelta cada punta."
donde "salida/BusI2C.sv. La forma de onda de las tres conversaciones quedo" \
      "en salida/BusI2C.vcd (se abre con GTKWave)."
correr "grep -n '^module' salida/BusI2C.sv"
correr "sed -n '/^module BusI2C/,/^endmodule/p' salida/BusI2C.sv"
correr "sed -n '/rule: arranque/,/rule: tomar_bit/p' salida/BusI2C.sv | grep -v 'rule: tomar_bit'"

titulo "Z3 revisa los pedidos (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. lambda-hdl le arma, a partir del" \
    "circuito, preguntas del tipo 'existe algun caso donde...?'" \
    "  unsat = no existe ninguno." \
    "  sat   = existe: encontro un caso." \
    "A Z3 no se le dan casos de prueba: las entradas quedan libres y el" \
    "busca entre todas las combinaciones posibles."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6."
echo; echo " -- a) El controlador, solo --"
pedir_a_z3 ControladorI2C_bmc.smt2 unsat "En los primeros 50 tics desde que se enciende, le pidan lo que" \
  "le pidan y venga lo que venga por el cable de datos, no se pasa de las" \
  "20 partes de una conversacion, y cuando esta libre tiene los dos cables" \
  "sueltos."
pedir_a_z3 ControladorI2C_induccion.smt2 unsat "Paso de induccion: si vale en un tic, vale en el siguiente." \
  "Con el anterior, vale para siempre."
pedir_a_z3 ControladorI2C_termina.smt2 sat "Existe una forma de que llegue a terminar una conversacion:" \
  "lo anterior no vale 'de vacio'."
echo; echo " -- b) El periferico, solo --"
pedir_a_z3 PerifericoI2C_bmc.smt2 unsat "En 40 tics, hagan lo que hagan los dos cables (aunque no sea" \
  "I2C), no cuenta mas de 8 bits por byte, no queda en una fase que no" \
  "existe y solo tira del cable de datos cuando le toca."
pedir_a_z3 PerifericoI2C_induccion.smt2 unsat "Paso de induccion de lo mismo: vale para siempre."
pedir_a_z3 PerifericoI2C_guarda.smt2 sat "Existe una senal que lo hace guardar un dato. Z3 la arma sola:" \
  "un arranque, la direccion 0x50 bit por bit, el sentido y los 8 bits."

echo; echo " -- c) El bus completo: primero, tres datos para la revision --"
nota "Dato 1. lambda-hdl no arma pedidos para la caja con sus dos piezas:" \
     "como cada una necesita lo que saca la otra, lo toma por un lazo (se" \
     "vio en S6 del paso 6). Los pedidos del bus completo se arman con" \
     "BusPlano, el mismo bus escrito en un solo modulo. Los archivos se" \
     "llaman BusPlano_*.smt2."
nota "Dato 2. Ese rechazo, mirando solo a Z3, se lee como un exito. En el" \
     "paso 6 se le pidio a lambda-hdl, para la caja, un pedido de 'existe" \
     "un caso' (emitDesignCoverBMC): el bus llega a terminar una lectura?" \
     "En un pedido asi, 'sat' es la respuesta buena. lambda-hdl no lo armo" \
     "y devolvio lo que sigue, que quedo guardado tal cual:"
if [ -f salida/BusI2C_rechazado.smt2 ]; then
  correr "cat salida/BusI2C_rechazado.smt2"
  echo "   No pregunta nada del bus: '(assert true)' quiere decir 'vale siempre'."
  echo; echo " \$ z3 salida/BusI2C_rechazado.smt2"
  r=$(timeout 60 z3 salida/BusI2C_rechazado.smt2 2>&1 | head -n 1)
  echo "   | ${r:-(sin respuesta)}"
  if [ "$r" = "sat" ]; then
    echo "   COMO SE ESPERABA: Z3 responde 'sat' sin haber revisado nada del bus."
    echo "         Quien mire solo esa respuesta cree que el caso se alcanza. El"
    echo "         comentario de emitDesignCoverBMC dice que al rechazar da 'unsat'."
  else
    echo "   Distinto de lo que vimos: aca respondio '${r:-nada}'. No es una falla."
  fi
else
  echo "   No esta salida/BusI2C_rechazado.smt2: el paso 6 no lo escribio. Mirar"
  echo "   el paso 6 para saber por que. Aca no se cuenta como otra falla."
fi
nota "Dato 3. Los pedidos del bus completo son mas largos y, tal como los" \
     "escribe lambda-hdl, Z3 no los responde. Se muestra con el mas facil:" \
     "comparar el modulo contra la traza del paso 6, con todas las entradas" \
     "ya fijas. Ahi no hay nada que buscar; es hacer la cuenta." \
     "Lo que sigue tarda 20 segundos a proposito."
echo; echo " \$ timeout 20 z3 salida/BusPlano_traza.smt2"
timeout 20 z3 salida/BusPlano_traza.smt2 > /tmp/z3_tal_cual.txt 2>&1
codigo=$?
if [ "$codigo" -eq 124 ]; then
  echo "   | (sin respuesta: se corto a los 20 segundos)"
  echo "   COMO SE ESPERABA: tal cual, Z3 no llega a responder."
else
  echo "   | $(head -n 1 /tmp/z3_tal_cual.txt)"
  echo "   Distinto de lo que vimos: aca si respondio. No es una falla."
fi
nota "Con dos ajustes responde en segundos. Ninguno cambia la pregunta:" \
     "1. lambda-hdl escribe cada pedido como definiciones anidadas" \
     "   (define-fun): cada tic se define a partir del anterior. Se lo" \
     "   reescribe como ecuaciones (declare-const + assert), que dicen lo" \
     "   mismo. Lo hace herramientas/a_ecuaciones.sed." \
     "2. A Z3 se le indica la estrategia: pasar todo a bits y buscar. Con la" \
     "   que elige solo, los pedidos con las entradas libres tardan mucho mas" \
     "   o no responden." \
     "Los pedidos que siguen usan los dos ajustes. Cada uno muestra los dos" \
     "comandos."
pedir_a_z3_bus BusPlano_traza.smt2 unsat "Ninguna diferencia. El bus en un solo modulo, tal como lo ve" \
  "Z3, da en los 216 tics del paso 6 las mismas 9 salidas que dio en Lean" \
  "la caja con sus dos piezas."

echo; echo " -- d) El bus completo: lo que se le pide --"
pedir_a_z3_bus BusPlano_bmc.smt2 unsat "En 90 tics (entra una conversacion entera), pidan lo que pidan y" \
  "cuando lo pidan, las dos puntas nunca tiran del cable de datos a la vez." \
  "Tampoco se rompe ninguna de las afirmaciones de cada punta."
pedir_a_z3_bus BusPlano_lectura.smt2 sat "En ese plazo el bus llega a terminar una lectura contestada:" \
  "lo anterior no vale 'de vacio'."
pedir_a_z3_bus BusPlano_se_lee.smt2 unsat "En 170 tics (entran una escritura y una lectura seguidas), con" \
  "cualquier dato, cualquier direccion y pidiendo en cualquier momento:" \
  "toda lectura contestada devuelve lo ultimo que se escribio." \
  "Este pedido lleva esa sola afirmacion. Con las diez juntas, a 170 tics," \
  "Z3 tardo 3 minutos cuando lo medimos; por eso se piden por separado."
pedir_a_z3_bus BusPlano_lee_escrito.smt2 sat "Control del pedido anterior. En esos 170 tics el bus llega a" \
  "leer un byte distinto de 0. El periferico se enciende con un 0 guardado," \
  "asi que ese byte lo escribio alguien antes: Z3 arma solo la escritura y" \
  "la lectura. El pedido anterior tampoco vale 'de vacio'."
pedir_a_z3_bus BusRoto_bmc.smt2 sat "Control negativo. Con el periferico roto a proposito (no suelta" \
  "el cable despues de contestar), Z3 encuentra el error. La pregunta sirve."

echo; echo " -- e) Hasta donde llega Z3 --"
pedir_a_z3_bus BusPlano_induccion.smt2 sat "Aca 'sat' no es un error del circuito." \
  "Es el paso de induccion para el bus completo. Z3 encuentra un estado de" \
  "partida, elegido libremente, desde el que algo se romperia: por ejemplo" \
  "las dos puntas tirando a la vez. La induccion de un paso no sabe si el" \
  "circuito puede llegar a ese estado, asi que no alcanza. Con Z3 el bus" \
  "completo queda revisado hasta 90 y 170 tics, y no mas." \
  "Para siempre, y para cualquier cantidad de pedidos, lo demuestra Lean" \
  "(paso 3)."

titulo "firtool y simulacion del Verilog (herramientas que no son Lean)"
que "Tres cosas:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "b) Icarus Verilog simula los dos Verilog (el directo y el de firtool)" \
    "   haciendo los mismos tres pedidos que uso Lean, y compara las 9" \
    "   salidas tic por tic." \
    "c) Lo mismo con las dos puntas unidas por un CABLE de simulacion, en" \
    "   lugar de la cuenta que escribe lambda-hdl. Verilog sabe simular un" \
    "   cable que vale 1 cuando nadie lo maneja y que cada punta puede tirar" \
    "   a 0 o soltar. Es lo mas parecido al cable de verdad que se puede" \
    "   probar aca. Sirve para comprobar que 'el Y de lo que suelta cada" \
    "   punta' es una buena forma de modelar ese cable."
donde "Entradas: salida/BusI2C.fir y salida/BusI2C.sv. Banco de prueba:" \
      "herramientas/banco_i2c.sv. El cable de simulacion:" \
      "herramientas/bus_con_cable.sv (escrito a mano, no lo genera lambda-hdl)." \
      "Lo que dio Lean, contra lo que se compara: salida/traza_lean.txt."
nota "Esto son casos, no una demostracion: los 216 tics de las tres" \
     "conversaciones del paso 6."
echo; echo " -- a) firtool --"
correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/BusI2C.fir -o salida/BusI2C_firtool.sv && echo escrito salida/BusI2C_firtool.sv"
echo; echo " -- b) Verilog directo --"
simular bus_directo herramientas/banco_i2c.sv salida/BusI2C.sv
echo; echo " -- b) Verilog de firtool --"
simular bus_firtool herramientas/banco_i2c.sv salida/BusI2C_firtool.sv
echo; echo " -- c) Las dos puntas unidas por un cable de simulacion --"
correr "grep -n 'tri1\|assign cable_sda\|assign sda' herramientas/bus_con_cable.sv"
simular bus_con_cable -DCON_CABLE herramientas/banco_i2c.sv herramientas/bus_con_cable.sv salida/BusI2C.sv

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
donde "Entrada: salida/BusI2C.sv. No se escribe nada en salida/."
nota "Es solo el conteo de piezas. No se hizo el paso siguiente (ubicarlas" \
     "en el chip y armar el archivo que se graba en la placa), ni se midio" \
     "velocidad. Un iCE40 de los chicos, el HX1K, trae 1280 celdas." \
     "En un chip de verdad las dos puntas no irian juntas: el controlador" \
     "va en un aparato y el periferico en otro. Aca se cuenta la caja entera."
correr "yosys -q -p 'read_verilog -sv -DSYNTHESIS salida/BusI2C.sv; synth_ice40 -top BusI2C; tee -o /tmp/piezas.txt stat' && sed -n '/Number of cells/,\$p' /tmp/piezas.txt"
flipflops=$(awk '/SB_DFF/ {n += $2} END {print n + 0}' /tmp/piezas.txt 2>/dev/null)
if [ "$flipflops" = "64" ]; then
  echo "   BIEN: 64 flip-flops. Los bits de memoria escritos son 71: 36 del"
  echo "         controlador, 26 del periferico y 9 de los dos registros testigo."
  echo "         Yosys cambio dos cosas por su cuenta:"
  echo "         - saco los 9 bits de los testigos: solo sirven para comprobar,"
  echo "           no manejan ninguna salida;"
  echo "         - guardo de otra forma la 'fase' del periferico. Escrita es un"
  echo "           numero de 3 bits. Yosys reconoce que es una lista de 6 estados"
  echo "           y pasa a usar un flip-flop por estado. Uno le sobra y lo saca:"
  echo "           quedan 5. Son 2 mas."
  echo "         71 - 9 + 2 = 64."
else
  echo "   FALLO: se esperaban 64 flip-flops y hay $flipflops."; fallas=$((fallas + 1))
fi

titulo "Lo generado aca es igual a lo que esta en el repo"
que "Comparar los archivos recien generados con los que estan versionados" \
    "en salida/. Si son iguales, lo que se lee en GitHub es lo que sale de" \
    "correr esto."
donde "/trabajo/salida (recien generado) contra /salida-del-repo (la copia" \
      "que guardo el Dockerfile antes de correr nada)."
nota "Los pedidos para Z3 del bus completo (BusPlano_*.smt2 y" \
     "BusRoto_bmc.smt2) no estan en el repo: pesan varios MB. Se generan" \
     "cada vez, y por eso no entran en esta comparacion."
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
if [ "$iguales" -lt 12 ] && [ "$fallas" -eq 0 ]; then
  echo "   FALLO: se esperaban 12 archivos."; fallas=$((fallas + 1))
fi

echo; echo; raya
echo " RESUMEN"
raya
echo " Tiempo dentro del contenedor: $(( $(date +%s) - inicio )) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para cualquier dato, cualquier direccion,
 cualquier cantidad de pedidos y cualquier forma de hacerlos):
   - Cada tic de cada circuito es un paso de las reglas escritas aparte.
   - La caja que se convierte a Verilog hace lo mismo que las dos puntas
     conectadas por los dos cables, donde cada punta ve en el mismo tic
     lo que hace la otra.
   - Escribir guarda: 80 tics despues de tomar el pedido, el periferico
     tiene guardado ese dato.
   - Leer devuelve lo guardado, tambien en 80 tics, y no lo cambia.
   - Si nadie tiene esa direccion, a los 44 tics el controlador avisa que
     nadie contesto, y lo guardado no cambia.
   - El bus se comporta como una variable de un byte, para listas de
     pedidos de cualquier largo.
   - Las dos puntas nunca tiran del cable de datos a la vez.
   - En los dos cables va exactamente lo que manda I2C, tic por tic.
   - El bus no inventa avisos.

 Que quedo COMPROBADO por herramientas de afuera (no es demostracion en Lean):
   - Z3, con las entradas libres: revisa todas las combinaciones, no casos
     sueltos. Cada punta sola cumple lo suyo para siempre. El bus completo
     cumple todo hasta 90 tics, y "se lee lo escrito" hasta 170 tics. Y
     encuentra el error en el periferico roto a proposito.
   - firtool acepta el FIRRTL.
   - El Verilog simulado coincide con Lean en los 216 tics de las tres
     conversaciones, por los dos caminos. Tambien coincide con las dos
     puntas unidas por un cable de simulacion.
   - Yosys lo arma con piezas de un chip iCE40: 64 flip-flops (el detalle
     esta en el paso 10).
   - El bus escrito en un solo modulo, que es el que revisa Z3, da lo
     mismo que la caja: simulado en Lean (paso 6) y comparado por Z3
     contra la traza (paso 8).

 Que se uso de lambda-hdl (asi de paso queda revisado):
   - El lenguaje para escribir circuitos: registros, reglas con guarda,
     salidas, afirmaciones y un circuito adentro de otro (submodTyped).
   - Su semantica de referencia (stepModule, runDesign): sobre ella estan
     hechas las demostraciones y la simulacion.
   - Sus lemas para un tic de un modulo simple (Streaming) y para desarmar
     un tic en etapas (StepCongr), y sus tacticas bv_cases y bv_bits.
   - Su chequeador estatico, su analisis de reglas y sus generadores de
     Verilog, FIRRTL, pedidos para Z3 y forma de onda.
   - Su funcion para cambiar nombres dentro de una expresion (substRefs)
     y su pedido para comparar un modulo contra una traza.

 Que se vio al usarlo (para la revision):
   - lambda-hdl no trae nada de I2C, ni patas de dos sentidos (las anota
     como pendientes en su ROADMAP). Se puede modelar igual, partiendo el
     cable en "lo que suelto" y "lo que veo".
   - Dos circuitos que se alimentan entre si: su chequeador, su simulador
     y sus generadores de Verilog y FIRRTL los aceptan, y esta bien que
     los acepten. Sus seis generadores de pedidos para Z3 de disenos con
     piezas adentro los rechazan como si fuera un lazo. Cuatro no dan un
     mensaje que lo explique: dejan en el pedido un simbolo sin definir.
     Hubo que escribir el bus en un solo modulo.
   - Ese rechazo deja el pedido en "(assert true)", y a eso Z3 responde
     'sat'. En un pedido de "existe un caso", 'sat' es la respuesta buena:
     mirando solo a Z3, el rechazo se lee como un exito (se ve en el
     paso 8, donde se le pasa a Z3 el pedido rechazado).
   - Para nombrar la salida de un circuito que todavia no se declaro hay
     que escribir el nombre a mano. El chequeador revisa despues que
     exista (probado en S1 del paso 6, con un nombre mal escrito).
   - Los pedidos largos, tal como los escribe, Z3 no los responde, ni
     siquiera con la version de Z3 que el repo fija. Reescritos como
     ecuaciones y con la estrategia directa, tarda segundos (paso 8).
   - La forma que su documentacion sugiere para dejar como teorema que un
     diseno pasa el chequeador (":= rfl") no termina con estos circuitos.
     Dando una vuelta por un valor de verdadero o falso, Lean lo revisa
     en segundos (pasan_el_chequeador, en I2C/TeoremasCircuito.lean).
   - Sus teoremas de comportamiento son todos sobre modulos sin otros
     adentro. Para la caja hubo que escribirlos (I2C/TeoremasBus.lean).
   - Su analisis de reglas cuenta 53 pares "en conflicto" en el
     periferico, de 66, porque no mira las guardas. Probados todos los
     casos, nunca chocan.
   - Las afirmaciones hablan de un solo tic. Para "se lee lo escrito"
     hicieron falta dos registros testigo.

 Que NO es esto:
   - No hay dos aparatos de verdad ni cables: es una simulacion, y los dos
     circuitos comparten un solo reloj.
   - No aparecen voltajes, ni la resistencia que mantiene los cables en
     1: lambda-hdl describe la logica, no la electricidad (esta explicado
     al principio). El cable de datos es una cuenta.
   - Es I2C en su forma mas simple: un controlador, un periferico y un
     byte por conversacion. No estan las conversaciones de varios bytes,
     el arranque repetido que usa el controlador para leer un registro,
     las direcciones de 10 bits, varios controladores, ni que el
     periferico frene el reloj cuando necesita tiempo.
   - Cada bit dura 4 tics para que el dibujo entre en pantalla. En un
     aparato real son muchos mas: depende del reloj y de la velocidad.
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
