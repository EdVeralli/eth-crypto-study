#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre la guardia contra la doble firma de punta a punta y va contando, en
# cada paso, que se ejecuta, con que comando y sobre que archivos.
set -u -o pipefail
cd /trabajo

TOTAL=13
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
  echo; echo " \$ iverilog -g2012 -s banco_guardia -o /tmp/$nombre.vvp $*"
  if ! iverilog -g2012 -s banco_guardia -o "/tmp/$nombre.vvp" "$@" 2>&1 | sed 's/^/   | /'; then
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

comparar() { # comparar <PROVED|FAIL> <patron.sv> <probado.sv> <que significa>...
  local esperado="$1" patron="$2" probado="$3" s r t0
  shift 3
  echo; echo " \$ python3 -I $LEC GuardiaFirma $patron $probado --workdir /tmp/lec"
  t0=$(date +%s)
  s=$(timeout 300 python3 -I "$LEC" GuardiaFirma "$patron" "$probado" --workdir /tmp/lec 2>&1)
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

# Lo que se le pide a Yosys para pasar el Verilog a preguntas para Z3.
A_PREGUNTAS="prep -top ReglaAMano; async2sync; dffunmap; opt_clean; check; write_smt2 -wires"

demostrar() { # demostrar <archivo.sv> <nombre> <PASSED|FAILED> <opciones> <que significa>...
  local archivo="$1" nombre="$2" esperado="$3" opciones="$4" s r t0
  shift 4
  echo; echo " \$ yosys -q -p 'read_verilog -sv -formal -DFORMAL $archivo; $A_PREGUNTAS /tmp/$nombre.smt2'"
  if ! yosys -q -p "read_verilog -sv -formal -DFORMAL $archivo; $A_PREGUNTAS /tmp/$nombre.smt2" > /tmp/yosys_demostrar.log 2>&1; then
    sed 's/^/   | /' /tmp/yosys_demostrar.log | tail -n 10
    echo "   FALLO: Yosys no pudo leer $archivo."; fallas=$((fallas + 1)); return
  fi
  echo " \$ yosys-smtbmc -s z3 --noprogress $opciones /tmp/$nombre.smt2"
  t0=$(date +%s)
  s=$(timeout 300 yosys-smtbmc -s z3 --noprogress $opciones "/tmp/$nombre.smt2" 2>&1)
  echo "$s" | grep -E "Checking assertions in step|Trying induction|induction|BMC failed|Assert failed|Status" \
    | sed 's/^## *[0-9:]* *//; s/^/   | /'
  r=$(echo "$s" | sed -n 's/.*Status: \([A-Z]*\).*/\1/p' | tail -n 1)
  echo "   [tardo $(( $(date +%s) - t0 )) s]"
  if [ "$r" = "$esperado" ]; then
    echo "   BIEN: se esperaba '$esperado'. $1"
  else
    echo "   FALLO: se esperaba '$esperado' y dio '${r:-nada}'. $1"; fallas=$((fallas + 1))
  fi
  shift
  for l in "$@"; do echo "         $l"; done
}

mutar() { # mutar <original> <copia> <expresion de sed> [<antes> <despues>]
  # Hace la copia con un error a proposito. Si el renglon cambiado es muy
  # largo, se le dice que pedazo mostrar de antes y de despues.
  echo; echo " \$ sed '$3' $1 > $2"
  sed "$3" "$1" > "$2"
  if cmp -s "$1" "$2"; then
    echo "   FALLO: el cambio a proposito no cambio nada."; fallas=$((fallas + 1))
  elif [ $# -ge 5 ]; then
    echo "   | renglones cambiados: $(diff "$1" "$2" | grep -c '^>')"
    echo "   | antes:   $(grep -o -F -m 1 -- "$4" "$1" | head -n 1)"
    echo "   | despues: $(grep -o -F -m 1 -- "$5" "$2" | head -n 1)"
  else
    diff "$1" "$2" | grep '^[<>]' | cut -c1-150 | sed 's/^/   | /'
  fi
}

raya
echo " lambda-hdl: una guardia contra la doble firma, para la llave de un validador"
raya
cat <<'TEXTO'
 Para que sirve esto: mostrar un caso donde lo que se gana con lambda-hdl
 es SEGURIDAD. lambda-hdl es un lenguaje para describir circuitos
 digitales, escrito dentro de Lean 4.

 El problema. Un validador de una cadena de bloques firma dos clases de
 mensajes: bloques y votos. Si firma dos que se contradicen, la red lo
 multa y lo expulsa (en ingles, "slashing"). No hace falta mala intencion:
 alcanza con un error del programa, un reinicio que se olvida de lo que
 firmo, o dos copias del mismo validador prendidas a la vez.

 La defensa de hoy. ethlambda trae una proteccion escrita en Rust: anota lo
 mas alto que firmo y se niega a firmar lo que no avance. Es un programa, y
 corre en la misma maquina que todo lo demas.

 Lo que se muestra aca. La misma regla, hecha circuito, para poner delante
 de la llave:

   PEDIDOS DE FIRMA           +-------------+
   voto:   origen, destino -->|   GUARDIA   |--> firmar el voto:   si / no
   bloque: turno           -->| (194 bits   |--> firmar el bloque: si / no
                              | de memoria) |
                              +-------------+
   La llave firma solo lo que la guardia deja pasar.

 Si el programa del validador se equivoca, igual no consigue dos firmas que
 se contradigan: la guardia no deja pasar la segunda. Y que la guardia
 cumple eso no se prueba con ejemplos. Se DEMUESTRA, para cualquier pedido
 y para siempre.

 La regla, en palabras (es la variante minima de la norma EIP-3076):
   - Un BLOQUE lleva un turno. Se firma solo si su turno es mayor que el
     mas alto ya firmado.
   - Un VOTO va de una epoca "origen" a una epoca "destino". Se firma solo
     si su destino es mayor que el mas alto ya firmado y su origen no es
     menor que el mas alto ya firmado.
   - Un voto con el origen en su destino o mas alla no se firma (salvo el
     del arranque, que va de la epoca 0 a la 0).
 "Lo mas alto ya firmado" son las MARCAS: tres numeros de 64 bits. Eso es
 toda la memoria de la guardia.

 Que es contradecirse (las faltas que multa la red):
   - dos bloques del mismo turno;
   - dos votos con el mismo destino (voto doble);
   - un voto que rodea a otro: sale de antes y llega mas lejos.

 Por que no aparecen la llave ni la firma:
   lambda-hdl describe la parte LOGICA de un circuito. Aca esta la decision
   de firmar o no. Firmar de verdad es otra cuenta, mucho mas grande, y no
   esta modelada. Tampoco esta la memoria que no se borra al cortar la luz:
   las marcas viven en registros comunes. La lista completa de lo que queda
   afuera esta al final.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl-guardia del repo. Cada paso dice que se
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
    "  Yosys    lee Verilog. Aca hace tres trabajos: armar la comparacion" \
    "           de dos Verilog, pasarle un Verilog a Z3 (con yosys-smtbmc," \
    "           que viene con el) y traducirlo a las piezas de un chip." \
    "  ABC      un demostrador para circuitos. Viene con Yosys. Demuestra" \
    "           que dos Verilog contestan siempre lo mismo." \
    "  Python   vuelve a aplicar la regla por su cuenta." \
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
correr "python3 --version"

titulo "Que version de lambda-hdl se usa"
que "El circuito usa lambda-hdl como biblioteca, sin copiar su codigo." \
    "La revision esta fijada: es la que revisamos (commit f262f06, 6 dic 2026)."
donde "lakefile.lean (lo que pedimos) y lake-manifest.json (lo que quedo fijado)."
correr "grep -n -A1 'require' lakefile.lean"
correr "grep -n '\"url\"\|\"rev\"' lake-manifest.json"

titulo "La regla y el circuito, tal como estan escritos"
que "Mostrar dos cosas:" \
    "a) La regla, como funciones comunes de Lean: dado lo que hay anotado y" \
    "   lo que piden, dice si se firma. No es un circuito; es la vara contra" \
    "   la que se mide. Esta pasada a mano de la regla de ethlambda." \
    "b) El circuito: cinco registros (la memoria de la guardia) y dos reglas" \
    "   del tipo 'cuando se firma tal cosa, anotarla'."
donde "Guardia/Regla.lean y Guardia/Circuito.lean. La regla de ethlambda se" \
      "leyo en crates/validator/src/slashing_protection/mod.rs (commit" \
      "0fa4bbf, 29 dic 2026)."
correr "sed -n '/^def Registro.revisarBloque/,/^      else .firmar/p' Guardia/Regla.lean"
correr "sed -n '/^def cuerpo/,/^  output \"firmar_bloque\"/p' Guardia/Circuito.lean"
nota "En el circuito: 'inputBV' es una entrada de varios bits, 'reg' un" \
     "registro, 'whenRule' una regla y 'output' una salida. 'bvUlt a b' es" \
     "'a es menor que b', sin signo. '~~~' es NO, '&&&' es Y, '|||' es O." \
     "Los 'if falla = ...' son para armar, mas adelante, guardias rotas a" \
     "proposito. En la guardia de verdad, 'falla' es 'ninguna'."

titulo "Compilar: Lean revisa todas las demostraciones"
que "lake baja lambda-hdl de GitHub en la revision fijada y compila." \
    "Compilar un archivo de teoremas ES revisar sus demostraciones: si una" \
    "estuviera mal, este paso falla. No hay otra etapa de 'verificar'."
donde "Lo bajado y lo compilado queda en /trabajo/.lake (dentro del contenedor)." \
      "Los teoremas estan en Guardia/TeoremasRegla.lean (sobre la regla)," \
      "Guardia/TeoremasCircuito.lean (sobre el circuito) y" \
      "Guardia/Ejemplos.lean (casos con numeros)."
nota "Tarda cerca de un minuto. Cada linea 'Built' es un archivo revisado."
correr "lake build"
cat <<'TEXTO'

 Los teoremas principales que acaba de revisar. Hablan de las salidas del
 circuito y valen para cualquier tira de pedidos, de cualquier largo, con
 cualquier numero de 64 bits:

   paso                      un tic del circuito es exactamente un tic de
                             la regla: deja anotado lo mismo y contesta lo
                             mismo.
   nunca_firma_dos_votos_que_se_contradigan
                             el circuito nunca manda firmar dos votos con
                             el mismo destino, ni uno que rodee a otro.
   nunca_firma_dos_bloques_del_mismo_turno
                             ni dos bloques del mismo turno.
   firma_el_voto_sii         no rechaza de mas: firma un voto si y solo si
                             se lo piden, esta bien formado y avanza
                             respecto de todos los que ya firmo.
   firma_el_bloque_sii       lo mismo para los bloques.
   un_rechazo_no_anota       si no firma nada, las marcas no se mueven.
   el_registro_queda_sano    el origen anotado nunca queda despues del
                             destino anotado.
   respuestas_eq_contestar   simular el circuito con una lista de pedidos
                             da lo que contesta la regla, sea cual sea la
                             lista.

 Sin 'firma_el_voto_sii' lo demas valdria poco: una guardia que nunca
 firma nada tampoco firma dos cosas que se contradigan.

 En Guardia/Ejemplos.lean estan, como teoremas, los casos con que ethlambda
 prueba su propia regla, con los mismos numeros. Sirven para ver que la
 regla quedo bien pasada de Rust a Lean.
TEXTO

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

titulo "Simular la guardia en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Hace seis cosas (G1 a G6):" \
    "pasa el chequeo estatico de lambda-hdl, lista las reglas, le hace" \
    "pedidos a la guardia durante 11 tics (la historia), sigue 2000 tics" \
    "mas con pedidos al azar, prueba tres guardias rotas a proposito y" \
    "escribe los archivos." \
    "Usa la semantica de referencia de lambda-hdl, la misma sobre la que" \
    "hablan los teoremas."
donde "El programa es Generar.lean. Escribe en /trabajo/salida. Antes se" \
      "vacia esa carpeta, para que todo lo que quede ahi sea recien generado."
nota "En G3 sale la historia: una fila por tic. Mirar la columna 'contesta'." \
     "En G4, despues de los pedidos al azar, se revisa todo lo que la" \
     "guardia mando firmar, de a pares, sin usar la regla." \
     "En G5 se ve que esa revision sirve: a las guardias rotas las descubre."
correr "rm -rf salida && mkdir salida"
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog generado por lambda-hdl. Es lo que se le da a una" \
    "herramienta de fabricacion o de placas programables. Las dos lineas" \
    "'assign' son la decision: salen en el mismo tic en que llega el pedido." \
    "Cada regla quedo como un 'if' dentro del bloque 'always_ff', que se" \
    "ejecuta en cada tic del reloj: ahi se anota lo firmado."
donde "salida/GuardiaFirma.sv. La forma de onda de la historia quedo en" \
      "salida/GuardiaFirma.vcd (se abre con GTKWave)."
correr "cat salida/GuardiaFirma.sv"

titulo "Z3 revisa los pedidos que arma lambda-hdl (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. lambda-hdl le arma, a partir del" \
    "circuito, preguntas del tipo 'existe algun caso donde...?'" \
    "  unsat = no existe ninguno." \
    "  sat   = existe: encontro un caso." \
    "Las entradas quedan libres: Z3 mira todas las combinaciones de numeros" \
    "de 64 bits, no casos sueltos."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6."
echo; echo " -- a) La guardia, con lo que se puede decir mirando un solo tic --"
pedir_a_z3 GuardiaFirma_bmc.smt2 unsat \
  "En 8 tics desde el encendido, el origen anotado nunca queda" \
  "despues del destino anotado."
pedir_a_z3 GuardiaFirma_induccion.smt2 unsat \
  "Paso de induccion: si eso vale en un tic, vale en el siguiente." \
  "Con el anterior, vale para siempre."
pedir_a_z3 GuardiaFirma_otro_voto.smt2 sat \
  "La guardia llega a firmar un segundo voto: no es que no firme nunca."
pedir_a_z3 GuardiaFirma_otro_bloque.smt2 sat \
  "Y llega a firmar un segundo bloque."
echo; echo " -- b) Dos momentos distintos: la copia con testigo --"
cat <<'TEXTO'
 Las afirmaciones de lambda-hdl hablan de un solo tic. "Nunca firma dos
 cosas que se contradigan" habla de dos momentos. Para poder preguntarselo
 a Z3 se arma una copia de la guardia con un TESTIGO: registros de mas que
 se acuerdan de un voto y de un bloque ya firmados. Cual recuerdan lo
 decide una entrada libre, 'recordar', que Z3 maneja como quiere: asi
 prueba con todos. El testigo no toca la guardia (lo revisa Lean: teorema
 el_testigo_no_toca_la_guardia).
TEXTO
pedir_a_z3 GuardiaConTestigo_bmc.smt2 unsat \
  "En 8 tics desde el encendido, nunca firma algo que contradiga" \
  "a lo que recuerda el testigo."
pedir_a_z3 GuardiaConTestigo_induccion.smt2 unsat \
  "Paso de induccion. Con el anterior: nunca, en ningun momento," \
  "firma dos votos que se contradigan ni dos bloques del mismo turno." \
  "Es lo mismo que demostro Lean, por otro camino."
pedir_a_z3 GuardiaConTestigo_otro_voto.smt2 sat \
  "Llega a firmar un voto teniendo otro recordado: la pregunta de" \
  "arriba no vale 'de vacio'."
pedir_a_z3 GuardiaConTestigo_otro_bloque.smt2 sat \
  "Lo mismo con los bloques."
pedir_a_z3 GuardiaSinAyudas_induccion.smt2 sat \
  "Para ver que hacen falta las ayudas. La induccion de arriba lleva" \
  "dos afirmaciones de mas: 'lo que recuerda el testigo esta cubierto" \
  "por las marcas'. Sin ellas Z3 encuentra un caso. No es un error de" \
  "la guardia: es un contenido de los registros que nunca puede darse," \
  "y sin las ayudas Z3 no tiene como saberlo."
echo; echo " -- c) Control: tres guardias rotas a proposito --"
pedir_a_z3 RotaMismoDestino_bmc.smt2 sat \
  "Rota: acepta un voto con el mismo destino que el ya firmado." \
  "Z3 encuentra dos votos firmados que se contradicen."
pedir_a_z3 RotaSinOrigen_bmc.smt2 sat \
  "Rota: no mira si el origen retrocede. Z3 encuentra un voto" \
  "firmado que rodea a otro."
pedir_a_z3 RotaMismoTurno_bmc.smt2 sat \
  "Rota: acepta un bloque del mismo turno. Z3 encuentra dos" \
  "bloques firmados del mismo turno."
echo; echo " -- d) Otro modo de preguntar: que Z3 busque solo la razon --"
cat <<'TEXTO'
 lambda-hdl trae otro generador (emitCHC). En vez de preguntar tic por tic,
 le pide a Z3 que encuentre por su cuenta una razon que valga para siempre.
 OJO: en este modo las respuestas van AL REVES de las de arriba.
   sat   = la encontro: el circuito cumple, para siempre.
   unsat = no puede haberla: hay un caso que rompe la regla.
TEXTO
pedir_a_z3 GuardiaFirma_chc.smt2 sat \
  "(aca 'sat' es lo bueno) El origen anotado nunca queda despues del" \
  "destino anotado, para siempre. Lo encuentra solo."
pedir_a_z3 GuardiaConTestigo_chc.smt2 sat \
  "(aca 'sat' es lo bueno) Nunca firma dos cosas que se contradigan." \
  "Esta copia lleva las dos ayudas. Sin ellas, probado aparte, Z3 no" \
  "contesta ni en cinco minutos: sigue haciendo falta escribirlas."
pedir_a_z3 RotaMismoDestino_chc.smt2 unsat \
  "(aca 'unsat' es lo malo) Control: en la guardia rota encuentra" \
  "el error tambien por este camino."

titulo "firtool, simulacion del Verilog y una cuenta aparte en Python"
que "Tres cosas, todas con herramientas que no son Lean:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "b) Icarus Verilog simula los dos Verilog (el directo y el de firtool)" \
    "   con las mismas entradas que uso Lean, tic por tic, y compara las" \
    "   respuestas." \
    "c) Python vuelve a decidir cada pedido con la regla escrita de nuevo," \
    "   con numeros enteros comunes. Despues mira de a pares todo lo que" \
    "   el circuito mando firmar."
donde "Entradas: salida/GuardiaFirma.fir y salida/GuardiaFirma.sv. Banco de" \
      "prueba: herramientas/banco_guardia.sv. Lo que dio Lean, contra lo que" \
      "se compara: salida/traza_guardia_lean.txt. La cuenta en Python:" \
      "herramientas/regla_con_python.py."
nota "Esto son casos, no una demostracion: los 2011 tics de la corrida." \
     "Desde el tic 711 los numeros tienen el bit mas alto en 1: si el" \
     "Verilog comparara con signo, aca se notaria."
echo; echo " -- a) firtool --"
correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/GuardiaFirma.fir -o salida/GuardiaFirma_firtool.sv && echo escrito salida/GuardiaFirma_firtool.sv"
echo; echo " -- b) Verilog directo --"
simular guardia_directo herramientas/banco_guardia.sv salida/GuardiaFirma.sv
echo; echo " -- b) Verilog de firtool --"
simular guardia_firtool herramientas/banco_guardia.sv salida/GuardiaFirma_firtool.sv
echo; echo " -- c) La regla, otra vez, en Python --"
correr "python3 herramientas/regla_con_python.py"

titulo "El comparador de lambda-hdl: el Verilog generado contra uno escrito a mano"
que "Hasta aca, lo demostrado habla del circuito segun Lean. Lo que se" \
    "fabricaria es el Verilog. Este paso achica esa distancia." \
    "Se escribio la regla a mano, directo en Verilog, sin lambda-hdl. Y se" \
    "DEMUESTRA que el Verilog generado y el escrito a mano contestan siempre" \
    "lo mismo. Se usa el comparador que trae lambda-hdl. Hace dos cosas:" \
    "  1. Con Yosys arma un circuito 'comparador': los dos Verilog adentro," \
    "     con las mismas entradas, y una salida que se enciende si en algun" \
    "     tic contestan distinto." \
    "  2. Le pide a ABC que demuestre que esa salida no se enciende nunca." \
    "No son casos: es despues de un reset, con cualquier entrada en cada" \
    "tic, para siempre."
donde "herramientas/regla_a_mano.sv (el escrito a mano) contra" \
      "salida/GuardiaFirma.sv (el generado) y salida/GuardiaFirma_firtool.sv." \
      "El comparador: $LEC" \
      "(lo bajo lake en el paso 4, con el resto de lambda-hdl)."
nota "lambda-hdl usa este comparador para sus dos caminos al Verilog (aca," \
     "el punto c). Aca se lo usa ademas contra un Verilog que no salio de" \
     "lambda-hdl (puntos a y b)." \
     "El escrito a mano guarda 'el mas alto entre la marca y lo nuevo', como" \
     "ethlambda. El generado copia lo nuevo y nada mas. Que da lo mismo es" \
     "parte de lo que se demuestra aca (y Lean, en conVoto_firmado)." \
     "'[LEC PROVED]' = demostrado: contestan siempre lo mismo." \
     "'[LEC FAIL]'   = encontro un caso donde contestan distinto." \
     "En su mensaje, 'unbounded' es 'sin limite de tics', y 'reset at cycle" \
     "0, then all inputs free' es 'un tic de reset y despues cualquier" \
     "entrada'."
correr "sed -n '/^module ReglaAMano/,\$p' herramientas/regla_a_mano.sv | sed '/ifdef FORMAL/,/endif/d'"
echo
echo " El comparador pide que los dos modulos se llamen igual. Se hace una copia"
echo " del escrito a mano con el nombre cambiado, y nada mas:"
correr "sed 's/^module ReglaAMano/module GuardiaFirma/' herramientas/regla_a_mano.sv > /tmp/regla_a_mano.sv && grep -n '^module' /tmp/regla_a_mano.sv"
echo; echo " -- a) El escrito a mano (patron) contra el generado --"
comparar PROVED /tmp/regla_a_mano.sv salida/GuardiaFirma.sv \
  "El Verilog generado contesta siempre lo mismo que el escrito a" \
  "mano: despues de un reset, con cualquier entrada, para siempre."
echo; echo " -- b) Control: una copia del generado con un error a proposito --"
echo " Se cambia un '<' por '<=' en la comparacion del destino. Es el error de"
echo " aceptar un voto con el mismo destino que el ya firmado."
mutar salida/GuardiaFirma.sv /tmp/GuardiaMutada.sv 's/((destino_firmado) < (destino))/((destino_firmado) <= (destino))/g' \
  '((destino_firmado) < (destino))' '((destino_firmado) <= (destino))'
comparar FAIL /tmp/regla_a_mano.sv /tmp/GuardiaMutada.sv \
  "El comparador nota el cambio: encuentra un caso donde contestan" \
  "distinto, a pocos tics del reset ('counterexample')."
echo; echo " -- c) El generado contra el que sale por firtool --"
comparar PROVED salida/GuardiaFirma.sv salida/GuardiaFirma_firtool.sv \
  "Los dos caminos al Verilog contestan siempre lo mismo."

titulo "Yosys y Z3 demuestran, sobre el Verilog, que nunca se contradice"
que "El paso anterior dice que el Verilog generado contesta siempre lo" \
    "mismo que el escrito a mano. Este demuestra, sobre el escrito a mano," \
    "lo principal: nunca manda firmar dos votos que se contradigan ni dos" \
    "bloques del mismo turno. Las dos cosas juntas alcanzan al Verilog" \
    "generado." \
    "Es la tercera vez que se demuestra lo mismo, y aca sin Lean y sin" \
    "lambda-hdl: Yosys lee el Verilog y le arma las preguntas a Z3" \
    "(yosys-smtbmc). Son dos preguntas: que vale desde el encendido, y el" \
    "paso de induccion."
donde "herramientas/regla_a_mano.sv, esta vez leido con -DFORMAL: eso le" \
      "suma al final un bloque con el testigo y las afirmaciones."
nota "'PASSED' = Z3 no encontro ningun caso que rompa una afirmacion." \
     "'FAILED' = encontro uno." \
     "Todo esto vale entre un reset y el siguiente. Un reset borra las" \
     "marcas (y el testigo): despues la guardia no se acuerda de nada."
correr "sed -n '/ifdef FORMAL/,/endif/p' herramientas/regla_a_mano.sv"
echo; echo " -- a) Desde el encendido, 5 tics --"
demostrar herramientas/regla_a_mano.sv regla PASSED "-t 5" \
  "En los primeros tics no se rompe ninguna afirmacion."
echo; echo " -- b) El paso de induccion --"
demostrar herramientas/regla_a_mano.sv regla PASSED "-i -t 1" \
  "Si las afirmaciones valen en un tic, valen en el siguiente." \
  "Con a), valen para siempre."
echo; echo " -- c) Control: el escrito a mano con un error a proposito --"
echo " Se cambia 'destino > destino_firmado' por 'destino >= destino_firmado'."
mutar herramientas/regla_a_mano.sv /tmp/regla_mutada_1.sv 's/destino > destino_firmado \&\& origen >= origen_firmado/destino >= destino_firmado \&\& origen >= origen_firmado/'
demostrar /tmp/regla_mutada_1.sv regla_mutada_1 FAILED "-t 5" \
  "Z3 encuentra dos votos firmados con el mismo destino."
echo " Y otro: se saca la comparacion del origen."
mutar herramientas/regla_a_mano.sv /tmp/regla_mutada_2.sv 's/destino > destino_firmado \&\& origen >= origen_firmado/destino > destino_firmado/'
demostrar /tmp/regla_mutada_2.sv regla_mutada_2 FAILED "-t 5" \
  "Z3 encuentra un voto firmado que rodea a otro."

titulo "Cuantas piezas ocuparia en un chip de verdad (Yosys)"
que "Hasta aca el circuito es una descripcion. Para que exista hay que" \
    "armarlo con piezas fisicas. Eso hace Yosys en su trabajo de siempre:" \
    "lee el Verilog y lo traduce a las piezas de un chip concreto. Sirve" \
    "para saber si el circuito se puede fabricar y cuanto lugar ocupa." \
    "Aca se le pide para un iCE40 de Lattice, un chip programable chico y" \
    "barato. Las piezas que usa:" \
    "  SB_DFF...  un flip-flop: guarda un bit. Son los registros." \
    "  SB_LUT4    una compuerta programable de hasta 4 entradas." \
    "  SB_CARRY   una ayuda para comparar y sumar numeros largos."
donde "Entrada: salida/GuardiaFirma.sv. No se escribe nada en salida/."
nota "Es solo el conteo de piezas. No se hizo el paso siguiente (ubicarlas" \
     "en el chip y armar el archivo que se graba), ni se midio velocidad ni" \
     "consumo."
correr "yosys -q -p 'read_verilog -sv -DSYNTHESIS salida/GuardiaFirma.sv; synth_ice40 -top GuardiaFirma; tee -o /tmp/piezas.txt stat' && sed -n '/Number of cells/,\$p' /tmp/piezas.txt"
flipflops=$(awk '/SB_DFF/ {n += $2} END {print n + 0}' /tmp/piezas.txt 2>/dev/null)
if [ "$flipflops" = "194" ]; then
  echo "   BIEN: 194 flip-flops, uno por cada bit de memoria de la guardia"
  echo "         (tres marcas de 64 bits y dos bits de 'ya firmo')."
else
  echo "   FALLO: se esperaban 194 flip-flops y hay $flipflops."; fallas=$((fallas + 1))
fi
echo
echo " Para comparar, las piezas del Verilog escrito a mano, que guarda 'el mas"
echo " alto' como ethlambda en vez de copiar lo nuevo:"
correr "yosys -q -p 'read_verilog -sv herramientas/regla_a_mano.sv; synth_ice40 -top ReglaAMano; tee -o /tmp/piezas_a_mano.txt stat' && sed -n '/Number of cells/,\$p' /tmp/piezas_a_mano.txt"
generado=$(awk '/Number of cells/ {print $NF}' /tmp/piezas.txt 2>/dev/null)
a_mano=$(awk '/Number of cells/ {print $NF}' /tmp/piezas_a_mano.txt 2>/dev/null)
if [ -n "$generado" ] && [ -n "$a_mano" ] && [ "$generado" -lt "$a_mano" ]; then
  echo "   BIEN: $generado piezas contra $a_mano. Copiar en vez de comparar ahorra"
  echo "         $((a_mano - generado)). Se puede hacer porque esta demostrado que da lo mismo."
  echo "         Yosys solo no lo descubre: las dos versiones contestan siempre"
  echo "         lo mismo (paso 10) y aun asi le quedan de distinto tamano."
else
  echo "   FALLO: se esperaba que el generado ocupara menos ($generado contra $a_mano)."
  fallas=$((fallas + 1))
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
if [ "$iguales" -lt 20 ] && [ "$fallas" -eq 0 ]; then
  echo "   FALLO: se esperaban 20 archivos."; fallas=$((fallas + 1))
fi

echo; echo; raya
echo " RESUMEN"
raya
echo " Tiempo dentro del contenedor: $(( $(date +%s) - inicio )) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para cualquier tira de pedidos, de
 cualquier largo, con cualquier numero de 64 bits):
   - Cada tic del circuito es un tic de la regla escrita aparte.
   - El circuito nunca manda firmar dos votos con el mismo destino, ni un
     voto que rodee a otro, ni dos bloques del mismo turno.
   - No rechaza de mas: firma exactamente lo que esta bien formado y
     avanza respecto de todo lo que ya firmo.
   - Un rechazo no anota nada, y las marcas nunca bajan.
   - Los casos con que ethlambda prueba su regla dan lo mismo aca, sobre la
     regla y sobre el circuito simulado.

 Que quedo DEMOSTRADO por herramientas de afuera (para toda entrada; no
 son casos, pero tampoco es Lean):
   - Z3, con las preguntas que arma lambda-hdl: nunca firma dos cosas que
     se contradigan, para siempre. Y encuentra el error en las tres
     guardias rotas.
   - El comparador de lambda-hdl (Yosys y ABC): el Verilog generado
     contesta siempre lo mismo que un Verilog escrito a mano, y que el que
     sale por firtool. Y nota un '<' cambiado por '<='.
   - Yosys con Z3: el Verilog escrito a mano nunca firma dos cosas que se
     contradigan, para siempre. Y encuentra el error en dos copias rotas.

 Que quedo COMPROBADO CON CASOS:
   - El Verilog simulado coincide con Lean en los 2011 tics, por los dos
     caminos, con numeros a los dos lados de dos a la 63.
   - Python, con la regla escrita de nuevo, decide lo mismo en los 2011
     tics, y no encuentra ninguna falta mirando de a pares lo firmado.
   - firtool acepta el FIRRTL.
   - Yosys la arma con piezas de un chip iCE40 (el detalle esta en el
     paso 12).

 Que se uso de lambda-hdl (asi de paso queda revisado):
   - El lenguaje para escribir circuitos: entradas de 64 bits, registros,
     reglas con guarda, salidas, afirmaciones (assertProp) y cosas que
     tienen que poder pasar (coverProp).
   - Su semantica de referencia (stepModule, runDesign): sobre ella estan
     hechas las demostraciones y la simulacion.
   - Su lema para un tic de un modulo simple (Streaming.stepModule_plain).
   - Su chequeador estatico, su analisis de reglas y sus generadores de
     Verilog, FIRRTL y forma de onda.
   - Sus generadores de preguntas para Z3: desde el encendido (emitBMC),
     el paso de induccion (emitKInductionStep), "tiene que poder pasar"
     (emitCoverBMC) y, por primera vez en estas demos, el que le pide a Z3
     que busque solo la razon (emitCHC).
   - Su comparador de Verilog (scripts/lec.py), tambien por primera vez.

 Que se vio al usarlo (para la revision):
   - Las afirmaciones hablan de un solo tic. "Nunca dos firmas que se
     contradigan" habla de dos momentos: hizo falta un testigo (registros
     de mas y una entrada libre) y dos afirmaciones de ayuda.
   - El paso de induccion da por buenas todas las afirmaciones en el tic
     anterior. Por eso las ayudas se escriben como afirmaciones comunes, y
     sirvio tal cual. Con ellas Z3 contesta al instante; sin ellas da un
     caso que no puede pasar.
   - emitCHC demuestra sola la afirmacion de un tic. La de dos momentos
     la demuestra si lleva las ayudas; sin ellas Z3 no contesta ni en
     cinco minutos. Ese modo esta para no tener que escribirlas: aca
     hicieron falta igual.
   - En emitCHC las respuestas van al reves que en los otros generadores
     ('sat' es lo bueno). Es facil leerlo mal.
   - Su comparador de Verilog sirvio tal cual, con el Yosys y el ABC de
     Debian, tambien contra un Verilog que no salio de lambda-hdl. Pide
     que los dos modulos se llamen igual.
   - Que el Verilog haga lo mismo que el circuito segun Lean sigue sin
     teorema en lambda-hdl: lo prueban con casos. Aca se sumo comparar
     contra un Verilog escrito a mano.
   - El Verilog generado trae las afirmaciones como '$fatal', para el
     simulador. El Yosys de la imagen no las lee (da error): hay que
     sacarlas con -DSYNTHESIS. Para demostrar sobre el Verilog hubo que
     escribirlas a mano, en otro archivo.
   - Su analisis de reglas dice aca "ningun conflicto", y es cierto: cada
     regla escribe sus propios registros. En las otras demos marcaba
     conflictos que no eran.
   - Los numeros de 64 bits se comparan sin signo en los tres formatos
     (Verilog, FIRRTL y preguntas para Z3). Probado con numeros a los dos
     lados de dos a la 63.
   - Sigue sin estar en lambda-hdl el lema que une su simulador con los
     teoremas. Esta escrito aca (runDesign_eq_outN), como en las otras
     demos.

 Que NO es esto:
   - No firma. La llave y la cuenta de la firma quedan afuera: aca esta
     solo la decision de dejar firmar o no.
   - Las marcas viven en registros comunes: si se corta la luz o alguien
     aprieta 'reset', se borran. Un aparato real las guarda en memoria que
     no se borra, y esa parte no se disena con lambda-hdl. La proteccion
     de ethlambda si las guarda en disco antes de firmar.
   - Cuida una sola llave. Y no puede saber de una copia de la llave que
     firme en otro lado.
   - Si le hacen firmar un voto o un bloque con un numero enorme, despues
     no firma nada mas: las marcas solo suben. No es una multa, pero el
     validador queda parado. Pasa igual con la regla de ethlambda. Esta
     dicho como teorema (con_el_destino_en_el_tope_no_firma_mas_votos).
   - La regla es mas estricta que las faltas: rechaza tambien repetir el
     mismo voto, que la red no multa. Es el precio de recordar solo tres
     numeros. ethlambda eligio lo mismo.
   - No esta la conexion con la llave. Para que proteja, no se tiene que
     poder firmar sin pasar por la guardia, y los numeros que ve tienen que
     ser los del mensaje que se firma. Eso queda para quien la conecte.
   - No se estudiaron los ataques fisicos al chip.
   - Tiene 198 patas: 196 de entrada, con el reloj y el reset, y 2 de
     salida. Es comodo para el modelo. En un chip de verdad los numeros
     llegarian de a poco, por menos patas.
   - No se midio velocidad ni consumo, y no se probo en una placa.
   - Las demostraciones de Lean hablan del circuito segun Lean. Que el
     Verilog generado haga lo mismo no esta demostrado en Lean. Lo que hay
     es lo de los pasos 9, 10 y 11: simulacion, y la comparacion contra un
     Verilog escrito a mano, que demuestran herramientas de afuera.

 Mas detalle: README.md de esta carpeta.
TEXTO
echo
if [ "$fallas" -eq 0 ]; then
  echo " RESULTADO FINAL: TODO BIEN. Ningun paso fallo."
  exit 0
fi
echo " RESULTADO FINAL: HUBO $fallas FALLA(S). Buscar 'FALLO' mas arriba."
exit 1
