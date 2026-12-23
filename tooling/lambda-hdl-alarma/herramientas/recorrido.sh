#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre la alarma de gas de punta a punta y va contando, en cada paso, que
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

pedir_a_z3() { # pedir_a_z3 <archivo.smt2> <respuesta esperada> <que significa>
  local r
  echo; echo " \$ z3 salida/$1"
  r=$(z3 "salida/$1" 2>&1 | head -n 1)
  echo "   | $r"
  if [ "$r" = "$2" ]; then
    echo "   BIEN: se esperaba '$2'. $3"
  else
    echo "   FALLO: se esperaba '$2'. $3"; fallas=$((fallas + 1))
  fi
}

simular() { # simular <archivo.sv> <nombre>
  local s
  echo; echo " \$ iverilog -g2012 -o /tmp/$2.vvp herramientas/banco_alarma.sv salida/$1"
  if ! iverilog -g2012 -o "/tmp/$2.vvp" herramientas/banco_alarma.sv "salida/$1" 2>&1 | sed 's/^/   | /'; then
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
echo " lambda-hdl: una alarma de gas, con un sensor, un boton y un LED"
raya
cat <<'TEXTO'
 Para que sirve esto: mostrar como se modela un aparato electronico con
 lambda-hdl, un lenguaje para describir circuitos digitales escrito dentro
 de Lean 4. Se escribe el circuito, se demuestra que cumple sus reglas, se
 simula y se llega a la lista de piezas que ocuparia en un chip.

 El aparato:

   SENSOR DE GAS ---"hay gas: si / no"----> +----------+
   (por ejemplo, un MQ135)                  | NUESTRO  |
                                            | CIRCUITO |---> LED (prendido / apagado)
   BOTON ----------"apretado: si / no"----> +----------+

 Las reglas del aparato:
   1. Al encender, el sensor esta frio y miente: durante 8 ciclos de reloj
      no se le hace caso.
   2. La luz se prende cuando el sensor avisa "gas" tres ciclos seguidos.
      Un aviso mas corto se toma como ruido.
   3. Una vez prendida, la luz no se apaga sola, aunque el gas se vaya.
   4. El boton la apaga, salvo que en ese momento haya gas sostenido.

 Los numeros (8 ciclos, 3 avisos) son chicos para que la historia entre en
 pantalla; en un aparato real dependen del reloj y del sensor.

 Por que no aparecen resistencias ni transistores:
   Un aparato tiene dos partes. La parte ELECTRICA son voltajes y
   corrientes: ahi estan la resistencia que cuida al LED y la parte del
   sensor que convierte el gas en una senal. La parte LOGICA es la decision
   de prender o no la luz, y se escribe en ceros y unos.
   lambda-hdl describe solo la parte logica. Para el, un cable vale 0 o 1
   en cada tic del reloj; no existe "2,7 voltios". Una resistencia no
   decide nada, solo limita la corriente: aca no hay como escribirla.
   Transistores si hay, y muchos: cada compuerta de un chip esta hecha de
   transistores. Pero no los escribe uno. Uno escribe la logica y una
   herramienta la traduce a piezas del chip (es el paso 10).
   La resistencia del LED y la conexion del sensor van en la placa, afuera
   del chip, y se disenan con otras herramientas.

 Tampoco hay sensor ni LED de verdad: el sensor es simulado, una lista de
 "si" y "no" que le pasamos al circuito.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl-alarma del repo. Cada paso dice que se ejecuta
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
donde "Las instalo el Dockerfile. Lean esta en /opt/elan y firtool en /opt/firtool."
correr "cat lean-toolchain"
correr "lean --version"
correr "lake --version"
correr "z3 --version"
correr "firtool --version | grep -i 'firtool\|circt' | sed 's/^ *//'"
correr "iverilog -V 2>/dev/null | head -n 1"
correr "yosys -V"

titulo "Que version de lambda-hdl se usa"
que "El circuito usa lambda-hdl como biblioteca, sin copiar su codigo." \
    "La revision esta fijada: es la que revisamos (commit f262f06, 6 dic 2026)."
donde "lakefile.lean (lo que pedimos) y lake-manifest.json (lo que quedo fijado)."
correr "grep -n -A1 'require' lakefile.lean"
correr "grep -n '\"url\"\|\"rev\"' lake-manifest.json"

titulo "Las reglas y el circuito, tal como estan escritos"
que "Mostrar dos cosas:" \
    "a) Las reglas, como una funcion comun de Lean: dado como esta el aparato" \
    "   y que entra, dice como queda. No es un circuito; es la vara contra la" \
    "   que se mide." \
    "b) El circuito: tres registros (la memoria del aparato) y cinco reglas" \
    "   del tipo 'cuando pasa tal cosa, cambia este registro'."
donde "Alarma/Especificacion.lean y Alarma/Circuito.lean."
correr "sed -n '/^def Estado.listo/,/^    else s.alarma/p' Alarma/Especificacion.lean"
correr "sed -n '/^def alarmaGas/,/^  coverProp/p' Alarma/Circuito.lean"
nota "En el circuito: 'reg' es un registro, 'whenRule' una regla, 'output'" \
     "una salida. 'assertProp' declara lo que nunca debe pasar y 'coverProp'" \
     "lo que tiene que poder pasar; las usa Z3 en el paso 8."

titulo "Compilar: Lean revisa todas las demostraciones"
que "lake baja lambda-hdl de GitHub en la revision fijada y compila." \
    "Compilar un archivo de teoremas ES revisar sus demostraciones: si una" \
    "estuviera mal, este paso falla. No hay otra etapa de 'verificar'."
donde "Lo bajado y lo compilado queda en /trabajo/.lake (dentro del contenedor)." \
      "Los teoremas estan en Alarma/Teoremas.lean."
nota "Tarda cerca de un minuto. Cada linea 'Built' es un archivo revisado."
correr "lake build"
cat <<'TEXTO'

 Los teoremas principales que acaba de revisar. Valen para cualquier
 secuencia de entradas y cualquier cantidad de ciclos:

   paso                      un ciclo del circuito es exactamente un paso
                             de las reglas.
   sin_luz_con_el_sensor_frio
                             la luz nunca esta prendida con el sensor frio.
   listo_desde_el_ciclo_8    el sensor se da por listo justo en el ciclo 8.
   sin_luz_durante_el_calentamiento
                             en los ciclos 0 a 7 la luz esta apagada, diga
                             lo que diga el sensor.
   aviso_corto_no_prende     con la luz apagada, tras un ciclo sin gas sigue
                             apagada los tres ciclos siguientes: hacen
                             falta tres avisos seguidos.
   gas_sostenido_prende      con el sensor listo, tres avisos seguidos
                             prenden la luz, este como este el boton.
   no_se_apaga_sola          prendida y sin boton, sigue prendida.
   el_boton_apaga            con boton y sin aviso de gas, se apaga.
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

titulo "Simular el aparato en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Pasa el chequeo estatico de" \
    "lambda-hdl y despues le cuenta al circuito una historia de 36 ciclos:" \
    "el sensor miente en frio, dos avisos cortos, gas sostenido, el boton." \
    "Usa la semantica de referencia, la misma sobre la que hablan los" \
    "teoremas. Al final escribe Verilog, FIRRTL, los pedidos para Z3, la" \
    "forma de onda y la traza."
donde "El programa es Generar.lean. Escribe en /trabajo/salida. Antes se" \
      "vacia esa carpeta, para que todo lo que quede ahi sea recien generado."
nota "En A3 sale un dibujo: una columna por ciclo de reloj, '#' = si, '.' = no." \
     "Mirar la fila 'led' contra la fila 'gas'. El sensor es simulado: la" \
     "fila 'gas' la inventamos nosotros." \
     "El LED sale un ciclo despues de la decision: es un registro." \
     "En A2, el analisis de reglas marca 2 pares 'C' (conflicto) porque dos" \
     "reglas escriben el mismo registro; sus guardas nunca valen a la vez."
correr "rm -rf salida && mkdir salida"
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog generado por lambda-hdl. Es lo que se le da a una" \
    "herramienta de fabricacion o de placas programables. Cada regla quedo" \
    "como un 'if', y los tres registros estan dentro del bloque 'always_ff'," \
    "que se ejecuta en cada tic del reloj."
donde "salida/AlarmaGas.sv. La forma de onda de la historia quedo en" \
      "salida/AlarmaGas.vcd (se abre con GTKWave)."
correr "cat salida/AlarmaGas.sv"

titulo "Z3 revisa los pedidos (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. lambda-hdl le arma, a partir del" \
    "circuito, preguntas del tipo 'existe algun caso donde...?'" \
    "  unsat = no existe ninguno." \
    "  sat   = existe: encontro un caso."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6."
pedir_a_z3 AlarmaGas_bmc.smt2 unsat "En 16 ciclos desde el arranque, la luz nunca se prende con el sensor frio."
pedir_a_z3 AlarmaGas_induccion.smt2 unsat "Paso de induccion: si eso vale en un ciclo, vale en el siguiente. Con el anterior, vale para siempre."
pedir_a_z3 AlarmaGas_se_prende.smt2 sat "La luz llega a prenderse de verdad (la propiedad no vale 'de vacio')."
pedir_a_z3 AlarmaRota_bmc.smt2 sat "Control negativo: en una alarma rota a proposito, que no espera el calentamiento, Z3 encuentra el error."

titulo "firtool y simulacion del Verilog (herramientas que no son Lean)"
que "Dos cosas:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "b) Icarus Verilog simula los dos Verilog (el directo y el de firtool)" \
    "   con la misma historia que uso Lean, y compara las salidas."
donde "Entradas: salida/AlarmaGas.fir y salida/AlarmaGas.sv. Banco de prueba:" \
      "herramientas/banco_alarma.sv. Lo que dio Lean, contra lo que se" \
      "compara: salida/traza_alarma_lean.txt."
nota "Esto son casos, no una demostracion: los 36 ciclos de la historia."
echo; echo " -- a) firtool --"
correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/AlarmaGas.fir -o salida/AlarmaGas_firtool.sv && echo escrito salida/AlarmaGas_firtool.sv"
echo; echo " -- b) Verilog directo --"
simular AlarmaGas.sv alarma_directo
echo; echo " -- b) Verilog de firtool --"
simular AlarmaGas_firtool.sv alarma_firtool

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
donde "Entrada: salida/AlarmaGas.sv. No se escribe nada en salida/."
nota "Estas piezas son las que estan hechas de transistores. Los pone el" \
     "chip; nosotros solo escribimos la logica." \
     "Es solo el conteo de piezas. No se hizo el paso siguiente (ubicarlas" \
     "en el chip y armar el archivo que se graba en la placa), ni se midio" \
     "velocidad. Un iCE40 de los chicos, el HX1K, trae 1280 celdas."
correr "yosys -q -p 'read_verilog -sv -DSYNTHESIS salida/AlarmaGas.sv; synth_ice40 -top AlarmaGas; tee -o /tmp/piezas.txt stat' && sed -n '/Number of cells/,\$p' /tmp/piezas.txt"
flipflops=$(awk '/SB_DFF/ {n += $2} END {print n + 0}' /tmp/piezas.txt 2>/dev/null)
if [ "$flipflops" = "7" ]; then
  echo "   BIEN: 7 flip-flops, uno por cada bit de memoria del aparato (4 + 2 + 1)."
else
  echo "   FALLO: se esperaban 7 flip-flops y hay $flipflops."; fallas=$((fallas + 1))
fi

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
if [ "$iguales" -lt 9 ] && [ "$fallas" -eq 0 ]; then
  echo "   FALLO: se esperaban 9 archivos."; fallas=$((fallas + 1))
fi

echo; echo; raya
echo " RESUMEN"
raya
echo " Tiempo dentro del contenedor: $(( $(date +%s) - inicio )) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para cualquier entrada y cualquier ciclo):
   - Cada ciclo del circuito es un paso de las reglas escritas aparte.
   - La luz nunca esta prendida con el sensor frio (ciclos 0 a 7).
   - Con la luz apagada, un aviso de menos de tres ciclos no la prende.
   - Tres avisos seguidos, con el sensor listo, la prenden.
   - Prendida, no se apaga sola; el boton la apaga si no hay aviso de gas.

 Que quedo COMPROBADO CON CASOS (por herramientas de afuera):
   - Z3 llega a lo mismo que Lean sobre el sensor frio, y encuentra el
     error en la alarma rota a proposito.
   - firtool acepta el FIRRTL.
   - El Verilog simulado coincide con Lean en los 36 ciclos de la historia.
   - Yosys lo arma con piezas de un chip iCE40: 7 flip-flops y un punado
     de compuertas.

 Que NO es esto:
   - No hay sensor ni LED de verdad: el sensor es una lista de si/no.
   - No aparecen resistencias ni transistores: lambda-hdl describe la
     logica, no la electricidad (esta explicado al principio).
   - No se probo en una placa. Falta ubicar las piezas en el chip y armar
     el archivo que se graba.
   - A un aparato real le faltan cosas: sincronizar las entradas con el
     reloj, filtrar el rebote del boton y elegir los tiempos segun el
     reloj y la hoja de datos del sensor.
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
