#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../correr-en-docker.sh.
# Recorre los dos ejemplos de punta a punta y va contando, en cada paso, que
# se ejecuta, con que comando y sobre que archivos.
set -u -o pipefail
cd /trabajo

TOTAL=10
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

mostrar() { # mostrar <archivo> <desde> <hasta>
  echo; echo " --- $1, lineas $2 a $3 ---"
  sed -n "$2,$3p" "$1" | sed 's/^/   | /'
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

compilar_fir() { # compilar_fir <modulo>
  correr "firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays salida/$1.fir -o salida/$1_firtool.sv && echo escrito salida/$1_firtool.sv"
}

simular() { # simular <banco.sv> <archivo.sv> <nombre>
  local s
  echo; echo " \$ iverilog -g2012 -o /tmp/$3.vvp herramientas/$1 salida/$2"
  if ! iverilog -g2012 -o "/tmp/$3.vvp" "herramientas/$1" "salida/$2" 2>&1 | sed 's/^/   | /'; then
    echo "   FALLO: iverilog no pudo compilar."; fallas=$((fallas + 1)); return
  fi
  echo " \$ vvp -n /tmp/$3.vvp"
  s=$(vvp -n "/tmp/$3.vvp" 2>&1)
  echo "$s" | sed 's/^/   | /'
  if ! echo "$s" | grep -q "^RESULTADO: BIEN"; then
    echo "   FALLO: la simulacion no coincide con Lean."; fallas=$((fallas + 1))
  fi
}

raya
echo " lambda-hdl: recorrido de los dos ejemplos"
raya
cat <<'TEXTO'
 lambda-hdl es un lenguaje para describir circuitos electronicos, escrito
 dentro de Lean 4. Aca se recorren dos circuitos chicos hechos con el:

   1. Un contador que da una vuelta cada 5 pasos.
   2. La funcion de mezcla G de BLAKE2s (RFC 7693).

 Para cada uno: Lean demuestra propiedades, simula el circuito y genera
 Verilog, FIRRTL y pedidos para Z3. Despues, herramientas que no son Lean
 (Z3, firtool, Icarus Verilog) revisan esos archivos.

 Todo corre dentro de este contenedor, en la carpeta /trabajo, que es una
 copia de tooling/lambda-hdl del repo. Cada paso dice que se ejecuta ("Que"),
 sobre que archivos ("Donde") y muestra el comando con un signo $ adelante.
 Las lineas que empiezan con "|" son la salida real del comando.
TEXTO

titulo "Con que herramientas se corre"
que "Mostrar las versiones instaladas en la imagen."
donde "Las instalo el Dockerfile. Lean esta en /opt/elan y firtool en /opt/firtool."
correr "cat lean-toolchain"
correr "lean --version"
correr "lake --version"
correr "z3 --version"
correr "firtool --version | grep -i 'firtool\|circt' | sed 's/^ *//'"
correr "iverilog -V 2>/dev/null | head -n 1"

titulo "Que version de lambda-hdl se usa"
que "Los ejemplos usan lambda-hdl como biblioteca, sin copiar su codigo." \
    "La revision esta fijada: es la que revisamos (commit f262f06, 6 dic 2026)."
donde "lakefile.lean (lo que pedimos) y lake-manifest.json (lo que quedo fijado)."
correr "grep -n -A1 'require' lakefile.lean"
correr "grep -n '\"url\"\|\"rev\"' lake-manifest.json"

titulo "Los circuitos, tal como estan escritos"
que "Mostrar el codigo de los dos circuitos. Son valores de Lean: una" \
    "descripcion del circuito que despues se puede simular, demostrar o imprimir."
donde "Ejemplo/Contador/Circuito.lean y Ejemplo/Blake2s/Circuito.lean."
mostrar Ejemplo/Contador/Circuito.lean 22 44
mostrar Ejemplo/Blake2s/Circuito.lean 19 54
nota "En la mezcla, cada 'wire' es una linea de G en el RFC 7693." \
     "Los giros (girar16, girar12...) no gastan compuertas: son recablear."

titulo "Compilar: Lean revisa todas las demostraciones"
que "lake baja lambda-hdl de GitHub en la revision fijada y compila." \
    "Compilar un archivo de teoremas ES revisar sus demostraciones: si una" \
    "estuviera mal, este paso falla. No hay otra etapa de 'verificar'."
donde "Lo bajado y lo compilado queda en /trabajo/.lake (dentro del contenedor)." \
      "Los teoremas estan en Ejemplo/Contador/Teoremas.lean y" \
      "Ejemplo/Blake2s/Teoremas.lean. La especificacion de BLAKE2s, contra la" \
      "que se compara el circuito, en Ejemplo/Blake2s/Especificacion.lean."
nota "Tarda uno o dos minutos. Cada linea 'Built' es un archivo revisado."
correr "lake build"
echo
echo " Los teoremas principales que acaba de revisar:"
echo "   siempre_en_rango      la cuenta nunca pasa de 4, en ningun ciclo."
echo "   cuenta_es_n_mod_5     con 'habilitar' siempre en 1, tras n ciclos vale n mod 5."
echo "   circuito_calcula_G    para CUALQUIER entrada, el circuito da lo mismo que G."
echo "   abc_oficial           la especificacion da el BLAKE2s publicado de \"abc\"."
echo "   abc_con_el_circuito   BLAKE2s armado con el circuito da ese mismo hash."

titulo "De que axiomas depende cada teorema"
que "Pedirle a Lean la lista de axiomas que usa cada demostracion." \
    "Lo normal es propext, Classical.choice y Quot.sound. No tiene que" \
    "aparecer sorryAx (prueba sin terminar) ni Lean.ofReduceBool (confiar" \
    "en el compilador en lugar del nucleo)."
donde "Auditoria.lean: una linea '#print axioms' por teorema."
correr "lake env lean Auditoria.lean"
if lake env lean Auditoria.lean 2>&1 | grep -q "sorryAx\|ofReduceBool"; then
  echo "   FALLO: aparece un axioma que no deberia."; fallas=$((fallas + 1))
else
  echo "   BIEN: no aparece sorryAx ni Lean.ofReduceBool."
fi

titulo "Simular los circuitos en Lean y generar los archivos"
que "Compilar y correr el programa 'generar'. Para cada circuito:" \
    "pasa el chequeo estatico de lambda-hdl, lo simula con la semantica de" \
    "referencia (la misma sobre la que hablan los teoremas) y escribe Verilog," \
    "FIRRTL, los pedidos para Z3 y las trazas de la simulacion."
donde "El programa es Generar.lean. Escribe en /trabajo/salida."
nota "En B2 calcula tres hashes BLAKE2s completos usando el circuito simulado" \
     "como funcion de mezcla, y los compara con valores conocidos."
correr "lake exe generar"

titulo "El Verilog que salio"
que "Mostrar el Verilog de la mezcla, generado por lambda-hdl." \
    "Se ve que los giros son solo reordenar bits: {x[15:0], x[31:16]}."
donde "salida/Blake2sG.sv. El del contador esta en salida/ContadorCiclico5.sv."
correr "cat salida/Blake2sG.sv"

titulo "Z3 revisa los pedidos (herramienta que no es Lean)"
que "Z3 es un demostrador automatico. Cada archivo .smt2 le pregunta:" \
    "'existe algun caso donde la propiedad falle?'" \
    "  unsat = no existe ninguno: la propiedad vale." \
    "  sat   = existe: encontro un caso."
donde "Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6."
echo; echo " -- Contador --"
pedir_a_z3 ContadorCiclico5_bmc.smt2 unsat "En 12 ciclos desde el arranque, la cuenta no pasa de 4."
pedir_a_z3 ContadorCiclico5_induccion.smt2 unsat "Paso de induccion: si no paso de 4, en el ciclo siguiente tampoco."
pedir_a_z3 ContadorCiclico5_alcanza_tope.smt2 sat "La cuenta llega a 4 de verdad (la propiedad no vale 'de vacio')."
pedir_a_z3 ContadorRoto_bmc.smt2 sat "Control negativo: en un contador roto a proposito, Z3 encuentra el error."
echo; echo " -- Mezcla de BLAKE2s --"
pedir_a_z3 Blake2sG_traza.smt2 unsat "En 8 mezclas, la version de Z3 del circuito no difiere de Lean."
pedir_a_z3 Blake2sG_traza_rota.smt2 sat "Control negativo: con una salida cambiada a proposito, Z3 la encuentra."

titulo "firtool y simulacion del Verilog (herramientas que no son Lean)"
que "Dos cosas:" \
    "a) firtool (CIRCT) compila el FIRRTL a SystemVerilog. Es un segundo" \
    "   camino al Verilog, que no pasa por el emisor de Verilog de lambda-hdl." \
    "b) Icarus Verilog simula los dos Verilog (el directo y el de firtool)" \
    "   con las mismas entradas que uso Lean, y compara las salidas."
donde "Entradas: salida/*.fir y salida/*.sv. Bancos de prueba:" \
      "herramientas/banco.sv y herramientas/banco_g.sv. Las salidas de Lean" \
      "contra las que se compara: salida/traza_lean.txt y salida/traza_g_lean.txt."
nota "Esto son casos, no una demostracion: 12 ciclos del contador y 82 mezclas."
echo; echo " -- a) firtool --"
compilar_fir ContadorCiclico5
compilar_fir Blake2sG
echo; echo " -- b) Contador: Verilog directo --"
simular banco.sv ContadorCiclico5.sv directo
echo; echo " -- b) Contador: Verilog de firtool --"
simular banco.sv ContadorCiclico5_firtool.sv firtool
echo; echo " -- b) Mezcla: Verilog directo --"
simular banco_g.sv Blake2sG.sv g_directo
echo; echo " -- b) Mezcla: Verilog de firtool --"
simular banco_g.sv Blake2sG_firtool.sv g_firtool

titulo "Lo generado aca es igual a lo que esta en el repo"
que "Comparar los archivos recien generados con los que estan versionados" \
    "en salida/. Si son iguales, lo que se lee en GitHub es lo que sale de" \
    "correr esto."
donde "/trabajo/salida (recien generado) contra /salida-del-repo (la copia" \
      "que guardo el Dockerfile antes de correr nada)."
echo; echo " \$ diff -r /salida-del-repo /trabajo/salida"
if ! diff -r /salida-del-repo /trabajo/salida > /tmp/diferencias.txt 2>&1; then
  sed 's/^/   | /' /tmp/diferencias.txt | head -n 40
  echo "   FALLO: hay diferencias."; fallas=$((fallas + 1))
else
  echo "   BIEN: $(ls salida | wc -l | tr -d ' ') archivos, ninguna diferencia."
fi

echo; echo; raya
echo " RESUMEN"
raya
fin=$(date +%s)
echo " Tiempo dentro del contenedor: $((fin - inicio)) segundos."
echo
cat <<'TEXTO'
 Que quedo DEMOSTRADO (por Lean, para todos los casos):
   - El contador nunca pasa de 4 y cuenta modulo 5.
   - El circuito de mezcla calcula exactamente la funcion G de BLAKE2s.
   - La especificacion usada da el hash publicado de "abc" y del mensaje vacio.

 Que quedo COMPROBADO CON CASOS (por herramientas de afuera):
   - Z3 coincide con Lean y detecta los dos errores puestos a proposito.
   - firtool acepta los dos FIRRTL.
   - El Verilog simulado coincide con Lean: 12 ciclos y 82 mezclas.

 Que NO es esto:
   - No es BLAKE2s completo en hardware: es su funcion de mezcla.
   - No es un circuito de ZK: lambda-hdl es para circuitos electronicos.
   - No esta sintetizado: no se midio cuanto ocupa ni a que velocidad anda.
   - Las demostraciones hablan del circuito segun Lean. Que el Verilog
     generado haga lo mismo esta comprobado con casos, no demostrado.

 Mas detalle, limites e ideas: README.md de esta carpeta.
TEXTO
echo
if [ "$fallas" -eq 0 ]; then
  echo " RESULTADO FINAL: TODO BIEN. Ningun paso fallo."
  exit 0
fi
echo " RESULTADO FINAL: HUBO $fallas FALLA(S). Buscar 'FALLO' mas arriba."
exit 1
