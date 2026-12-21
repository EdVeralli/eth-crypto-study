#!/usr/bin/env bash
# Corre DENTRO del contenedor. Lo llama ../comprobar-con-herramientas.sh.
# Comprueba los archivos de salida/ con herramientas que no son Lean.
set -u
fallas=0

esperar() { # esperar <archivo.smt2> <respuesta esperada> <explicacion>
  local salida
  salida=$(z3 "salida/$1" 2>&1 | head -n 1)
  if [ "$salida" = "$2" ]; then
    echo "  bien   z3 $1 -> $salida   ($3)"
  else
    echo "  FALLO  z3 $1 -> $salida, se esperaba $2   ($3)"
    fallas=$((fallas + 1))
  fi
}

compilar_fir() { # compilar_fir <nombre del modulo>
  if firtool --format=fir --disable-all-randomization --strip-debug-info \
       --verification-flavor=if-else-fatal \
       --lowering-options=disallowLocalVariables,disallowPackedArrays \
       "salida/$1.fir" -o "salida/$1_firtool.sv"; then
    echo "  bien   escrito salida/$1_firtool.sv"
  else
    echo "  FALLO  firtool rechazo salida/$1.fir"; fallas=$((fallas + 1))
  fi
}

simular() { # simular <banco.sv> <archivo.sv> <nombre>
  if ! iverilog -g2012 -o "/tmp/$3.vvp" "herramientas/$1" "salida/$2" 2> "/tmp/$3.log"; then
    echo "  FALLO  iverilog no pudo compilar $2"; cat "/tmp/$3.log"
    fallas=$((fallas + 1)); return
  fi
  local salida
  salida=$(vvp -n "/tmp/$3.vvp" 2>&1)
  echo "$salida" | grep -E "ciclo|mezcla|RESULTADO"
  if ! echo "$salida" | grep -q "^RESULTADO: BIEN"; then
    fallas=$((fallas + 1))
  fi
}

z3 --version
firtool --version | grep -i "firtool\|circt" | sed 's/^ *//'

echo
echo "#### Contador"
echo "== A. Z3 sobre los pedidos que genero lambda-hdl =="
esperar ContadorCiclico5_bmc.smt2 unsat "12 ciclos desde el arranque: la cuenta no pasa de 4"
esperar ContadorCiclico5_induccion.smt2 unsat "paso de induccion: si no paso de 4, en el ciclo siguiente tampoco"
esperar ContadorCiclico5_alcanza_tope.smt2 sat "la cuenta llega a 4 de verdad"
esperar ContadorRoto_bmc.smt2 sat "control negativo: en el circuito roto Z3 encuentra el error"

echo "== B. firtool (CIRCT) compila el FIRRTL a SystemVerilog =="
compilar_fir ContadorCiclico5

echo "== C. El Verilog directo, simulado, contra la traza de Lean =="
simular banco.sv ContadorCiclico5.sv directo

echo "== D. El Verilog que saco firtool, simulado, contra la traza de Lean =="
simular banco.sv ContadorCiclico5_firtool.sv firtool

echo
echo "#### BLAKE2s: la funcion de mezcla G"
echo "== E. Z3: su version del circuito contra las salidas de Lean =="
esperar Blake2sG_traza.smt2 unsat "8 mezclas: Z3 no encuentra diferencia con Lean"
esperar Blake2sG_traza_rota.smt2 sat "control negativo: con una salida cambiada, Z3 la encuentra"

echo "== F. firtool (CIRCT) compila el FIRRTL a SystemVerilog =="
compilar_fir Blake2sG

echo "== G. El Verilog directo, simulado, contra la traza de Lean =="
simular banco_g.sv Blake2sG.sv g_directo

echo "== H. El Verilog que saco firtool, simulado, contra la traza de Lean =="
simular banco_g.sv Blake2sG_firtool.sv g_firtool

echo
if [ "$fallas" -eq 0 ]; then
  echo "TODO BIEN: las herramientas de afuera coinciden con Lean."
  exit 0
fi
echo "HUBO $fallas FALLA(S)."
exit 1
