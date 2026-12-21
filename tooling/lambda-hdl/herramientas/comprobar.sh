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

simular() { # simular <archivo.sv> <nombre>
  if ! iverilog -g2012 -o "/tmp/$2.vvp" herramientas/banco.sv "salida/$1" 2> "/tmp/$2.log"; then
    echo "  FALLO  iverilog no pudo compilar $1"; cat "/tmp/$2.log"
    fallas=$((fallas + 1)); return
  fi
  local salida
  salida=$(vvp -n "/tmp/$2.vvp" 2>&1)
  echo "$salida" | grep -E "ciclo|RESULTADO"
  if ! echo "$salida" | grep -q "^RESULTADO: BIEN"; then
    fallas=$((fallas + 1))
  fi
}

echo "== A. Z3 sobre los pedidos que genero lambda-hdl =="
z3 --version
esperar ContadorCiclico5_bmc.smt2 unsat "12 ciclos desde el arranque: la cuenta no pasa de 4"
esperar ContadorCiclico5_induccion.smt2 unsat "paso de induccion: si no paso de 4, en el ciclo siguiente tampoco"
esperar ContadorCiclico5_alcanza_tope.smt2 sat "la cuenta llega a 4 de verdad"
esperar ContadorRoto_bmc.smt2 sat "control negativo: en el circuito roto Z3 encuentra el error"

echo "== B. firtool (CIRCT) compila el FIRRTL a SystemVerilog =="
firtool --version | grep -i version
if firtool --format=fir --disable-all-randomization --strip-debug-info \
     --verification-flavor=if-else-fatal \
     --lowering-options=disallowLocalVariables,disallowPackedArrays \
     salida/ContadorCiclico5.fir -o salida/ContadorCiclico5_firtool.sv; then
  echo "  bien   escrito salida/ContadorCiclico5_firtool.sv"
else
  echo "  FALLO  firtool rechazo el FIRRTL"; fallas=$((fallas + 1))
fi

echo "== C. El Verilog directo, simulado, contra la traza de Lean =="
simular ContadorCiclico5.sv directo

echo "== D. El Verilog que saco firtool, simulado, contra la traza de Lean =="
simular ContadorCiclico5_firtool.sv firtool

echo
if [ "$fallas" -eq 0 ]; then
  echo "TODO BIEN: las herramientas de afuera coinciden con Lean."
  exit 0
fi
echo "HUBO $fallas FALLA(S)."
exit 1
