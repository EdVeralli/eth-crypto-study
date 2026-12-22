#!/usr/bin/env bash
# Corre DENTRO del contenedor: bash correr-en-docker.sh contador
# Comprueba el ejemplo del contador, que no entra en el recorrido principal:
# Lean compila y genera, y despues Z3, firtool e Icarus revisan lo generado.
set -u -o pipefail
cd /trabajo
fallas=0

esperar() { # esperar <archivo.smt2> <respuesta esperada> <explicacion>
  local r
  r=$(z3 "salida/$1" 2>&1 | head -n 1)
  if [ "$r" = "$2" ]; then
    echo "  bien   z3 $1 -> $r   ($3)"
  else
    echo "  FALLO  z3 $1 -> $r, se esperaba $2   ($3)"; fallas=$((fallas + 1))
  fi
}

simular() { # simular <archivo.sv> <nombre>
  local s
  if ! iverilog -g2012 -o "/tmp/$2.vvp" herramientas/banco.sv "salida/$1"; then
    echo "  FALLO  iverilog no pudo compilar $1"; fallas=$((fallas + 1)); return
  fi
  s=$(vvp -n "/tmp/$2.vvp" 2>&1)
  echo "$s" | grep -E "ciclo|RESULTADO"
  echo "$s" | grep -q "^RESULTADO: BIEN" || fallas=$((fallas + 1))
}

echo "== Lean: compilar, axiomas y generar =="
lake build Ejemplo.Contador.Teoremas || fallas=$((fallas + 1))
lake env lean Auditoria/Contador.lean || fallas=$((fallas + 1))
lake exe generar || fallas=$((fallas + 1))

echo "== A. Z3 sobre los pedidos que genero lambda-hdl =="
esperar ContadorCiclico5_bmc.smt2 unsat "12 ciclos desde el arranque: la cuenta no pasa de 4"
esperar ContadorCiclico5_induccion.smt2 unsat "paso de induccion: si no paso de 4, en el ciclo siguiente tampoco"
esperar ContadorCiclico5_alcanza_tope.smt2 sat "la cuenta llega a 4 de verdad"
esperar ContadorRoto_bmc.smt2 sat "control negativo: en el circuito roto Z3 encuentra el error"

echo "== B. firtool (CIRCT) compila el FIRRTL a SystemVerilog =="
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

echo "== E. Lo generado es igual a lo que esta en el repo =="
for f in /salida-del-repo/Contador*; do
  n=$(basename "$f")
  if ! diff -q "$f" "salida/$n" > /dev/null; then
    echo "  FALLO  $n cambio"; fallas=$((fallas + 1))
  fi
done
diff -q /salida-del-repo/traza_lean.txt salida/traza_lean.txt > /dev/null || { echo "  FALLO  traza_lean.txt cambio"; fallas=$((fallas + 1)); }

echo
if [ "$fallas" -eq 0 ]; then echo "TODO BIEN: el contador."; exit 0; fi
echo "HUBO $fallas FALLA(S)."; exit 1
