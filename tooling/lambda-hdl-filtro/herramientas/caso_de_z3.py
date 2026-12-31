"""Muestra el caso que encontro Z3 contra el filtro roto, y comprueba aparte
que es un caso de verdad.

Recibe por la entrada lo que contesto Z3 a salida/ComparacionRota_bmc.smt2:
la palabra "sat" y despues los valores que eligio, con esta forma:
  ((dato_t0 #x05) (simple_salida_t0 #x00) (roto_salida_t0 #x00) ...)
"dato" es la lectura que entra, "simple_salida" lo que saca el filtro simple
con 2 tics de espera y "roto_salida" lo que saca el filtro roto.

Despues vuelve a hacer la cuenta por su cuenta, con esas lecturas: el filtro
bueno saca la del medio de las lecturas de 6, 5 y 4 tics antes, y el roto la
de 5 tics antes, tal cual.
"""
import re
import sys

texto = sys.stdin.read()
valores = {}
for nombre, tic, hexa in re.findall(r"\((dato|simple_salida|roto_salida)_t(\d+)\s+#x([0-9a-fA-F]+)\)", texto):
    valores[(nombre, int(tic))] = int(hexa, 16)
tics = 1 + max((t for (_, t) in valores), default=-1)
if "sat" not in texto.split() or tics == 0 or len(valores) != 3 * tics:
    print("   No se pudo leer el caso de Z3.")
    print("RESULTADO: FALLO")
    sys.exit(1)

entra = [valores[("dato", t)] for t in range(tics)]


def lectura(k):
    return entra[k] if k >= 0 else 0


print("   tic  entra  filtro bueno  filtro roto")
distintos = 0
bien = True
for t in range(tics):
    bueno = valores[("simple_salida", t)]
    roto = valores[("roto_salida", t)]
    marca = ""
    if bueno != roto:
        distintos += 1
        marca = "  <- sacan distinto"
    print("   %3d  %5d  %12d  %11d%s" % (t, entra[t], bueno, roto, marca))
    # La cuenta aparte.
    bueno_aparte = sorted([lectura(t - 6), lectura(t - 5), lectura(t - 4)])[1]
    roto_aparte = lectura(t - 5)
    if bueno != bueno_aparte or roto != roto_aparte:
        bien = False
if not bien:
    print("   FALLO: la cuenta aparte no da lo que dice Z3.")
elif distintos == 0:
    print("   FALLO: en el caso de Z3 los dos filtros sacan lo mismo.")
else:
    print("   BIEN: con esas lecturas, la cuenta hecha aparte en Python da lo mismo")
    print("         que dice Z3 en los %d tics. El caso es de verdad." % tics)
print("RESULTADO: " + ("BIEN" if bien and distintos > 0 else "FALLO"))
sys.exit(0 if bien and distintos > 0 else 1)
