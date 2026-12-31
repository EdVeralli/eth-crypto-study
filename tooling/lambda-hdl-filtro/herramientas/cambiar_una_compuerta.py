"""Hace una copia de un circuito ya traducido a piezas, con UNA compuerta
cambiada a proposito. Es para un control: el comparador tiene que notar el
cambio.

Uso: cambiar_una_compuerta.py <entrada.v> <salida.v>

En el archivo que escribe Yosys, cada compuerta programable (SB_LUT4) lleva
una tabla de 16 bits (LUT_INIT) que dice que responde para cada combinacion
de sus 4 entradas. Aca se toma la primera compuerta y se le da vuelta la
tabla entera: donde respondia 1 responde 0, y al reves.
"""
import re
import sys

entrada, salida = sys.argv[1], sys.argv[2]
texto = open(entrada).read()
tablas = list(re.finditer(r"\.LUT_INIT\(16'h([0-9a-fA-F]{4})\)", texto))
if not tablas:
    print(" FALLO: no se encontro ninguna compuerta en %s" % entrada)
    sys.exit(1)
primera = tablas[0]
vieja = primera.group(1)
nueva = "%04x" % (int(vieja, 16) ^ 0xFFFF)
with open(salida, "w") as f:
    f.write(texto[:primera.start(1)] + nueva + texto[primera.end(1):])
print(" compuertas en %s: %d" % (entrada, len(tablas)))
print(" la tabla de la primera: %s -> %s (todas sus respuestas, al reves)" % (vieja, nueva))
print(" escrito %s" % salida)
