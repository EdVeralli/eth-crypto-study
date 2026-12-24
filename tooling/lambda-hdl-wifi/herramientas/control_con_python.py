"""Una segunda opinion sobre el control de errores, con una herramienta que no
es Lean ni lambda-hdl: la funcion crc32 de zlib, la biblioteca de compresion
que trae Python. Es el mismo control que usan los archivos .zip y .png, y
tambien el de WiFi.

Lee dos cosas que escribio Lean y las vuelve a calcular por su cuenta:
  1. salida/traza_tramas_lean.txt: los bits que entrego el receptor del
     circuito para la primera trama (la que llego sin ruido).
  2. Wifi/Ejemplos.lean: los bytes del mensaje de ejemplo de la norma.
"""
import re
import sys
import zlib

fallas = 0


def revisar(bien, texto):
    global fallas
    print(("   BIEN: " if bien else "   FALLO: ") + texto)
    if not bien:
        fallas += 1


def hexa(b):
    return " ".join("%02X" % x for x in b)


# 1. Lo que entrego el receptor del circuito, leido de la traza de Lean.
# Columnas: enviar semilla dato ruido pide aire_activo aire_bit sale recibido
# termino buena mala.
bits = []
veredicto = None
for linea in open("salida/traza_tramas_lean.txt"):
    c = linea.split()
    if c[7] == "1":
        bits.append(int(c[8]))
    if c[9] == "1":
        veredicto = "buena" if c[10] == "1" else "mala"
        break
entregado = bytes(
    sum(bits[8 * k + i] << i for i in range(8)) for k in range(len(bits) // 8)
)
trama, control = entregado[:-4], entregado[-4:]
print(" 1. La primera trama de la traza (%d bits entregados por el receptor)" % len(bits))
print("   trama:    " + hexa(trama))
print("   control:  " + hexa(control) + "   (el circuito la dio por " + str(veredicto) + ")")
segun_zlib = zlib.crc32(trama).to_bytes(4, "little")
print("   zlib.crc32(trama), empezando por el byte de menos peso: " + hexa(segun_zlib))
revisar(len(bits) == 112 and trama == bytes.fromhex("d4000000001122334455"),
        "la trama entregada es el ACK de 10 bytes.")
revisar(control == segun_zlib,
        "el control que armo el circuito es el que calcula zlib.")
revisar(zlib.crc32(entregado) == 0x2144DF1C,
        "con el control al final, zlib da 0x2144DF1C. Es nuestro 'residuo',")
print("         0xDEBB20E3, con todos los bits dados vuelta (zlib da vuelta el")
print("         resultado al terminar; el circuito no).")

# 2. El mensaje de ejemplo de la norma, con los bytes que estan en Lean.
fuente = open("Wifi/Ejemplos.lean").read()
cuerpo = fuente.split("def mensajeDeLaNorma")[1].split("]")[0]
mensaje = bytes(int(x, 16) for x in re.findall(r"0x([0-9A-Fa-f]{2})", cuerpo))
segun_zlib = zlib.crc32(mensaje).to_bytes(4, "little")
print(" 2. El mensaje de ejemplo de la norma (%d bytes, leidos de Wifi/Ejemplos.lean)"
      % len(mensaje))
print("   zlib.crc32(mensaje), empezando por el byte de menos peso: " + hexa(segun_zlib))
revisar(len(mensaje) == 96 and segun_zlib == bytes.fromhex("673321b6"),
        "es 67 33 21 B6, el control que trae la norma para ese mensaje.")

# 3. La prueba clasica.
print(" 3. La prueba clasica de este control: el texto 123456789")
print("   zlib.crc32: 0x%08X" % zlib.crc32(b"123456789"))
revisar(zlib.crc32(b"123456789") == 0xCBF43926,
        "es 0xCBF43926, el mismo numero del teorema control_de_los_nueve_digitos.")

print("RESULTADO: " + ("BIEN" if fallas == 0 else "FALLO (%d)" % fallas))
sys.exit(1 if fallas else 0)
