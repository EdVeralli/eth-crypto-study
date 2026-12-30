"""Una segunda opinion sobre la guardia, con una herramienta que no es Lean ni
lambda-hdl: la regla escrita otra vez, en Python, con numeros enteros comunes.

Lee salida/traza_guardia_lean.txt, que escribio Lean: los pedidos de cada tic
y lo que contesto el circuito simulado. Hace dos cosas por su cuenta:

  1. Vuelve a decidir cada pedido con su propia version de la regla y compara
     con lo que contesto el circuito.
  2. Junta todo lo que el circuito mando firmar y lo mira de a pares contra
     las dos faltas que multa la red: el voto doble y el voto que rodea a
     otro. Aca no se usa la regla ni las marcas: solo las firmas.

Cada linea de la traza es:
  pide_voto origen destino pide_bloque turno firmar_voto firmar_bloque
(origen, destino y turno, en hexadecimal).
"""
import sys

TRAZA = "salida/traza_guardia_lean.txt"
fallas = 0


def revisar(bien, texto):
    global fallas
    print(("   BIEN: " if bien else "   FALLO: ") + texto)
    if not bien:
        fallas += 1


class Marcas:
    """Lo mas alto que se firmo. None quiere decir 'nunca firmo'."""

    origen = None
    destino = None
    turno = None


def se_firma_el_voto(m, origen, destino):
    # Un origen en su destino o mas alla no vale, salvo el voto del arranque.
    if origen >= destino and origen != 0:
        return False
    if m.destino is None:
        return True
    return destino > m.destino and origen >= m.origen


def se_firma_el_bloque(m, turno):
    return m.turno is None or turno > m.turno


def anotar_voto(m, origen, destino):
    m.origen = origen if m.origen is None else max(m.origen, origen)
    m.destino = destino if m.destino is None else max(m.destino, destino)


def anotar_bloque(m, turno):
    m.turno = turno if m.turno is None else max(m.turno, turno)


# 1. La regla, otra vez.
m = Marcas()
tics = 0
distintos = []
votos = []    # (origen, destino) de cada voto que el circuito mando firmar
turnos = []   # turno de cada bloque que el circuito mando firmar
for linea in open(TRAZA):
    c = linea.split()
    pide_voto, pide_bloque = c[0] == "1", c[3] == "1"
    origen, destino, turno = int(c[1], 16), int(c[2], 16), int(c[4], 16)
    circuito = (c[5] == "1", c[6] == "1")
    # Las dos decisiones miran las marcas de antes del tic.
    python = (pide_voto and se_firma_el_voto(m, origen, destino),
              pide_bloque and se_firma_el_bloque(m, turno))
    if python != circuito:
        distintos.append(tics)
    if python[0]:
        anotar_voto(m, origen, destino)
    if python[1]:
        anotar_bloque(m, turno)
    if circuito[0]:
        votos.append((origen, destino))
    if circuito[1]:
        turnos.append(turno)
    tics += 1

print(" 1. La regla, escrita de nuevo en Python")
print("   tics leidos de la traza: %d" % tics)
revisar(tics > 0 and not distintos,
        "Python decide lo mismo que el circuito en los %d tics." % tics)
if distintos:
    print("   tics distintos: %s" % distintos[:20])

# 2. Lo firmado, de a pares, contra las dos faltas.
dobles = 0
rodeos = 0
for i in range(len(votos)):
    o1, d1 = votos[i]
    for j in range(i + 1, len(votos)):
        o2, d2 = votos[j]
        if d1 == d2:
            dobles += 1
        if (o1 < o2 and d2 < d1) or (o2 < o1 and d1 < d2):
            rodeos += 1
pares_votos = len(votos) * (len(votos) - 1) // 2
pares_bloques = len(turnos) * (len(turnos) - 1) // 2
print(" 2. Lo que el circuito mando firmar, mirado de a pares")
print("   votos firmados: %d (%d pares)   bloques firmados: %d (%d pares)"
      % (len(votos), pares_votos, len(turnos), pares_bloques))
revisar(len(votos) > 1 and dobles == 0,
        "ningun par de votos tiene el mismo destino (voto doble).")
revisar(len(votos) > 1 and rodeos == 0,
        "ningun voto rodea a otro.")
revisar(len(turnos) > 1 and len(set(turnos)) == len(turnos),
        "ningun turno de bloque se repite.")

print("RESULTADO: " + ("BIEN" if fallas == 0 else "FALLO (%d)" % fallas))
sys.exit(1 if fallas else 0)
