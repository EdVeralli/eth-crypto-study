"""Una segunda opinion sobre los filtros, con una herramienta que no es Lean
ni lambda-hdl: la cuenta hecha otra vez, en Python.

Lee salida/traza_filtro_lean.txt, que escribio Lean: la lectura que entro en
cada tic y lo que saco cada filtro simulado. Cada linea, en decimal:
  entra  simple  en_etapas  roto

Hace dos cosas por su cuenta:

  1. Vuelve a calcular lo que tiene que salir. La del medio la saca
     ordenando las tres lecturas (sorted), que no es como la calcula el
     circuito (el circuito compara de a dos).
  2. Busca las lecturas "sueltas": las que estan lejos de las otras dos de
     su ventana, que entre si estan cerca. Y mira que ninguna haya salido
     por los filtros buenos.
"""
import sys

TRAZA = "salida/traza_filtro_lean.txt"
CERCA = 2    # dos lecturas estan "cerca" si difieren en 2 o menos
LEJOS = 20   # y una esta "lejos" si difiere en mas de 20 de las otras dos
fallas = 0


def revisar(bien, texto):
    global fallas
    print(("   BIEN: " if bien else "   FALLO: ") + texto)
    if not bien:
        fallas += 1


entra, simple, etapas, roto = [], [], [], []
with open(TRAZA) as f:
    for linea in f:
        e, s, p, r = (int(x) for x in linea.split())
        entra.append(e)
        simple.append(s)
        etapas.append(p)
        roto.append(r)
tics = len(entra)
print(" Leidos %d tics de %s" % (tics, TRAZA))


def lectura(k):
    """La lectura del tic k. Antes del primer tic, los registros valen 0."""
    return entra[k] if k >= 0 else 0


def del_medio(k):
    """La del medio de las lecturas de los tics k, k+1 y k+2."""
    return sorted([lectura(k), lectura(k + 1), lectura(k + 2)])[1]


# 1. La cuenta, otra vez.
print(" 1. La cuenta hecha de nuevo, ordenando las tres lecturas")
# Hasta que les llega algo, los filtros sacan lo que hay al encender: 0.
revisar(simple[:2] == [0, 0] and etapas[:4] == [0, 0, 0, 0] and roto[:5] == [0] * 5,
        "al arrancar sacan 0, lo que hay al encender: el simple en sus 2 "
        "primeros tics, el de etapas en sus 4 primeros y el roto en sus 5 "
        "primeros.")
revisar(all(simple[t] == del_medio(t - 4) for t in range(2, tics)),
        "filtro simple: despues, en cada tic saca la del medio de las "
        "lecturas de 4, 3 y 2 tics antes (las que todavia no entraron "
        "cuentan como 0).")
revisar(all(etapas[t] == del_medio(t - 6) for t in range(4, tics)),
        "filtro en etapas: la del medio de las lecturas de 6, 5 y 4 tics "
        "antes.")
revisar(all(etapas[t] == simple[t - 2] for t in range(2, tics)),
        "filtro en etapas: lo mismo que el simple, 2 tics despues.")
revisar(all(roto[t] == lectura(t - 5) for t in range(5, tics)),
        "filtro roto: la lectura de 5 tics antes, tal cual (no filtra).")

# 2. Las lecturas sueltas.
print(" 2. Las lecturas sueltas: lejos de las otras dos de su ventana")
ventanas = 0
salieron_simple = 0
salieron_etapas = 0
for k in range(tics - 2):
    v = [entra[k], entra[k + 1], entra[k + 2]]
    for i in range(3):
        otras = [v[j] for j in range(3) if j != i]
        if abs(otras[0] - otras[1]) <= CERCA and all(abs(v[i] - o) > LEJOS for o in otras):
            ventanas += 1
            # Esta ventana sale por el simple en el tic k+4 y por el de
            # etapas en el tic k+6.
            if k + 4 < tics and simple[k + 4] == v[i]:
                salieron_simple += 1
            if k + 6 < tics and etapas[k + 6] == v[i]:
                salieron_etapas += 1
sueltas_por_el_roto = 0
for t in range(5, tics):
    k = t - 5
    if 1 <= k < tics - 1:
        antes, esta, despues = entra[k - 1], entra[k], entra[k + 1]
        if abs(antes - despues) <= CERCA and abs(esta - antes) > LEJOS \
                and abs(esta - despues) > LEJOS and roto[t] == esta:
            sueltas_por_el_roto += 1
print("   ventanas con dos lecturas cerca (a %d o menos) y una lejos (a mas "
      "de %d): %d" % (CERCA, LEJOS, ventanas))
revisar(ventanas > 100 and salieron_simple == 0,
        "por el filtro simple no salio la lectura lejana en ninguna.")
revisar(ventanas > 100 and salieron_etapas == 0,
        "por el filtro en etapas, tampoco.")
revisar(sueltas_por_el_roto > 30,
        "(control) por el filtro roto salieron %d lecturas sueltas."
        % sueltas_por_el_roto)

print("RESULTADO: " + ("BIEN" if fallas == 0 else "FALLO (%d)" % fallas))
sys.exit(1 if fallas else 0)
