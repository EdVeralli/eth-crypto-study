# Una guardia contra la doble firma hecha con lambda-hdl

**Para qué sirve esto:** mostrar un caso donde lo que se gana con
[`lambda-hdl`](https://github.com/lambdaclass/lambda-hdl) es **seguridad**.
El ejemplo sale de ethlambda: la regla que impide que un validador firme dos
cosas que se contradigan. Acá esa regla está hecha circuito, para ponerla
delante de la llave, y está **demostrado** que el circuito la cumple.

En Ethereum, un validador que firma dos mensajes que se contradicen recibe
una multa y queda afuera de la red. Puede pasar sin mala intención, por un
error del programa. La defensa es una regla corta: anotar lo más alto que se
firmó y negarse a firmar lo que no avance. ethlambda la tiene escrita en
Rust. Acá es un circuito chico, con 194 bits de memoria, que a cada pedido de
firma contesta "firmar" o "no firmar".

Se responden cuatro preguntas:

1. ¿Puede el circuito mandar a firmar dos cosas que se contradigan?
   **Demostrado que no**: nunca, para cualquier tira de pedidos, de cualquier
   largo y con cualquier número de 64 bits.
2. ¿Rechaza de más? **Demostrado que no**: firma exactamente lo que está bien
   formado y avanza respecto de todo lo que ya firmó. Sin esto, lo anterior
   lo cumpliría también una guardia que no firma nunca nada.
3. ¿Es la regla de ethlambda? Los casos con que ethlambda prueba su regla dan
   lo mismo acá. Están como **teoremas**, sobre la regla y sobre el circuito.
4. ¿Y el Verilog, que es lo que se fabricaría? Herramientas que no son Lean
   **demuestran** que contesta siempre lo mismo que un Verilog escrito a
   mano, y que ese nunca manda firmar dos cosas que se contradigan.

Después se simula y se llega a la lista de piezas que ocuparía en un chip.

**El beneficio que muestra es seguridad.** Velocidad y consumo no se
midieron. Más abajo está por qué: [Qué se gana](#qué-se-gana-seguridad).

**Sirve también para revisar lambda-hdl.** lambda-hdl no trae nada de
validadores ni de firmas: la guardia es nuestra, escrita con las piezas del
lenguaje. Lo nuevo respecto de las otras demos:

- números de 64 bits, comparados sin signo;
- una propiedad que habla de dos momentos distintos ("nunca dos firmas que
  se contradigan");
- el modo en que Z3 busca por su cuenta la razón de que algo valga siempre
  (`emitCHC`);
- el comparador de Verilog que trae lambda-hdl (`scripts/lec.py`), usado
  también contra un Verilog que no salió de lambda-hdl.

Más abajo está anotado qué piezas del repo usamos y qué vimos al usarlas:
[Qué usamos de lambda-hdl y qué vimos al usarlo](#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo).

lambda-hdl es un lenguaje para describir circuitos digitales, escrito dentro
de Lean 4. La revisión general de la herramienta está en
[`../lambda-hdl/README.md`](../lambda-hdl/README.md). Hay otras cinco demos
aparte: una alarma de gas, en [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/),
la comunicación serie, en [`../lambda-hdl-serie/`](../lambda-hdl-serie/), el
bus I2C, en [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/), una trama WiFi, en
[`../lambda-hdl-wifi/`](../lambda-hdl-wifi/), y un filtro de ruido rehecho
para ir más rápido, en [`../lambda-hdl-filtro/`](../lambda-hdl-filtro/).

Para verlo andar hace falta solo Docker:

```bash
cd tooling/lambda-hdl-guardia
```

```bash
bash correr-en-docker.sh
```

## El problema: firmar dos cosas que se contradicen

Primero las palabras.

- Un **validador** es una computadora que participa de una
  cadena de bloques. Firma mensajes con una llave propia.
- Un **turno** (en inglés, *slot*) es un tramo corto de tiempo. En cada
  turno, a un validador le toca proponer un bloque.
- Una **época** (*epoch*) es un tramo más largo, hecho de varios turnos.
- Un **voto** (*attestation*) dice: "partiendo de la época `origen`, apoyo
  la época `destino`".

Un validador firma dos clases de mensajes: bloques y votos. Contradecirse es
que **un mismo validador** firme dos cosas que no pueden valer a la vez. Hay
tres formas, y son las tres faltas que Ethereum castiga:

| Falta | Qué es | Ejemplo |
|---|---|---|
| Bloque doble | Dos bloques distintos para el mismo turno. | Firma el bloque A para el turno 96, y también el bloque B para el turno 96. |
| Voto doble | Dos votos distintos con el mismo destino. | Firma el voto `2 -> 3`, y después otro voto distinto que también apunta a la época 3. |
| Voto que rodea a otro | Un voto que parte de antes y llega más lejos que otro ya firmado. O al revés. | Ya firmó `3 -> 4` y después firma `1 -> 5`: parte de antes (1 es menor que 3) y llega más lejos (5 es mayor que 4). |

Un voto se escribe `origen -> destino`.

El castigo se llama *slashing*: el validador pierde parte del dinero que puso
en garantía y queda afuera.

### Firma muchas veces, pero una sola vez por momento

En Ethereum un validador firma todo el tiempo: un voto en cada época y un
bloque cada vez que le toca el turno. Eso está bien, porque cada firma es de
un momento distinto. Las dos primeras faltas son firmar **dos veces para el
mismo momento**: dos bloques para el turno 96, o dos votos para la época 3.
La tercera, el voto que rodea a otro, es firmar un voto que se cruza con uno
anterior.

No hace falta mala intención. Pasa cuando el que firma no se acuerda, o no
sabe, que ya firmó. Dos historias:

- **El reinicio.** Le toca el turno 96. El programa arma el bloque A, lo
  firma y lo manda. La máquina se cuelga y se reinicia. El programa vuelve,
  ve que sigue siendo el turno 96 y no se acuerda de nada. Arma otro bloque,
  el B, que sale un poco distinto, y lo firma. Para el programa, firmó una
  sola vez. Para la red hay dos bloques del turno 96 firmados con la misma
  llave.
- **Las dos copias.** La misma llave está en dos máquinas, la principal y
  una de respaldo, y quedaron las dos prendidas. En el turno 96 cada una
  arma su bloque y lo firma. Cada máquina firmó una sola vez. Juntas,
  firmaron dos.

También alcanza con un error del programa.

Por eso la defensa es, en el fondo, una memoria: acordarse de lo último que
se firmó con esa llave y negarse a firmar lo que no avance.

## La regla

La norma EIP-3076 trata de cómo evitar esas faltas. La protección de
ethlambda sigue su variante mínima, y es la que se usa acá. De cada llave se
guardan tres números, las **marcas**:

- el turno más alto en que firmó un bloque;
- el origen más alto de los votos que firmó;
- el destino más alto de los votos que firmó.

Y se revisa cada pedido contra las marcas:

- **Un bloque** se firma solo si su turno es **mayor** que el más alto
  firmado.
- **Un voto** se firma solo si su destino es **mayor** que el más alto
  firmado y su origen **no es menor** que el más alto firmado.
- Un voto con el origen en su destino o más allá no se firma nunca. La única
  excepción es el voto del arranque, que va de la época 0 a la 0.
- El orden es: revisar, anotar y recién después firmar. Un rechazo no anota
  nada.

Por qué alcanza: si los destinos firmados siempre suben, no hay dos iguales.
Y si además los orígenes nunca bajan, ningún voto rodea a otro.

**La regla es más estricta que las faltas.** Rechaza cosas que no son falta.
Dos ejemplos: repetir exactamente el mismo voto, y un voto viejo que llega
tarde aunque no contradiga a ninguno. Hay dos razones. La regla mira solo los
números, no el contenido: no puede saber si dos bloques del turno 96 son el
mismo o son distintos. Y recuerda solo tres números, no todo lo firmado.
ethlambda eligió lo mismo.

La regla se leyó en ethlambda, en el archivo
`crates/validator/src/slashing_protection/mod.rs` (commit `0fa4bbf`, 29 dic
2026). Está vuelta a escribir en Lean, a mano, función por función:
[`Guardia/Regla.lean`](Guardia/Regla.lean). No es una traducción automática.
Por eso se repiten acá, como teoremas, los casos con que ese archivo prueba
la regla.

## El aparato

```text
  PEDIDOS DE FIRMA            +-------------+
  voto:   origen, destino --> |   GUARDIA   | --> firmar el voto:   sí / no
  bloque: turno           --> |  (194 bits  | --> firmar el bloque: sí / no
                              | de memoria) |
                              +-------------+
  La llave firma solo lo que la guardia deja pasar.
```

Un **tic** es un golpe del reloj del circuito. La guardia contesta en el
mismo tic en que le llega el pedido. En el tic siguiente ya lo tiene anotado.

| Señal | Tamaño | Qué es |
|---|---|---|
| `pide_voto` (entrada) | 1 bit | Piden firmar un voto. |
| `origen`, `destino` (entradas) | 64 bits cada una | Las dos épocas del voto. |
| `pide_bloque` (entrada) | 1 bit | Piden firmar un bloque. |
| `turno` (entrada) | 64 bits | El turno del bloque. |
| `firmar_voto` (salida) | 1 bit | La guardia deja firmar el voto. |
| `firmar_bloque` (salida) | 1 bit | La guardia deja firmar el bloque. |

En un mismo tic pueden venir un voto y un bloque. Van por marcas separadas:
uno no frena al otro.

La memoria son cinco registros:

| Registro | Tamaño | Qué guarda |
|---|---|---|
| `firmo_voto` | 1 bit | Si ya firmó algún voto. |
| `origen_firmado` | 64 bits | El origen más alto firmado. |
| `destino_firmado` | 64 bits | El destino más alto firmado. |
| `firmo_bloque` | 1 bit | Si ya firmó algún bloque. |
| `turno_firmado` | 64 bits | El turno más alto firmado. |

En total, 194 bits. El circuito son esos cinco registros y dos reglas:
"cuando se firma un voto, anotarlo" y "cuando se firma un bloque, anotarlo".
Está en [`Guardia/Circuito.lean`](Guardia/Circuito.lean).

Tiene dos diferencias con la regla de ethlambda. Las dos están demostradas:

- **"Nunca firmó" es un bit aparte.** No se escribe con un cero, porque el
  turno 0 y la época 0 existen y se pueden firmar una vez.
- **Al anotar, copia lo nuevo.** ethlambda guarda "el más alto entre la marca
  y lo nuevo". Acá se copia lo nuevo y nada más: si pasó la revisión, ya es
  el más alto (teoremas `conVoto_firmado` y `conBloque_firmado`). Así ocupa
  menos piezas.

## Por qué no aparecen la llave ni la firma

lambda-hdl describe la parte **lógica** de un circuito. Acá está la decisión
de dejar firmar o no. Quedan afuera tres cosas:

- **La firma.** Firmar de verdad es otra cuenta, mucho más grande. No está
  modelada.
- **La conexión con la llave.** La idea es que la guardia y la llave vivan
  juntas, aparte del programa del validador, y que no se pueda firmar sin
  pasar por la guardia. Así, si el programa se equivoca, lo peor que puede
  pedir es algo que la guardia rechaza. Esa conexión no está armada: es lo
  que habría que construir alrededor.
- **La memoria que no se borra.** Las marcas viven en registros comunes. Si
  se corta la luz o alguien aprieta `reset`, se borran. Un aparato de verdad
  las guarda en una memoria que no se borra, y esa parte no se diseña con
  lambda-hdl.

La lista completa está al final: [Lo que esta demo no es](#lo-que-esta-demo-no-es).

## Lo que ethlambda ya tiene

ethlambda ya tiene esta protección, escrita en Rust. **Esta demo no la
reemplaza.** Muestra cómo se llevaría esa regla a un circuito, con la
demostración incluida.

Lo que cubre la protección de ethlambda, según los comentarios del archivo
que leímos:

| Caso | ¿Lo cubre? | Cómo |
|---|---|---|
| Un reinicio | Sí | Antes de firmar anota en disco lo que va a firmar. Si no puede anotar, no firma. Al volver, lee lo anotado. |
| Dos programas sobre la misma carpeta de llaves | Sí | El primero deja trabada la carpeta. El segundo no arranca. |
| La misma llave copiada a otra carpeta o a otra máquina | No | No puede ver lo que firma una copia en otro lado. |

El último caso tampoco lo cubre esta guardia: una regla que vive en un solo
lugar no puede saber lo que firma una copia en otro.

La protección de ethlambda tiene además cosas que acá no están: guarda las
marcas en disco, lleva muchas llaves y puede pasarle su historial a otro
programa, en el formato de EIP-3076.

Lo que suma esta demo está en la sección que sigue.

## Qué se gana: seguridad

- **Seguridad: sí, y es lo que se muestra.**
  - La regla no está probada con ejemplos: está **demostrada**, para
    cualquier pedido y para siempre. En el archivo de ethlambda que leímos,
    la regla viene con pruebas de casos. Acá esos casos están, y además el
    teorema general.
  - La demostración llega hasta el circuito. Y herramientas de afuera llegan
    hasta el Verilog.
  - Lo que hay que revisar es poco: cinco registros, dos reglas y 920 piezas
    de un chip chico. No hay sistema operativo ni otro programa adentro.
  - En ethlambda la regla es parte del programa del validador. Hecha
    circuito y puesta junto a la llave, un error de ese programa no la puede
    saltear. Esa unión con la llave no está armada: es la idea, no lo que
    muestra la demo.
- **Velocidad: no se midió.** La respuesta sale en el mismo tic, pero no
  medimos cuánto puede durar un tic. Tampoco se puede comparar con ethlambda.
  Según los comentarios de ese archivo, allá el registro se guarda en disco y
  cada firma espera esa escritura, que lleva milisegundos. Esta guardia no
  guarda nada que sobreviva a un corte de luz: compararlas sería injusto.
- **Consumo: no se midió.** Se sabe cuántas piezas ocupa. No cuánta energía
  gasta.

Para medir la velocidad haría falta el paso que sigue al conteo de piezas:
ubicarlas en el chip. Ahí sale cuánto puede durar un tic. Para el consumo
habría que medirlo en una placa.

## Cómo correrlo

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-guardia`) con las herramientas y una
   copia de esta carpeta adentro. La primera vez tarda unos minutos. La
   imagen ocupa unos 3,9 GB según el Docker de esta Mac; el número cambia de
   una instalación de Docker a otra. Comparte casi todo con las de las demos
   serie, I2C y WiFi: si alguna de esas ya está, lo nuevo ocupa menos de
   1 MB.
2. **Corre el recorrido** dentro de un contenedor. Son 13 pasos y tarda unos
   2 minutos en esta Mac. No escribe nada en la máquina.

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante
y después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas y para qué sirve cada una. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Muestra la regla y el circuito tal como están escritos. |
| 4 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. Lista los teoremas principales. |
| 5 | Lista los axiomas de cada teorema, para ver que no haya trampa. |
| 6 | Simula: una historia de 11 tics y 2000 tics más con pedidos al azar. Prueba tres guardias rotas a propósito. Genera los archivos. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 responde 15 preguntas que arma lambda-hdl. |
| 9 | firtool e Icarus Verilog: se simula el Verilog por dos caminos y se compara con Lean. Python vuelve a aplicar la regla. |
| 10 | El comparador de lambda-hdl demuestra que el Verilog generado contesta siempre lo mismo que uno escrito a mano. |
| 11 | Yosys y Z3 demuestran, sobre el Verilog escrito a mano, que nunca firma dos cosas que se contradigan. |
| 12 | Yosys cuenta cuántas piezas ocuparía en un chip. |
| 13 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un tramo de muestra, tal como sale (30 dic 2026; los segundos cambian un poco
de una corrida a otra):

```text
 $ python3 -I .lake/packages/lambda-hdl/scripts/lec.py GuardiaFirma /tmp/regla_a_mano.sv salida/GuardiaFirma.sv --workdir /tmp/lec
   | [LEC PROVED] GuardiaFirma: regla_a_mano.sv == GuardiaFirma.sv (unbounded; reset at cycle 0, then all inputs free)
   [tardo 2 s]
   BIEN: se esperaba 'PROVED'. El Verilog generado contesta siempre lo mismo que el escrito a
         mano: despues de un reset, con cualquier entrada, para siempre.

 -- b) Control: una copia del generado con un error a proposito --
 Se cambia un '<' por '<=' en la comparacion del destino. Es el error de
 aceptar un voto con el mismo destino que el ya firmado.

 $ sed 's/((destino_firmado) < (destino))/((destino_firmado) <= (destino))/g' salida/GuardiaFirma.sv > /tmp/GuardiaMutada.sv
   | renglones cambiados: 2
   | antes:   ((destino_firmado) < (destino))
   | despues: ((destino_firmado) <= (destino))

 $ python3 -I .lake/packages/lambda-hdl/scripts/lec.py GuardiaFirma /tmp/regla_a_mano.sv /tmp/GuardiaMutada.sv --workdir /tmp/lec
   | [LEC FAIL] GuardiaFirma: regla_a_mano.sv vs GuardiaMutada.sv: counterexample at cycle 2 (log: /tmp/lec/GuardiaFirma__GuardiaMutada.abc.log)
   [tardo 2 s]
   BIEN: se esperaba 'FAIL'. El comparador nota el cambio: encuentra un caso donde contestan
         distinto, a pocos tics del reset ('counterexample').
```

Y la última línea:

```text
 RESULTADO FINAL: TODO BIEN. Ningun paso fallo.
```

Probado solo en esta Mac (Intel). La imagen es para `linux/amd64`; en una Mac
con chip Apple corre por emulación. Ahí no lo probamos. La receta de la
imagen es la misma que la de la demo de la trama WiFi
([`../lambda-hdl-wifi/`](../lambda-hdl-wifi/)), hasta el punto en que se
copia esta carpeta. Esa sí se armó y corrió bien en una M3: lo cuenta su
README.

Sin Docker se puede correr solo la parte de Lean, con
[elan](https://github.com/leanprover/elan) instalado: `bash correr.sh`.

## Las herramientas, una por una

| Herramienta | Qué es | Para qué se usa acá |
|---|---|---|
| **Lean** | Un lenguaje de programación que además revisa demostraciones. | Ahí están escritos la regla, el circuito y sus teoremas. Compilar es revisar las demostraciones. También corre la simulación. |
| **Z3** | Un demostrador automático. | Se le pregunta "¿existe algún caso donde firme dos cosas que se contradigan?". Deja las entradas libres y busca entre todas las combinaciones. Es una segunda opinión, aparte de Lean. |
| **Verilog** | El formato en que se entregan los circuitos digitales. No es una herramienta: es un archivo de texto. | lambda-hdl lo genera a partir del circuito. Es lo que leen las herramientas de fabricación. |
| **firtool** | Un traductor de circuitos, del proyecto CIRCT. | Genera el Verilog por un segundo camino, para comparar. |
| **Icarus Verilog** | Un simulador de Verilog. | Hace andar el Verilog como si fuera el chip, con los mismos pedidos, y se compara con lo que dio Lean. |
| **Yosys** | Un programa de código abierto que lee Verilog. | Tres trabajos: armar la comparación de dos Verilog, pasarle un Verilog a Z3 (con `yosys-smtbmc`, que viene con él) y traducir el Verilog a las piezas de un chip. |
| **ABC** | Un demostrador para circuitos. Viene con Yosys. | Demuestra que dos Verilog contestan siempre lo mismo. |
| **El comparador de lambda-hdl** (`scripts/lec.py`) | Un guion de lambda-hdl que usa Yosys y ABC. | Arma un circuito "comparador" con los dos Verilog adentro y demuestra que nunca contestan distinto. |
| **Python** | Un lenguaje de programación. | Vuelve a aplicar la regla, escrita de nuevo con números enteros comunes. No sabe nada de Lean ni de lambda-hdl. |

En la imagen hay **dos Z3**. El que se usa es el 5.4.1, la versión que fija
lambda-hdl. El otro es el 4.8.12, el que trae Debian: está porque la imagen
comparte casi todo con la de la demo serie, que lo usa para una comparación.
Acá no se usa.

## Qué se ve al correrlo

El programa le hace pedidos a la guardia durante 11 tics. Los números son
los de las pruebas de ethlambda. Salida real (30 dic 2026):

```text
== G3. Simulacion en Lean (runDesign): una historia de 11 tics ==
  Un voto se escribe 'origen -> destino' (son epocas). Un bloque lleva su
  turno. La guardia contesta en el mismo tic.

    tic  le piden                   contesta        por que
      0  voto 2 -> 3                FIRMAR          primer voto
      1  voto 2 -> 3                no firmar       mismo destino: seria un voto doble
      2  voto 3 -> 4                FIRMAR          avanza
      3  voto 1 -> 5                no firmar       el origen retrocede: rodearia al anterior
      4  voto 3 -> 5                FIRMAR          avanza (el rechazo no habia anotado nada)
      5  voto 7 -> 6                no firmar       el origen esta despues del destino
      6  bloque 96                  FIRMAR          primer bloque
      7  bloque 96                  no firmar       mismo turno: seria un bloque doble
      8  bloque 128                 FIRMAR          avanza
      9  bloque 100                 no firmar       el turno retrocede
     10  voto 5 -> 6 y bloque 129   FIRMAR los dos  voto y bloque juntos: marcas separadas

  Al final queda anotado: voto 5 -> 6; bloque 129
  bien: contesto lo esperado en los 11 tics (la lista esta escrita a mano)
  bien: el circuito y la regla de Lean puro contestan lo mismo
```

Qué mirar:

- **Tics 0 y 1:** el mismo voto dos veces. El primero se firma, el segundo
  no.
- **Tic 3:** el voto `1 -> 5` parte de antes que el `3 -> 4` ya firmado y
  llega más lejos. Lo rodearía. No se firma.
- **Tic 4:** el rechazo del tic 3 no anotó nada. Por eso `3 -> 5` se firma.
- **Tic 10:** un voto y un bloque en el mismo tic. Se firman los dos.

Después vienen **2000 tics más, con pedidos al azar**. Los pedidos se arman
cerca de las marcas, que es donde una guardia se puede equivocar: repetir lo
firmado, retroceder uno, avanzar uno. En total son 2011 tics:

```text
    votos pedidos     1277   firmados  285   rechazados  992
        por origen despues del destino   494
        por destino que no avanza        335
        por origen que retrocede         163
    bloques pedidos    989   firmados  413   rechazados  576
```

Sobre esa corrida se revisa todo lo que la guardia mandó firmar, **de a
pares y sin usar la regla**: 40470 pares de votos y 85078 pares de bloques.
Ninguno se contradice. Desde el tic 711 los números tienen el bit más alto en
1: si alguna comparación se hiciera con signo, ahí se notaría.

Y se hace lo mismo con **tres guardias rotas a propósito**. La revisión de a
pares las descubre:

| Guardia rota | Qué le falta | Pares en falta en los 2011 tics |
|---|---|---|
| `RotaMismoDestino` | Acepta un voto con el mismo destino que el ya firmado. | 84 pares de votos |
| `RotaSinOrigen` | No mira si el origen retrocede. | 2822 pares de votos |
| `RotaMismoTurno` | Acepta un bloque del mismo turno que el ya firmado. | 257 pares de bloques |

## Qué queda demostrado

La prueba va en tres eslabones:

1. **La regla cumple lo que queremos.** Sobre las funciones comunes de Lean
   se demuestra que lo firmado siempre avanza y que por eso nunca se
   contradice ([`Guardia/TeoremasRegla.lean`](Guardia/TeoremasRegla.lean)).
2. **El circuito hace lo que dice la regla**, tic por tic: deja anotado lo
   mismo y contesta lo mismo
   ([`Guardia/TeoremasCircuito.lean`](Guardia/TeoremasCircuito.lean)).
3. **Por lo tanto el circuito cumple.** Los teoremas finales hablan de las
   salidas `firmar_voto` y `firmar_bloque` del circuito.

Todo vale para cualquier tira de pedidos, de cualquier largo, con cualquier
número de 64 bits. No son casos de prueba.

| Teorema | Qué dice |
|---|---|
| `paso` | Un tic del circuito es exactamente un tic de la regla: deja anotado lo mismo y las dos salidas contestan lo mismo. |
| `registro_tras` | Después de `n` tics, el circuito tiene anotado lo que dice la regla. |
| `los_votos_firmados_avanzan` | De dos votos que el circuito mandó firmar, el de después apunta a un destino mayor y no parte de un origen menor. |
| `nunca_firma_dos_votos_que_se_contradigan` | El circuito nunca manda firmar dos votos con el mismo destino, ni uno que rodee a otro. |
| `nunca_firma_dos_bloques_del_mismo_turno` | Ni dos bloques del mismo turno. |
| `firma_el_voto_sii` | No rechaza de más. Manda firmar un voto si y solo si se lo piden, está bien formado y avanza respecto de todos los que ya mandó firmar. |
| `firma_el_bloque_sii` | Lo mismo para los bloques. |
| `un_rechazo_no_anota` | Si en un tic no manda firmar nada, las marcas quedan como estaban. |
| `el_registro_queda_sano`, `la_afirmacion_vale_siempre` | El origen anotado nunca queda después del destino anotado. Es la afirmación que el circuito declara con `assertProp`. |
| `conVoto_firmado`, `conBloque_firmado` | Al anotar, copiar lo nuevo da lo mismo que guardar el más alto. |
| `el_testigo_no_toca_la_guardia`, `la_copia_lleva_la_misma_guardia` | La copia que se le da a Z3 lleva la misma guardia, y el testigo no escribe sus registros. |
| `respuestas_eq_contestar` | Simular el circuito con cualquier lista de pedidos da lo que contesta la regla. |
| `runDesign_eq_outN`, `simulacion_eq` | Lo que da el simulador de lambda-hdl son las salidas de las que hablan los teoremas. |

**Los casos con números** están en
[`Guardia/Ejemplos.lean`](Guardia/Ejemplos.lean). Cada uno está dos veces:
sobre la regla y sobre el circuito simulado.

- Los de ethlambda, con sus mismos números: el primer voto se firma; un voto
  que avanza se firma; repetir el destino se rechaza; un destino que
  retrocede se rechaza; un origen que retrocede se rechaza; un origen después
  del destino se rechaza; un rechazo no mueve las marcas; el mismo turno dos
  veces se rechaza; un turno que retrocede se rechaza; el turno 0 se firma
  una sola vez; un bloque no frena un voto. Quedan afuera dos de sus pruebas,
  porque necesitan más de una llave y esta guardia cuida una sola.
- Propios: el voto del arranque (de 0 a 0) se firma una sola vez; un origen
  igual al destino se rechaza; los números con el bit más alto en 1 se
  comparan sin signo. Y dos más, solo sobre el circuito: un voto y un bloque
  en el mismo tic, y lo que pasa al llegar al número más grande.
- Un límite de la regla, dicho como teorema: con la marca en el número más
  grande de 64 bits, esa llave no firma nunca más
  (`con_el_destino_en_el_tope_no_firma_mas_votos`,
  `con_el_turno_en_el_tope_no_firma_mas_bloques`).

**Los axiomas.** [`Auditoria.lean`](Auditoria.lean) lista de qué axiomas
depende cada uno de los 48 teoremas principales. Aparecen solo los tres de
siempre de Lean (`propext`, `Classical.choice`, `Quot.sound`) o menos. No
aparece `sorryAx` (una prueba sin terminar) ni `Lean.ofReduceBool` (confiar
en el compilador en lugar del núcleo). Hay además 28 lemas de apoyo.
Revisados aparte, dependen de los mismos axiomas.

**Hasta dónde llega.** Estos teoremas hablan del circuito tal como lo
entiende Lean, encendido desde cero y sin `reset` en el medio. Que el Verilog
generado haga lo mismo no está demostrado en Lean. Para eso está la sección
que sigue.

## Qué se comprueba con las otras herramientas

Nada de esto es una demostración en Lean. Pero no todo son casos: Z3 y ABC
revisan todas las entradas posibles.

### Lo que demuestran herramientas de afuera

**Z3, con las preguntas que arma lambda-hdl.** Son quince. `unsat` quiere
decir "no existe ningún caso"; `sat`, "encontré uno".

| Pregunta | Respuesta | Qué significa |
|---|---|---|
| `GuardiaFirma_bmc` | `unsat` | En 8 tics desde el encendido, el origen anotado nunca queda después del destino anotado. |
| `GuardiaFirma_induccion` | `unsat` | Si eso vale en un tic, vale en el siguiente: vale para siempre. |
| `GuardiaFirma_otro_voto` | `sat` | La guardia llega a firmar un segundo voto: no es que no firme nunca. |
| `GuardiaFirma_otro_bloque` | `sat` | Y un segundo bloque. |
| `GuardiaConTestigo_bmc` | `unsat` | En 8 tics, nunca firma algo que contradiga a lo que recuerda el testigo. |
| `GuardiaConTestigo_induccion` | `unsat` | Paso de inducción. Con la anterior: nunca firma dos votos que se contradigan ni dos bloques del mismo turno. |
| `GuardiaConTestigo_otro_voto` | `sat` | Llega a firmar un voto teniendo otro recordado: lo anterior no vale "de vacío". |
| `GuardiaConTestigo_otro_bloque` | `sat` | Lo mismo con los bloques. |
| `GuardiaSinAyudas_induccion` | `sat` | Sin las dos afirmaciones de ayuda, la inducción no alcanza. Ver abajo. |
| `RotaMismoDestino_bmc` | `sat` | **Rota a propósito.** Z3 encuentra dos votos firmados con el mismo destino. |
| `RotaSinOrigen_bmc` | `sat` | **Rota a propósito.** Z3 encuentra un voto firmado que rodea a otro. |
| `RotaMismoTurno_bmc` | `sat` | **Rota a propósito.** Z3 encuentra dos bloques firmados del mismo turno. |
| `GuardiaFirma_chc` | `sat` (acá es lo bueno) | Z3 encuentra por su cuenta la razón: el origen anotado nunca queda después del destino. |
| `GuardiaConTestigo_chc` | `sat` (acá es lo bueno) | Lo mismo para "nunca dos firmas que se contradigan", con las dos ayudas puestas. |
| `RotaMismoDestino_chc` | `unsat` (acá es lo malo) | **Rota a propósito.** También por este camino encuentra el error. |

**El testigo.** Las afirmaciones de lambda-hdl hablan de un solo tic, y
"nunca dos firmas que se contradigan" habla de dos momentos. Para poder
preguntárselo a Z3 se arma una copia de la guardia con un **testigo**:
registros de más que se acuerdan de un voto y de un bloque ya firmados. Cuál
recuerdan lo decide una entrada libre, `recordar`, que Z3 maneja como quiere:
así prueba con todos. El testigo no toca la guardia; lo revisa Lean.

**Las dos ayudas.** El paso de inducción arranca de un contenido cualquiera
de los registros, también de uno que nunca puede darse. Para descartarlos
hacen falta dos afirmaciones de más: "lo que recuerda el testigo está
cubierto por las marcas". Sin ellas, Z3 encuentra un caso
(`GuardiaSinAyudas_induccion`). No es un error de la guardia.

**Las tres últimas preguntas van al revés.** Las arma otro generador
(`emitCHC`), que le pide a Z3 que busque por su cuenta una razón que valga
para siempre. Ahí `sat` quiere decir "la encontré: el circuito cumple".

**El comparador de lambda-hdl: el Verilog generado contra uno escrito a
mano.** La regla está escrita otra vez, directo en Verilog y sin lambda-hdl:
[`herramientas/regla_a_mano.sv`](herramientas/regla_a_mano.sv). El comparador
arma un circuito con los dos Verilog adentro y una salida que se enciende si
alguna vez contestan distinto. ABC demuestra que esa salida no se enciende
nunca: después de un tic de `reset`, con cualquier entrada en cada tic, para
siempre.

| Comparación | Resultado |
|---|---|
| El escrito a mano contra el generado | `[LEC PROVED]`: contestan siempre lo mismo. |
| El escrito a mano contra una copia del generado con un `<` cambiado por `<=` | `[LEC FAIL]`: encuentra un caso donde contestan distinto. |
| El generado contra el que sale por firtool | `[LEC PROVED]`. |

La tercera es la comparación que lambda-hdl hace en su propio repo, con sus
diseños. Las dos primeras son nuevas: se compara contra algo que no salió de
lambda-hdl.

**Yosys y Z3, sobre el Verilog escrito a mano.** Ese archivo trae al final
un bloque con el mismo testigo y las mismas afirmaciones, que solo se lee
para esta prueba. Yosys le arma las preguntas a Z3:

| Prueba | Resultado |
|---|---|
| Desde el encendido, 5 tics | `PASSED`: no se rompe ninguna afirmación. |
| El paso de inducción | `PASSED`: si valen en un tic, valen en el siguiente. Con la anterior, valen para siempre. |
| Con `>` cambiado por `>=` en el destino | `FAILED`: Z3 encuentra dos votos firmados con el mismo destino. |
| Sin la comparación del origen | `FAILED`: Z3 encuentra un voto firmado que rodea a otro. |

**Las dos cosas juntas.** El Verilog generado contesta siempre lo mismo que
el escrito a mano, y el escrito a mano nunca manda firmar dos cosas que se
contradigan. Por lo tanto el Verilog generado tampoco. Es una demostración
hecha entera con herramientas de afuera, sin Lean. Tiene dos límites:

- Vale entre un `reset` y el siguiente. Un `reset` borra las marcas, y
  después la guardia no se acuerda de nada.
- Cubre "nunca dos firmas que se contradigan". Que no rechace de más está
  demostrado en Lean y comprobado con casos, pero no por este camino.

Así, lo principal está demostrado tres veces, por caminos distintos: Lean
sobre el circuito, Z3 sobre las preguntas que arma lambda-hdl, y Yosys con Z3
sobre el Verilog.

### Lo que se comprueba con casos

- **Simulación del Verilog.** Icarus Verilog hace andar el Verilog directo y
  el que sale por firtool con las mismas entradas que usó Lean. Los dos
  contestan igual que Lean en los 2011 tics. Firman 285 votos y 413 bloques.
- **La regla, otra vez, en Python.**
  [`herramientas/regla_con_python.py`](herramientas/regla_con_python.py)
  vuelve a decidir cada pedido con la regla escrita de nuevo. Coincide con
  el circuito en los 2011 tics. Después mira de a pares lo firmado: ningún
  voto doble, ningún voto que rodee a otro, ningún turno repetido.
- **firtool acepta el FIRRTL** que genera lambda-hdl.

### Cuántas piezas ocupa

Yosys traduce el Verilog a las piezas de un chip programable chico, un iCE40
de Lattice:

| Pieza | Qué es | El generado | El escrito a mano |
|---|---|---|---|
| `SB_DFFESR` | Un flip-flop: guarda un bit. | 194 | 194 |
| `SB_LUT4` | Una compuerta programable de hasta 4 entradas. | 470 | 525 |
| `SB_CARRY` | Una ayuda para comparar números largos. | 256 | 256 |
| Total | | **920** | 975 |

Los 194 flip-flops son los 194 bits de memoria. El escrito a mano ocupa 55
piezas más porque guarda "el más alto", como ethlambda, en vez de copiar lo
nuevo. Las dos versiones contestan siempre lo mismo, pero Yosys no descubre
solo ese ahorro. Sale de un teorema.

Es solo el conteo de piezas. No se hizo el paso siguiente (ubicarlas en el
chip y armar el archivo que se graba) ni se midió velocidad o consumo.

## Roto a propósito: falla cuando tiene que fallar

Un recorrido que siempre dice "todo bien" no sirve. Lo probamos rompiendo
cosas a propósito (30 dic 2026), en copias aparte de esta carpeta:

- **El circuito cambiado para que acepte un destino igual al ya firmado.**
  Es un "mayor o igual" donde va un "mayor". Lean rechaza la demostración de
  que el circuito decide lo mismo que la regla (`firmar_voto_eval`, paso 4),
  y muestra las dos comparaciones que no coinciden. Sin eso no se genera
  nada, y fallan los pasos que siguen. El recorrido termina con
  `HUBO 49 FALLA(S)` y el comando da error. El único paso de después que
  sigue dando bien es el 11: trabaja sobre el Verilog escrito a mano, que no
  se tocó. Un detalle: junto con el circuito se cambió la copia de esa
  cuenta que lleva el archivo de teoremas. Si se cambia solo el circuito,
  Lean rechaza antes, en los teoremas que dicen cómo es el circuito
  (`reglas_eq` y `salidas_eq`).
- **La regla mal copiada, para que rechace solo un destino menor.** Es el
  mismo error, pero puesto en la regla. Lean rechaza el teorema que dice
  cuándo la regla firma un voto (`revisarVoto_firma`, paso 4). También
  termina con `HUBO 49 FALLA(S)`. Aparte probamos, con esa regla
  mal copiada, el caso de ethlambda "repetir el destino se rechaza": Lean
  también lo rechaza. Hubo que probarlo suelto, porque Lean se detiene en el
  primer archivo que falla.
- **Un archivo de `salida/` cambiado** (un renglón agregado a
  `GuardiaFirma.sv`). Falla solo el paso 13: `HUBO 1 FALLA(S)`.

Además, cada corrida lleva adentro diez pruebas con algo roto:

- En el paso 6, las **tres guardias rotas** simuladas: la revisión de a pares
  les encuentra firmas en falta.
- En el paso 8, Z3 tiene que encontrarles el error a esas tres, y a una de
  ellas también con `emitCHC`.
- En el paso 10, el comparador tiene que notar un `<` cambiado por `<=` en
  una copia del Verilog generado.
- En el paso 11, Yosys y Z3 tienen que encontrar el error en dos copias
  rotas del Verilog escrito a mano.

## Qué usamos de lambda-hdl y qué vimos al usarlo

Esta sección es el registro para la revisión. Todo está comprobado sobre la
revisión `f262f06` de lambda-hdl (6 dic 2026).

### Qué usamos

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| El lenguaje (`Core.Builder`): `buildModule`, `inputBit`, `inputBV`, `reg`, `whenRule`, `<==`, `output` | Escribir la guardia: 5 registros y 2 reglas. | Bien. Se lee de corrido. Las tres guardias rotas salen del mismo texto, con un `if` común de Lean (punto 10). |
| Las expresiones: `bvUlt`, `bvEq`, `litBV`, `~~~`, `&&&`, `\|\|\|` | Las comparaciones de 64 bits. | Bien. "Menor sin signo" quiere decir lo mismo en Lean, en Verilog, en FIRRTL y en las preguntas para Z3 (punto 7). |
| `assertProp` y `coverProp` | Declarar lo que nunca debe pasar y lo que tiene que poder pasar. | Bien para cosas de un solo tic. Para dos momentos hizo falta un testigo (punto 1). |
| `Check.checkDesign` | El chequeo estático de los seis módulos. | Bien. Para la guardia y su copia con testigo queda también como teorema (`pasan_el_chequeador`). |
| `Schedule.reportSchedule` | El análisis de reglas. | Bien. No marca ningún conflicto, y es cierto (punto 8). |
| La semántica de referencia: `stepModule`, `initModState`, `runDesign`, `initDesignState` | Sobre ella están hechas las demostraciones y la simulación. | Bien. Es ejecutable y a la vez se puede razonar sobre ella. El núcleo de Lean la evalúa con números de 64 bits concretos (`decide +kernel`). |
| `Streaming.stepModule_plain` y `StepCongr.env0Of` | Un tic de la guardia, que no tiene cables internos. | Bien. Sirvió tal cual con un módulo que lleva afirmaciones. |
| `Support.stepN` y `Streaming.outN` | Hablar de "el tic `n`" en los teoremas. | Bien. Falta el lema que los une con el simulador (punto 9). |
| `Backend.Verilog.emitDesign` | El Verilog de la guardia. | Bien. Simulado, coincide con Lean. Comparado, contesta siempre lo mismo que el escrito a mano. Las afirmaciones que trae no las lee Yosys (punto 6). |
| `Backend.FIRRTL.emitDesign` | El FIRRTL, para firtool. | Bien. firtool lo acepta y su Verilog contesta siempre lo mismo que el directo. |
| `Backend.SMT2`: `emitBMC`, `emitKInductionStep`, `emitCoverBMC` | Doce preguntas para Z3. | Bien. Z3 las responde en segundos. La inducción necesita dos ayudas escritas a mano (punto 2). |
| `Backend.SMT2.emitCHC` | Tres preguntas más, en las que Z3 busca solo la razón. | Bien para la afirmación de un tic. Para la de dos momentos necesitó las mismas ayudas (punto 3). Las respuestas van al revés (punto 4). |
| `Sim.VCD.dumpVCD` | La forma de onda de la historia de 11 tics. | Bien. |
| `scripts/lec.py` | Comparar dos Verilog: el generado contra el escrito a mano y contra el de firtool. | Bien. Sirvió tal cual (punto 5). |

### Qué vimos

1. **Las afirmaciones hablan de un solo tic.** "Nunca dos firmas que se
   contradigan" habla de dos momentos. Para preguntárselo a Z3 hubo que
   armar el testigo: cinco registros de más y una entrada libre. En las
   demos serie, I2C y WiFi también hicieron falta registros testigo. En Lean
   no hace falta: el teorema habla directamente de dos tics `i < j`.
2. **La inducción de un paso necesita ayudas escritas a mano, y se escriben
   como afirmaciones comunes.** El generador del paso de inducción da por
   buenas todas las afirmaciones en el tic anterior. Entonces alcanza con
   declarar las ayudas con `assertProp`, sin nada especial. Con ellas Z3
   contesta al instante. Sin ellas da un caso que nunca puede darse.
3. **`emitCHC` no reemplazó a las ayudas.** Ese modo está para que Z3
   encuentre por su cuenta la razón de que una afirmación valga siempre. Con
   la afirmación de un tic lo hace al instante. Con la de dos momentos, lo
   hace si la copia lleva las dos ayudas. Sin ellas, probado aparte, Z3 no
   contestó en cinco minutos. O sea que acá hubo que escribirlas igual.
4. **En `emitCHC` las respuestas van al revés.** En los demás generadores
   `unsat` es lo bueno. En este, lo bueno es `sat`. Lo dice el encabezado
   del archivo que genera, pero en un recorrido con los dos modos juntos es
   fácil leerlo mal.
5. **Su comparador de Verilog sirvió tal cual.** lambda-hdl lo usa para
   comparar sus dos caminos al Verilog. Acá se lo usó además contra un
   Verilog que no salió de lambda-hdl, y anduvo sin tocar nada, con el Yosys
   0.23 y el ABC que trae Debian. Tres cosas a saber: pide que los dos
   módulos se llamen igual; busca la entrada `reset` por el nombre; y cuando
   encuentra una diferencia dice en qué tic, pero no con qué valores.
6. **Yosys no lee las afirmaciones del Verilog generado.** lambda-hdl las
   escribe como llamadas a `$fatal`, para el simulador. El Yosys de la
   imagen (0.23) da error al leerlas: hay que sacarlas con `-DSYNTHESIS`. Con
   el Verilog de firtool pasa lo mismo, en el modo en que lo usamos. Por eso,
   para demostrar sobre el Verilog, las afirmaciones se escribieron a mano en
   otro archivo.
7. **Los números de 64 bits se comparan sin signo en los tres formatos.** El
   Verilog directo, el de firtool y las preguntas para Z3 dan lo mismo que
   Lean con números a los dos lados de dos a la 63. Es comprobación con
   casos y con herramientas de afuera: los generadores no están demostrados.
8. **El análisis de reglas acá acierta.** No marca ningún conflicto entre
   las dos reglas, y es cierto: cada una escribe sus propios registros. En
   las otras demos marcaba conflictos que no podían pasar, porque no mira
   las guardas.
9. **Sigue faltando el lema que une su simulador con los teoremas.** La
   simulación se hace con `runDesign` y los teoremas se escriben con `outN`.
   El repo no demuestra que sean lo mismo. Está escrito acá otra vez
   (`runDesign_eq_outN`), y vale para cualquier diseño.
10. **Un `if` común de Lean arma una familia de circuitos.** Las tres
    guardias rotas son la guardia buena con una opción distinta
    (`cuerpo falla`). Los controles salen del mismo texto que el circuito de
    verdad, así que no se pueden desacomodar.
11. **Que el Verilog haga lo mismo que el circuito según Lean sigue sin
    teorema.** lambda-hdl lo prueba simulando lado a lado. Acá se sumó otra
    cosa: comparar contra un Verilog escrito a mano y demostrar la propiedad
    sobre ese Verilog. No reemplaza al teorema, pero no depende del
    generador.
12. **Probado aparte: el generador que le pide a Z3 los valores del caso
    encontrado** (`emitBMCWithModel`). Con una guardia rota, Z3 devuelve el
    valor de cada entrada, de cada registro y de cada afirmación en cada
    tic. Sirve para armar el caso. No está en el recorrido: el caso que
    elige Z3 trae números enormes y pedidos de más, y cuesta leerlo.

## Lo que esta demo no es

- **No firma.** La llave y la cuenta de la firma quedan afuera. Acá está
  solo la decisión de dejar firmar o no.
- **No está la conexión con la llave.** Para que proteja, no se tiene que
  poder firmar sin pasar por la guardia, y los números que ve tienen que ser
  los del mensaje que se firma. Eso queda para quien la conecte.
- **Las marcas se borran si se corta la luz o con un `reset`.** Viven en
  registros comunes. Un aparato de verdad las guarda en una memoria que no
  se borra. La protección de ethlambda sí las guarda en disco antes de
  firmar.
- **Cuida una sola llave.** Y no puede saber de una copia de la llave que
  firme en otro lado. Dos copias del programa que pasan por la misma guardia
  no pueden hacerla contradecirse. Dos copias con una llave cada una, sí: la
  guardia no se entera.
- **Un número enorme la deja parada.** Las marcas solo suben. Si le hacen
  firmar un voto o un bloque con el número más grande de 64 bits, después no
  firma nada más. No es una multa, pero el validador queda parado. Pasa
  igual con la regla de ethlambda. Quien pide las firmas tiene que cuidar
  que no le llegue un número disparatado.
- **La regla es más estricta que las faltas.** Rechaza también cosas que la
  red no multa.
- **No se estudiaron los ataques físicos al chip.**
- **Tiene 198 patas**: 196 de entrada, con el reloj y el `reset`, y 2 de
  salida. Es cómodo para el modelo. En un chip de verdad los números
  llegarían de a poco, por menos patas.
- **No se midió velocidad ni consumo, y no se probó en una placa.**
- **Las demostraciones de Lean hablan del circuito según Lean.** Que el
  Verilog generado haga lo mismo no está demostrado en Lean: lambda-hdl
  todavía no demuestra sus generadores. Lo que hay es simulación, y la
  comparación contra un Verilog escrito a mano, que demuestran herramientas
  de afuera.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Guardia/Regla.lean`](Guardia/Regla.lean) | La regla, como funciones comunes de Lean. No es un circuito: es la vara para medir. |
| [`Guardia/TeoremasRegla.lean`](Guardia/TeoremasRegla.lean) | Eslabón 1: lo que cumple la regla. |
| [`Guardia/Circuito.lean`](Guardia/Circuito.lean) | El circuito de la guardia, el testigo y las guardias rotas. |
| [`Guardia/TeoremasCircuito.lean`](Guardia/TeoremasCircuito.lean) | Eslabones 2 y 3: el circuito hace lo que dice la regla. Los teoremas finales. |
| [`Guardia/Ejemplos.lean`](Guardia/Ejemplos.lean) | Los casos de ethlambda y los propios, como teoremas. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | El programa que simula y escribe `salida/`. |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso. |
| [`herramientas/banco_guardia.sv`](herramientas/banco_guardia.sv) | El banco de prueba para simular el Verilog. |
| [`herramientas/regla_a_mano.sv`](herramientas/regla_a_mano.sv) | La regla escrita a mano en Verilog, para comparar. Al final trae el testigo y las afirmaciones para Yosys y Z3. |
| [`herramientas/regla_con_python.py`](herramientas/regla_con_python.py) | La regla escrita de nuevo en Python. |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado: 20 archivos. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión `f262f06` de lambda-hdl. |
