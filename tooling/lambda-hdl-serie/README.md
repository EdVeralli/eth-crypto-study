# Comunicación serie hecha con lambda-hdl

**Para qué sirve esto:** mostrar cómo se modela algo digital de verdad con
[`lambda-hdl`](https://github.com/lambdaclass/lambda-hdl). El ejemplo es la
comunicación serie (UART): la forma más común de mandar datos por un solo
cable. Es, por ejemplo, la que usa un ESP para hablar con la computadora.

Se arma el enlace completo (un transmisor, un cable y un receptor), se
demuestra que **lo que se manda es lo que llega**, se simula y se llega a la
lista de piezas que ocuparía en un chip.

**Sirve también para revisar lambda-hdl.** El transmisor es el que trae el
repo, sin tocar. El receptor no existe en el repo: lo escribimos nosotros.
Más abajo está anotado qué piezas del repo usamos y qué vimos al usarlas:
[Qué usamos de lambda-hdl y qué vimos al usarlo](#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo).

lambda-hdl es un lenguaje para describir circuitos digitales, escrito dentro
de Lean 4. La revisión general de la herramienta está en
[`../lambda-hdl/README.md`](../lambda-hdl/README.md). Hay otras cinco demos
aparte: una alarma de gas, en [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/),
el bus I2C, en [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/), una trama WiFi,
en [`../lambda-hdl-wifi/`](../lambda-hdl-wifi/), una guardia contra la
doble firma, en [`../lambda-hdl-guardia/`](../lambda-hdl-guardia/), y un
filtro de ruido rehecho para ir más rápido, en
[`../lambda-hdl-filtro/`](../lambda-hdl-filtro/).

Para verlo andar hace falta solo Docker:

```bash
cd tooling/lambda-hdl-serie
```

```bash
bash correr-en-docker.sh
```

## Cómo viaja un byte por un solo cable

Primero una palabra: un **tic** es un golpe del reloj del circuito. En la
demo de la alarma lo llamamos "ciclo". Es lo mismo.

El cable se llama **línea** y lleva un bit por vez. En reposo vale 1. Para
mandar un byte se manda una **trama** de 10 bits, uno detrás del otro:

```text
  reposo | arranque | b0 b1 b2 b3 b4 b5 b6 b7 | parada | reposo
     1   |    0     |   los 8 bits del byte   |   1    |   1
```

- El **arranque** (un 0) le avisa al receptor que empieza una trama.
- Los **8 bits** del byte van del menos pesado (b0) al más pesado (b7).
- La **parada** (un 1) le sirve al receptor para comprobar que no perdió la
  cuenta.

Acá cada bit dura 4 tics en el cable, así que una trama dura 40 tics. Es el
formato que se conoce como 8N1: 8 bits de datos, sin paridad, 1 bit de parada.

## El aparato

```text
  enviar, dato --> +--------------+      linea       +------------+ --> llego
                   |  TRANSMISOR  |----------------->|  RECEPTOR  |
  listo <--------- | (lambda-hdl) |  (un solo bit)   | (nuestro)  | --> recibido
                   +--------------+                  +------------+
  \____________________ EnlaceSerie (la caja) ____________________/
```

| Pieza | De quién es | Qué hace |
|---|---|---|
| El transmisor (`UARTTx`) | De lambda-hdl. Se usa tal cual. | Toma un byte y lo pone en la línea, bit por bit. |
| El receptor (`ReceptorSerie`) | Nuestro. lambda-hdl no trae uno. | Mira la línea, arma el byte y avisa. |
| La caja (`EnlaceSerie`) | Nuestra. | Tiene a los dos adentro, unidos por la línea. |

Las señales:

- **`enviar`** y **`dato`** (entradas): le piden al transmisor que mande `dato`.
- **`listo`** (salida): el transmisor está libre. Si le piden enviar cuando
  está ocupado, ese pedido se pierde: hay que esperar a `listo`. Cuando le
  piden y está libre, decimos que **toma** el byte.
- **`linea`** (salida): el cable, para poder mirarlo.
- **`llego`** y **`recibido`** (salidas): el receptor avisa, durante un tic,
  que tiene un byte completo, y lo muestra.

Cómo trabaja el receptor. No sabe cuándo va a llegar una trama. Espera a que
la línea baje a 0 y desde ahí cuenta tics. Mira la línea en el tercer tic de
cada bit, lejos de los bordes. Si en el tercer tic del arranque la línea ya
volvió a 1, era ruido y lo descarta. Si la parada no vale 1, tira lo que armó
y no avisa.

## Por qué no aparecen voltajes ni cables de verdad

lambda-hdl describe **solo la parte lógica** de un circuito. Para lambda-hdl,
el cable vale 0 o 1 en cada tic del reloj. No existe "3,3 voltios", ni el
conector, ni el chip que adapta la señal para el USB. Eso es la parte
eléctrica y se diseña con otras herramientas.

Tampoco hay dos aparatos de verdad. El transmisor y el receptor son dos
circuitos en la misma simulación y comparten un solo reloj. En la vida real
cada punta tiene el suyo, y nunca van exactamente a la misma velocidad. Por
eso el receptor no mira el cable en el borde de cada bit sino más adentro.

## Cómo correrlo

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-serie`) con las herramientas y una copia
   de esta carpeta adentro. La primera vez tarda unos minutos. La imagen
   ocupa unos 3,9 GB según el Docker de esta Mac. El número cambia de una
   instalación de Docker a otra: en una Mac con chip Apple, la imagen de la
   demo de WiFi, que es casi igual a esta, dio 5,2 GB. Comparte casi todo
   con la de la alarma (`lambda-hdl-alarma`): si esa ya está, lo nuevo
   ocupa unos 120 MB.
2. **Corre el recorrido** dentro de un contenedor. Son 11 pasos y tarda unos
   2 minutos en esta Mac. No escribe nada en la máquina.

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante
y después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas y para qué sirve cada una. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. |
| 4 | Muestra las piezas tal como están escritas: el transmisor de lambda-hdl, las reglas del receptor, su circuito y la caja. |
| 5 | Lista los axiomas de cada teorema, para ver que no haya trampa. |
| 6 | Manda "HOLA" por el enlace, prueba los 256 bytes posibles, mete ruido y genera los archivos. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 busca casos que rompan lo que se le pide a cada circuito. |
| 9 | firtool e Icarus Verilog: se simula el Verilog y se compara con Lean. |
| 10 | Yosys cuenta cuántas piezas ocuparía en un chip. |
| 11 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un tramo de muestra, tal como sale (23 dic 2026):

```text
 -- c) El enlace completo --

 $ z3 salida/EnlaceSerie_bmc.smt2
   | unsat      [tardo 3 s]
   BIEN: se esperaba 'unsat'. En 90 tics (entran dos tramas seguidas), pidan lo que pidan y
         cuando lo pidan, cada vez que el enlace avisa muestra el byte que se
         mando. Tampoco se rompe ninguna de las afirmaciones de adentro.

 $ z3 salida/EnlaceSerie_llega.smt2
   | sat      [tardo 0 s]
   BIEN: se esperaba 'sat'. El aviso llega de verdad: lo anterior no vale 'de vacio'.

 $ z3 salida/EnlaceRoto_bmc.smt2
   | sat      [tardo 1 s]
   BIEN: se esperaba 'sat'. Control negativo. Con el receptor roto a proposito (arma el
         byte al reves), Z3 encuentra el error. La pregunta sirve.
```

Y la última línea:

```text
 RESULTADO FINAL: TODO BIEN. Ningun paso fallo.
```

Probado en esta Mac (Intel). La imagen es para `linux/amd64`; en una Mac con
chip Apple corre por emulación. Ahí no lo probamos nosotros. Quien revisó la
demo la corrió en una M3 y le dio TODO BIEN, con Lean bajado aparte: la
receta de entonces lo bajaba con elan, y esa descarga se le colgaba. La
receta de ahora lo baja con `curl`. Con ella, en esa M3 se armó y corrió
bien la demo de la trama WiFi ([`../lambda-hdl-wifi/`](../lambda-hdl-wifi/)),
que baja Lean con el mismo tramo de la receta. Esta demo no se volvió a
correr ahí desde ese cambio.

Sin Docker se puede correr solo la parte de Lean, con
[elan](https://github.com/leanprover/elan) instalado: `bash correr.sh`.

## Las herramientas, una por una

| Herramienta | Qué es | Para qué se usa acá |
|---|---|---|
| **Lean** | Un lenguaje de programación que además revisa demostraciones. | Ahí están escritos los circuitos y sus teoremas. Compilar es revisar las demostraciones. También corre la simulación. |
| **Z3** | Un demostrador automático. | Se le pregunta "¿existe algún caso donde llegue un byte distinto del que se mandó?". Deja las entradas libres y busca entre todas las combinaciones. Es una segunda opinión, aparte de Lean. |
| **Verilog** | El formato en que se entregan los circuitos digitales. No es una herramienta: es un archivo de texto. | lambda-hdl lo genera a partir del circuito. Es lo que leen las herramientas de fabricación. |
| **firtool** | Un traductor de circuitos, del proyecto CIRCT. | Genera el Verilog por un segundo camino, para comparar. |
| **Icarus Verilog** | Un simulador de Verilog. | Hace andar el Verilog como si fuera el chip, mandando el mismo texto, y se compara con lo que dio Lean. |
| **Yosys** | Un programa de código abierto que traduce el Verilog a las piezas físicas de un chip concreto. | Dice cuántas piezas ocuparía el circuito. |

En la imagen hay **dos Z3**. El que se usa es el 5.4.1, la versión que fija
lambda-hdl. El otro es el 4.8.12, el que trae Debian: quedó instalado para
mostrar que con ese los pedidos largos no responden. Está explicado
[más abajo](#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo), en el punto 6.

## Qué se ve al correrlo

El programa manda el texto "HOLA" por el enlace: pide enviar todo el tiempo,
una letra cada 41 tics. Dibuja lo que pasa con la primera letra. Salida real
(23 dic 2026):

```text
  La primera letra, 'H' (0x48 = 01001000), tic por tic (# = 1, . = 0).
  Las filas:
    enviar  le piden al transmisor que mande (entrada)
    listo   el transmisor esta libre y puede tomar un byte
    bit     donde empieza cada bit de la trama: A = arranque,
            0 a 7 = los bits del byte, P = parada
    linea   el cable: un solo bit que va del transmisor al receptor
    llego   el receptor avisa que tiene un byte completo
    tic      0         1         2         3         4
             01234567890123456789012345678901234567890123456
    enviar   ..#############################################
    listo    ###........................................#...
    bit         A   0   1   2   3   4   5   6   7   P
    linea    ###................####........####....#####...
    llego    ..........................................#....

  Letra por letra:
    letra  byte   la toma en el tic   llega en el tic   lo que llego
     'H'   0x48          2                42           'H' 0x48
     'O'   0x4F         43                83           'O' 0x4F
     'L'   0x4C         84               124           'L' 0x4C
     'A'   0x41        125               165           'A' 0x41
  Texto recibido: "HOLA"
```

Qué mirar:

- **Tic 2:** le piden enviar y el transmisor está libre. Toma la 'H'. Desde el
  tic siguiente `listo` baja: está ocupado.
- **Tics 3 a 6:** la línea baja a 0. Es el arranque.
- **Tics 7 a 38:** los 8 bits de la 'H', cuatro tics cada uno. La 'H' es
  `01001000` y viaja empezando por el bit de la derecha: 0, 0, 0, 1, 0, 0, 1,
  0. Por eso hay dos tramos en 1: el bit 3 y el bit 6.
- **Tics 39 a 42:** la parada, en 1.
- **Tic 42:** el receptor levanta `llego` por un tic. Son 40 tics después de
  que el transmisor tomó la letra.
- **Tic 43:** el transmisor queda libre (`listo`) y toma la 'O' en ese mismo
  tic.

Los tics de la tabla los calculamos aparte, a mano; el programa falla si
Lean da otra cosa. También falla si la línea no coincide, en alguno de los
172 tics, con la trama calculada a mano.

Después manda los **256 bytes posibles**, de a uno, y todos llegan igual.

Y por último deja al receptor solo y le pone **ruido** en la línea:

```text
    tic      0         1         2         3         4         5         6
             0123456789012345678901234567890123456789012345678901234567890123
    rx       ###.#####..#####....########....####........####....############
    ocupado  ....##....##.....######################################.........
    llego    .......................................................#........
  bien: los dos pulsos se descartaron y la trama buena llego en el tic 55: 'K' 0x4B
  bien: una trama con el bit de parada en 0 se descarta, no avisa nada
  limite: un pulso de 3 tics ya pasa por arranque. Avisa en el tic [41] el byte 0xFF
```

- **Tic 3:** un pulso de 1 tic. El receptor empieza a contar (`ocupado`) y dos
  tics después lo descarta.
- **Tics 9 y 10:** un pulso de 2 tics. Lo mismo.
- **Tic 16 en adelante:** una trama buena, la de la 'K'. Avisa en el tic 55.
- **El límite:** un pulso de 3 tics ya no se distingue de un arranque. El
  receptor lo toma por una trama y entrega un byte que nadie mandó (0xFF).
  Es lo esperable de un receptor que mira una sola vez por bit.

## Qué queda demostrado

La prueba va en tres eslabones:

1. **Las reglas cumplen lo que queremos.** Las reglas del transmisor y del
   receptor están escritas aparte, como funciones comunes de Lean. Sobre esas
   funciones se demuestra que lo que se manda es lo que llega
   ([`Serie/TeoremasReglas.lean`](Serie/TeoremasReglas.lean)).
2. **Cada circuito hace lo que dicen sus reglas**, tic por tic
   ([`Serie/TeoremasCircuito.lean`](Serie/TeoremasCircuito.lean)).
3. **La caja que se convierte a Verilog hace lo mismo que los dos circuitos
   conectados** ([`Serie/TeoremasEnlace.lean`](Serie/TeoremasEnlace.lean)).

Por lo tanto, el diseño completo cumple lo que queremos. Todo vale para
cualquier byte, para cualquier cantidad de bytes y para cualquier forma de
pedir los envíos. No son casos de prueba.

| Teorema | Qué dice |
|---|---|
| `paso_tx` | Un tic del transmisor de lambda-hdl es exactamente un paso de sus reglas. |
| `paso_rx` | Lo mismo para nuestro receptor. |
| `paso_enlace` | Un tic de la caja es un tic del transmisor y uno del receptor, con el cable entre los dos. |
| `enlace_lo_tomado_llega` | Si el enlace toma un byte en el tic `n`, en el tic `n + 40` avisa y muestra ese mismo byte. |
| `enlace_no_inventa` | Si avisa en el tic `n`, es porque en el tic `n − 40` tomó un byte, y es ese el que muestra. |
| `enlace_trama` | En el cable va la trama correcta: el arranque, los 8 bits del menos pesado al más pesado y la parada, 4 tics cada uno. |
| `enlace_recibidos_eq_tomados` | **El principal.** La tira de bytes que llegó hasta el tic `n + 40` es la tira de bytes que el enlace tomó hasta el tic `n`: los mismos, en el mismo orden, sin que falte ni sobre ninguno. |
| `circuito_ruido_corto` | Con el receptor en reposo, un pulso de ruido de 1 o 2 tics no produce ningún aviso, y el receptor queda igual que recién encendido. |
| `simulacion_eq` | La simulación del paso 6 y estos teoremas hablan del mismo circuito, tic por tic. |
| `pasan_el_chequeador` | Los tres diseños pasan el chequeador estático de lambda-hdl. |

Cómo se llega a "cualquier byte y cualquier cantidad":

- **Cualquier byte.** Lean recorre el viaje completo, los 40 tics, de cada
  uno de los 256 bytes posibles (`viaje_revisado`). Lo hace dentro de su
  núcleo, sin confiar en código compilado. Por eso ese archivo es el que más
  tarda en compilar.
- **Cualquier cantidad.** Al terminar una trama, el transmisor y el receptor
  quedan exactamente igual que recién encendidos. Entonces lo que vale para
  la primera trama vale para todas las que siguen.

Los axiomas que usan (`propext`, `Classical.choice` y `Quot.sound`) son los
tres normales de Lean. No aparece `sorryAx` (prueba sin terminar) ni
`Lean.ofReduceBool` (confiar en el compilador).

## Qué se comprueba con las otras herramientas

Nada de esto es una demostración en Lean. Z3 revisa todas las entradas
posibles, pero sobre el archivo que lambda-hdl le arma y hasta cierta
cantidad de tics. firtool, Icarus Verilog y Yosys trabajan con casos.

**Z3** responde nueve pedidos. `unsat` quiere decir "no existe ningún caso";
`sat`, "encontré uno".

| Pedido | Respuesta | Qué significa |
|---|---|---|
| `UARTTx_bmc` | `unsat` | En 16 tics, el transmisor de lambda-hdl no rompe ninguna de las tres afirmaciones que trae. |
| `UARTTx_induccion` | `unsat` | Si valen en un tic, valen en el siguiente: valen para siempre. Son los mismos dos pedidos que corre lambda-hdl en sus pruebas. |
| `ReceptorSerie_bmc` | `unsat` | En 16 tics, venga lo que venga por el cable, el receptor no cuenta bits de más ni avisa mientras está recibiendo. |
| `ReceptorSerie_induccion` | `unsat` | Lo mismo, para siempre. |
| `ReceptorSerie_llega` | `sat` | Existe una línea que lo hace avisar. Z3 la encuentra solo: tiene que armar una trama entera. |
| `EnlaceSerie_bmc` | `unsat` | En 90 tics (entran dos tramas seguidas), pidan lo que pidan y cuando lo pidan, cada vez que el enlace avisa muestra el byte que se mandó. |
| `EnlaceSerie_llega` | `sat` | El aviso llega de verdad: lo anterior no vale "de vacío". |
| `EnlaceRoto_bmc` | `sat` | **Control negativo.** Con el receptor roto a propósito (arma el byte al revés), Z3 encuentra el error. |
| `EnlaceSerie_induccion` | `sat` | Ver abajo. |

**Hasta dónde llega Z3.** El último pedido es el paso de inducción para
"llega lo que se mandó", y responde `sat`. No es un error del circuito. Z3
encuentra un estado de partida, elegido libremente, desde el que la
afirmación se rompería. La inducción de un paso no sabe si el circuito puede
llegar a ese estado, así que no alcanza. Probamos también con dos, tres y
cuatro pasos, y tampoco. Quizá se llegue con muchos más pasos o agregando
afirmaciones auxiliares; no lo intentamos. Con Z3, entonces, "llega lo que se mandó"
queda revisado hasta 90 tics y no más. Para siempre, y para cualquier
cantidad de bytes, lo demuestra Lean.

Para poder escribirle a Z3 "llega lo que se mandó" hubo que agregar a la caja
un registro testigo, `anotado`, que guarda el último byte que el transmisor
tomó. Las afirmaciones de lambda-hdl hablan de un solo tic; para comparar
con algo que pasó 40 tics antes hay que guardarlo.

**firtool** acepta el circuito y genera su Verilog.

**Icarus Verilog** simula los dos Verilog mandando el mismo texto: coinciden
con Lean en los 172 tics, en las cuatro salidas.

**Yosys** arma el circuito con las piezas de un chip iCE40 de Lattice, un
chip programable chico y barato:

```text
   Number of cells:                130
     SB_CARRY                       18
     SB_DFFESR                      37
     SB_DFFESS                       9
     SB_LUT4                        66
```

Cómo leerlo:

- `SB_DFF...` es un flip-flop: una pieza que guarda un bit. Hay 46.
- `SB_LUT4` es una compuerta programable de hasta 4 entradas.
- `SB_CARRY` es una ayuda para sumar.

Los bits de memoria que escribimos son 55: 31 del transmisor, 16 del
receptor y 8 del registro testigo. Yosys sacó 9 por su cuenta. Sacó los 8
del testigo, que solo sirve para comprobar y no maneja ninguna salida. Y
sacó el bit más alto del registro del transmisor, que vale siempre 1.

Un iCE40 de los chicos, el HX1K, trae 1280 celdas: sobra lugar.

## Controles: falla cuando tiene que fallar

Un recorrido que siempre dice "todo bien" no sirve. Lo probamos rompiendo
cosas a propósito (23 dic 2026):

- **El receptor cambiado**, para que mire la línea un tic más tarde. Lean
  rechaza las demostraciones del receptor en el paso 3. La simulación del
  paso 6 avisa que los bytes llegan un tic tarde (en el 43 en lugar del 42).
  El recorrido termina con `HUBO 23 FALLA(S)` y el comando da error.
- **Un archivo de `salida/` cambiado.** Falla solo el paso 11:
  `HUBO 1 FALLA(S)`.

Además, cada corrida lleva dos controles adentro. En el paso 6 se prueba un
receptor roto, que arma el byte al revés: `0x48` llega como `0x12`. Y en el
paso 8 Z3 tiene que encontrar ese mismo error (`EnlaceRoto_bmc`).

## Qué usamos de lambda-hdl y qué vimos al usarlo

Esta sección es el registro para la revisión. Todo está comprobado sobre la
revisión `f262f06` de lambda-hdl (6 dic 2026).

### Qué usamos

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| El lenguaje (`Core.Builder`): `buildModule`, `inputBit`, `inputBV`, `reg`, `whenRule`, `<==`, `output` | Escribir el receptor y la caja. | Bien. El receptor son 5 registros y 8 reglas, y se lee de corrido. |
| `submodTyped` y `SubInputWire.bind` | Meter el transmisor y el receptor adentro de la caja. | Bien. Probamos conectar mal a propósito. Un nombre de pata equivocado, un ancho equivocado o una salida que no existe no compilan. Una entrada sin conectar compila, pero la rechaza el chequeador. |
| `assertProp` y `coverProp` | Declarar lo que nunca debe pasar y lo que tiene que poder pasar. | Bien para cosas de un solo tic. Para "llega lo que se mandó" hizo falta un registro testigo. |
| `Protocols.Peripherals.uartTx` | El transmisor. | Bien. Se usa sin cambios, con 4 tics por bit. |
| La semántica de referencia: `stepModule`, `initModState`, `stepDesign`, `runDesign` | Sobre ella están hechas las demostraciones y la simulación. | Bien. Es ejecutable y a la vez se puede razonar sobre ella. |
| `Streaming.stepModule_plain` | Un tic del receptor (no tiene cables internos). | Bien. |
| `Support.stepModule_flat` | Un tic del transmisor (tiene cables internos). | Bien. |
| `StepCongr.stepModule_eq` | Desarmar en etapas un tic de la caja. | Sirve, pero es la única ayuda que hay para un circuito con otros adentro (punto 3). |
| `Support.stepN` y `Streaming.outN` | Hablar de "el tic `n`" en los teoremas. | Bien. |
| La táctica `bv_cases` | Abrir un byte en sus 256 valores. | Bien. Junto con `decide +kernel` revisa los 256 viajes sin axiomas de más. |
| `Check.checkDesign` | El chequeo estático de los tres diseños. | Bien. Pasa por `rfl`, así que queda como teorema. |
| `Schedule.reportSchedule` | El análisis de reglas. | Marca conflictos que no pueden pasar (punto 5). |
| `Backend.Verilog.emitDesign` | El Verilog de la caja con los dos adentro. | Bien. Simulado, coincide con Lean. |
| `Backend.FIRRTL.emitDesign` | El FIRRTL, para firtool. | Bien. firtool lo acepta y su Verilog también coincide. |
| `Backend.SMT2`: `emitBMC`, `emitKInductionStep`, `emitCoverBMC` | Los pedidos a Z3 de un circuito solo. | Bien. Si por error se les da un circuito con otros adentro, se niegan con un mensaje claro. |
| `Backend.SMT2`: `emitDesignBMC`, `emitDesignCoverBMC`, `emitDesignKInductionStep` | Los pedidos a Z3 del enlace completo. | Bien con Z3 5.4.1. Con un Z3 viejo no responden (punto 6). |
| `Sim.VCD.dumpVCD` | La forma de onda del envío. | Bien. |
| `Examples.TinyTapeout.decodeUart` | Un decodificador de prueba del repo (un programa, no un circuito). | Lee en nuestra línea lo mismo que nuestro receptor: una segunda opinión. |

### Qué vimos

1. **lambda-hdl trae transmisor serie pero no receptor.** Buscamos en todo el
   repo y no hay ningún circuito que reciba. El de esta demo es nuevo.
2. **Sobre su transmisor no hay ningún teorema.** Lo que el repo revisa es
   que la línea descanse en 1 y que los contadores no se pasen (con Z3). Y lo
   prueba con casos: un byte (`0xA5`) en su programa principal, seis bytes en
   su demo para Tiny Tapeout, y lo incluye en la batería que compara Lean
   con los archivos generados. Nada dice que por el cable vaya el byte
   correcto para todos los bytes. Acá queda demostrado (`paso_tx` y
   `enlace_trama`).
3. **Sus teoremas de comportamiento son todos sobre circuitos sin otros
   adentro.** Para la caja, que tiene dos, no había lemas. Los que hicieron
   falta están en [`Serie/TeoremasEnlace.lean`](Serie/TeoremasEnlace.lean):
   `paso_enlace` dice que un tic de la caja es un tic de cada uno de los de
   adentro. Son unas 250 líneas, de las 1260 que suman las demostraciones, y
   hoy habría que repetirlas para cada caja nueva.
4. **Falta el lema que une la simulación con los teoremas.** Se simula con
   `runDesign` y los teoremas se escriben con `outN`. El repo no demuestra
   que sean lo mismo. Lo demostramos para cualquier diseño
   (`runDesign_eq_outN`); son pocas líneas.
5. **El análisis de reglas no mira las guardas.** En el receptor cuenta 22
   pares de reglas "en conflicto", de 28. En su propio transmisor, 6 de 6.
   Cuenta como conflicto dos cosas (`classifyPair`, en `Core/Schedule.lean`):
   que dos reglas escriban el mismo registro, o que cada una lea un registro
   que la otra escribe. Lo segundo no cambia lo que hace el circuito, porque
   todas las reglas leen los valores de antes del tic. Lo primero sí
   importaría, y es lo que probamos. En los 131072 casos posibles del
   receptor, nunca valen a la vez dos reglas que escriban el mismo registro.
   El número del análisis no sirve para saber si hay un problema.
6. **Los pedidos para Z3 dependen de la versión de Z3.** Con el Z3 5.4.1, el
   que fija lambda-hdl, todos responden en segundos. Con el 4.8.12, el que
   trae Debian, los largos no responden. Lo medimos (23 dic 2026). El pedido
   "el receptor llega a avisar" (44 tics) llenó en 6 minutos los 4 GB de
   memoria que le dimos, sin responder. El del enlace (90 tics) no respondió
   en 5 minutos. Al Z3 nuevo le llevan menos de un segundo y 3 segundos.
   El mismo pedido del enlace, reescrito como ecuaciones en lugar de
   definiciones anidadas, lo resuelve el Z3 viejo en 2 segundos. El
   recorrido lo muestra en el paso 8, con
   [`herramientas/a_ecuaciones.sed`](herramientas/a_ecuaciones.sed).
   El repo no dice qué versión de Z3 hace falta. Con su camino oficial (Nix)
   viene la 5.4.1; quien use el Z3 de su sistema puede encontrarse con esto.
   Después, en la demo de I2C, vimos que con pedidos más grandes tampoco
   responde el 5.4.1: ver el punto 6 de
   [su README](../lambda-hdl-i2c/README.md#qué-vimos).
7. **Lo que tarda muchos tics no se puede escribir directo como afirmación.**
   Las afirmaciones hablan de un solo tic. Para "llega lo que se mandó" hubo
   que agregar un registro testigo, y aun así la inducción de un paso no lo
   prueba. Coincide con un límite que ellos mismos declaran.
8. **El contador de tics del transmisor mide siempre 16 bits.** Acá cuenta de
   0 a 3. De los 30 flip-flops que le quedan al transmisor, 16 son de ese
   contador. Está pensado para relojes rápidos: su ejemplo para una placa
   usa 217 tics por bit.
9. **Los generadores coinciden entre sí con un circuito adentro de otro.** El
   Verilog directo, el que sale por FIRRTL y firtool, y los pedidos a Z3 dan
   lo mismo que Lean en todo lo que probamos. Esto es comprobación con casos:
   los generadores no están demostrados.
10. **I2C está en otra demo:** [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/). Su
    cable de datos lo manejan las dos puntas. lambda-hdl todavía no tiene
    patas de dos sentidos: lo anota como pendiente en su hoja de ruta
    ("Pads"). Se puede modelar igual, partiendo el cable en "lo que pongo" y
    "lo que leo". El propio repo ya parte así las patas de dos sentidos en
    su demo para Tiny Tapeout (`uio_in`, `uio_out` y `uio_oe`), aunque ahí
    las usa solo como entradas.

## Lo que esta demo no es

- **No hay dos aparatos de verdad ni un cable.** Es una simulación, y los dos
  circuitos comparten un solo reloj. No está modelado que cada punta tenga
  su reloj, ni la sincronización de la entrada con el reloj del receptor.
- **Cada bit dura 4 tics** para que el dibujo entre en pantalla. En un
  aparato real son cientos: depende del reloj y de la velocidad elegida.
- **El receptor es el más simple posible.** Mira una sola vez por bit, no
  tiene paridad y el aviso dura un tic. Un pulso de ruido de 3 tics lo
  engaña.
- **No se probó en una placa.** Falta ubicar las piezas en el chip y armar el
  archivo que se graba; tampoco medimos velocidad.
- **Las demostraciones hablan del circuito según Lean**, encendido desde
  cero. Que el Verilog generado haga lo mismo está comprobado con casos, no
  demostrado: lambda-hdl todavía no demuestra sus generadores.
- **No es I2C.** Esa es otra demo: [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/).

## Archivos

| Archivo | Qué es |
|---|---|
| [`Serie/Especificacion.lean`](Serie/Especificacion.lean) | Las reglas del transmisor, del receptor y de los dos conectados, como funciones comunes de Lean. No son circuitos: son la vara para medir. |
| [`Serie/Circuitos.lean`](Serie/Circuitos.lean) | Los circuitos: el transmisor de lambda-hdl, nuestro receptor y la caja. |
| [`Serie/TeoremasReglas.lean`](Serie/TeoremasReglas.lean) | Eslabón 1: sobre las reglas, lo que se manda es lo que llega. |
| [`Serie/TeoremasCircuito.lean`](Serie/TeoremasCircuito.lean) | Eslabón 2: cada circuito hace lo que dicen sus reglas. |
| [`Serie/TeoremasEnlace.lean`](Serie/TeoremasEnlace.lean) | Eslabón 3: la caja hace lo mismo que los dos conectados. Los teoremas finales. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | El programa que simula y escribe `salida/`. Ahí está también el receptor roto. |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso. |
| [`herramientas/banco_serie.sv`](herramientas/banco_serie.sv) | El banco de prueba para simular el Verilog. |
| [`herramientas/a_ecuaciones.sed`](herramientas/a_ecuaciones.sed) | Reescribe un pedido para Z3 como ecuaciones (punto 6). |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión `f262f06` de lambda-hdl. |
