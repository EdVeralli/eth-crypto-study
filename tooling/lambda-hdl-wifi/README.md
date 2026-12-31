# Una trama WiFi hecha con lambda-hdl

**Para qué sirve esto:** mostrar cómo se modela algo digital de verdad con
[`lambda-hdl`](https://github.com/lambdaclass/lambda-hdl). El ejemplo es WiFi:
lo que un aparato le hace a un paquete de datos antes de mandarlo por el aire,
y lo que hace el que lo recibe para saber si llegó bien.

Se arma el camino completo (un emisor, el aire y un receptor) y se responden
tres preguntas:

1. Sin ruido, ¿lo que llega es lo que se mandó? **Demostrado**, para
   cualquier trama, de cualquier largo y con cualquier semilla.
2. Si el aire cambia un bit, ¿el receptor se da cuenta? **Demostrado**:
   siempre, sea cual sea el bit.
3. ¿Las cuentas son las del WiFi de verdad? **Sí**: dan los números que
   escribe la norma y los que calcula una biblioteca conocida.

Después se simula y se llega a la lista de piezas que ocuparía en un chip.

**Sirve también para revisar lambda-hdl.** lambda-hdl no trae nada de WiFi:
el emisor, el receptor y la caja son nuestros, escritos con las piezas del
lenguaje. Lo nuevo respecto de las otras demos es que adentro va una pieza de
lambda-hdl que trae **su propio teorema**: un verificador genérico. Se usa
sin tocar, y nuestra demostración se apoya en la de ellos. Más abajo está
anotado qué piezas del repo usamos y qué vimos al usarlas:
[Qué usamos de lambda-hdl y qué vimos al usarlo](#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo).

lambda-hdl es un lenguaje para describir circuitos digitales, escrito dentro
de Lean 4. La revisión general de la herramienta está en
[`../lambda-hdl/README.md`](../lambda-hdl/README.md). Hay otras cinco demos
aparte: una alarma de gas, en [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/),
la comunicación serie, en [`../lambda-hdl-serie/`](../lambda-hdl-serie/), el
bus I2C, en [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/), una guardia contra
la doble firma, en [`../lambda-hdl-guardia/`](../lambda-hdl-guardia/), y un
filtro de ruido rehecho para ir más rápido, en
[`../lambda-hdl-filtro/`](../lambda-hdl-filtro/).

Para verlo andar hace falta solo Docker:

```bash
cd tooling/lambda-hdl-wifi
```

```bash
bash correr-en-docker.sh
```

## Qué hace el WiFi con una trama

Primero una palabra: un **tic** es un golpe del reloj del circuito. Acá viaja
un bit por tic.

Una **trama** es el paquete de datos que se manda de una vez. Antes de que
salga al aire se le hacen dos cosas.

1. **Se le agrega un control de errores.** Son 32 bits que se calculan con
   todos los bits de la trama y viajan al final. El que recibe repite la
   cuenta. Si no le da, algún bit llegó cambiado y la trama se tira. La norma
   lo llama FCS. La cuenta es un CRC-32, la misma que usan Ethernet y los
   archivos zip.
2. **Se mezclan los bits.** Cada bit se da vuelta o no según una secuencia
   que parece al azar. Es para que no salgan tiras largas de ceros o de unos,
   que a la radio le hacen mal. La secuencia la produce un registro de 7
   bits, el **mezclador** (en inglés, *scrambler*). Su valor de arranque es
   la **semilla**, y cambia en cada trama.

El que recibe tiene que desmezclar, y para eso necesita la semilla. No se la
mandan aparte: la deduce. Antes de la trama viajan 16 bits en cero (acá, "el
arranque"; la norma lo llama campo SERVICE). Un cero mezclado deja a la vista
el bit de la secuencia, así que con los primeros 7 el receptor arma la
semilla. Los otros 9 están reservados y no llevan nada.

Lo que sale al aire, en orden:

```text
  arranque (16 ceros) | la trama (los bits que sean) | el control (32 bits)
  \___________________________ todo mezclado ___________________________/
```

Todo esto es de la norma IEEE 802.11, en la variante que usan 802.11a y
802.11g.

## El aparato

```text
                +--------+  el aire  +----------+    +-------------+
  enviar,    -->| EMISOR |---------->| RECEPTOR |--->| VERIFICADOR |-> buena
  semilla, dato +--------+     ^     +----------+    +-------------+   o mala
                               |
                             ruido
  \_______________________ TramaWifi (la caja) ________________________/
```

| Pieza | De quién es | Qué hace |
|---|---|---|
| El emisor (`EmisorWifi`) | Nuestro. | Manda el arranque, toma los bits de la trama, calcula el control y lo manda al final. Mezcla todo. |
| El aire | Nuestro. Es un cable dentro de la caja. | Lleva el bit del emisor al receptor. Cuando `ruido` vale 1, lo da vuelta. |
| El receptor (`ReceptorWifi`) | Nuestro. | Arma la semilla con los primeros 7 bits, desmezcla y entrega los bits. |
| El verificador (`FoldChecker1x32`) | De lambda-hdl. Se usa tal cual. | Repite la cuenta del control sobre lo que entrega el receptor y dice si da lo esperado. |
| La caja (`TramaWifi`) | Nuestra. | Tiene a los tres adentro, unidos por el aire. |

Las señales:

- **`enviar`**, **`semilla`** y **`dato`** (entradas). Para mandar una trama
  se sube `enviar` con el emisor libre; en ese tic se lee la `semilla`.
  `enviar` se deja en 1 y se le da un bit de la trama por tic en `dato`.
  Para terminar se baja `enviar`.
- **`ruido`** (entrada): en el tic en que vale 1, el bit que va por el aire
  llega dado vuelta.
- **`pide`** (salida): el emisor está tomando bits de la trama.
- **`aire_activo`** y **`aire_bit`** (salidas): hay señal en el aire, y el
  bit que puso el emisor, ya mezclado. Están para poder mirarlo.
- **`sale`** y **`recibido`** (salidas): el receptor entrega un bit, ya
  desmezclado.
- **`termino`**, **`buena`** y **`mala`** (salidas): la señal se cortó, y el
  veredicto. Valen durante un tic.

Los tiempos, para una trama de `n` bits que se pide en el tic `t`:

| Tics | Qué pasa |
|---|---|
| `t` | Se pide el envío. El emisor lee la semilla. |
| `t + 1` a `t + 16` | El arranque: 16 ceros, mezclados. El receptor arma la semilla con los 7 primeros. |
| `t + 17` a `t + 16 + n` | La trama, un bit por tic. El receptor entrega cada bit en el mismo tic en que entra al emisor. |
| `t + 17 + n` a `t + 48 + n` | Se bajó `enviar` y sale el control: 32 bits. |
| `t + 49 + n` | El veredicto: `termino`, y `buena` o `mala`. El emisor ya está libre. |

El largo de la trama no se avisa de antemano: lo marca `enviar`. Puede ser
cualquier cantidad de bits, no hace falta que sea múltiplo de 8.

## Por qué no aparecen la radio ni la antena

lambda-hdl describe **solo la parte lógica** de un circuito. Para lambda-hdl,
un cable vale 0 o 1 en cada tic del reloj.

En un WiFi de verdad, después de esta parte vienen otras que convierten los
bits en ondas de radio, y al revés en el que recibe. Eso no está modelado.
Acá "el aire" es un cable, y el ruido solo puede dar vuelta bits: no se
pierden ni aparecen bits de más.

Tampoco hay dos aparatos de verdad. El emisor y el receptor son dos circuitos
en la misma simulación y comparten un solo reloj. Por eso el receptor entrega
cada bit en el mismo tic en que sale.

La lista completa de lo que queda afuera está en
[Lo que esta demo no es](#lo-que-esta-demo-no-es).

## Cómo correrlo

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-wifi`) con las herramientas y una copia
   de esta carpeta adentro. La primera vez tarda unos minutos. La imagen
   ocupa unos 3,9 GB según el Docker de esta Mac. El número cambia de una
   instalación de Docker a otra: el de una Mac con chip Apple informó
   5,2 GB con esta misma receta. Comparte casi todo con las de la demo
   serie (`lambda-hdl-serie`) y la del bus I2C (`lambda-hdl-i2c`): si
   alguna de esas ya está, lo nuevo ocupa unos 3 MB.
2. **Corre el recorrido** dentro de un contenedor. Son 11 pasos y tarda entre
   3 y 4 minutos en esta Mac. No escribe nada en la máquina.

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante
y después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas y para qué sirve cada una. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. |
| 4 | Muestra las piezas tal como están escritas: las dos cuentas del WiFi, las reglas del receptor, su circuito, el verificador de lambda-hdl y la caja. |
| 5 | Lista los axiomas de cada teorema, para ver que no haya trampa. |
| 6 | Manda una trama y muestra lo que viaja por el aire. Prueba las 128 semillas, otros largos y los ejemplos de la norma. Mete ruido. Genera los archivos. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 busca casos que rompan lo que se le pide a cada circuito. |
| 9 | firtool e Icarus Verilog: se simula el Verilog y se compara con Lean. Python calcula el control por su cuenta. |
| 10 | Yosys cuenta cuántas piezas ocuparía en un chip. |
| 11 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un tramo de muestra, tal como sale (23 dic 2026; los segundos cambian un poco
de una corrida a otra):

```text
 $ z3 salida/TramaWifi_bmc.smt2
   | unsat      [tardo 10 s]
   BIEN: se esperaba 'unsat'. En 52 tics, con cualquier semilla, cualquier trama y cualquier
         ruido:
           - sin ruido, cada bit que entrega el receptor es el que se mando;
           - sin ruido, la trama se da por buena;
           - con un solo bit cambiado, de la trama o del control, se da por mala.
         En 52 tics entran tramas de hasta 2 bits: 16 tics de arranque, 32 del
         control, y el tic del pedido y el del veredicto. Es poco, y abajo se
         cuenta por que no se le pide mas.

 $ z3 salida/TramaWifi_buena.smt2
   | sat      [tardo 2 s]
   BIEN: se esperaba 'sat'. En esos 52 tics el aparato llega a dar una trama por buena.

 $ z3 salida/TramaWifi_mala.smt2
   | sat      [tardo 2 s]
   BIEN: se esperaba 'sat'. Y tambien llega a dar una por mala. Lo de arriba no vale 'de
         vacio': Z3 arma solo el envio, y en el segundo caso tambien el ruido.

 $ z3 salida/TramaRota_bmc.smt2
   | sat      [tardo 0 s]
   BIEN: se esperaba 'sat'. Roto a proposito. Con un receptor que desmezcla mirando un bit
         equivocado, Z3 encuentra el error antes de los 24 tics. La pregunta
         sirve.
```

Y la última línea:

```text
 RESULTADO FINAL: TODO BIEN. Ningun paso fallo.
```

Probado en esta Mac (Intel). La imagen es para `linux/amd64`; en una Mac con
chip Apple corre por emulación. Ahí no lo probamos nosotros: lo probó quien
revisó la demo, en una M3, con el comando de arriba y sin tocar nada. Lean
bajó al primer intento, en unos dos minutos. El recorrido dio TODO BIEN en
151 segundos, con los 16 archivos iguales a los del repo. Todo el comando,
con armar la imagen y bajar Lean, le tardó unos 7 minutos. Con la receta
anterior, que bajaba Lean con elan, en esa M3 la descarga se colgaba.

Sin Docker se puede correr solo la parte de Lean, con
[elan](https://github.com/leanprover/elan) instalado: `bash correr.sh`.

## Las herramientas, una por una

| Herramienta | Qué es | Para qué se usa acá |
|---|---|---|
| **Lean** | Un lenguaje de programación que además revisa demostraciones. | Ahí están escritos los circuitos y sus teoremas. Compilar es revisar las demostraciones. También corre la simulación. |
| **Z3** | Un demostrador automático. | Se le pregunta "¿existe algún caso donde, sin ruido, llegue un bit distinto del que se mandó?". Deja las entradas libres y busca entre todas las combinaciones. Es una segunda opinión, aparte de Lean. |
| **Verilog** | El formato en que se entregan los circuitos digitales. No es una herramienta: es un archivo de texto. | lambda-hdl lo genera a partir del circuito. Es lo que leen las herramientas de fabricación. |
| **firtool** | Un traductor de circuitos, del proyecto CIRCT. | Genera el Verilog por un segundo camino, para comparar. |
| **Icarus Verilog** | Un simulador de Verilog. | Hace andar el Verilog como si fuera el chip, con las mismas entradas, y se compara con lo que dio Lean. |
| **Yosys** | Un programa de código abierto que traduce el Verilog a las piezas físicas de un chip concreto. | Dice cuántas piezas ocuparía el circuito. |
| **Python y zlib** | Python es un lenguaje de programación. zlib es la biblioteca de compresión que trae. | Calcula el control de errores por su cuenta. No sabe nada de Lean ni de lambda-hdl: es una segunda opinión sobre la cuenta. |

En la imagen hay **dos Z3**. El que se usa es el 5.4.1, la versión que fija
lambda-hdl. El otro es el 4.8.12, el que trae Debian: está porque la imagen
comparte casi todo con la de la demo serie, que lo usa para una comparación.
Acá no se usa.

## Qué se ve al correrlo

El programa manda un **ACK**: el aviso de "recibido" que un aparato WiFi
contesta cada vez que le llega bien una trama. Es de las tramas más cortas
que hay: 10 bytes, más los 4 del control. Salida real (23 dic 2026):

```text
== S3. Simulacion en Lean (runDesign): se manda una trama, 135 tics ==
  La trama: un aviso de 'recibido' (ACK) de WiFi, 10 bytes:
    D4 00 00 00 00 11 22 33 44 55
  La historia: 2 tics sin pedir nada; en el tic 2 se pide enviar, con la
  semilla 1011101; desde el tic 19 se dan los 80 bits, uno por tic; en el
  tic 99 se deja de pedir. Sin ruido.

  Lo que viaja, por partes (en hexadecimal, de a 8 bits):
    parte      tics        lo que se quiere mandar         lo que va por el aire
    arranque     3 a  18   00 00                           36 98
    trama       19 a  98   D4 00 00 00 00 11 22 33 44 55   41 F3 16 AA 2F D4 AC 0C 98 86
    control     99 a 130   71 EA F2 4B                     55 FA EB 16
  Lo que entrego el receptor (tics 19 a 130):
    trama    D4 00 00 00 00 11 22 33 44 55
    control  71 EA F2 4B

  El primer byte de la trama, D4, bit por bit. Viaja primero el bit de
  menos peso. 'en el aire' es 'en claro' dado vuelta donde la secuencia
  vale 1; el receptor lo da vuelta otra vez y recupera el original.
    tic           19  20  21  22  23  24  25  26
    en claro       0   0   1   0   1   0   1   1
    secuencia      1   0   1   0   1   0   0   1
    en el aire     1   0   0   0   0   0   1   0
    recibido       0   0   1   0   1   0   1   1

  bien: hay senal en el aire del tic 3 al 130: 16 + 80 + 32 = 128 bits
  bien: por el aire va lo que se quiere mandar, dado vuelta segun la
        secuencia de la semilla (calculado aparte, sin simular)
  bien: el emisor pidio un bit por tic del 19 al 99 (los 80 de la trama y
        el tic en que se le deja de pedir)
  bien: el receptor entrego 112 bits, del tic 19 al 130
  bien: la trama llego igual a como se mando
  bien: el control que armo el emisor es 71 EA F2 4B, el de esa trama
        (es el numero 0x4BF2EA71, empezando por su byte de menos peso)
  bien: el receptor aviso que termino en el tic 131, y solo ahi, con
        'buena' en 1 y 'mala' en 0
  bien: las reglas de Lean puro y el circuito dan lo mismo en los 135 tics
```

Qué mirar:

- **Tic 2:** se pide el envío, con la semilla `1011101`.
- **Tics 3 a 18:** el arranque. Se quieren mandar ceros (`00 00`) y por el
  aire va `36 98`: es la secuencia misma. Con los primeros 7 bits el receptor
  arma la semilla.
- **Tics 19 a 98:** los 80 bits de la trama. Lo que va por el aire no se
  parece a lo que se quiere mandar: eso es mezclar.
- **Tics 99 a 130:** el control, `71 EA F2 4B`. El emisor lo fue calculando
  mientras pasaba la trama.
- **Tic 131:** el receptor avisa que terminó y el aparato la da por buena.
- **El cuadro del primer byte:** el bit que va por el aire es el bit en claro,
  dado vuelta donde la secuencia vale 1. El receptor lo da vuelta otra vez
  con la misma secuencia y recupera el original.

Todo lo que dice "bien" es una comprobación: el programa falla si Lean da
otra cosa. Lo que va por el aire se calcula además aparte, con las reglas
escritas en Lean puro, y se compara tic por tic con lo que da el circuito.

Después prueba otras cosas (S4):

- **Las 128 semillas posibles.** La misma trama, mezclada de 128 formas,
  llega igual y se da por buena.
- **La secuencia de la norma.** Con la semilla `1111111`, del circuito sale,
  bit por bit, la secuencia de 127 bits que escribe la norma.
- **El mensaje de ejemplo de la norma**, de 96 bytes. El emisor le arma el
  control `67 33 21 B6`, que es el que trae la norma.
- **Otros largos:** tramas de 0 a 40 bits. Todas llegan igual.
- **Dos tramas pegadas:** la segunda se pide en el mismo tic en que termina
  la primera. Llegan bien las dos.

Y por último mete **ruido** (S5):

```text
== S5. Ruido en el aire ==
  La misma trama del ACK. El ruido da vuelta el bit que va por el aire en
  los tics que se le indiquen.
  bien: un bit cambiado, probado en cada uno de los 112 lugares (80 de la
        trama y 32 del control): 112 de 112 se dan por malas. Al receptor
        le llega cambiado ese bit y ningun otro.
  bien: ruido en los 9 bits reservados del arranque (tics 10 a 18),
        probadas las 512 combinaciones: 512 de 512 llegan igual y se dan
        por buenas. Esos bits no llevan nada. Esto ademas esta
        demostrado: los teoremas no le piden nada al ruido en esos tics.
  ruido en los 7 bits con que el receptor arma la semilla (tics 3 a 9),
        probadas las 127 formas de ensuciarlos (de a uno, de a dos, hasta
        los siete a la vez): 127 de 127 se dan por malas. El receptor
        arma mal la semilla y desmezcla todo mal. Esto no lo cubre ningun
        teorema: se ve aca, en la simulacion, con esta trama.
  (ahora se prueban todos los pares de bits cambiados: son 6216 envios y
  tarda cerca de un minuto)
  dos bits cambiados, probados todos los pares de lugares: 6216 de 6216 se
        dan por malas. Tampoco lo cubre un teorema nuestro: es una
        propiedad conocida de este control, vista aca para esta trama.
  limite: 15 bits cambiados en lugares elegidos a proposito (dentro de
        33 bits seguidos). Llegan 15 bits distintos y el receptor la da por
        BUENA. Ningun control de 32 bits puede notar todos los cambios:
        este cambio es justo un multiplo del polinomio del control.
  roto a proposito: con un receptor que desmezcla mirando un bit
        equivocado, sin ruido, llegan 56 bits distintos y la trama se da
        por mala.
```

- **Un bit cambiado** se nota en los 112 lugares. Esto además está
  demostrado para cualquier trama (pregunta 2).
- **Los 9 bits reservados** del arranque no llevan nada: el ruido ahí no
  molesta, en ninguna de las 512 combinaciones. Esto además está demostrado:
  los teoremas no le piden nada al ruido en esos 9 tics.
- **Los 7 bits de la semilla** son el punto débil del arranque. Si el ruido
  toca alguno, el receptor arma mal la semilla y desmezcla todo mal. La trama
  se da por mala, que es lo correcto, en las 127 formas de ensuciarlos (de a
  uno, de a dos, hasta los siete a la vez). Pero esto no está demostrado: se
  ve en la simulación, con esta trama.
- **Dos bits cambiados** también se notan, en todos los pares de esta trama.
  Tampoco está demostrado en general.
- **El límite.** Un cambio de 15 bits elegidos a propósito pasa por bueno.
  No es un error del circuito: un control de 32 bits no puede notar todos los
  cambios posibles. El WiFi de verdad tiene el mismo límite.

## Qué queda demostrado

La prueba va en cuatro eslabones:

1. **La cuenta del control hace lo que tiene que hacer.** Si a una trama se
   le pega su control y se pasa todo por la cuenta, queda siempre el mismo
   número. Si se cambia un bit, no queda ese número
   ([`Wifi/TeoremasCrc.lean`](Wifi/TeoremasCrc.lean)).
2. **Las reglas cumplen lo que queremos.** Las reglas del emisor y del
   receptor están escritas aparte, como funciones comunes de Lean. Sobre
   esas funciones se demuestra qué va por el aire y qué entrega el receptor
   ([`Wifi/TeoremasReglas.lean`](Wifi/TeoremasReglas.lean)).
3. **Cada circuito hace lo que dicen sus reglas**, tic por tic
   ([`Wifi/TeoremasCircuito.lean`](Wifi/TeoremasCircuito.lean)).
4. **La caja que se convierte a Verilog hace lo mismo que las tres piezas
   conectadas.** Acá entra el teorema que lambda-hdl trae para su verificador
   ([`Wifi/TeoremasCaja.lean`](Wifi/TeoremasCaja.lean)).

Por lo tanto, el diseño completo cumple lo que queremos. Todo vale para
cualquier trama, de cualquier largo, con cualquier semilla, y pidiéndola en
cualquier momento en que el emisor esté libre. No son casos de prueba.

| Teorema | Qué dice |
|---|---|
| `paso_emisor`, `paso_receptor` | Un tic de cada circuito es exactamente un paso de sus reglas. |
| `paso_caja` | Un tic de la caja es un tic de cada una de sus tres piezas, con el aire en el medio. |
| `trama_en_el_aire` | Por el aire va, tic por tic, lo que manda WiFi: los 16 ceros del arranque, la trama y su control, todo dado vuelta según la secuencia de la semilla. |
| `sin_ruido_llega_lo_mandado` | **Pregunta 1.** Sin ruido, el receptor entrega cada bit de la trama igual a como entró al emisor, y en el mismo tic. |
| `trama_sin_ruido_es_buena` | **Pregunta 1.** Sin ruido, cuando la trama termina el aparato la da por buena. |
| `trama_con_un_bit_cambiado_es_mala` | **Pregunta 2.** Si el ruido da vuelta un solo bit de la trama o de su control, el que sea, el aparato la da por mala. |
| `veredicto` | El verificador de lambda-hdl hace la cuenta del control sobre lo que entrega el receptor. Sale de su propio teorema, `foldChecker_acc`. |
| `aire_libre_al_terminar` | Cuando avisa que terminó, el emisor ya está libre: se puede pedir otra trama en ese mismo tic, y para ella vale todo lo anterior. |
| `trama_entera_da_el_residuo`, `un_bit_cambiado_no_da_el_residuo` | Las dos cuentas sobre el control en que se apoyan los de arriba. |
| `secuencia_de_la_norma`, `control_del_ack`, `control_del_mensaje_de_la_norma`, `control_de_los_nueve_digitos` | **Pregunta 3.** Las reglas dan los números conocidos: la secuencia de 127 bits de la norma, el control del ACK, el del mensaje de ejemplo de la norma y el de la prueba clásica de este control (el texto `123456789`). |
| `simulacion_eq` | La simulación del paso 6 y estos teoremas hablan del mismo circuito, tic por tic. |
| `pasan_el_chequeador` | Los cuatro diseños pasan el chequeador estático de lambda-hdl. |

**Una condición que llevan los teoremas de la caja:** que el ruido no toque
los 7 primeros bits, los que el receptor usa para armar la semilla. Al ruido
en los otros 9 bits del arranque no le piden nada: puede haber cualquiera.

Cómo se llega a "cualquier trama, de cualquier largo":

- **Sin ruido queda siempre el mismo número.** El control son los 32 bits
  del registro de la cuenta, dados vuelta. Cada uno está elegido justo para
  que, al pasarlo por la cuenta, ese paso haga siempre lo mismo, haya lo que
  haya en el registro. Después de 32 pasos, lo que había se corrió 32 lugares
  y salió entero. Lo que queda es un número fijo, `0xDEBB20E3`, sea cual sea
  la trama. Por eso al verificador se le da ese número como "lo esperado".
- **Un bit cambiado se nota siempre.** Si se da vuelta un bit de la entrada,
  el resultado de la cuenta cambia en un valor que depende solo de dónde
  estaba ese bit, no de la trama (`pasoCrc_xor`). Y ese valor nunca es cero,
  porque un paso de la cuenta nunca convierte en cero algo que no lo era
  (`pasoCrc_cero`). Entonces el resultado no puede ser el número esperado.
- **Cualquier semilla.** Después de los 7 primeros bits del arranque, el
  mezclador del receptor queda igual al del emisor, sea cual sea la semilla
  (`rx_semilla`).
- **Una trama tras otra.** Los teoremas piden solo que el emisor esté libre
  al pedir. Y al terminar una trama queda libre.

**Lo que las preguntas 1 y 2 no dicen.** Hablan del aparato contra sí mismo.
Si nos equivocáramos al copiar el mezclador de la norma, en la regla y en el
circuito a la vez, las dos seguirían valiendo: el emisor y el receptor se
entenderían entre ellos, pero ya no sería WiFi. Para eso está la pregunta 3,
que ata las reglas a los números de la norma. Lo probamos: está en
[Roto a propósito](#roto-a-propósito-falla-cuando-tiene-que-fallar).

Los axiomas que usan (`propext`, `Classical.choice` y `Quot.sound`) son los
tres normales de Lean. No aparece `sorryAx` (prueba sin terminar) ni
`Lean.ofReduceBool` (confiar en el compilador).

## Qué se comprueba con las otras herramientas

Nada de esto es una demostración en Lean. Z3 revisa todas las entradas
posibles, pero sobre el archivo que lambda-hdl le arma y hasta cierta
cantidad de tics. zlib, firtool, Icarus Verilog y Yosys trabajan con casos.

**Z3** responde once pedidos. `unsat` quiere decir "no existe ningún caso";
`sat`, "encontré uno".

| Pedido | Respuesta | Qué significa |
|---|---|---|
| `EmisorWifi_bmc` | `unsat` | En 56 tics, le pidan lo que le pidan y cuando se lo pidan, el arranque no pasa de 16 bits y la trama empieza justo después del arranque. |
| `EmisorWifi_induccion` | `unsat` | Si vale en un tic, vale en el siguiente: vale para siempre. |
| `EmisorWifi_termina` | `sat` | Existe una forma de que llegue al último bit del control de una trama. |
| `ReceptorWifi_bmc` | `unsat` | En 24 tics, llegue lo que llegue por el aire, el receptor no cuenta más de 16 bits de arranque. |
| `ReceptorWifi_induccion` | `unsat` | Lo mismo, para siempre. |
| `ReceptorWifi_llega` | `sat` | Existe una señal con la que llega a entregar un bit de la trama. |
| `TramaWifi_bmc` | `unsat` | En 52 tics, con cualquier semilla, cualquier trama y cualquier ruido: sin ruido, cada bit que entrega el receptor es el que se mandó y la trama se da por buena; con un solo bit cambiado, se da por mala. |
| `TramaWifi_buena` | `sat` | En esos 52 tics el aparato llega a dar una trama por buena. |
| `TramaWifi_mala` | `sat` | Y también llega a dar una por mala: lo anterior no vale "de vacío". |
| `TramaRota_bmc` | `sat` | **Roto a propósito.** Con un receptor que desmezcla mirando un bit equivocado, Z3 encuentra el error. |
| `TramaWifi_induccion` | `sat` | Ver abajo. |

**Hasta dónde llega Z3.** En 52 tics entran tramas de hasta 2 bits: 16 tics
de arranque, 32 del control, el tic del pedido y el del veredicto. Es poco.
No se le pide más porque no llega. La cuenta del control hace un "o
exclusivo" tras otro, y para Z3 cada tic que se agrega multiplica el
trabajo. Lo medimos (23 dic 2026), en esta misma imagen:

| Tics | Trama más larga que entra | Z3, tal cual | Z3, con los dos ajustes de la demo I2C |
|---|---|---|---|
| 52 | 2 bits | 10 segundos | 5 segundos |
| 56 | 6 bits | casi 3 minutos | medio minuto |
| 60 | 10 bits | no respondió en 5 minutos | algo más de 3 minutos |

Son segundos de esta Mac. En otra máquina cambian; lo que no cambia es la
forma: cada 4 tics que se agregan, el tiempo se multiplica varias veces.

Una trama de verdad tiene cientos o miles de bits. Con Z3, entonces, el
aparato queda revisado para tramas de hasta 2 bits y no más. Para cualquier
largo lo demuestra Lean.

El último pedido de la tabla de arriba es el paso de inducción para el
aparato completo, y responde `sat`. No es un error del circuito. Z3
encuentra un estado de partida, elegido libremente, desde el que algo se
rompería: por ejemplo, el receptor con una semilla que el emisor nunca le
mandó. La inducción de un paso no sabe si el circuito puede llegar a ese
estado, así que no alcanza.

Para poder escribirle a Z3 "no hubo ruido" y "hubo un solo bit cambiado", la
caja tiene dos registros testigo: `sucio` y `golpes`. Las afirmaciones de
lambda-hdl hablan de un solo tic; para hablar de lo que pasó antes hay que
guardarlo.

**A Z3 se le pide un poco menos de lo que demuestra Lean.** `sucio` se
prende con ruido en cualquiera de los 16 bits del arranque, no solo en los 7
de la semilla. Entonces Z3 deja afuera todo envío con ruido en el arranque.
Los teoremas de Lean dejan afuera solo los que lo tienen en esos 7 bits: en
los otros 9 puede haber cualquier ruido.

**zlib**, desde Python, calcula el mismo control que el circuito: `71 EA F2
4B` para el ACK y `67 33 21 B6` para el mensaje de la norma. El control es,
entonces, el CRC-32 de siempre.

**firtool** acepta el circuito y genera su Verilog.

**Icarus Verilog** simula los dos Verilog con las mismas entradas: dos tramas
seguidas, la primera sin ruido y la segunda con un bit cambiado. Coinciden
con Lean en los 264 tics, en las ocho salidas.

**Yosys** arma el circuito con las piezas de un chip iCE40 de Lattice, un
chip programable chico y barato:

```text
   Number of cells:                241
     SB_CARRY                       10
     SB_DFF                          4
     SB_DFFESR                      24
     SB_DFFESS                      64
     SB_LUT4                       139
```

Cómo leerlo:

- `SB_DFF...` es un flip-flop: una pieza que guarda un bit. Hay 92.
- `SB_LUT4` es una compuerta programable de hasta 4 entradas.
- `SB_CARRY` es una ayuda para sumar.

Los bits de memoria que escribimos son 93: 46 del emisor, 12 del receptor,
32 del verificador y 3 de los dos registros testigo. Yosys cambió dos cosas
por su cuenta. Sacó los 3 bits de los testigos, que solo sirven para
comprobar y no manejan ninguna salida. Y guardó de otra forma la "fase" del
emisor: escrita es un número de 2 bits; Yosys reconoce que es una lista de 4
estados y pasa a usar un flip-flop por estado, que son 2 más. 93 − 3 + 2 = 92.

Los 64 flip-flops `SB_DFFESS` son los que arrancan en 1: los dos registros de
32 bits del control, el del emisor y el del verificador.

Un iCE40 de los chicos, el HX1K, trae 1280 celdas: sobra lugar. En un aparato
de verdad el emisor y el receptor no irían juntos; acá se cuenta la caja
entera.

## Roto a propósito: falla cuando tiene que fallar

Un recorrido que siempre dice "todo bien" no sirve. Lo probamos rompiendo
cosas a propósito (23 dic 2026; repetido el 24 dic 2026, con lo que se
agregó después de la revisión):

- **El emisor cambiado, para que mande el control sin darlo vuelta.** Es
  una negación menos en el circuito del emisor. Lean rechaza la demostración
  de que ese circuito hace lo que dicen sus reglas (paso 3). La simulación
  del paso 6 también lo nota: el control sale al aire con todos los bits al
  revés, y avisa `FALLO: lo que va por el aire no es lo esperado`. Sin
  archivos generados fallan los pasos que siguen. El recorrido termina con
  `HUBO 39 FALLA(S)` y el comando da error.
- **El mezclador mal copiado de la norma, en la regla y en el circuito a la
  vez.** Hace `x7 xor x3` en lugar de `x7 xor x4`. Todos los teoremas del
  aparato siguen pasando: el emisor y el receptor se entienden entre ellos,
  así que sin ruido sigue llegando lo que se mandó. Lean rechaza uno solo,
  `secuencia_de_la_norma`: el que compara con la secuencia que escribe la
  norma (paso 3). El programa del paso 6 usa ese archivo, así que no se
  genera nada y fallan los pasos que siguen: `HUBO 39 FALLA(S)`. Aparte le
  dimos a Z3 el pedido del aparato completo armado con ese mezclador, y
  respondió `unsat`, igual que con el bueno. Ese mezclador mal copiado no es
  cualquiera: es el "espejo" del de la norma (x^7 + x^3 + 1 en lugar de
  x^7 + x^4 + 1), y también recorre los 127 valores antes de repetirse. Por
  eso pasa hasta el teorema que dice que el mezclador da la vuelta en 127
  pasos (`mezclador_da_la_vuelta`, en
  [`Wifi/Ejemplos.lean`](Wifi/Ejemplos.lean)).
- **Un archivo de `salida/` cambiado** (un renglón agregado a
  `TramaWifi.sv`). Falla solo el paso 11: `HUBO 1 FALLA(S)`.

La segunda prueba muestra para qué está la pregunta 3. Las preguntas 1 y 2
comparan al aparato consigo mismo. Un error copiado igual en las dos puntas
no las rompe, y ahí no lo notan ni Lean ni Z3. Tampoco alcanza con pedir que
el mezclador dé una vuelta completa: el mal copiado la da. Lo delata la
comparación con los números de la norma.

Además, cada corrida lleva adentro tres pruebas con algo roto:

- En el paso 6, el chequeador de lambda-hdl recibe **un circuito con una pata
  mal nombrada** (se llama `bit`, que es una palabra reservada de Verilog) y
  lo tiene que rechazar.
- En el paso 6 se prueba un **receptor roto**, que desmezcla mirando un bit
  equivocado. Sin ruido, le llegan 56 bits distintos y la trama se da por
  mala.
- En el paso 8, Z3 tiene que encontrar ese mismo error (`TramaRota_bmc`).

## Qué usamos de lambda-hdl y qué vimos al usarlo

Esta sección es el registro para la revisión. Todo está comprobado sobre la
revisión `f262f06` de lambda-hdl (6 dic 2026).

### Qué usamos

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| El lenguaje (`Core.Builder`): `buildModule`, `inputBit`, `inputBV`, `reg`, `whenRule`, `<==`, `output` | Escribir el emisor, el receptor y la caja. | Bien. El emisor son 4 registros y 8 reglas; el receptor, 2 y 4. Cada regla quedó con su comentario al lado y se lee de corrido. |
| `submodTyped`, `SubInputWire.bind` y `.out` | Meter las tres piezas adentro de la caja y conectarlas en fila. | Bien. |
| `assertProp` y `coverProp` | Declarar lo que nunca debe pasar y lo que tiene que poder pasar. | Bien para cosas de un solo tic. Para "no hubo ruido" y "hubo un solo bit cambiado" hicieron falta dos registros testigo (punto 9). |
| `Protocols.Streaming.foldChecker` | El verificador: repite la cuenta del control. | Bien. Se usa sin cambios, con datos de 1 bit y un registro de 32 (punto 2). |
| `Streaming.foldChecker_acc` y `StepImpl` | El teorema del verificador y la condición que pide. | Bien. El teorema alcanzó tal cual. La condición sale sola de a un bit; de a un byte hay que demostrarla un paso por vez (punto 3). |
| La semántica de referencia: `stepModule`, `initModState`, `stepDesign`, `initDesignState`, `runDesign` | Sobre ella están hechas las demostraciones y la simulación. | Bien. Es ejecutable y a la vez se puede razonar sobre ella. |
| `Streaming.stepModule_plain` | Un tic del emisor y un tic del receptor (no tienen cables internos). | Bien. |
| `StepCongr.stepModule_eq`, `combRound` y `subStepFn` | Desarmar en etapas un tic de la caja. | Sirven, pero son la única ayuda que hay para un circuito con otros adentro (punto 5). |
| `Support.stepN`, `Streaming.outN` y `Streaming.fedWords` | Hablar de "el tic `n`" y de "los datos que entraron" en los teoremas. | Bien. |
| `Streaming.extractLsb'_zero_one_eq` y `ushiftRight_ushiftRight'` | Dos lemas chicos sobre vectores de bits. | Bien. Ahorraron trabajo en las cuentas del control. |
| `Check.checkDesign` | El chequeo estático de los cuatro diseños y del circuito con la pata mal nombrada. | Bien. Rechaza la pata con un mensaje que dice qué hacer. Queda como teorema dando la misma vuelta que en la demo I2C. |
| `Schedule.reportSchedule` | El análisis de reglas. | Marca conflictos que no pueden pasar (punto 7). |
| `HExpr.freeRefs` | Listar lo que miran las guardas de cada módulo, para probar todos los casos. | Bien. |
| `Backend.Verilog.emitDesign` | El Verilog de la caja con las tres piezas adentro. | Bien. Simulado, coincide con Lean. |
| `Backend.FIRRTL.emitDesign` | El FIRRTL, para firtool. | Bien. firtool lo acepta y su Verilog también coincide. |
| `Backend.SMT2`: `emitBMC`, `emitKInductionStep`, `emitCoverBMC` | Los pedidos a Z3 del emisor solo y del receptor solo. | Bien. Z3 los responde en segundos. |
| `Backend.SMT2`: `emitDesignBMC`, `emitDesignCoverBMC`, `emitDesignKInductionStep` | Los pedidos a Z3 de la caja. | Acá aceptan la caja (punto 4). Z3 los responde solo hasta unos 56 tics (punto 8). |
| `Sim.VCD.dumpVCD` | La forma de onda de dos tramas seguidas. | Bien. |

### Qué vimos

1. **lambda-hdl no trae nada de WiFi, ni un mezclador, ni un CRC.** La
   palabra WiFi aparece solo en el nombre de una pata de su ejemplo para una
   placa (`wifi_gpio0`). En su hoja de ruta anota como pendiente un estudio
   con dos formas de hacer un CRC: de a un bit por tic ("serial") y de a
   varios ("parallel"), las dos con la misma interfaz de "listo/válido"
   (ready/valid) y contra una misma especificación en Lean. Y en sus notas
   de investigación propone demostrar primero que la cuenta es lineal. De
   todo eso, acá está la cuenta de a un bit, para el CRC-32, con su
   especificación y con esa demostración (`pasoCrc_xor`), y con lo que sale
   de ella: un bit cambiado se nota siempre. De la de a varios bits está
   solo la condición que pide el verificador, ya demostrada (punto 3): falta
   armar el circuito. Tampoco está la interfaz de listo/válido: acá cada
   dato pasa en el tic en que llega, y el que recibe no puede frenar al que
   manda.
2. **Su verificador genérico sirvió tal cual, con su teorema.** `foldChecker`
   es una pieza que va haciendo una cuenta con cada dato que le llega y al
   final la compara con un valor esperado. En sus ejemplos lo usa con una
   suma y con un hash simple (`Examples/StreamingExamples.lean`). Acá hace un
   CRC-32 de verdad. Su teorema `foldChecker_acc` dice justo lo que hacía
   falta: después de un `clear`, lo que muestra es la cuenta sobre todos los
   datos que entraron. Es la primera vez en estas demos que usamos un teorema
   de ellos sobre una pieza de ellos. En la demo serie, su transmisor no
   traía ninguno.
3. **Con pasos más largos, la condición del verificador ya no sale sola.
   Tiene salida, y es corta.** Para usar su teorema hay que mostrar que el
   circuito de la cuenta calcula lo mismo que la función de Lean
   (`StepImpl`). Sus ejemplos lo hacen en una línea, por definición (`rfl`),
   y con nuestro paso de a un bit también alcanza. Probamos pasos más largos:
   con dos bits por tic, alcanza; con un byte por tic (ocho pasos, uno tras
   otro), Lean se queda sin el tiempo que da por defecto. La salida es no
   pedirle los ocho pasos de una sola vez. Se demuestra para una tira de
   pasos cualquiera: un paso solo sale por definición, y el resto lo hace la
   inducción sobre la tira. Son unas veinte líneas, y no vale solo para un
   byte: vale para datos de cualquier ancho. Como muestra está también el de
   cuatro bytes por tic (32 pasos), que pasa igual. La idea de demostrarlo
   así salió de la revisión de esta demo (24 dic 2026). Las dos cosas, el
   intento que falla y la demostración que pasa, están en
   [`herramientas/paso_de_a_un_byte.lean`](herramientas/paso_de_a_un_byte.lean)
   y el recorrido las corre en el paso 4. El circuito de la demo sigue de a
   un bit, que es como trabajan el emisor y el receptor.
4. **Con las piezas en fila, sus generadores de pedidos para Z3 sí aceptan
   la caja.** Acá el emisor alimenta al receptor y el receptor al
   verificador: ninguna pieza necesita lo que saca otra que esté más
   adelante. `emitDesignBMC` y sus compañeros arman los pedidos de la caja
   con sus tres piezas, y llevan también las afirmaciones de cada pieza. En
   la demo I2C, donde las dos piezas se alimentan entre sí, los rechazaban:
   ver el punto 4 de [su README](../lambda-hdl-i2c/README.md#qué-vimos).
5. **Sus teoremas de comportamiento son todos sobre circuitos sin otros
   adentro.** Para la caja, que tiene tres, no había lemas. Los que hicieron
   falta están en [`Wifi/TeoremasCaja.lean`](Wifi/TeoremasCaja.lean):
   `paso_caja` dice que un tic de la caja es un tic de cada una de las de
   adentro. Es lo mismo que pasó en las demos serie e I2C, y hoy hay que
   repetirlo para cada caja nueva.
6. **Falta el lema que une la simulación con los teoremas.** Se simula con
   `runDesign` y los teoremas se escriben con `outN`. El repo no demuestra
   que sean lo mismo. Está demostrado acá para cualquier diseño
   (`runDesign_eq_outN`); son pocas líneas.
7. **El análisis de reglas no mira las guardas.** Cuenta pares de reglas "en
   conflicto": 14 de 28 en el emisor, 5 de 6 en el receptor, 2 de 3 en la
   caja, y 1 de 1 en su propio verificador. Probamos todo lo que pueden ver
   las guardas de cada módulo, 356 casos en total: nunca valen a la vez dos
   reglas que escriban el mismo registro. El número del análisis no sirve
   para saber si hay un problema. El caso más corto está en su propio
   verificador: tiene dos reglas, una pide `clear` y la otra pide que no
   haya `clear`. No pueden valer a la vez, y el análisis las cuenta en
   conflicto igual, porque las dos escriben el mismo registro.
8. **Z3 no llega lejos con este circuito.** Los números están en la tabla de
   [Hasta dónde llega Z3](#qué-se-comprueba-con-las-otras-herramientas). Con
   los dos ajustes que sirvieron en la demo I2C (reescribir el pedido como
   ecuaciones e indicarle la estrategia) gana unos pocos tics, no más. El
   resultado general necesita a Lean.
9. **Las afirmaciones hablan de un solo tic.** Para "no hubo ruido" y "hubo
   un solo bit cambiado" hicieron falta dos registros testigo en la caja. Y
   aun así la inducción de un paso no prueba lo que le pedimos al aparato
   completo. Es lo mismo que vimos en las demos serie e I2C.
10. **Detalles del lenguaje.** El chequeador rechaza una pata llamada con una
    palabra reservada de Verilog (nos pasó con `bit`) y el mensaje propone
    otro nombre. El `===` para comparar sirve con vectores de bits; para dos
    bits sueltos hay que escribir un "o exclusivo" negado.
11. **Los generadores coinciden entre sí, también con una pieza de ellos
    adentro.** El Verilog directo, el que sale por FIRRTL y firtool, y los
    pedidos a Z3 dan lo mismo que Lean en todo lo que probamos. Esto es
    comprobación con casos: los generadores no están demostrados.

## Lo que esta demo no es

- **No hay radio.** Ni antena, ni modulación, ni frecuencias. "El aire" es un
  cable, y el ruido solo puede dar vuelta bits: no se pierden ni aparecen
  bits de más.
- **Es la parte digital de WiFi más cercana a los datos, y no toda.** Faltan
  el preámbulo y el encabezado que avisa el largo y la velocidad, el código
  que corrige errores, el entrelazado y los bits de cierre y de relleno. Acá
  el largo lo marca la señal `enviar`.
- **No están las reglas de la conversación.** Escuchar antes de hablar,
  contestar "recibido", repetir si no contestan. El ACK del ejemplo se usa
  solo como una trama corta conocida.
- **No hay dos aparatos de verdad.** Es una simulación, y el emisor y el
  receptor comparten un solo reloj.
- **Con ruido, los teoremas cubren un solo bit cambiado** de la trama o de
  su control, más cualquier ruido en los 9 bits reservados del arranque. No
  cubren el ruido en los 7 bits de la semilla ni dos bits cambiados: eso se
  ve en la simulación, con una trama. Y hay cambios de muchos bits que pasan
  por buenos: es el límite de cualquier control de 32 bits.
- **La semilla 0 no mezcla nada.** La norma pide usar una distinta de 0. Los
  teoremas valen igual para las 128.
- **No se probó en una placa.** Falta ubicar las piezas en el chip y armar el
  archivo que se graba; tampoco medimos velocidad.
- **Las demostraciones hablan del circuito según Lean**, encendido desde
  cero. Que el Verilog generado haga lo mismo está comprobado con casos, no
  demostrado: lambda-hdl todavía no demuestra sus generadores.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Wifi/Especificacion.lean`](Wifi/Especificacion.lean) | Las reglas, como funciones comunes de Lean: el mezclador, el control, el emisor, el receptor y los dos conectados por el aire. No son circuitos: son la vara para medir. |
| [`Wifi/Circuitos.lean`](Wifi/Circuitos.lean) | Los circuitos: nuestro emisor, nuestro receptor, el verificador de lambda-hdl y la caja. |
| [`Wifi/TeoremasCrc.lean`](Wifi/TeoremasCrc.lean) | Eslabón 1: la cuenta del control. |
| [`Wifi/TeoremasReglas.lean`](Wifi/TeoremasReglas.lean) | Eslabón 2: sobre las reglas, qué va por el aire y qué entrega el receptor. |
| [`Wifi/TeoremasCircuito.lean`](Wifi/TeoremasCircuito.lean) | Eslabón 3: cada circuito hace lo que dicen sus reglas. |
| [`Wifi/TeoremasCaja.lean`](Wifi/TeoremasCaja.lean) | Eslabón 4: la caja hace lo mismo que las tres piezas conectadas. Los teoremas finales. |
| [`Wifi/Ejemplos.lean`](Wifi/Ejemplos.lean) | Los números de la norma, como teoremas. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | El programa que simula y escribe `salida/`. Ahí está también el receptor roto. |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso. |
| [`herramientas/banco_wifi.sv`](herramientas/banco_wifi.sv) | El banco de prueba para simular el Verilog. |
| [`herramientas/control_con_python.py`](herramientas/control_con_python.py) | Calcula el control de errores con zlib y lo compara con el del circuito. |
| [`herramientas/paso_de_a_un_byte.lean`](herramientas/paso_de_a_un_byte.lean) | Las dos pruebas del punto 3 de "Qué vimos": la que falla y la que pasa. No es parte de la biblioteca. |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión `f262f06` de lambda-hdl. |
