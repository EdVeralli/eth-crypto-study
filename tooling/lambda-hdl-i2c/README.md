# El bus I2C hecho con lambda-hdl

**Para qué sirve esto:** mostrar cómo se modela algo digital de verdad con
[`lambda-hdl`](https://github.com/lambdaclass/lambda-hdl). El ejemplo es I2C:
una forma muy usada de conectar un chip con sus sensores, memorias y
pantallas, con solo dos cables. Es, por ejemplo, la que usa un ESP para
hablar con un sensor.

Se arma el bus completo (un controlador, un periférico y los dos cables), se
demuestra que **lo que se escribe es lo que después se lee**, se simula y se
llega a la lista de piezas que ocuparía en un chip.

**Sirve también para revisar lambda-hdl.** lambda-hdl no trae nada de I2C:
los dos circuitos y la caja que los conecta son nuestros, escritos con las
piezas del lenguaje. Lo nuevo respecto de las otras demos es el cable de
datos, que lo manejan las dos puntas: adentro de la caja hay dos circuitos
que se alimentan entre sí. Más abajo está anotado qué piezas del repo usamos
y qué vimos al usarlas:
[Qué usamos de lambda-hdl y qué vimos al usarlo](#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo).

lambda-hdl es un lenguaje para describir circuitos digitales, escrito dentro
de Lean 4. La revisión general de la herramienta está en
[`../lambda-hdl/README.md`](../lambda-hdl/README.md). Hay otras cinco demos
aparte: una alarma de gas, en [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/),
la comunicación serie, en [`../lambda-hdl-serie/`](../lambda-hdl-serie/),
una trama WiFi, en [`../lambda-hdl-wifi/`](../lambda-hdl-wifi/), una
guardia contra la doble firma, en
[`../lambda-hdl-guardia/`](../lambda-hdl-guardia/), y un filtro de ruido
rehecho para ir más rápido, en
[`../lambda-hdl-filtro/`](../lambda-hdl-filtro/).

Para verlo andar hace falta solo Docker:

```bash
cd tooling/lambda-hdl-i2c
```

```bash
bash correr-en-docker.sh
```

## Cómo es I2C

Primero una palabra: un **tic** es un golpe del reloj del circuito. En la
demo de la alarma lo llamamos "ciclo". Es lo mismo.

Hay dos cables, y los comparten todos los aparatos conectados:

- **SCL**, el reloj. Marca el ritmo. Lo maneja el **controlador**, que es el
  que manda.
- **SDA**, los datos, de a un bit. Por este cable hablan los dos, por turnos:
  a veces el controlador y a veces el **periférico** (el sensor, la memoria),
  que es el que responde.

Cada periférico tiene una **dirección**, un número de 7 bits. El controlador
nombra una dirección y solo contesta el periférico que la tiene.

Para que dos aparatos puedan compartir el cable de datos, ninguno pone un 1
en el cable. Cada punta puede hacer solo dos cosas: **tirar** del cable a 0,
o **soltarlo**. Si todas lo sueltan, el cable queda en 1. Si cualquiera tira,
queda en 0.

Una conversación, parte por parte:

```text
  arranque | direccion | sentido | respuesta | dato     | respuesta | parada
           | 7 bits    | 1 bit   | 1 bit     | 8 bits   | 1 bit     |
```

- **Arranque:** el dato baja mientras el reloj está alto. Quiere decir
  "empieza una conversación".
- **Dirección y sentido:** a quién le habla y para qué. Sentido 0 es "te
  escribo un dato"; sentido 1 es "pasame tu dato".
- **Respuesta:** el que venía hablando suelta el cable, y el que escuchaba
  tira a 0 para decir "recibido". Si nadie tira, el cable queda en 1: no hay
  nadie en esa dirección.
- **Dato:** 8 bits, primero el más pesado. En una escritura los pone el
  controlador. En una lectura los pone el periférico.
- **Parada:** el dato sube mientras el reloj está alto. Fin.

Fuera del arranque y la parada, el dato cambia solo con el reloj bajo y se lo
mira con el reloj alto. Por eso el arranque y la parada se reconocen: son los
únicos momentos en que el dato cambia con el reloj alto.

Acá cada una de esas 20 partes (el arranque, cada bit, cada respuesta y la
parada) dura 4 tics. Una conversación completa dura 80 tics. Si nadie
contesta a la dirección, el controlador corta ahí con la parada: 44 tics. En
el código, a cada parte la llamamos "lugar".

## El aparato

```text
  pedir, leer,       +-------------+      scl (el reloj)      +-------------+
  direccion, dato -->| CONTROLADOR |------------------------->| PERIFERICO  |
  listo, termino, <--|  (nuestro)  |<----- sda (los datos) -->|  (nuestro)  |
  contesto, leido    +-------------+                          +-------------+
  \_________________________ BusI2C (la caja) _________________________/
```

| Pieza | De quién es | Qué hace |
|---|---|---|
| El controlador (`ControladorI2C`) | Nuestro. | Recibe un pedido (escribir o leer un byte en una dirección) y lo convierte en una conversación por los dos cables. Son 10 registros y 13 reglas. |
| El periférico (`PerifericoI2C`) | Nuestro. | El más simple que sirve: una memoria de un solo casillero, en la dirección `0x50`. Si le escriben un byte, lo guarda. Si lo leen, lo devuelve. Son 7 registros y 12 reglas. |
| La caja (`BusI2C`) | Nuestra. | Tiene a los dos adentro y hace de cables. |

Las señales de la caja:

- **`pedir`**, **`leer`**, **`direccion`** y **`dato`** (entradas): el pedido.
  `leer` en 0 es escribir `dato`; en 1 es leer.
- **`listo`** (salida): el controlador está libre. Si le piden cuando está
  ocupado, ese pedido se pierde: hay que esperar a `listo`. Cuando le piden y
  está libre, decimos que **toma** el pedido.
- **`termino`** (salida): el controlador avisa, durante un tic, que la
  conversación terminó. En ese momento **`contesto`** dice si alguien
  respondió a la dirección y **`leido`** muestra el byte leído.
- **`scl`**, **`sda`**, **`suelta_c`**, **`suelta_p`** y **`guardado`**
  (salidas): los dos cables, quién suelta el cable de datos y el byte que
  tiene el periférico. Están para poder mirar.

Cómo trabaja el periférico. No cuenta tics: sigue al cable de reloj. En cada
tic compara los dos cables con lo que había en el tic anterior. Así se entera
de cuatro cosas: un arranque, una parada, que el reloj subió (ahí toma el bit
que hay en el cable) o que el reloj bajó (ahí cambia lo que pone él). Un
arranque lo hace empezar de nuevo, esté como esté.

## Por qué no aparecen voltajes, resistencias ni transistores

lambda-hdl describe **solo la parte lógica** de un circuito. Para lambda-hdl,
un cable vale 0 o 1 en cada tic del reloj.

En un bus I2C de verdad, cada punta tiene un transistor que tira del cable a
0, y hay una resistencia que lo lleva a 1 cuando todas lo sueltan. Acá todo
eso se resume en una cuenta: **el cable de datos vale 1 solo si las dos
puntas lo sueltan**. De cuánto tiene que ser la resistencia, o cuánto tarda
el cable en subir, se ocupa la parte eléctrica, que se diseña con otras
herramientas.

Por eso cada punta tiene dos patas para el cable de datos en lugar de una:
`sda_suelta` (lo que hace: 1 lo suelta, 0 tira) y `sda_in` (lo que ve en el
cable). La caja hace de cable: calcula el Y de lo que suelta cada punta y se
lo da a las dos.

Tampoco hay dos aparatos de verdad. El controlador y el periférico son dos
circuitos en la misma simulación y comparten un solo reloj. En la vida real
cada aparato tiene el suyo.

## Cómo correrlo

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-i2c`) con las herramientas y una copia de
   esta carpeta adentro. La primera vez tarda unos minutos. La imagen ocupa
   unos 3,9 GB según el Docker de esta Mac. El número cambia de una
   instalación de Docker a otra: en una Mac con chip Apple, la imagen de la
   demo de WiFi, que es casi igual a esta, dio 5,2 GB. Comparte casi todo
   con la de la demo serie (`lambda-hdl-serie`): si esa ya está, lo nuevo
   ocupa unos 2 MB.
2. **Corre el recorrido** dentro de un contenedor. Son 11 pasos y tarda unos
   3 minutos en esta Mac. No escribe nada en la máquina.

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante
y después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas y para qué sirve cada una. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. |
| 4 | Muestra las piezas tal como están escritas: el modelo de cuatro renglones, las reglas del periférico, su circuito y la caja. |
| 5 | Lista los axiomas de cada teorema, para ver que no haya trampa. |
| 6 | Hace tres conversaciones y dibuja los dos cables. Prueba los 256 bytes y las 128 direcciones posibles. Deja al periférico solo contra otro controlador. Genera los archivos. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 busca casos que rompan lo que se le pide a cada circuito y al bus completo. También recibe el pedido que lambda-hdl rechazó, para ver qué responde. |
| 9 | firtool e Icarus Verilog: se simula el Verilog y se compara con Lean. Una de las simulaciones usa un cable de verdad de simulación. |
| 10 | Yosys cuenta cuántas piezas ocuparía en un chip. |
| 11 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un tramo de muestra, tal como sale (23 dic 2026; los segundos cambian un poco
de una corrida a otra):

```text
 $ sed -E -f herramientas/a_ecuaciones.sed salida/BusPlano_se_lee.smt2 > /tmp/BusPlano_se_lee.smt2
 $ z3 'tactic.default_tactic=(then simplify bit-blast sat)' /tmp/BusPlano_se_lee.smt2
   | unsat      [tardo 10 s]
   BIEN: se esperaba 'unsat'. En 170 tics (entran una escritura y una lectura seguidas), con
         cualquier dato, cualquier direccion y pidiendo en cualquier momento:
         toda lectura contestada devuelve lo ultimo que se escribio.
         Este pedido lleva esa sola afirmacion. Con las diez juntas, a 170 tics,
         Z3 tardo 3 minutos cuando lo medimos; por eso se piden por separado.

 $ sed -E -f herramientas/a_ecuaciones.sed salida/BusPlano_lee_escrito.smt2 > /tmp/BusPlano_lee_escrito.smt2
 $ z3 'tactic.default_tactic=(then simplify bit-blast sat)' /tmp/BusPlano_lee_escrito.smt2
   | sat      [tardo 3 s]
   BIEN: se esperaba 'sat'. Control del pedido anterior. En esos 170 tics el bus llega a
         leer un byte distinto de 0. El periferico se enciende con un 0 guardado,
         asi que ese byte lo escribio alguien antes: Z3 arma solo la escritura y
         la lectura. El pedido anterior tampoco vale 'de vacio'.

 $ sed -E -f herramientas/a_ecuaciones.sed salida/BusRoto_bmc.smt2 > /tmp/BusRoto_bmc.smt2
 $ z3 'tactic.default_tactic=(then simplify bit-blast sat)' /tmp/BusRoto_bmc.smt2
   | sat      [tardo 0 s]
   BIEN: se esperaba 'sat'. Control negativo. Con el periferico roto a proposito (no suelta
         el cable despues de contestar), Z3 encuentra el error. La pregunta sirve.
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
| **Z3** | Un demostrador automático. | Se le pregunta, por ejemplo, "¿existe algún caso donde las dos puntas tiren del cable a la vez?". Deja las entradas libres y busca entre todas las combinaciones. Es una segunda opinión, aparte de Lean. |
| **Verilog** | El formato en que se entregan los circuitos digitales. No es una herramienta: es un archivo de texto. | lambda-hdl lo genera a partir del circuito. Es lo que leen las herramientas de fabricación. |
| **firtool** | Un traductor de circuitos, del proyecto CIRCT. | Genera el Verilog por un segundo camino, para comparar. |
| **Icarus Verilog** | Un simulador de Verilog. | Hace andar el Verilog como si fuera el chip, con los mismos pedidos, y se compara con lo que dio Lean. |
| **Yosys** | Un programa de código abierto que traduce el Verilog a las piezas físicas de un chip concreto. | Dice cuántas piezas ocuparía el circuito. |

El Z3 que se usa es el 5.4.1, la versión que fija lambda-hdl. En la imagen
hay otro, el 4.8.12 que trae Debian. Está ahí solo porque la imagen comparte
sus capas con la de la demo serie, que lo usa para una comparación. Acá no se
usa.

## Qué se ve al correrlo

El programa hace tres conversaciones seguidas y dibuja los dos cables, una
columna por tic. Salida real (23 dic 2026):

```text
  La historia:
    en el tic   2 se pide escribir 0xA7 en la direccion 0x50
    en el tic  84 se pide leer de la direccion 0x50
    en el tic 166 se pide escribir 0xFF en la direccion 0x21
  En la direccion 0x50 esta el periferico. En la 0x21 no hay nadie.

  Los dibujos: una columna por tic. En scl y sda, '#' = 1 y '.' = 0.
    parte  que se esta diciendo. Cada letra vale para su columna y las
           tres que siguen: A = arranque, 6 a 0 = los bits de la
           direccion, L = el sentido (0 escribir, 1 leer), R = respuesta,
           7 a 0 = los bits del dato, P = parada
    scl    el cable de reloj
    sda    el cable de datos. Se lo lee con el reloj en '#'
    tira   quien tira del cable de datos a 0: c = el controlador,
           p = el periferico, - = nadie (ahi sda queda en '#')

  a) La escritura, primera mitad: el arranque, la direccion 0x50 (en bits,
     1010000), el sentido (0 = escribir) y la respuesta del periferico.
    tic       0         10        20        30        40
              01234567890123456789012345678901234567890123456
    parte         A   6   5   4   3   2   1   0   L   R   7
    scl       ######...##..##..##..##..##..##..##..##..##..##
    sda       ####....####....####........................###
    tira      ----cccc----cccc----ccccccccccccccccccccpppp---
```

Qué mirar en el dibujo a):

- **La fila `tira`** dice quién tira del cable de datos. Donde tiene una
  letra, `sda` está en `.`: el cable vale 0 cuando alguien tira, y 1 cuando
  lo sueltan todos. Nunca tiran los dos a la vez.
- **Tic 4:** el arranque. El cable de datos (`sda`) baja y el reloj (`scl`)
  todavía está alto.
- **Tics 8 a 35:** los 7 bits de la dirección `0x50`, que es `1010000`. Se
  ven los dos unos (tics 8 a 11 y 16 a 19). Cada vez que `sda` cambia, `scl`
  está en `.`: cambia solo con el reloj bajo.
- **Tics 36 a 39:** el sentido. Vale 0: es una escritura.
- **Tics 40 a 43:** la respuesta. El controlador suelta el cable y el que
  tira es el periférico (la `p`). Reconoció su dirección.

El pedido se había tomado en el tic 2: le piden al controlador, que está
libre, y desde el tic siguiente queda ocupado.

La lectura, del lado del dato:

```text
  c) La lectura, segunda mitad: ahora el dato lo pone el periferico (mirar
     la fila tira). Despues, el controlador no tira en la respuesta: es su
     forma de avisar que no quiere mas.
    tic       120       130       140       150       160
              01234567890123456789012345678901234567890123456
    parte       R   7   6   5   4   3   2   1   0   R   P
    scl       #..##..##..##..##..##..##..##..##..##..##..####
    sda       ##....####....####........################..###
    tira      --pppp----pppp----pppppppp----------------cc---
```

- **Tics 126 a 157:** los 8 bits de `0xA7` (`10100111`), el byte que se había
  escrito antes. Ahora los pone el periférico: en `tira` hay una `p` en cada
  cero del dato, y el controlador no toca el cable.
- **Tics 158 a 161:** la segunda respuesta. En una lectura le toca al
  controlador, y no tira: en I2C es la forma de decir "no quiero más bytes".
- **Tics 162 a 164:** la parada. El controlador baja el dato, sube el reloj y
  después suelta el dato. En el tic 164 avisa que terminó.

Los otros dos dibujos muestran la segunda mitad de la escritura y el llamado
a la dirección `0x21`, donde no hay nadie: en la respuesta ninguno tira, el
cable queda en 1 y el controlador corta con la parada.

Después viene la tabla, y lo que lee un **analizador lógico de juguete**: un
programa aparte que mira solo los dos cables, sin saber nada de los
circuitos, y escribe lo que ve.

```text
  Las tres conversaciones:
    que se pide                          lo toma  avisa  contesto  leido  guardado
    escribir 0xA7 en la direccion 0x50       2     82     si       -     0xA7
    leer de la direccion 0x50               84    164     si     0xA7    0xA7
    escribir 0xFF en la direccion 0x21     166    210     no       -     0xA7
  Lo que ve un analizador logico enganchado a los dos cables:
        S A0a A7a P S A1a A7n P S 42n P
        (S = arranque, P = parada, a = contestaron, n = no contestaron;
         el primer byte de cada conversacion es la direccion corrida un
         lugar, con el sentido abajo: 0x50 escribir = A0, 0x50 leer = A1)
```

Los tics y los valores de la tabla los calculamos aparte, a mano; el programa
falla si Lean da otra cosa. También falla si alguno de los dos cables no
coincide, en alguno de los 216 tics, con lo calculado aparte.

Después el programa hace tres pruebas más:

- **Los 256 bytes.** Escribe y lee cada byte posible por el bus completo.
  Todos vuelven igual.
- **Las 128 direcciones.** Llama a cada dirección posible. El periférico
  contesta en una sola, la `0x50`. En las otras 127 nadie contesta, el
  controlador corta a los 44 tics y el byte guardado no cambia.
- **El periférico solo, contra otro controlador.** Los dos cables los maneja
  una señal escrita a mano, con otro ritmo, que hace cosas que nuestro
  controlador nunca hace. Una conversación cortada por la mitad no produce
  nada. Un arranque nuevo en medio de un dato descarta ese dato. Un
  controlador tres veces más lento anda igual. Y si lo llaman por otra
  dirección, no toca el cable.

## Qué queda demostrado

La prueba va en tres eslabones:

1. **Las reglas cumplen lo que queremos.** Las reglas del controlador y del
   periférico están escritas aparte, como funciones comunes de Lean. Sobre
   esas funciones se demuestra que lo que se escribe es lo que se lee
   ([`I2C/TeoremasReglas.lean`](I2C/TeoremasReglas.lean)).
2. **Cada circuito hace lo que dicen sus reglas**, tic por tic
   ([`I2C/TeoremasCircuito.lean`](I2C/TeoremasCircuito.lean)).
3. **La caja que se convierte a Verilog hace lo mismo que las dos puntas
   conectadas por los dos cables** ([`I2C/TeoremasBus.lean`](I2C/TeoremasBus.lean)).

Por lo tanto, el diseño completo cumple lo que queremos. Todo vale para
cualquier dato, cualquier dirección, cualquier cantidad de pedidos y
cualquier forma de hacerlos. No son casos de prueba.

La vara es **el modelo**: cuatro renglones que dicen qué tiene que pasar con
un pedido si el periférico tiene guardado el byte `g`.

```lean
def modelo (g : BitVec 8) (p : Pedido) : Respuesta × BitVec 8 :=
  if p.direccion == direccionPropia then
    if p.leer then ({ contesto := true, leido := g }, g)
    else ({ contesto := true, leido := 0#8 }, p.dato)
  else ({ contesto := false, leido := 0#8 }, g)
```

Es una variable de un byte: escribir la cambia, leer la devuelve, y un
llamado a otra dirección no hace nada.

| Teorema | Qué dice |
|---|---|
| `paso_ctrl`, `paso_per` | Un tic del controlador, o del periférico, es exactamente un paso de sus reglas. Vale para cualquier contenido de los registros y cualquier entrada. |
| `paso_bus` | Un tic de la caja es un tic de cada punta, con los dos cables entre las dos: cada punta ve, en ese mismo tic, lo que hace la otra. |
| `bus_escritura_guarda` | Si el bus toma un pedido de escribir en la dirección del periférico, 80 tics después avisa, dice que le contestaron, y el periférico tiene guardado ese dato. |
| `bus_lectura_devuelve` | Si toma un pedido de leer, 80 tics después avisa y muestra el byte que el periférico tenía. Lo guardado no cambia. |
| `bus_sin_respuesta` | Si llama a otra dirección, a los 44 tics avisa que nadie contestó. Lo guardado no cambia. |
| `bus_lo_escrito_se_lee` | Si se escribe y más tarde se lee, sin otro pedido en el medio, se lee lo que se escribió. |
| `bus_como_una_variable` | **El principal.** Cada vez que el bus está libre, la lista de respuestas que dio hasta ahí es la que da el modelo para la lista de pedidos que tomó, y el periférico tiene guardado lo que dice el modelo. Vale para listas de cualquier largo. |
| `bus_habla_uno_solo` | En ningún tic las dos puntas tiran del cable de datos a la vez. |
| `bus_cables_en_conversacion` | Durante una conversación, en los dos cables va exactamente lo que manda I2C, tic por tic: el arranque, la dirección, el sentido, la respuesta, el dato, la segunda respuesta y la parada. |
| `bus_cables_en_reposo` | Con el bus libre, los dos cables valen 1. |
| `bus_aviso_fue_pedido` | El bus no inventa avisos. Si avisa que terminó, es porque tomó un pedido 80 tics antes, o 44 si en esa dirección no había nadie. |
| `simulacion_eq` | La simulación del paso 6 y estos teoremas hablan del mismo circuito, tic por tic. |
| `pasan_el_chequeador` | Los tres diseños pasan el chequeador estático de lambda-hdl, con la conexión de ida y vuelta incluida. |

"Lo que manda I2C" es nuestra lectura del formato, escrita aparte de los
circuitos y de las reglas: dos funciones cortas, `relojEn` y `datoEn`, en
[`I2C/Especificacion.lean`](I2C/Especificacion.lean). No hay una
especificación oficial en Lean contra la cual comparar. El analizador de
juguete del paso 6 es una segunda lectura del formato, independiente de esa.

Cómo se llega a "cualquier dato y cualquier cantidad":

- **Cualquier dato.** Lean sigue una conversación entera, tic por tic, con el
  dato, la dirección y el byte guardado **sin fijar**. No prueba valores:
  hace la cuenta con letras, y lo que sale vale para todos a la vez. Son tres
  casos: una escritura, una lectura y un llamado a una dirección donde no hay
  nadie.
- **Cualquier cantidad.** Al terminar una conversación el bus queda otra vez
  en reposo. Y se demuestra que en cualquier tic el bus está en reposo o en
  algún punto de una conversación que el controlador tomó: no hay otra
  posibilidad. Entonces lo que vale para una conversación vale para todas las
  que siguen.

Los axiomas que usan (`propext`, `Classical.choice` y `Quot.sound`) son los
tres normales de Lean. No aparece `sorryAx` (prueba sin terminar) ni
`Lean.ofReduceBool` (confiar en el compilador).

## Qué se comprueba con las otras herramientas

Nada de esto es una demostración en Lean. Z3 revisa todas las entradas
posibles, pero sobre el archivo que lambda-hdl le arma y hasta cierta
cantidad de tics. firtool, Icarus Verilog y Yosys trabajan con casos.

**Z3** responde trece pedidos. `unsat` quiere decir "no existe ningún caso";
`sat`, "encontré uno".

| Pedido | Respuesta | Qué significa |
|---|---|---|
| `ControladorI2C_bmc` | `unsat` | En los primeros 50 tics, le pidan lo que le pidan y venga lo que venga por el cable de datos, el controlador no se pasa de las 20 partes de una conversación, y cuando está libre tiene los dos cables sueltos. |
| `ControladorI2C_induccion` | `unsat` | Si vale en un tic, vale en el siguiente: vale para siempre. |
| `ControladorI2C_termina` | `sat` | Existe una forma de que llegue a terminar una conversación: lo anterior no vale "de vacío". |
| `PerifericoI2C_bmc` | `unsat` | En 40 tics, hagan lo que hagan los dos cables (aunque no sea I2C), el periférico no cuenta más de 8 bits por byte, no queda en una fase que no existe y solo tira del cable cuando le toca. |
| `PerifericoI2C_induccion` | `unsat` | Lo mismo, para siempre. |
| `PerifericoI2C_guarda` | `sat` | Existe una señal que lo hace guardar un dato. Z3 la arma solo: un arranque, la dirección `0x50` bit por bit, el sentido y los 8 bits. |
| `BusPlano_traza` | `unsat` | El bus escrito en un solo módulo, tal como lo ve Z3, da en los 216 tics del paso 6 las mismas 9 salidas que dio en Lean la caja con sus dos piezas. |
| `BusPlano_bmc` | `unsat` | En 90 tics (entra una conversación entera), pidan lo que pidan y cuando lo pidan, las dos puntas nunca tiran del cable a la vez. Tampoco se rompe ninguna de las afirmaciones de cada punta. |
| `BusPlano_lectura` | `sat` | En ese plazo el bus llega a terminar una lectura contestada. |
| `BusPlano_se_lee` | `unsat` | En 170 tics (entran una escritura y una lectura seguidas), toda lectura contestada devuelve lo último que se escribió. |
| `BusPlano_lee_escrito` | `sat` | Control del anterior: en esos 170 tics el bus llega a leer un byte distinto de 0. El periférico se enciende con un 0, así que ese byte lo escribió alguien antes. |
| `BusRoto_bmc` | `sat` | **Control negativo.** Con el periférico roto a propósito (no suelta el cable después de contestar), Z3 encuentra el error. |
| `BusPlano_induccion` | `sat` | Ver abajo. |

Aparte de esos trece, el recorrido le pasa a Z3 el pedido que lambda-hdl
rechazó ([`salida/BusI2C_rechazado.smt2`](salida/BusI2C_rechazado.smt2)).
Z3 responde `sat` sin revisar nada del bus. No es un resultado sobre el
circuito: es el punto 4 de [más abajo](#qué-vimos).

**Por qué "BusPlano".** lambda-hdl no arma pedidos para la caja con sus dos
piezas adentro (punto 4 de [más abajo](#qué-vimos)). Los pedidos del bus
completo se arman con el mismo bus escrito en un solo módulo, que hace
nuestra función `aplanar` ([`I2C/Plano.lean`](I2C/Plano.lean)). Que ese
módulo es igual a la caja **no está demostrado**. Está comprobado de dos
formas: simulados en Lean dan lo mismo (las tres conversaciones y las 256
corridas de escribir y leer), y Z3 no encuentra ninguna diferencia contra la
traza (`BusPlano_traza`).

**Los dos ajustes para Z3.** Los pedidos del bus completo, tal como los
escribe lambda-hdl, Z3 no los responde. El recorrido lo muestra con el más
fácil, que tiene todas las entradas fijas: en 20 segundos no contesta. Con
dos ajustes, que no cambian la pregunta, responde en segundos:

1. lambda-hdl escribe cada pedido como definiciones anidadas (`define-fun`):
   cada tic se define a partir del anterior. Se lo reescribe como ecuaciones
   (`declare-const` más `assert`), que dicen lo mismo. Lo hace
   [`herramientas/a_ecuaciones.sed`](herramientas/a_ecuaciones.sed).
2. A Z3 se le indica la estrategia: pasar todo a bits y buscar
   (`tactic.default_tactic=(then simplify bit-blast sat)`).

Hacen falta los dos. Lo medimos con Z3 5.4.1 (23 dic 2026):

| Cómo se le da el pedido | Comparar con la traza (216 tics, entradas fijas) | El periférico roto (60 tics, entradas libres) |
|---|---|---|
| Tal cual lo escribe lambda-hdl | sin respuesta en 60 s | sin respuesta en más de 7 minutos |
| Tal cual, con la estrategia indicada | sin respuesta en 5 minutos | `sat` en 12,5 s |
| Como ecuaciones | `unsat` en 0,3 s | sin respuesta en 150 s |
| Como ecuaciones, con la estrategia indicada | `unsat` en 0,6 s | `sat` en 0,2 s |

"Sin respuesta" quiere decir que lo cortamos nosotros a ese tiempo. Los
pedidos de cada circuito solo son más chicos y responden tal cual, en un par
de segundos o menos.

**Hasta dónde llega Z3.** El último pedido de la tabla es el paso de
inducción para el bus completo, y responde `sat`. No es un error del
circuito. Z3 encuentra un estado de partida, elegido libremente, desde el
que algo se rompería: por ejemplo, las dos puntas tirando a la vez. La
inducción de un paso no sabe si el circuito puede llegar a ese estado, así
que no alcanza. Probamos también con 2, 4 y 8 pasos, y tampoco. Con Z3,
entonces, el bus completo queda revisado hasta 90 y 170 tics, y no más. Para
siempre, y para cualquier cantidad de pedidos, lo demuestra Lean.

Con cada circuito solo, en cambio, la inducción de un paso cierra. Para eso
hubo que agregar **afirmaciones de apoyo**: dos en el controlador y una en el
periférico. Dicen cosas que son ciertas pero que nadie pediría, como "con los
8 bits ya recibidos, el reloj está alto". Sin ellas Z3 responde `sat`. Lo
probamos: al controlador sin las suyas le alcanza con inducción de 4 pasos;
al periférico no le alcanza ni con 4.

Para poder escribirle a Z3 "se lee lo escrito" hubo que agregar a la caja
dos **registros testigo**: `anotado`, el último byte que se escribió, y
`era_lectura`, si el último pedido fue una lectura. Las afirmaciones de
lambda-hdl hablan de un solo tic; para comparar con algo que pasó 80 tics
antes hay que guardarlo.

**firtool** acepta el circuito y genera su Verilog.

**Icarus Verilog** hace tres simulaciones con los mismos tres pedidos, y las
tres coinciden con Lean en los 216 tics, en las nueve salidas:

- el Verilog que escribe lambda-hdl;
- el que sale por FIRRTL y firtool;
- los dos circuitos generados, pero unidos por un **cable de simulación** en
  lugar de la cuenta que escribe lambda-hdl
  ([`herramientas/bus_con_cable.sv`](herramientas/bus_con_cable.sv), escrito
  a mano). Verilog sabe simular un cable que vale 1 cuando nadie lo maneja y
  que cada punta puede tirar a 0 o soltar. Es lo más parecido al cable de
  verdad que se puede probar acá. Sirve para comprobar que "el Y de lo que
  suelta cada punta" es una buena forma de modelar ese cable.

**Yosys** arma el circuito con las piezas de un chip iCE40 de Lattice, un
chip programable chico y barato:

```text
   Number of cells:                203
     SB_CARRY                       12
     SB_DFF                          5
     SB_DFFESR                      54
     SB_DFFESS                       3
     SB_DFFSS                        2
     SB_LUT4                       127
```

Cómo leerlo:

- `SB_DFF...` es un flip-flop: una pieza que guarda un bit. Hay 64.
- `SB_LUT4` es una compuerta programable de hasta 4 entradas.
- `SB_CARRY` es una ayuda para sumar.

Los bits de memoria que escribimos son 71: 36 del controlador, 26 del
periférico y 9 de los dos registros testigo. Yosys cambió dos cosas por su
cuenta. Sacó los 9 bits de los testigos, que solo sirven para comprobar y no
manejan ninguna salida. Y guardó de otra forma la `fase` del periférico:
escrita es un número de 3 bits, pero Yosys reconoce que es una lista de 6
estados y pasa a usar un flip-flop por estado. Uno le sobra y lo saca: quedan
5, que son 2 más. 71 − 9 + 2 = 64.

Un iCE40 de los chicos, el HX1K, trae 1280 celdas: sobra lugar. En un aparato
de verdad las dos puntas no irían juntas: el controlador va en un chip y el
periférico en otro. Acá se cuenta la caja entera.

## Controles: falla cuando tiene que fallar

Un recorrido que siempre dice "todo bien" no sirve. Lo probamos rompiendo
cosas a propósito (23 dic 2026):

- **El periférico cambiado, para que no conteste cuando lo llaman.** Su
  regla `contestar` suelta el cable en lugar de tirar. Lean rechaza la
  demostración de que el circuito hace lo que dicen sus reglas (paso 3). La
  simulación del paso 6 muestra las tres conversaciones cortadas, como si no
  hubiera nadie, y avisa:
  `FALLO: el controlador aviso en [46, 128, 210], no en [82, 164, 210]`. Sin
  archivos generados fallan los pasos que siguen. El recorrido termina con
  `HUBO 37 FALLA(S)` y el comando da error.
- **Un cambio que en el bus no se nota.** A la regla `parada` del periférico
  le sacamos un renglón: al ver una parada ya no suelta el cable de datos.
  Dentro de la caja eso no cambia nada, porque mientras el periférico tira,
  el cable está en 0 y no le puede llegar una parada. Los dibujos, la tabla
  y las pruebas del paso 6 salen iguales, y las tres simulaciones del paso 9
  dan bien. Lo encuentran Lean y Z3, que miran al periférico solo, con
  cualquier cosa en los cables: Lean rechaza la demostración (paso 3) y Z3
  encuentra el caso en los dos pedidos del periférico (paso 8). Cambian
  además 6 archivos generados (paso 11). Termina con `HUBO 10 FALLA(S)`.
- **Un archivo de `salida/` cambiado** (un renglón agregado a `BusI2C.sv`).
  Falla solo el paso 11: `HUBO 1 FALLA(S)`.

El segundo control muestra para qué sirve cada herramienta. Una simulación
prueba los casos que uno pensó. Lean y Z3 revisan todos, también los que
nadie pensó.

Además, cada corrida lleva controles adentro:

- En el paso 6, el chequeador de lambda-hdl recibe **tres cajas mal armadas**
  y las tiene que rechazar: un nombre mal escrito en el cable de datos, el
  reloj del periférico sin conectar, y un periférico que contesta en el
  mismo tic en que mira el cable (un lazo de verdad).
- En el paso 6 se prueba un **periférico roto**, que no suelta el cable
  después de contestar. Es un error conocido en I2C: el cable queda trabado
  en 0. Se escribe `0xA7` y queda guardado `0x00`, y las dos puntas tiran a
  la vez durante 12 tics.
- En el paso 8, Z3 tiene que encontrar ese mismo error (`BusRoto_bmc`).

## Qué usamos de lambda-hdl y qué vimos al usarlo

Esta sección es el registro para la revisión. Todo está comprobado sobre la
revisión `f262f06` de lambda-hdl (6 dic 2026).

### Qué usamos

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| El lenguaje (`Core.Builder`): `buildModule`, `inputBit`, `inputBV`, `reg`, `whenRule`, `alwaysRule`, `<==`, `output` | Escribir el controlador, el periférico y la caja. | Bien. Cada regla del protocolo quedó como una regla del circuito, con su comentario al lado, y se lee de corrido. |
| `submodTyped`, `SubInputWire.bind` y `.out` | Meter los dos circuitos adentro de la caja y conectarlos. | Bien, salvo para el cable de ida y vuelta: ahí hay que escribir dos nombres a mano (punto 3). |
| `assertProp` y `coverProp` | Declarar lo que nunca debe pasar y lo que tiene que poder pasar. | Bien para cosas de un solo tic. Para "se lee lo escrito" hicieron falta dos registros testigo (punto 11). |
| La semántica de referencia: `stepModule`, `initModState`, `stepDesign`, `initDesignState`, `runDesign` | Sobre ella están hechas las demostraciones y la simulación. | Bien. Resuelve sola la ida y vuelta entre los dos circuitos (punto 2). |
| `Streaming.stepModule_plain` | Un tic del controlador y un tic del periférico (no tienen cables internos). | Bien. |
| `StepCongr.stepModule_eq`, `combRound` y `subStepFn` | Desarmar en etapas un tic de la caja. | Sirven, pero son la única ayuda que hay para un circuito con otros adentro (punto 8). |
| `Support.stepN` y `Streaming.outN` | Hablar de "el tic `n`" en los teoremas. | Bien. |
| Las tácticas `bv_cases` y `bv_bits` | Abrir un vector de bits en todos sus valores y comparar dos vectores bit por bit. | Bien. |
| `Check.checkDesign` | El chequeo estático de los tres diseños y de las tres cajas mal armadas. | Bien. Acepta la ida y vuelta y rechaza las tres cajas malas con mensajes claros. Dejarlo como teorema costó (punto 7). |
| `Schedule.reportSchedule` | El análisis de reglas. | Marca conflictos que no pueden pasar (punto 10). |
| `Backend.Verilog.emitDesign` | El Verilog de la caja con los dos adentro. | Bien. Simulado, coincide con Lean. |
| `Backend.FIRRTL.emitDesign` | El FIRRTL, para firtool. | Bien. firtool lo acepta y su Verilog también coincide. |
| `Backend.SMT2`: `emitBMC`, `emitKInductionStep`, `emitCoverBMC` | Los pedidos a Z3 de cada circuito solo y del bus en un solo módulo. | Bien con los chicos. Los del bus completo Z3 no los responde tal cual (punto 6). |
| `Backend.SMT2.emitDesignBMC` y los otros cinco generadores para diseños con piezas adentro | Los pedidos a Z3 de la caja. | No sirven para esta caja: la rechazan los seis (punto 4). |
| `Backend.SMT2.emitTraceEquivCheck` | Comparar el bus en un solo módulo, tal como lo ve Z3, con lo que dio Lean. | Bien, con los dos ajustes. Es una buena pieza: sirve de puente entre Lean y Z3. |
| `AutoPipeline.substRefs` | Cambiar los nombres de las señales al escribir el bus en un solo módulo. | Bien. Es de otra parte del repo (la que reparte un circuito en etapas); nos sirvió para esto. |
| `Sim.VCD.dumpVCD` | La forma de onda de las tres conversaciones. | Bien. |

### Qué vimos

1. **lambda-hdl no trae nada de I2C, ni patas de dos sentidos.** La palabra
   I2C aparece una sola vez en todo el repo: en su hoja de ruta, donde anota
   como pendientes las patas de dos sentidos ("Pads"). Para hablar con otros
   aparatos trae un transmisor serie y un maestro SPI
   (`Protocols/Peripherals.lean`). El controlador, el periférico y la caja de
   esta demo son nuevos. Se puede modelar igual, partiendo el cable en "lo
   que suelto" y "lo que veo" y haciendo la cuenta en la caja. Es la idea
   con que el propio repo presenta las patas de dos sentidos en su demo para
   Tiny Tapeout (`uio_in`, `uio_out` y `uio_oe`), aunque ahí las usa solo
   como entradas.
2. **Dos circuitos que se alimentan entre sí: casi todo lambda-hdl lo
   acepta, y está bien que lo acepte.** En la caja, lo que ve el controlador
   depende de lo que saca el periférico, y al revés. No es un lazo: lo que
   saca cada punta depende solo de sus registros. El chequeador lo acepta, y
   rechaza un lazo de verdad (lo probamos). La semántica repite 9 veces la
   ronda en que calcula los cables; a este bus le alcanza con la primera, y
   está demostrado (`paso_bus`). Los generadores de Verilog y de FIRRTL lo
   escriben bien, y firtool lo acepta.
3. **Para escribir esa conexión hay que nombrar dos salidas a mano.**
   `submodTyped` devuelve las salidas de un circuito recién después de
   declararlo con todas sus entradas conectadas. El controlador se declara
   primero y necesita el cable de datos, que se arma con una salida suya y
   una del periférico. En ese momento no existe ninguna de las dos.
   Escribimos los dos nombres a mano (`.ref .bit "u_c_sda_suelta"` y
   `.ref .bit "u_p_sda_suelta"`). El chequeador revisa después que existan:
   con un nombre mal escrito dice `Undefined signal reference`. Funciona,
   pero se pierde la ayuda de los nombres con tipo justo en la conexión más
   delicada. Vendría bien poder declarar primero los circuitos y conectarlos
   después.
4. **Los generadores de pedidos para Z3 de diseños con piezas adentro
   rechazan esta caja.** Son seis y probamos los seis. Los cuatro
   `emitDesign…` (`BMC`, `KInductionStep`, `CoverBMC` y `TraceEquivCheck`)
   ordenan las piezas enteras, no señal por señal. Como cada pieza necesita
   algo de la otra, lo toman por un lazo. Es un límite que el código declara
   en un comentario (`subCombSchedule`, en `Backend/SMT2.lean`), y que sus
   propias pruebas registran como rechazo esperado con otro diseño
   (`refusals`, en `Examples/Regressions.lean`). En lugar del pedido escriben
   `; ERROR: SMT2 self-check failed: undefined symbol '__lambdahdl_combinational_cycle_or_unsupported__' (fail-closed)`,
   que no dice que el diseño está bien y que el límite es del generador. Los
   dos `emitCompositional…` también la rechazan, con un mensaje que sí nombra
   el problema: `compositional checking: cyclic wire/instance dependency graph`.
   El chequeador, que mira señal por señal, acepta la misma caja.

   **Ese rechazo no siempre falla del lado seguro.** El pedido rechazado
   queda reducido a `(assert true)`, y a eso Z3 responde `sat`. En un pedido
   de "nunca pasa" (`emitDesignBMC`), `sat` se lee como "encontré un error":
   es una alarma, está bien. Pero `emitDesignCoverBMC` arma pedidos de
   "existe un caso", donde `sat` es la respuesta buena. Quien mire solo lo
   que dice Z3 cree que el caso se alcanza. El comentario de esa función dice
   que al rechazar da `unsat`, y así lo hace cuando rechaza por otros
   motivos; el que deja `(assert true)` es el autochequeo general
   (`guardScript`). Lo vimos con esta caja (23 dic 2026), y el recorrido lo
   muestra en el paso 8: el pedido rechazado queda guardado tal cual en
   [`salida/BusI2C_rechazado.smt2`](salida/BusI2C_rechazado.smt2), se lo
   pasa a Z3 y Z3 responde `sat`. Es el único archivo de `salida/` que trae
   la línea `; ERROR`: los demás pedidos pasan por un control de nuestro
   programa que no deja escribir uno así.

   lambda-hdl tiene esa misma defensa en su propio generador: `writeSMT2`
   (en `Examples/Regressions.lean`) se niega a escribir un pedido que
   empiece con `; ERROR`. Dentro de su flujo, entonces, un pedido rechazado
   no llega a Z3. El problema aparece cuando se usa la función suelta y el
   archivo lo escribe otro programa, como acá.

   Lo avisamos en el repo de lambda-hdl el 28 dic 2026: es el
   [issue 37](https://github.com/lambdaclass/lambda-hdl/issues/37), en
   inglés. Trae un ejemplo más chico que esta caja (dos celdas de un bit en
   anillo), dónde está el origen en su código y un arreglo posible, de pocas
   líneas.
5. **No hay una pasada que escriba un diseño en un solo módulo.** La
   escribimos para este caso: `aplanar`, unas 40 líneas en
   [`I2C/Plano.lean`](I2C/Plano.lean). Sirve para un solo nivel de piezas,
   y para piezas sin cables internos ni memorias. No está demostrado que el
   resultado sea igual a la caja: está comprobado con simulación y con Z3.
   Una pasada general dentro de lambda-hdl, con su demostración, resolvería
   el punto 4 para cualquier diseño.
6. **Los pedidos grandes, tal como los escribe lambda-hdl, Z3 no los
   responde. Ni siquiera el Z3 que el repo fija.** En la demo serie lo vimos
   solo con un Z3 viejo. Acá, con pedidos más grandes, pasa con el 5.4.1. La
   tabla de arriba muestra que hacen falta dos ajustes juntos: escribir
   ecuaciones en lugar de definiciones anidadas, e indicarle a Z3 la
   estrategia. Con los dos, el pedido que no respondía en más de 7 minutos
   responde en 0,2 segundos. Aun así, los pedidos crecen rápido con los
   tics. Con los dos ajustes, las diez afirmaciones del bus a 46 tics llevan
   medio segundo, a 84 tics 2,6 segundos, a 120 tics 12 segundos y a 170
   tics 3 minutos. lambda-hdl podría escribir las ecuaciones directamente, o
   documentar la estrategia.
7. **Dejar como teorema que un diseño pasa el chequeador no sale como dice
   el repo.** Un comentario de `Check.lean` propone
   `theorem ... : checkDesign d = .ok () := rfl`, y otro de `CheckSupport.lean`
   dice que se prueba con `decide +kernel` o con `rfl`. Con estos circuitos
   no anda ninguna de las dos. Con `rfl`, Lean se rinde al minuto con el
   periférico (se le acaba el límite de trabajo), y con el controlador y con
   el bus no respondió en 3 minutos. Con `decide +kernel` no compila: falta
   la instancia que le permite decidir esa igualdad. Dando una vuelta por un
   sí o no (`pasa`, en
   [`I2C/TeoremasCircuito.lean`](I2C/TeoremasCircuito.lean)), el núcleo de
   Lean revisa cada diseño en 4 a 13 segundos. En la demo serie, con
   circuitos más chicos, `rfl` alcanzaba.
8. **Sus teoremas de comportamiento son todos sobre circuitos sin otros
   adentro.** Es lo mismo que vimos en la demo serie. Para la caja hubo que
   escribir los lemas: que un tic de la caja es un tic de cada punta
   (`paso_bus`). Acá suma una dificultad: como los dos circuitos se
   alimentan entre sí, hay que demostrar que la primera ronda de cables ya
   deja todo en su valor final. Son unas 370 líneas, de las 1800 que suman
   las demostraciones, y hoy habría que repetirlas para cada caja nueva.
9. **Falta el lema que une la simulación con los teoremas.** Se simula con
   `runDesign` y los teoremas se escriben con `outN`. También lo vimos en la
   demo serie. Está demostrado acá para cualquier diseño
   (`runDesign_eq_outN`); son pocas líneas.
10. **El análisis de reglas no mira las guardas.** En el controlador cuenta
    25 pares de reglas "en conflicto", de 78. En el periférico, 53 de 66.
    Cuenta como conflicto dos cosas (`classifyPair`, en
    `Core/Schedule.lean`): que dos reglas escriban el mismo registro, o que
    cada una lea un registro que la otra escribe. Lo segundo no cambia lo
    que hace el circuito, porque todas las reglas leen los valores de antes
    del tic. Lo primero sí importaría, y es lo que probamos. Con todos los
    casos de lo que miran las guardas (2048 en el controlador y 524288 en el
    periférico), nunca valen a la vez dos reglas que escriban el mismo
    registro. El número del análisis no sirve para saber si hay un problema.
11. **Lo que tarda muchos tics no se puede escribir directo como
    afirmación.** Las afirmaciones hablan de un solo tic. Para "se lee lo
    escrito" hubo que agregar dos registros testigo. Y para que la inducción
    cierre en cada circuito hubo que agregar tres afirmaciones de apoyo,
    que hay que encontrar a mano.
12. **Los generadores coinciden entre sí, también con la ida y vuelta.** El
    Verilog directo, el que sale por FIRRTL y firtool, y los pedidos a Z3 dan
    lo mismo que Lean en todo lo que probamos. Esto es comprobación con
    casos: los generadores no están demostrados.
13. **Una regla no se puede imprimir.** Para listar en el paso 6 qué escribe
    cada regla hubo que armar el listado a mano: las reglas no traen una
    forma de mostrarse.

## Lo que esta demo no es

- **No hay dos aparatos de verdad ni cables.** Es una simulación, y los dos
  circuitos comparten un solo reloj. No está modelado que cada aparato tenga
  su reloj, ni la sincronización de las entradas del periférico.
- **No aparecen voltajes, ni la resistencia que mantiene los cables en 1.**
  lambda-hdl describe la lógica, no la electricidad. El cable de datos es
  una cuenta.
- **Es I2C en su forma más simple:** un controlador, un periférico y un byte
  por conversación. No están las conversaciones de varios bytes, el arranque
  repetido que usa un controlador para leer un registro, las direcciones de
  10 bits, varios controladores en el mismo bus, ni que el periférico frene
  el reloj cuando necesita tiempo.
- **Cada bit dura 4 tics** para que el dibujo entre en pantalla. En un
  aparato real son muchos más: depende del reloj y de la velocidad elegida.
- **No se probó en una placa.** Falta ubicar las piezas en el chip y armar el
  archivo que se graba; tampoco medimos velocidad.
- **Las demostraciones hablan del circuito según Lean**, encendido desde
  cero. Que el Verilog generado haga lo mismo está comprobado con casos, no
  demostrado: lambda-hdl todavía no demuestra sus generadores.
- **Lo que Z3 revisa del bus completo es el bus escrito en un solo módulo.**
  Que sea igual a la caja está comprobado, no demostrado.

## Archivos

| Archivo | Qué es |
|---|---|
| [`I2C/Especificacion.lean`](I2C/Especificacion.lean) | Las reglas del controlador, del periférico y de los dos conectados, como funciones comunes de Lean. Y el modelo: lo que se espera del bus. No son circuitos: son la vara para medir. |
| [`I2C/Circuitos.lean`](I2C/Circuitos.lean) | Los circuitos: el controlador, el periférico y la caja. |
| [`I2C/Plano.lean`](I2C/Plano.lean) | `aplanar`: escribe la caja en un solo módulo. Se usa solo para los pedidos a Z3. |
| [`I2C/TeoremasReglas.lean`](I2C/TeoremasReglas.lean) | Eslabón 1: sobre las reglas, lo que se escribe es lo que se lee. |
| [`I2C/TeoremasCircuito.lean`](I2C/TeoremasCircuito.lean) | Eslabón 2: cada circuito hace lo que dicen sus reglas. |
| [`I2C/TeoremasBus.lean`](I2C/TeoremasBus.lean) | Eslabón 3: la caja hace lo mismo que las dos puntas conectadas. Los teoremas finales. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | El programa que simula y escribe `salida/`. Ahí están también el analizador de juguete, las cajas mal armadas y el periférico roto. |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso. |
| [`herramientas/banco_i2c.sv`](herramientas/banco_i2c.sv) | El banco de prueba para simular el Verilog. |
| [`herramientas/bus_con_cable.sv`](herramientas/bus_con_cable.sv) | Las dos puntas unidas por un cable de simulación. Escrito a mano. |
| [`herramientas/a_ecuaciones.sed`](herramientas/a_ecuaciones.sed) | Reescribe un pedido para Z3 como ecuaciones (punto 6). |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. Los pedidos para Z3 del bus completo no están: pesan varios MB y se generan en cada corrida. Sí está el pedido que lambda-hdl rechazó (punto 4 de [Qué vimos](#qué-vimos)). |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión `f262f06` de lambda-hdl. |
