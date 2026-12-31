# Una alarma de gas hecha con lambda-hdl

**Para qué sirve esto:** mostrar cómo se modela un aparato electrónico con
[`lambda-hdl`](https://github.com/lambdaclass/lambda-hdl), de punta a punta.
Se escribe el circuito, se demuestra que cumple sus reglas, se simula y se
llega a la lista de piezas que ocuparía en un chip.

lambda-hdl es un lenguaje para describir circuitos digitales, escrito dentro
de Lean 4. La revisión general de la herramienta está en
[`../lambda-hdl/README.md`](../lambda-hdl/README.md). Acá hay un solo ejemplo.
Hay otras cinco demos aparte: la comunicación serie, en
[`../lambda-hdl-serie/`](../lambda-hdl-serie/), el bus I2C, en
[`../lambda-hdl-i2c/`](../lambda-hdl-i2c/), una trama WiFi, en
[`../lambda-hdl-wifi/`](../lambda-hdl-wifi/), una guardia contra la doble
firma, en [`../lambda-hdl-guardia/`](../lambda-hdl-guardia/), y un filtro de
ruido rehecho para ir más rápido, en
[`../lambda-hdl-filtro/`](../lambda-hdl-filtro/).

Para verlo andar hace falta solo Docker:

```bash
cd tooling/lambda-hdl-alarma
```

```bash
bash correr-en-docker.sh
```

## El aparato

```text
  SENSOR DE GAS ---"hay gas: sí / no"----> +----------+
  (por ejemplo, un MQ135)                  | NUESTRO  |
                                           | CIRCUITO |---> LED (prendido / apagado)
  BOTÓN ----------"apretado: sí / no"----> +----------+
```

Es un detector de gas como el de una cocina. El circuito es la parte que
decide cuándo prender la luz. Sus reglas:

1. Al encender, el sensor está frío y miente. Durante 8 ciclos de reloj no se
   le hace caso.
2. La luz se prende cuando el sensor avisa "gas" tres ciclos seguidos. Un
   aviso más corto se toma como ruido.
3. Una vez prendida, la luz no se apaga sola, aunque el gas se vaya.
4. El botón la apaga, salvo que en ese momento haya gas sostenido.

Un "ciclo" es un tic del reloj del circuito. Los números (8 y 3) son chicos a
propósito, para que la historia entre en pantalla. En un aparato real
dependen del reloj y de la hoja de datos del sensor.

Del sensor se usa la pata digital que traen los módulos armados: dice "hay
gas" o "no hay gas", según un umbral que se ajusta en el módulo. Según el
módulo, esa pata puede venir invertida; se resuelve negando la entrada.

## Por qué no aparecen resistencias ni transistores

Un aparato tiene dos partes:

- **La parte eléctrica.** Son voltajes y corrientes. Ahí están la resistencia
  que cuida al LED (sin ella se puede quemar) y la parte del sensor que
  convierte el gas en una señal.
- **La parte lógica.** Es la decisión: ¿prendo la luz o no? Se escribe en
  ceros y unos.

lambda-hdl describe **solo la parte lógica**. Para lambda-hdl, un cable vale 0
o 1 en cada tic del reloj. No existe "2,7 voltios" ni "15 miliamperes".

**Las resistencias** no se pueden escribir, por eso mismo. Una resistencia no
decide nada: solo limita la corriente. Es un dato de la parte eléctrica.

**Los transistores** sí están, y son muchos, pero no los escribe uno. Cada
compuerta de un chip está hecha de transistores. Uno escribe la lógica ("si
hay gas tres veces seguidas, prender") y una herramienta la traduce a las
piezas del chip. Esa traducción es el paso 10 del recorrido. Es parecido a
escribir un programa: uno no escribe los transistores del procesador que lo
corre.

Entonces, en un aparato armado quedarían tres cosas:

| Parte | Qué es | Con qué se diseña |
|---|---|---|
| El chip con nuestro circuito | La decisión, en ceros y unos | lambda-hdl (esto) |
| La resistencia del LED | Limita la corriente de la luz | Cuenta eléctrica, con la hoja de datos del LED |
| El módulo del sensor | Convierte el gas en "sí / no" | Ya viene armado |

Esta demo cubre la primera fila.

## Cómo correrlo

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-alarma`) con las herramientas y una copia
   de esta carpeta adentro. La primera vez tarda unos minutos. La imagen
   ocupa unos 3,8 GB según el Docker de esta Mac. El número cambia de una
   instalación de Docker a otra.
2. **Corre el recorrido** dentro de un contenedor. Son 11 pasos y tardó
   82 segundos en esta Mac. No escribe nada en la máquina.

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante
y después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas y para qué sirve cada una. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Muestra las reglas y el circuito. |
| 4 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. |
| 5 | Lista los axiomas de cada teorema, para ver que no haya trampa. |
| 6 | Le cuenta una historia al circuito y genera los archivos. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 busca un caso que rompa la regla del sensor frío. |
| 9 | firtool y Icarus Verilog: se simula el Verilog y se compara con Lean. |
| 10 | Yosys cuenta cuántas piezas ocuparía en un chip. |
| 11 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un paso de muestra, tal como sale (23 dic 2026):

```text
==============================================================================
 PASO 8 de 11: Z3 revisa los pedidos (herramienta que no es Lean)
==============================================================================
 Que:    Z3 es un demostrador automatico. lambda-hdl le arma, a partir del
         circuito, preguntas del tipo 'existe algun caso donde...?'
           unsat = no existe ninguno.
           sat   = existe: encontro un caso.
 Donde:  Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6.

 $ z3 salida/AlarmaGas_bmc.smt2
   | unsat
   BIEN: se esperaba 'unsat'. En 16 ciclos desde el arranque, la luz nunca se prende con el sensor frio.

 $ z3 salida/AlarmaGas_induccion.smt2
   | unsat
   BIEN: se esperaba 'unsat'. Paso de induccion: si eso vale en un ciclo, vale en el siguiente. Con el anterior, vale para siempre.

 $ z3 salida/AlarmaGas_se_prende.smt2
   | sat
   BIEN: se esperaba 'sat'. La luz llega a prenderse de verdad (la propiedad no vale 'de vacio').

 $ z3 salida/AlarmaRota_bmc.smt2
   | sat
   BIEN: se esperaba 'sat'. Control negativo: en una alarma rota a proposito, que no espera el calentamiento, Z3 encuentra el error.
```

Y la última línea:

```text
 RESULTADO FINAL: TODO BIEN. Ningun paso fallo.
```

Probado solo en esta Mac (Intel). La imagen es para `linux/amd64`; en una Mac
con chip Apple corre por emulación. Ahí no lo probamos. La receta baja Lean
igual que la de la demo de la trama WiFi
([`../lambda-hdl-wifi/`](../lambda-hdl-wifi/)). Esa sí se armó y corrió bien
en una M3: lo cuenta su README.

Sin Docker se puede correr solo la parte de Lean, con
[elan](https://github.com/leanprover/elan) instalado: `bash correr.sh`.

## Las herramientas, una por una

| Herramienta | Qué es | Para qué se usa acá |
|---|---|---|
| **Lean** | Un lenguaje de programación que además revisa demostraciones. | Ahí están escritos el circuito y sus teoremas. Compilar es revisar las demostraciones. También corre la simulación. |
| **Z3** | Un demostrador automático. | Se le pregunta "¿existe algún caso donde la luz se prenda con el sensor frío?". Responde que no. Es una segunda opinión, aparte de Lean. |
| **Verilog** | El formato en que se entregan los circuitos digitales. No es una herramienta: es un archivo de texto. | lambda-hdl lo genera a partir del circuito. Es lo que leen las herramientas de fabricación. |
| **firtool** | Un traductor de circuitos, del proyecto CIRCT. | Genera el Verilog por un segundo camino, para comparar. |
| **Icarus Verilog** | Un simulador de Verilog. | Hace andar el Verilog como si fuera el chip, con la misma historia, y se compara con lo que dio Lean. |
| **Yosys** | Un programa de código abierto que traduce el Verilog a las piezas físicas de un chip concreto. | Dice cuántas piezas ocuparía el circuito. Ver más abajo. |

## Qué se ve al correrlo

El programa le cuenta al circuito una historia de 36 ciclos y muestra qué
hizo la luz. El sensor es simulado: la fila `gas` la inventamos nosotros.
Salida real (23 dic 2026):

```text
  Lo que paso, ciclo por ciclo (# = si, . = no):
    ciclo  0         1         2         3
           012345678901234567890123456789012345
    gas    ..#####...#..##..####......#####....
    boton  ........................#.....#..#..
    listo  ........############################
    led    ....................#####.....####..

  bien: la luz estuvo prendida en los ciclos esperados, [20, 21, 22, 23, 24, 30, 31, 32, 33]
  bien: el sensor se dio por listo desde el ciclo 8
```

Qué mirar:

- **Ciclos 2 a 6:** el sensor frío dice "gas" y la luz no se prende.
- **Ciclo 10, y ciclos 13 y 14:** dos avisos cortos. No pasa nada.
- **Ciclos 17 a 20:** gas sostenido. La luz se prende en el 20: se decide en
  el 19 y la salida lo muestra un ciclo después, porque es un registro.
- **Ciclos 21 a 24:** el gas se fue y la luz sigue, hasta el botón.
- **Ciclo 30:** botón con gas presente. La luz no se apaga.

Los ciclos en que la luz tiene que estar prendida los calculamos a mano
aparte; el programa falla si Lean da otra cosa.

## Qué queda demostrado

La prueba va en tres partes: el circuito hace lo que dicen las reglas; las
reglas cumplen lo que queremos; por lo tanto el circuito lo cumple. Todo vale
para cualquier secuencia de entradas y cualquier cantidad de ciclos, no para
algunos casos de prueba.

| Teorema | Qué dice |
|---|---|
| `paso` | Un ciclo del circuito es exactamente un paso de las reglas. |
| `sin_luz_con_el_sensor_frio` | La luz nunca está prendida con el sensor frío. |
| `listo_desde_el_ciclo_8` | El sensor se da por listo justo en el ciclo 8. |
| `sin_luz_durante_el_calentamiento` | En los ciclos 0 a 7 la luz está apagada, diga lo que diga el sensor. |
| `aviso_corto_no_prende` | Con la luz apagada, tras un ciclo sin gas sigue apagada los tres ciclos siguientes: hacen falta tres avisos seguidos. |
| `gas_sostenido_prende` | Con el sensor listo, tres avisos seguidos prenden la luz, esté como esté el botón. |
| `no_se_apaga_sola` | Prendida y sin botón, sigue prendida. |
| `el_boton_apaga` | Con botón y sin aviso de gas, se apaga. |

Los axiomas que usan (`propext`, `Classical.choice` y `Quot.sound`) son los
tres normales de Lean. No aparece `sorryAx` (prueba sin terminar) ni
`Lean.ofReduceBool` (confiar en el compilador).

## Qué se comprueba con las otras herramientas

Esto son casos, no demostraciones.

- **Z3** llega por su lado a que la luz nunca se prende con el sensor frío:
  16 ciclos desde el arranque más el paso de inducción. El **control
  negativo** es una alarma rota a propósito, que no espera el calentamiento:
  ahí Z3 tiene que encontrar el error, y lo encuentra.
- **firtool** acepta el circuito y genera su Verilog.
- **Icarus Verilog** simula los dos Verilog con la misma historia: coinciden
  con Lean en los 36 ciclos.
- **Yosys** arma el circuito con las piezas de un chip iCE40 de Lattice, un
  chip programable chico y barato. Salieron 21 piezas:

```text
   Number of cells:                 21
     SB_CARRY                        2
     SB_DFFESR                       7
     SB_LUT4                        12
```

Cómo leerlo:

- `SB_DFF...` es un flip-flop: una pieza que guarda un bit. Hay 7, uno por
  cada bit de memoria del aparato (4 de la espera, 2 de los avisos, 1 de la
  luz).
- `SB_LUT4` es una compuerta programable de hasta 4 entradas. Con esas se
  arman las decisiones.
- `SB_CARRY` es una ayuda para sumar.

Un iCE40 de los chicos, el HX1K, trae 1280 celdas: sobra lugar.

## Lo que esta demo no es

- **No hay sensor ni LED de verdad.** El sensor es una lista de sí/no.
- **No se probó en una placa.** Falta ubicar las piezas en el chip y armar el
  archivo que se graba; tampoco medimos velocidad. lambda-hdl trae una demo
  para la placa ULX3S que serviría de molde.
- **A un aparato real le faltan cosas:** sincronizar las entradas con el
  reloj, filtrar el rebote del botón y elegir los tiempos según el reloj y la
  hoja de datos del sensor.
- **Las demostraciones hablan del circuito según Lean.** Que el Verilog
  generado haga lo mismo está comprobado con casos, no demostrado: lambda-hdl
  todavía no demuestra sus generadores.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Alarma/Especificacion.lean`](Alarma/Especificacion.lean) | Las reglas, como una función común de Lean. No es un circuito: es la vara para medir. |
| [`Alarma/Circuito.lean`](Alarma/Circuito.lean) | El circuito: dos entradas, dos salidas, tres registros y cinco reglas. |
| [`Alarma/Teoremas.lean`](Alarma/Teoremas.lean) | Las demostraciones. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | El programa que simula la historia y escribe `salida/`. Ahí está también la alarma rota. |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso. |
| [`herramientas/banco_alarma.sv`](herramientas/banco_alarma.sv) | El banco de prueba para simular el Verilog. |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión `f262f06` de lambda-hdl. |
