# Un filtro de ruido hecho con lambda-hdl, y rehecho para ir más rápido

**Para qué sirve esto:** mostrar un caso donde lo que se gana con
[`lambda-hdl`](https://github.com/lambdaclass/lambda-hdl) es **velocidad**.
Es un ejemplo de electrónica: un filtro que saca el ruido de las lecturas de
un sensor. El filtro está armado dos veces, una simple y otra más rápida, y
está **demostrado** que las dos sacan lo mismo. No sale de ethlambda: es
electrónica común, la de cualquier aparato que lee un sensor.

Rehacer un circuito por dentro sin cambiar lo que hace se llama *refactor*.
El riesgo de un refactor es romper algo sin darse cuenta. Acá el cambio se
hace con red: un teorema dice que lo que sale no cambió, y después se mide
cuánto se ganó.

Un sensor entrega una lectura por tic del reloj: un número de 0 a 255. Cada
tanto una sale mal. El filtro mira las tres últimas y saca **la del medio**:

```text
entran:  20, 21, 200, 22, 23        (el 200 es ruido)
salen:   21, 22, 23                 (el 200 no sale)
```

Se responden cinco preguntas:

1. ¿El filtro rápido saca lo mismo que el simple? **Demostrado que sí**: para
   cualquier tira de lecturas, de cualquier largo, saca exactamente lo mismo,
   2 tics después.
2. ¿Y lo que sacan es un filtro? **Demostrado**: sale la del medio de tres
   lecturas seguidas, y una lectura mala suelta no sale nunca.
3. ¿Cuánto más rápido va? **Medido**: el filtro simple llega a unos 78
   millones de lecturas por segundo. El rápido, a entre 173 y 194 millones.
   Es más del doble, para un chip concreto, y cuesta 40 bits de memoria más.
4. ¿Y si el cambio se hace mal? Hay un filtro **roto a propósito**, con el
   error típico de este cambio. El chequeador de lambda-hdl lo acepta y una
   prueba con una rampa no lo nota. Lo descubren los teoremas, Z3, el
   comparador de Verilog y el evaluador de lambda-hdl.
5. ¿Y el Verilog, que es lo que se fabricaría? Herramientas que no son Lean
   **demuestran** que saca siempre lo mismo que un Verilog escrito a mano. Y
   que las piezas del chip que se miden sacan lo mismo que el Verilog.

**El beneficio que muestra es velocidad.** El consumo no se midió. Más abajo
está el detalle: [Qué se gana](#qué-se-gana-velocidad).

## Lo nuevo: partes de lambda-hdl que no habíamos usado

Las otras demos usan el lenguaje de lambda-hdl, su simulador, sus
generadores y su comparador de Verilog. Esta usa, **por primera vez**, las
partes de lambda-hdl que están hechas para este trabajo: partir un cálculo
en etapas, comparar dos versiones de un circuito y estimar la velocidad.

| Parte de lambda-hdl | Qué hace | Para qué se usó acá |
|---|---|---|
| `Pipeline.delayMatch` | Arma los registros que hacen esperar una señal. | Las dos esperas del filtro en etapas. Y, con un 0 donde iba un 1, el filtro roto. |
| `Pipeline.Pipe4Spec` y el teorema `pipe4_refines_spec` | Describe un cálculo partido en etapas (una "tubería") y demuestra qué sale por la punta. | Sobre ese teorema se apoya la demostración principal. |
| `AutoPipeline.autoPipelineModule` | Parte un cálculo en etapas **sola**: decide dónde van los registros. | Se le dio la cuenta del filtro. Eligió los mismos cortes que hicimos a mano. |
| `Estimate.reportPPA` | Estima la velocidad de un circuito sin salir de Lean. | Una primera cuenta, antes de medir: 7 niveles de compuertas contra 3. |
| `scripts/eval_design.py` | El evaluador de variantes: dice si una variante de un circuito puede reemplazar al original. | Aprueba el filtro en etapas como reemplazo del simple, y rechaza el roto. |
| `scripts/lec.py --cand-cells` | El comparador de Verilog, en el modo que compara contra las piezas de un chip. | Demostrar que las piezas cuya velocidad se mide sacan lo mismo que el Verilog. |
| `outChecked` | Lee la salida de un circuito que está adentro de otro. | Los circuitos que comparan dos filtros. |

Y una herramienta de afuera que tampoco habíamos usado: **nextpnr**, que
acomoda las piezas dentro de un chip y mide la velocidad.

Qué piezas ya conocidas se usaron y qué vimos al usarlas está más abajo:
[Qué usamos de lambda-hdl y qué vimos al usarlo](#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo).

lambda-hdl es un lenguaje para describir circuitos digitales, escrito dentro
de Lean 4. La revisión general de la herramienta está en
[`../lambda-hdl/README.md`](../lambda-hdl/README.md). Hay otras cinco demos
aparte: una alarma de gas, en [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/),
la comunicación serie, en [`../lambda-hdl-serie/`](../lambda-hdl-serie/), el
bus I2C, en [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/), una trama WiFi, en
[`../lambda-hdl-wifi/`](../lambda-hdl-wifi/), y una guardia contra la doble
firma, en [`../lambda-hdl-guardia/`](../lambda-hdl-guardia/).

Para verlo andar hace falta solo Docker:

```bash
cd tooling/lambda-hdl-filtro
```

```bash
bash correr-en-docker.sh
```

## El problema: lecturas con ruido

Un **sensor** mide algo: una temperatura, una presión, un nivel de luz. Un
conversor pasa esa medida a número. Al filtro le llega **una lectura por
tic**: un número de 8 bits, de 0 a 255. Un **tic** es un golpe del reloj del
circuito.

Cada tanto una lectura sale mal: un pico o una caída que no tiene nada que
ver con las de al lado. Eso es **ruido**: una interferencia, un falso
contacto.

El filtro más simple contra eso es **la mediana de tres**: mirar las tres
últimas lecturas y quedarse con la del medio. Ni la más chica ni la más
grande.

| Las tres lecturas | La del medio | Qué pasa |
|---|---|---|
| 20, 21, 200 | 21 | El pico de 200 no sale. |
| 24, 0, 25 | 24 | Una caída a 0 tampoco. |
| 20, 80, 80 | 80 | Un cambio de verdad sí pasa: con dos lecturas en 80 ya sale 80. |
| 21, 200, 200 | 200 | El límite: dos picos seguidos sí salen. |

Los cuatro renglones están como teoremas en
[`Filtro/Ejemplos.lean`](Filtro/Ejemplos.lean).

Por qué la del medio y no el promedio: el promedio de 20, 21 y 200 es 80. El
pico se mete en el resultado. La del medio lo deja afuera entero.

## Los dos filtros

Por fuera los dos son iguales:

| Señal | Tamaño | Qué es |
|---|---|---|
| `dato` (entrada) | 8 bits | La lectura de este tic. |
| `salida` (salida) | 8 bits | La lectura filtrada. |

Y los dos empiezan igual: **la ventana**, tres registros (`m0`, `m1` y `m2`)
con las tres últimas lecturas. Un **registro** guarda un valor de un tic al
siguiente.

Para sacar la del medio hacen falta **tres comparaciones**, una detrás de la
otra:

1. ordenar las dos primeras: queda una menor y una mayor;
2. tomar la menor entre esa mayor y la tercera;
3. tomar la mayor entre la menor del paso 1 y lo que dio el paso 2.

Con 20, 21 y 200: el paso 1 da menor 20 y mayor 21. El paso 2, la menor
entre 21 y 200, da 21. El paso 3, la mayor entre 20 y 21, da 21.

```text
SIMPLE:     [ventana] --> C1 C2 C3 --> [sal]
EN ETAPAS:  [ventana] --> C1 --> [r] --> C2 --> [r] --> C3 --> [sal]

C1, C2 y C3 son las tres comparaciones. Los corchetes son registros.
```

**El filtro simple** hace las tres comparaciones dentro de un mismo tic. Es
fácil de leer. Pero en un tic la señal tiene que atravesar todo lo que hay
entre un registro y el siguiente, y acá son tres comparaciones en fila. El
tic no puede durar menos que eso. Eso le pone un techo a la velocidad del
reloj.

**El filtro en etapas** hace una comparación por tic. Entre una y la otra
hay registros que guardan lo que se lleva calculado. Ahora en un tic se
atraviesa una sola comparación: el tic puede durar menos, y entran más
lecturas por segundo.

Es como una línea de montaje. En el filtro simple, un solo operario hace los
tres trabajos antes de soltar la pieza. En el de etapas hay tres operarios,
uno por trabajo, y la cinta avanza más seguido. Cada pieza tarda parecido en
salir, pero salen más piezas por minuto.

| | Filtro simple | Filtro en etapas |
|---|---|---|
| Registros | 4: `m0`, `m1`, `m2`, `sal` | 9: los mismos, más `lo1`, `hi1`, `espera_c_d0`, `mid2`, `espera_lo_d0` |
| Bits de memoria | 32 | 72 |
| Reglas | 2 | 6 |
| Comparaciones en fila dentro de un tic | 3 | 1 |
| Cuándo sale la respuesta | En el tic `t` | En el tic `t + 2` |

Los dos están en [`Filtro/Circuito.lean`](Filtro/Circuito.lean). La cuenta
de la mediana, como función común de Lean, está en
[`Filtro/Mediana.lean`](Filtro/Mediana.lean): es la vara contra la que se
miden los circuitos.

## Dónde está el riesgo: los registros de espera

Al partir en etapas, no todos los valores se usan en todas las etapas. La
tercera lectura no se usa en la etapa 1: se usa recién en la 2. Entonces
tiene que **esperar un tic** en un registro, para llegar a la etapa 2 junto
con las otras dos, ya ordenadas. Lo mismo le pasa a la menor que sale de la
etapa 1: se usa recién en la 3.

Si un valor no espera, llega un tic antes y se mezclan lecturas de tics
distintos. El circuito sigue andando y saca números. Pero no son los que
corresponden.

Para esas esperas lambda-hdl trae una pieza, `Pipeline.delayMatch`. Se le
dice cuántos tics tiene que esperar una señal y arma los registros. En el
filtro en etapas se usa dos veces, con 1 tic cada vez. Los registros
`espera_c_d0` y `espera_lo_d0`, con sus reglas, no están escritos en
`Circuito.lean`: los arma ella.

**El filtro roto a propósito** es el filtro en etapas con un solo cambio: la
espera de la tercera lectura vale 0 en lugar de 1. Es el error típico de
este refactor. Qué le pasa:

- **No filtra nada.** Saca cada lectura tal cual, 5 tics después. Un pico
  que entra, sale. Está demostrado (`el_roto_no_filtra`).
- **El chequeador estático de lambda-hdl lo acepta.** Está bien escrito: los
  nombres y los tamaños coinciden. Lo que tiene mal es lo que calcula.
- **Una prueba con una rampa no lo descubre.** Con lecturas que suben o
  bajan parejo saca lo mismo que el filtro bueno. También está demostrado
  (`en_subida_el_roto_no_se_nota`, `en_bajada_el_roto_no_se_nota`).
- **Lo descubren** los teoremas, Z3, el comparador de Verilog, el evaluador
  de lambda-hdl y cualquier prueba que tenga un pico.

## Por qué no aparecen el sensor ni el conversor

lambda-hdl describe la parte **lógica** de un circuito: lo que pasa con
ceros y unos de un tic al siguiente. Al filtro las lecturas le llegan ya
hechas número. Quedan afuera:

- **El sensor.** Es la parte analógica, la que mide. No se puede escribir
  con lambda-hdl.
- **El conversor**, que pasa la señal del sensor a un número de 8 bits.
- **De dónde sale el ruido.** Acá una lectura mala es un número que no tiene
  que ver con los de al lado, y nada más.

La lista completa está al final: [Lo que esta demo no es](#lo-que-esta-demo-no-es).

## Qué se gana: velocidad

**Velocidad: sí, y está medida.** nextpnr acomodó cada filtro dentro de un
chip programable, un iCE40 HX8K de Lattice, y midió cuál es la velocidad
máxima del reloj. Lo hizo 5 veces por filtro, porque el resultado cambia un
poco de un acomodo a otro. Medido el 30 dic 2026, en MHz (millones de tics
por segundo, o sea millones de lecturas por segundo):

| Acomodo | Filtro simple | En etapas, hecho a mano | En etapas, armado por lambda-hdl |
|---|---|---|---|
| 1 | 78,06 | 173,37 | 206,74 |
| 2 | 79,23 | 192,01 | 206,74 |
| 3 | 79,23 | 181,06 | 201,78 |
| 4 | 77,72 | 192,27 | 204,08 |
| 5 | 79,23 | 194,10 | 194,10 |

Comparando el peor acomodo en etapas con el mejor del simple, el filtro en
etapas va **2,2 veces más rápido**.

De dónde sale la diferencia. En el primer acomodo, el camino más lento entre
dos registros tarda:

| | Filtro simple | En etapas, hecho a mano | En etapas, armado por lambda-hdl |
|---|---|---|---|
| En las compuertas | 6,4 ns | 2,5 ns | 2,6 ns |
| En los cables que las unen | 6,4 ns | 3,3 ns | 2,2 ns |
| En total: lo mínimo que dura un tic | 12,8 ns | 5,8 ns | 4,8 ns |

En el filtro simple la señal atraviesa las tres comparaciones. En los de
etapas, una sola. No llega a ser 3 veces más rápido: en cada tramo hay un
costo fijo, el de los cables y el de los propios registros.

Los dos filtros en etapas tienen la misma cantidad de piezas y sacan siempre
lo mismo. Que den números distintos muestra cuánto se mueve esta medida de
un acomodo a otro: el hecho a mano solo ya va de 173 a 194.

**Lo que cuesta:**

- **40 bits de memoria más**: de 32 a 72 flip-flops.
- **Más piezas**: de 110 a 152. Ya acomodado en el chip son 9 celdas más: de
  92 a 101, de las 7680 que tiene.
- **La respuesta sale 2 tics después.** En tiempo es parecido, porque cada
  tic dura menos de la mitad. Desde que entra una lectura hasta que sale la
  mediana que la incluye pasan 2 tics en el filtro simple y 4 en el de
  etapas. Con el reloj al máximo de cada uno son 2 tics de 12,8 ns contra 4
  de 5,8 ns: unos 26 ns contra unos 23 ns. Es una cuenta nuestra sobre lo
  medido.

**Cuándo conviene.** Cuando las lecturas llegan muy seguido, o cuando el
filtro comparte el reloj con algo que tiene que ir rápido. Si las lecturas
llegan despacio, el filtro simple alcanza, ocupa menos y contesta 2 tics
antes.

**Lo que pone lambda-hdl.** Partir un cálculo en etapas es una técnica
conocida de la electrónica, y se puede hacer en cualquier lenguaje de
circuitos. Lo que suma lambda-hdl es poder hacerlo sin miedo:

- El cambio está **demostrado**: no se probó con ejemplos que los dos
  filtros den lo mismo. Vale para cualquier tira de lecturas.
- Trae la pieza que arma las esperas (`delayMatch`) y la descripción de una
  tubería de etapas con su teorema (`Pipe4Spec`).
- Puede hacer el cambio **solo** (`AutoPipeline`): se le da la cuenta y un
  tope, y pone los registros. Acá puso los mismos cinco que nosotros.
- Da una **estimación** antes de medir (`Estimate`): 7 niveles de compuertas
  en el filtro simple y 3 en el de etapas. La proporción se parece a lo que
  después midió nextpnr.
- Trae el **evaluador** que decide si una variante puede reemplazar al
  original, y el **comparador** que llega hasta las piezas del chip.

**Consumo: no se midió.** El filtro en etapas tiene más del doble de
flip-flops. Cuánto más gasta no lo sabemos.

**Seguridad: no es el tema de esta demo.** Para eso está la de la guardia
contra la doble firma.

## Cómo correrlo

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-filtro`) con las herramientas y una
   copia de esta carpeta adentro. La primera vez tarda unos minutos. La
   imagen ocupa unos 4,2 GB según el Docker de esta Mac; el número cambia de
   una instalación de Docker a otra. Comparte casi todo con las de las demos
   serie, I2C, WiFi y guardia: si alguna de esas ya está, lo nuevo es
   nextpnr, que ocupa unos 250 MB.
2. **Corre el recorrido** dentro de un contenedor. Son 14 pasos y tarda unos
   2 minutos en esta Mac. No escribe nada en la máquina.

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante
y después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas y para qué sirve cada una. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Muestra la cuenta y los dos circuitos tal como están escritos. |
| 4 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. Lista los teoremas principales. |
| 5 | Lista los axiomas de cada teorema, para ver que no haya trampa. |
| 6 | Simula: una historia de 17 tics y 2000 tics más. Prueba el filtro roto. Muestra lo que armó sola la pieza automática y la estimación de velocidad de lambda-hdl. Genera los archivos. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 responde 7 preguntas que arma lambda-hdl. |
| 9 | firtool e Icarus Verilog: se simula el Verilog por dos caminos y se compara con Lean. Python vuelve a hacer la cuenta. |
| 10 | El comparador de lambda-hdl demuestra que el Verilog generado saca siempre lo mismo que uno escrito a mano. |
| 11 | El evaluador de variantes de lambda-hdl aprueba el filtro en etapas y rechaza el roto. |
| 12 | Yosys pasa los filtros a piezas de un chip y las cuenta. El comparador demuestra que las piezas sacan lo mismo que el Verilog. |
| 13 | **La medida.** nextpnr acomoda las piezas en el chip y dice qué tan rápido puede ir cada filtro. |
| 14 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un tramo de muestra, tal como sale (30 dic 2026; los segundos cambian un poco
de una corrida a otra):

```text
 -- a) La variante: el filtro en etapas --

 $ python3 -I .lake/packages/lambda-hdl/scripts/eval_design.py Filtro --gen-dir /tmp/evaluador --sv /tmp/evaluador/variante_en_etapas.sv --allow-no-z3 --skip-pnr | grep ...
   | "verified_pass": true,
   | "result": "[LEC PROVED] Filtro: Filtro.sv == variante_en_etapas.sv"
   | "result": "[LEC PROVED] Filtro: Filtro.sv == variante_en_etapas_eval_ecp5_gates.v"
   [tardo 3 s]
   BIEN: se esperaba 'verified_pass: true'. El evaluador de lambda-hdl aprueba el
         filtro en etapas como reemplazo del simple con espera: sacan
         siempre lo mismo, tambien ya hecho piezas de un chip ECP5.

 -- b) Control: el filtro roto como variante --

 $ python3 -I .lake/packages/lambda-hdl/scripts/eval_design.py Filtro --gen-dir /tmp/evaluador --sv /tmp/evaluador/variante_rota.sv --allow-no-z3 --skip-pnr | grep ...
   | "verified_pass": false,
   | "result": "[LEC FAIL] Filtro: Filtro.sv vs variante_rota.sv: counterexample at cycle 6"
   | "result": "[LEC FAIL] Filtro: Filtro.sv vs variante_rota_eval_ecp5_gates.v: counterexample at cycle 6"
   [tardo 3 s]
   BIEN: se esperaba 'verified_pass: false'. Lo rechaza. Sin este control,
         'aprobada' no diria nada.
```

Y más abajo, la medida:

```text
 Resultado, en MHz (millones de lecturas por segundo), de 5 acomodos:
   filtro simple                 de 77.72 a 79.23
   filtro en etapas, a mano      de 173.37 a 194.10
   filtro en etapas, automatico  de 194.10 a 206.74

   BIEN: el filtro en etapas puede ir mucho mas rapido que el simple.
         Comparando el peor acomodo de etapas con el mejor del simple:
         2.2 veces mas rapido. (Se pide al menos 1.5 veces.)
```

Y la última línea:

```text
 RESULTADO FINAL: TODO BIEN. Ningun paso fallo.
```

Probado solo en esta Mac (Intel). La imagen es para `linux/amd64`; en una Mac
con chip Apple corre por emulación. Ahí no lo probamos. La receta de la
imagen es la misma que la de la demo de la trama WiFi
([`../lambda-hdl-wifi/`](../lambda-hdl-wifi/)), con una capa más, la de
nextpnr, hasta el punto en que se copia esta carpeta. La de WiFi sí se armó
y corrió bien en una M3: lo cuenta su README.

Sin Docker se puede correr solo la parte de Lean, con
[elan](https://github.com/leanprover/elan) instalado: `bash correr.sh`. La
medida de velocidad necesita las demás herramientas: va solo con Docker.

## Las herramientas, una por una

| Herramienta | Qué es | Para qué se usa acá |
|---|---|---|
| **Lean** | Un lenguaje de programación que además revisa demostraciones. | Ahí están escritos la cuenta, los circuitos y sus teoremas. Compilar es revisar las demostraciones. También corre la simulación. |
| **Z3** | Un demostrador automático. | Se le pregunta "¿existe alguna tira de lecturas con la que los dos filtros saquen distinto?". Deja las lecturas libres y busca entre todas. Es una segunda opinión, aparte de Lean. |
| **Verilog** | El formato en que se entregan los circuitos digitales. No es una herramienta: es un archivo de texto. | lambda-hdl lo genera a partir del circuito. Es lo que leen las herramientas de fabricación. |
| **firtool** | Un traductor de circuitos, del proyecto CIRCT. | Genera el Verilog por un segundo camino, para comparar. |
| **Icarus Verilog** | Un simulador de Verilog. | Hace andar el Verilog como si fuera el chip, con las mismas lecturas, y se compara con lo que dio Lean. |
| **Yosys** | Un programa de código abierto que lee Verilog. | Dos trabajos: armar la comparación de dos Verilog y traducir un Verilog a las piezas de un chip. |
| **ABC** | Un demostrador para circuitos. Viene con Yosys. | Demuestra que dos Verilog sacan siempre lo mismo. |
| **El comparador de lambda-hdl** (`scripts/lec.py`) | Un guion de lambda-hdl que usa Yosys y ABC. | Arma un circuito "comparador" con los dos Verilog adentro y demuestra que nunca sacan distinto. |
| **El evaluador de lambda-hdl** (`scripts/eval_design.py`) | Otro guion de lambda-hdl, montado sobre el comparador. | Se le da un circuito de referencia y una variante. Dice si la variante saca siempre lo mismo, también ya pasada a piezas de un chip. |
| **nextpnr** | **La nueva.** Un programa de código abierto que acomoda las piezas de un circuito dentro de un chip programable: decide en qué lugar va cada una y por dónde pasan los cables que las unen. | Después de acomodar, calcula cuánto tarda la señal en el camino más lento entre dos registros. De ahí sale la velocidad máxima del reloj. No hace falta tener el chip: nextpnr trae adentro sus tiempos. |
| **Python** | Un lenguaje de programación. | Vuelve a hacer la cuenta de otra manera: ordena las tres lecturas y se queda con la del medio. No sabe nada de Lean ni de lambda-hdl. |

En la imagen hay **dos Z3**. El que se usa es el 5.4.1, la versión que fija
lambda-hdl. El otro es el 4.8.12, el que trae Debian: está porque la imagen
comparte casi todo con la de la demo serie, que lo usa para una comparación.
Acá no se usa.

## Qué se ve al correrlo

El programa les da a los filtros una historia de 17 tics. Entra un pico de
200, después una caída a 0, y al final un cambio de verdad: la lectura sube
a 80 y se queda. Salida real (30 dic 2026):

```text
== G3. Simulacion en Lean (runDesign): una historia de 17 tics ==
  Entra una lectura por tic. Cada columna es lo que saca un filtro en ese
  tic. Los primeros tics sacan 0: todavia no les llego nada.

    tic  entra  simple  en etapas  roto   que pasa
      0     20       0          0     0
      1     21       0          0     0
      2     21       0          0     0
      3     22      20          0     0
      4    200      21          0     0    entra un pico: 200
      5     22      21         20    20
      6     23      22         21    21
      7     23      22         21    21
      8      0      23         22    22    entra una lectura caida a 0
      9     24      23         22   200 <- el roto deja salir el 200
     10     24      23         23    22 <- el bueno saca la del medio de 200, 22 y 23
     11     80      23         23    23    cambio de verdad: sube a 80 y se queda
     12     80      24         23    23
     13     81      24         23     0 <- el roto deja salir el 0
     14     81      80         24    24    el simple ya saca 80
     15     81      80         24    24
     16     81      81         80    80    el filtro en etapas ya saca 80

  ('<-' marca los tics donde el filtro roto saca distinto que el bueno.)
```

Qué mirar:

- **El 200 y el 0 no aparecen** en las columnas `simple` ni `en etapas`.
- **La columna `en etapas` es la `simple`, corrida 2 filas hacia abajo.** Es
  el teorema principal, visto en un caso.
- **El 80 sí pasa**: es un cambio de verdad, no un pico.
- **La columna `roto`** deja salir el 200 en el tic 9 y el 0 en el tic 13.
  En el tic 10 saca 22 donde iba 23. En los otros 14 tics saca lo mismo que
  el bueno: por eso es un error difícil de ver.

Después vienen **2000 tics más**: 1000 lecturas de sensor (un nivel que sube
y baja de a uno, con 84 lecturas malas metidas al azar, a veces dos
seguidas), 984 lecturas al azar y 16 en los bordes (0, 255 y los dos lados
de 128). En total son 2017 tics. En todos, el filtro simple saca la mediana
que calcula Lean puro, y el de etapas saca lo mismo 2 tics después.

**Con qué prueba se nota el filtro roto:**

| Prueba | Tics | ¿Se nota? |
|---|---|---|
| Una rampa que sube de 0 a 255, de a 5 | 52 | No: saca lo mismo que el bueno. |
| Una señal quieta en 100 | 30 | No. |
| La historia de arriba, con el pico y la caída | 17 | Sí: saca distinto en 3 tics. |
| Los 2017 tics | 2017 | Sí: saca distinto en 989 tics. |

Es lo que dicen los teoremas: no depende de elegir bien la prueba.

**Lo que armó sola la pieza automática de lambda-hdl.** Se le dio la cuenta
de la mediana sin memoria y un tope: que ninguna etapa pase de cierta
profundidad. Devolvió la cuenta partida, con 2 tics de demora y 5 registros.
Son los mismos cortes que hicimos a mano:

| Hecho a mano | Automático | Qué guarda |
|---|---|---|
| `lo1` | `_ap_s1_lo` | La menor de las dos primeras. |
| `hi1` | `_ap_s1_hi` | La mayor de las dos primeras. |
| `espera_c_d0` | `_ap_s1_c` | La tercera, que espera. |
| `espera_lo_d0` | `_ap_s2_lo` | La menor, que espera. |
| `mid2` | `_ap_s2_mid` | La menor entre la mayor y la tercera. |

El tope es la perilla. Con uno más chico arma más etapas: 3 tics de demora y
8 registros. Con uno más grande, menos: 1 tic y 2 registros.

**La estimación de lambda-hdl**, antes de medir: 7 niveles de compuertas
entre un registro y el siguiente en el filtro simple, y 3 en el de etapas.

## Qué queda demostrado

La prueba va en tres eslabones:

1. **La cuenta cumple lo que queremos.** Sobre la función común de Lean se
   demuestra que lo que sale es una de las tres lecturas, que es la del
   medio y que un pico no sale
   ([`Filtro/TeoremasMediana.lean`](Filtro/TeoremasMediana.lean)).
2. **El filtro simple hace esa cuenta**, tic por tic.
3. **El filtro en etapas saca lo mismo que el simple, 2 tics después.** Acá
   se usa la tubería de lambda-hdl, en tres pasos:
   - un tic del circuito es un tic de la tubería (`paso_etapas`);
   - entonces el circuito saca, en todos los tics, lo que saca la tubería
     (`sigue_a_la_tuberia`: este paso lambda-hdl no lo trae);
   - y el teorema de lambda-hdl (`pipe4_refines_spec`) dice qué sale por la
     punta de la tubería: lo que entró 3 tics antes, con la cuenta hecha.

Los eslabones 2 y 3 están en
[`Filtro/TeoremasCircuito.lean`](Filtro/TeoremasCircuito.lean). Todo vale
para cualquier tira de lecturas, de cualquier largo. No son casos de prueba.

| Teorema | Qué dice |
|---|---|
| `mantiene_el_comportamiento` | **El principal: el refactor mantiene el comportamiento.** En todos los tics, el filtro en etapas saca en el tic `t + 2` lo que el filtro simple saca en el tic `t`. |
| `en_etapas_arranca_en_cero` | En los tics 0 y 1 el filtro en etapas saca 0. Con el anterior, queda dicho qué saca en todos los tics. |
| `tic_a_tic` | El filtro en etapas saca en cada tic lo mismo que el filtro simple con 2 tics de espera. Es, palabra por palabra, lo que se les pregunta a Z3 y al comparador. |
| `el_simple_saca_lo_que_debe`, `el_simple_saca_la_mediana` | El filtro simple saca, en el tic `n + 4`, la del medio de las lecturas de los tics `n`, `n + 1` y `n + 2`. |
| `en_etapas_saca_la_mediana` | El filtro en etapas saca la misma, en el tic `n + 6`. |
| `mediana_es_una_de_las_tres`, `mediana_es_la_del_medio` | Lo que sale es una de las tres lecturas: el filtro no inventa números. Y está en el medio: al menos dos son menores o iguales, y al menos dos son mayores o iguales. |
| `un_pico_no_sale`, `un_pico_no_sale_del_filtro` | Si de tres lecturas seguidas dos están entre un piso y un techo, lo que sale también, valga lo que valga la tercera. Está sobre la cuenta y sobre el circuito. |
| `paso_simple`, `paso_etapas`, `paso_roto`, `paso_con_espera` | Un tic de cada circuito: qué queda en los registros y qué se ve en la salida, para cualquier contenido de los registros y cualquier lectura. |
| `sigue_a_la_tuberia` | El paso que lambda-hdl no trae: un circuito que en cada tic hace lo que dice la tubería saca, en todos los tics, lo que saca la tubería. |
| `el_roto_no_filtra` | El filtro roto saca cada lectura tal cual, 5 tics después. |
| `en_subida_el_roto_no_se_nota`, `en_bajada_el_roto_no_se_nota` | Con tres lecturas en subida o en bajada, el filtro roto saca lo mismo que el bueno. |
| `lo_que_armo_lambda_hdl`, `nucleo_partido_forma` | Lo que devolvió la pieza automática: 2 tics de demora y cinco registros, los mismos cinco que pusimos a mano. |
| `el_nucleo_partido_saca_la_mediana` | La pieza automática saca, 2 tics después, la mediana de lo que le entró. Vale arrancando con cualquier cosa en los registros. |
| `la_pieza_automatica_mantiene_el_comportamiento` | La cuenta partida por lambda-hdl saca en el tic `t + 2` lo que la cuenta sin partir saca en el tic `t`. |
| `pasan_el_chequeador`, `pasan_el_chequeador_los_de_partes` | El chequeador estático de lambda-hdl acepta todos los diseños. También el roto. |
| `simular_el_simple`, `simular_en_etapas`, `simular_el_roto` | Simular cada filtro con cualquier lista de lecturas da lo que dice la cuenta. |
| `runDesign_eq_outN` | Lo que da el simulador de lambda-hdl son las salidas de las que hablan los teoremas. |

**Los casos con números** están en
[`Filtro/Ejemplos.lean`](Filtro/Ejemplos.lean). También son teoremas: Lean
hace la cuenta.

- Sobre la cuenta: el pico no sale, esté en el lugar que esté; una caída a 0
  tampoco; un cambio de verdad sí pasa; dos picos seguidos sí salen.
- Sobre los circuitos simulados, con diez lecturas que llevan un pico de
  200: el filtro simple y el de etapas no lo dejan salir, y el roto sí, en
  el tic 7.
- Con una rampa de diez lecturas, el filtro roto y el bueno sacan lo mismo
  (`con_la_rampa_el_roto_no_se_nota`).

**Los axiomas.** [`Auditoria.lean`](Auditoria.lean) lista de qué axiomas
depende cada uno de los 38 teoremas principales, y los dos de lambda-hdl que
tocan a esta demo. Aparecen solo los tres de siempre de Lean (`propext`,
`Classical.choice`, `Quot.sound`) o menos. No aparece `sorryAx` (una prueba
sin terminar) ni `Lean.ofReduceBool` (confiar en el compilador en lugar del
núcleo). Hay además 40 lemas de apoyo. Revisados aparte, dependen de los
mismos axiomas.

**Hasta dónde llega.**

- Estos teoremas hablan del circuito tal como lo entiende Lean, encendido
  desde cero y sin `reset` en el medio. Que el Verilog generado haga lo
  mismo no está demostrado en Lean. Para eso está la sección que sigue.
- **Del filtro entero armado con la pieza automática no hay teorema en
  Lean.** Está demostrada la pieza sola. El filtro entero lleva un circuito
  adentro de otro, y para eso lambda-hdl no trae lemas. Lo cubren Z3, el
  comparador y el evaluador.

## Qué se comprueba con las otras herramientas

Nada de esto es una demostración en Lean. Pero no todo son casos: Z3 y ABC
revisan todas las lecturas posibles.

### Lo que demuestran herramientas de afuera

**Z3, con las preguntas que arma lambda-hdl.** Para preguntar por dos
filtros a la vez se arma un **circuito de comparación**: adentro van los dos
filtros, con la misma entrada, y una afirmación: "en este tic sacan lo
mismo". Son siete preguntas. `unsat` quiere decir "no existe ningún caso";
`sat`, "encontré uno".

| Pregunta | Respuesta | Qué significa |
|---|---|---|
| `Comparacion_bmc` | `unsat` | En 12 tics desde el encendido, con cualquier lectura en cada tic, el filtro en etapas y el simple con 2 tics de espera sacan lo mismo. |
| `Comparacion_induccion` | `unsat` | Si sacaron lo mismo 6 tics seguidos, arrancando con cualquier cosa en los registros, en el siguiente también. Con la anterior: sacan lo mismo para siempre. |
| `Comparacion_induccion_corta` | `sat` | Con 5 tics de historia no alcanza. Muestra por qué son 6. Ver abajo. |
| `Comparacion_sale_algo` | `sat` | Llega a salir algo distinto de cero: "sacan lo mismo" no vale porque los dos saquen siempre cero. |
| `ComparacionRota_bmc` | `sat` | **Roto a propósito.** Z3 encuentra lecturas con las que el filtro roto saca distinto que el bueno. |
| `ComparacionAutomatica_bmc` | `unsat` | En 12 tics, el filtro hecho a mano y el armado con la pieza automática sacan lo mismo. |
| `ComparacionAutomatica_induccion` | `unsat` | Paso de inducción. Con la anterior: sacan lo mismo para siempre. |

**Por qué 6 tics.** El paso de inducción arranca de un contenido cualquiera
de los registros, también de uno que nunca puede darse. Hacen falta 6 tics
para que todo lo que había termine de salir: 3 de la ventana y 3 de las
etapas. Con 5, Z3 encuentra un caso. No es un error del filtro.

**El caso que encuentra Z3 contra el filtro roto.** Se le pide que diga las
lecturas que eligió, y un programa aparte, en Python, rehace la cuenta:

```text
   tic  entra  filtro bueno  filtro roto
     0    192             0            0
     1    191             0            0
     2     64             0            0
     3    225             0            0
     4      0             0            0
     5      0           191          192  <- sacan distinto
     6      0           191          191
     7      0           191           64  <- sacan distinto
```

**Las dos últimas preguntas cubren algo que Lean no.** Lean demostró la
pieza automática sola. Z3 revisa el filtro entero armado con ella.

**El comparador de lambda-hdl: el Verilog generado contra uno escrito a
mano.** El filtro simple está escrito otra vez, directo en Verilog y sin
lambda-hdl: [`herramientas/filtro_a_mano.sv`](herramientas/filtro_a_mano.sv).
La cuenta está hecha de otra manera: pregunta en qué orden están las tres
lecturas y elige la del medio. El comparador arma un circuito con los dos
Verilog adentro y una salida que se enciende si alguna vez sacan distinto.
ABC demuestra que esa salida no se enciende nunca: después de un tic de
`reset`, con cualquier lectura en cada tic, para siempre.

| Comparación | Resultado |
|---|---|
| El filtro simple escrito a mano contra el generado | `[LEC PROVED]`: sacan siempre lo mismo. |
| **El refactor:** el escrito a mano con 2 tics de espera contra el filtro en etapas generado | `[LEC PROVED]`. Es el teorema principal, esta vez sobre el Verilog y sin Lean. |
| El simple con espera generado contra el filtro en etapas generado | `[LEC PROVED]`. |
| El escrito a mano con espera contra el filtro roto | `[LEC FAIL]`: encuentra un caso donde sacan distinto. |
| El escrito a mano con espera contra una copia del filtro en etapas con un selector dado vuelta | `[LEC FAIL]`. |
| El filtro en etapas hecho a mano contra el armado con la pieza automática | `[LEC PROVED]`. |
| Cada generado contra el que sale por firtool (los tres) | `[LEC PROVED]`. |

Lo nuevo respecto de las otras demos: en la segunda y en la tercera los dos
circuitos tienen **los registros en lugares distintos**. No se pueden
comparar registro por registro. El comparador los da por iguales lo mismo,
en cerca de un segundo.

**El evaluador de variantes de lambda-hdl.** Es un guion para decidir si una
variante de un circuito se puede usar en lugar del circuito de referencia.
En lambda-hdl se usa para probar variantes que propone una IA. Revisa que la
variante saque siempre lo mismo que la referencia y que siga sacando lo
mismo después de pasarla a las piezas de un chip (un ECP5 de Lattice). Acá
la referencia es el filtro simple con 2 tics de espera. El evaluador también
puede revisar las respuestas de Z3 de un diseño. Acá no se le pasaron: Z3 va
aparte, en el paso 8.

| Variante | Veredicto |
|---|---|
| El filtro en etapas | Aprobada (`verified_pass: true`). |
| El filtro roto | Rechazada. |
| El filtro armado con la pieza automática | Aprobada. |
| El filtro en etapas, pidiendo también la medida de velocidad | Rechazada. Las comparaciones dan `PROVED`, pero para medir usa una herramienta que Debian no trae (`nextpnr-ecp5`), y el evaluador no aprueba lo que no pudo medir. |

Por el último renglón, la medida de esta demo se hace con el nextpnr para
chips iCE40, que Debian sí trae.

**El comparador, contra las piezas del chip.** Lo que mide nextpnr no es el
Verilog: son las piezas a las que Yosys lo tradujo. Antes de medir se
demuestra que esas piezas sacan siempre lo mismo que el Verilog. El
comparador tiene un modo para eso (`--cand-cells`): se le dice cómo se
comporta cada pieza. lambda-hdl lo usa así con sus propios circuitos, para
chips ECP5. Acá se usa para el iCE40.

| Comparación | Resultado |
|---|---|
| Las piezas de cada filtro contra su Verilog (los tres) | `[LEC PROVED]`. |
| Una copia de las piezas del filtro en etapas con **una compuerta cambiada** | `[LEC FAIL]`: lo nota, entre las 56 compuertas del circuito. |
| De punta a punta: las piezas del filtro en etapas contra el filtro simple con espera | `[LEC PROVED]`. |

**Las cosas juntas.** El filtro simple generado saca siempre lo mismo que el
escrito a mano. El filtro en etapas generado saca lo mismo que ese, 2 tics
después. Y las piezas del chip sacan lo mismo que el Verilog. Entonces lo
que midió nextpnr como "el doble de rápido" es un circuito que saca siempre
lo mismo que el filtro simple escrito a mano, 2 tics después. Es una
demostración hecha entera con herramientas de afuera, sin Lean. Tiene dos
límites:

- Vale desde un `reset`, con todos los registros en cero. El comparador
  supone eso.
- Dice que los filtros sacan lo mismo. Que eso que sacan sea la del medio
  está demostrado en Lean y comprobado con casos, no por este camino.

Así, lo principal está demostrado por varios caminos distintos: Lean sobre
el circuito, Z3 sobre las preguntas que arma lambda-hdl, y Yosys con ABC
sobre el Verilog y sobre las piezas.

### Lo que se comprueba con casos

- **Simulación del Verilog.** Icarus Verilog hace andar el Verilog directo y
  el que sale por firtool con las mismas lecturas que usó Lean. Los cuatro
  filtros (simple, en etapas, automático y roto) sacan lo mismo que Lean en
  los 2017 tics. De esas lecturas, 528 son de 128 o más: si el Verilog
  comparara con signo, ahí se notaría.
- **La cuenta, otra vez, en Python.**
  [`herramientas/mediana_con_python.py`](herramientas/mediana_con_python.py)
  vuelve a calcular lo que tiene que salir, ordenando las tres lecturas.
  Coincide en los 2017 tics. Después busca las lecturas sueltas: las que
  están lejos de las otras dos de su ventana. Hay 255 ventanas así. Por los
  filtros buenos no salió ninguna de esas lecturas. Por el roto salieron 82.
- **firtool acepta el FIRRTL** que genera lambda-hdl, también el del filtro
  automático, que lleva un módulo adentro de otro.

### Cuántas piezas ocupa

Yosys traduce el Verilog a las piezas de un chip programable chico, un iCE40
de Lattice:

| Pieza | Qué es | Filtro simple | En etapas, a mano | En etapas, automático |
|---|---|---|---|---|
| `SB_DFFSR` | Un flip-flop: guarda un bit. | 32 | 72 | 72 |
| `SB_LUT4` | Una compuerta programable de hasta 4 entradas. | 54 | 56 | 56 |
| `SB_CARRY` | Una ayuda para comparar números. | 24 | 24 | 24 |
| Total | | **110** | **152** | 152 |

Los flip-flops son los bits de memoria: 32 y 72. Las piezas de comparar
(`SB_CARRY`) son las mismas 24 en los tres: 8 por cada una de las tres
comparaciones. Partir en etapas no agrega comparaciones: lo que se agrega
son registros. Probado aparte con Yosys: una comparación de 8 bits sola
lleva 8 `SB_CARRY`, y los tres filtros tienen tres comparadores antes de
pasar a piezas.

Ya acomodados por nextpnr, el filtro simple ocupa 92 celdas del chip y el de
etapas 101, de 7680. Son 9 celdas más para 40 flip-flops más: en una celda
entran una compuerta y un flip-flop juntos, y buena parte de los flip-flops
nuevos quedó en la misma celda que la compuerta que los calcula.

No se armó el archivo que se graba en el chip ni se midió consumo.

## Roto a propósito: falla cuando tiene que fallar

Un recorrido que siempre dice "todo bien" no sirve. Lo probamos rompiendo
cosas a propósito (30 dic 2026), en seis copias aparte de esta carpeta:

- **El filtro en etapas, con el error de la espera.** Es el 0 donde va el 1,
  pero puesto en el filtro bueno. Lean rechaza los teoremas que dicen cómo
  es el circuito (`lo_que_armo_lambda_hdl` y `etapas_reglas`, paso 4): falta
  el registro `espera_c_d0`. Sin eso no se genera nada, y fallan todos los
  pasos que siguen. El recorrido termina con `HUBO 87 FALLA(S)` y el comando
  da error.
- **La cuenta mal copiada:** en el último paso toma la menor donde va la
  mayor. Lean rechaza cuatro teoremas de la cuenta (paso 4):
  `mediana_es_la_del_medio`, `un_pico_no_sale`, `mediana_en_subida` y
  `mediana_en_bajada`. También termina con `HUBO 87 FALLA(S)`.
- **El filtro simple, con el último selector al revés.** Lean rechaza los
  teoremas que dicen cómo son sus reglas (`simple_reglas` y
  `con_espera_reglas`, paso 4). También `HUBO 87 FALLA(S)`.
- **El Verilog escrito a mano, con un caso mal:** con las lecturas en cierto
  orden elige la que no es. Lean no se entera, porque ese archivo no pasa
  por Lean. Lo nota el comparador en el paso 10: las dos comparaciones
  contra el escrito a mano dan `FAIL` donde se esperaba `PROVED`. Termina
  con `HUBO 2 FALLA(S)`.
- **A la medida se le pide de más:** que el filtro en etapas vaya 5 veces
  más rápido que el simple, en lugar de 1,5. Falla solo el paso 13:
  `HUBO 1 FALLA(S)`.
- **Un archivo de `salida/` cambiado** (un renglón agregado a
  `FiltroEnEtapas.sv`). Falla solo el paso 14: `HUBO 1 FALLA(S)`.

Además, cada corrida lleva adentro sus propias pruebas con algo roto:

- En el paso 6, **el filtro roto** simulado: con el pico y la caída tiene
  que sacar distinto que el bueno, y con la rampa y la señal quieta, no.
- En el paso 8, Z3 tiene que encontrarle el error al filtro roto. Y tiene
  que decir que con 5 tics de historia la inducción no alcanza.
- En el paso 9, Python tiene que ver salir lecturas sueltas por el filtro
  roto: salieron 82.
- En el paso 10, el comparador tiene que rechazar el filtro roto, y también
  una copia del Verilog generado con un selector dado vuelta.
- En el paso 11, el evaluador de lambda-hdl tiene que rechazar el filtro
  roto.
- En el paso 12, el comparador tiene que notar una compuerta cambiada entre
  las 56 del circuito.

## Qué usamos de lambda-hdl y qué vimos al usarlo

Esta sección es el registro para la revisión. Todo está comprobado sobre la
revisión `f262f06` de lambda-hdl (6 dic 2026).

### Lo que usamos por primera vez

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| `Pipeline.delayMatch` (`Core/Pipeline.lean`) | Las dos esperas del filtro en etapas, los 2 tics de espera del filtro simple que se usa para comparar, y el filtro roto. | Bien. Los registros que arma salen en el Verilog con nombres que se entienden (`espera_c_d0`), y Lean los evalúa solo. Con 0 tics no arma nada (punto 3). |
| `Pipeline.Pipe4Spec`, `Pipe4Spec.step`, `Pipe4Spec.run` y el teorema `pipe4_refines_spec` | Describir el cálculo en etapas sin hablar de circuitos, y apoyar ahí la demostración principal. | Bien. El teorema sirvió tal cual. Falta el paso que lo une con un circuito (punto 1). |
| `AutoPipeline.autoPipelineModule` (`Core/AutoPipeline.lean`) | Que lambda-hdl parta sola la cuenta de la mediana. | Bien. Eligió los mismos cortes que hicimos a mano. Su teorema pide hipótesis que no salen del módulo generado (punto 4). De este archivo solo habíamos usado una función de apoyo, en la demo I2C. |
| `Estimate.reportPPA` y `Estimate.estimateModule` (`Core/Estimate.lean`) | Una primera estimación de velocidad, sin salir de Lean. | Bien como proporción: 7 niveles contra 3 (punto 6). |
| `scripts/eval_design.py` | Decidir si el filtro en etapas puede reemplazar al simple. | Bien, sin tocar nada. Tres cosas a saber, y su medida de velocidad no se pudo usar (puntos 7 y 8). |
| `scripts/lec.py --cand-cells` | Demostrar que las piezas del chip sacan lo mismo que el Verilog. | Bien, con un chip distinto del que usa lambda-hdl. Con el archivo entero de modelos es lento (punto 9). |
| `SubModHandle.outChecked` | Leer la salida de un filtro que está adentro de un circuito de comparación. | Bien. |

### Piezas ya conocidas, usadas para algo nuevo

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| `submod` y los generadores de preguntas para diseños con partes: `emitDesignBMC`, `emitDesignKInductionStep`, `emitDesignCoverBMC` | Comparar dos versiones de un mismo circuito: van las dos adentro de un circuito de comparación. Ya se habían usado en las demos serie, I2C y WiFi, para otra cosa. | Bien. Z3 responde las siete preguntas al instante. La inducción pide 6 tics de historia (punto 10). |
| `scripts/lec.py` | Comparar dos circuitos que tienen los registros en lugares distintos. En la demo de la guardia se había usado con circuitos de los mismos registros. | Bien: los da por iguales en cerca de un segundo (punto 11). |

### Lo ya usado en las otras demos

| Pieza de lambda-hdl | Para qué la usamos | Cómo nos fue |
|---|---|---|
| El lenguaje (`Core.Builder`): `buildModule`, `inputBV`, `reg`, `wire`, `alwaysRule`, `<==`, `output` | Escribir los filtros. | Bien. El filtro roto sale del mismo texto que el bueno, con un número distinto. |
| Las expresiones: `mux`, `bvUlt`, `bvEq`, `litBV`, `~~~` | Las comparaciones de 8 bits y los selectores. | Bien. "Menor sin signo" quiere decir lo mismo en Lean, en Verilog, en FIRRTL y en las preguntas para Z3. |
| `assertProp` y `coverProp` | "Sacan lo mismo" y "llega a salir algo". | Bien. |
| `Check.checkDesign` | El chequeo estático de los nueve diseños. | Bien. Para ocho de ellos queda también como teorema. No ve el error del filtro roto (punto 3). Para los diseños con partes pidió una vuelta (punto 13). |
| `Schedule.reportSchedule` | El análisis de reglas. | Bien. No marca ningún conflicto, y es cierto: cada regla escribe sus propios registros. |
| La semántica de referencia: `stepModule`, `initModState`, `runDesign`, `initDesignState` | Sobre ella están hechas las demostraciones y la simulación. | Bien. |
| `Streaming.stepModule_plain` y `Support.stepModule_flat` | Un tic de un módulo sin partes adentro. El segundo, para la pieza automática, que tiene cables internos. | Bien. Para un módulo con otro adentro no hay lema (punto 5). |
| `Support.stepN` y `Streaming.outN` | Hablar de "el tic `n`" en los teoremas. | Bien. Falta el lema que los une con el simulador (punto 15). |
| `Backend.Verilog.emitDesign` y `Backend.FIRRTL.emitDesign` | El Verilog y el FIRRTL de los filtros. | Bien. Simulados, coinciden con Lean. Comparados, sacan siempre lo mismo que el escrito a mano. |
| `Sim.VCD.dumpVCD` | La forma de onda de la historia de 17 tics. | Bien. |

### Qué vimos

1. **La tubería y el circuito no están unidos por un teorema.** lambda-hdl
   trae la descripción de una tubería de etapas (`Pipe4Spec`) con su
   teorema, y trae las piezas que arman los registros (`delayMatch`,
   `buildPipe4Module`). No trae el teorema que una las dos cosas: que el
   circuito armado hace lo que dice la descripción. En su ejemplo
   (`Examples/Showcase.lean`) el teorema habla de la descripción, y el
   circuito se arma aparte. Acá ese paso está escrito: `paso_etapas` (un tic
   del circuito es un tic de la tubería) y `sigue_a_la_tuberia` (entonces
   vale en todos los tics). El segundo sirve para cualquier circuito con una
   ventana de tres lecturas adelante; no es general.
2. **`delayMatch` anduvo bien, y en lambda-hdl no se usa.** Fuera del
   archivo donde está definida no aparece en ningún otro archivo de código
   del repo. Esta demo es, hasta donde vimos, su primer uso.
3. **Una espera de 0 tics pasa todos los chequeos.** `delayMatch` con 0
   devuelve la señal tal cual, sin registro; lo dice su comentario. El
   filtro roto es eso: un 0 donde iba un 1. El chequeador estático lo
   acepta, porque no mira si las ramas de un cálculo llegan con la misma
   demora. La hoja de ruta de lambda-hdl anota ese chequeo como pendiente
   (`docs/ROADMAP.md`, fila "Pipelines"). Mientras tanto lo descubren los
   teoremas, Z3, el comparador y el evaluador. Una prueba con una rampa, no.
4. **La pieza automática eligió los mismos cortes, pero su teorema todavía
   no la alcanza.** `autoPipelineModule` puso los mismos cinco registros que
   nosotros. El teorema que trae lambda-hdl sobre ella
   (`autoPipe_retiming_sound`) pide como hipótesis cómo se mueven los
   registros, y esas hipótesis no salen del módulo generado: lo dicen su
   README y su hoja de ruta. Acá, para este módulo, se demostró directo y
   sin hipótesis (`la_pieza_automatica_mantiene_el_comportamiento`). Un
   detalle: para leer en Lean lo que generó no alcanza un `rfl` común,
   porque lo arma con bucles. Hubo que usar `with_unfolding_all rfl`.
5. **Del filtro entero armado con la pieza automática no hay teorema en
   Lean.** Lleva un módulo adentro de otro, y los lemas de un tic que trae
   lambda-hdl son para módulos sin partes adentro. Es el límite 8 de la
   revisión general. Lo cubren Z3, el comparador y el evaluador.
6. **La estimación se acercó en la proporción.** `Estimate` dice 7 niveles
   contra 3, y el doble de MHz. nextpnr midió algo más del doble. Los MHz
   que escribe (250 y 500) son para otra familia de chips y los da como
   aproximados: en el iCE40 se midieron 78 y de 173 a 207.
7. **El evaluador de variantes sirvió tal cual para un refactor.** Anduvo
   sin tocar nada, con el Yosys 0.23 de Debian, en unos 3 segundos por
   variante. Tres cosas a saber. Pide que la referencia y la variante tengan
   el mismo nombre de módulo, y que el archivo de la referencia se llame
   igual. Compara tic a tic: para un cambio que demora la salida, la
   referencia tiene que llevar la misma demora (por eso el filtro simple con
   2 tics de espera). Y si falta la herramienta de medir rechaza todo, que
   es lo prudente.
8. **Su camino para medir velocidad es para otro chip, con una herramienta
   que Debian no trae.** lambda-hdl mide sus circuitos con `make pnr`: pasa
   a piezas de un chip ECP5, demuestra que las piezas sacan lo mismo que el
   Verilog, mide con `nextpnr-ecp5` y comprueba que el comparador rechaza un
   circuito con compuertas cambiadas. Debian no trae `nextpnr-ecp5`. Acá se
   siguió el mismo camino para un chip iCE40, con las herramientas de
   Debian. Va con el límite 10 de la revisión general.
9. **El modo `--cand-cells` del comparador anduvo con otro chip.** Acepta la
   palabra `ecp5` o un archivo con los modelos de las piezas. Con el archivo
   de modelos de iCE40 que trae Yosys anduvo, pero lento: 93 segundos la
   comparación del filtro simple. Pasándole solo los modelos de las tres
   piezas que aparecen tarda 1 segundo.
10. **Las preguntas para diseños con partes anduvieron tal cual.** Dos
    cosas a saber. La inducción necesitó 6 tics de historia: los que tarda
    en salir todo lo que había en los registros, 3 de la ventana y 3 de las
    etapas. Con 5, Z3 da un caso que no puede pasar. Y no hay variante "con
    los valores del caso" para diseños con partes (para módulos sueltos sí:
    `emitBMCWithModel`). Para ver el caso del filtro roto hubo que agregar
    un `(get-value ...)` al final de la pregunta, a mano.
11. **El comparador de Verilog demostró un cambio de lugar de los
    registros.** Dos circuitos con los registros en lugares distintos, uno
    con 6 y otro con 9, dados por iguales en cerca de un segundo. Supone que
    todo arranca en cero: lo dice la hoja de ruta de lambda-hdl. Acá es así.
12. **firtool aceptó el FIRRTL de un módulo adentro de otro**, y el
    comparador dio su Verilog por igual al directo.
13. **Dejar como teorema que un diseño con partes pasa el chequeador pidió
    la misma vuelta que en la demo I2C**: pasar por un sí o no. Es el límite
    22 de la revisión general.
14. **Sin cables intermedios, el Verilog repite cuentas.** El filtro simple
    está escrito sin cables internos. En su Verilog la cuenta sale en un
    solo renglón, con nueve comparaciones escritas donde hay tres distintas.
    Al pasarlo a piezas no se nota: Yosys arma tres comparadores (probado
    aparte) y sale con las mismas 24 piezas de comparar que el filtro en
    etapas. Es el límite 13 de la revisión general, visto otra vez.
15. **Sigue faltando el lema que une su simulador con los teoremas.** Está
    escrito acá otra vez (`runDesign_eq_outN`), como en las demos serie,
    I2C, WiFi y guardia. Es el límite 16.

## Lo que esta demo no es

- **No están el sensor ni el conversor.** Las lecturas llegan ya hechas
  número.
- **Es la del medio de tres.** Tapa una lectura mala. Dos seguidas pasan:
  está dicho como teorema (`dos_picos_seguidos_salen`). Para más hace falta
  una ventana más larga.
- **La velocidad la midió una sola herramienta, para un solo chip.** nextpnr,
  para un iCE40 HX8K, sin decirle qué patas usar. Es una cuenta sobre el
  circuito ya acomodado: no se probó en una placa. Con otro chip u otra
  herramienta los MHz cambian.
- **No es la medida que trae lambda-hdl.** La suya es para chips ECP5 y
  necesita herramientas que esta imagen no tiene. Acá se siguió el mismo
  camino con las que sí están.
- **No se midió consumo.** Tampoco se armó el archivo que se graba en el
  chip.
- **Ir más rápido tiene precio**: 40 flip-flops más, y la respuesta sale 2
  tics después. Si las lecturas llegan despacio, conviene el filtro simple.
- **No es un filtro de producción.** No tiene señal de "lectura válida" ni
  forma de frenarlo: toma una lectura en cada tic, siempre.
- **Las demostraciones de Lean hablan del circuito según Lean.** Que el
  Verilog generado haga lo mismo no está demostrado en Lean: lambda-hdl
  todavía no demuestra sus generadores. Lo que hay es simulación, y
  comparaciones que demuestran herramientas de afuera: contra un Verilog
  escrito a mano y contra las piezas del chip.
- **Del filtro armado con la pieza automática, entero, no hay teorema en
  Lean.** Sí de la pieza sola.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Filtro/Mediana.lean`](Filtro/Mediana.lean) | La cuenta de la mediana, como funciones comunes de Lean. No es un circuito: es la vara para medir. |
| [`Filtro/TeoremasMediana.lean`](Filtro/TeoremasMediana.lean) | Eslabón 1: lo que cumple la cuenta. |
| [`Filtro/Circuito.lean`](Filtro/Circuito.lean) | Los circuitos: el filtro simple, el filtro en etapas, el roto, el armado con la pieza automática y los tres de comparación. |
| [`Filtro/TeoremasCircuito.lean`](Filtro/TeoremasCircuito.lean) | Eslabones 2 y 3: los circuitos hacen la cuenta, y el refactor mantiene el comportamiento. |
| [`Filtro/Ejemplos.lean`](Filtro/Ejemplos.lean) | Los casos con números, como teoremas. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | El programa que simula y escribe `salida/`. |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso. |
| [`herramientas/banco_filtro.sv`](herramientas/banco_filtro.sv) | El banco de prueba para simular el Verilog. |
| [`herramientas/filtro_a_mano.sv`](herramientas/filtro_a_mano.sv) | El filtro simple escrito a mano en Verilog, y el mismo con 2 tics de espera. Para comparar. |
| [`herramientas/mediana_con_python.py`](herramientas/mediana_con_python.py) | La cuenta hecha de nuevo en Python. |
| [`herramientas/caso_de_z3.py`](herramientas/caso_de_z3.py) | Muestra el caso que encuentra Z3 contra el filtro roto y lo rehace aparte. |
| [`herramientas/cambiar_una_compuerta.py`](herramientas/cambiar_una_compuerta.py) | Cambia una compuerta en un circuito ya pasado a piezas. Para el control del paso 12. |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado: 21 archivos. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión `f262f06` de lambda-hdl. |
