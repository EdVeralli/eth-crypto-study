# lambda-hdl: revisión y dos ejemplos básicos

Nos pidieron revisar bien [`lambdaclass/lambda-hdl`](https://github.com/lambdaclass/lambda-hdl),
armar un ejemplo básico y entender qué se puede hacer. Esta carpeta es la
respuesta: la revisión, dos circuitos chicos nuestros que corren de punta a
punta, y una lista de límites e ideas.

Los dos circuitos:

1. **Un contador.** El "hola mundo": sirve para recorrer la herramienta entera.
2. **La función de mezcla de BLAKE2s.** Una pieza de un hash de verdad, el que
   hoy usan las firmas de ethlambda. Demostrada igual a su especificación.

Revisión hecha el 21 dic 2026 sobre la revisión `f262f06` de lambda-hdl (6 dic
2026, la última de `main` a esa fecha). No tocamos ese repo: nuestro ejemplo lo
usa como biblioteca.

Hay un tercer circuito, en carpeta aparte y con su propio Docker: **una alarma
de gas** (un sensor, un botón y un LED), del 23 dic 2026. Es la demo de cómo
se modela un aparato. Está en [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/).

Y un cuarto, también en carpeta aparte y con su propio Docker: **la
comunicación serie** (un transmisor, un cable y un receptor), del 23 dic 2026.
Usa el transmisor que trae lambda-hdl y demuestra que lo que se manda es lo
que llega. Su README anota qué piezas de lambda-hdl se usaron y qué se vio al
usarlas: es la segunda parte de esta revisión. Está en
[`../lambda-hdl-serie/`](../lambda-hdl-serie/).

Y un quinto, también en carpeta aparte y con su propio Docker: **el bus I2C**
(un controlador, un periférico y los dos cables), del 23 dic 2026. lambda-hdl
no trae nada de I2C: es todo nuevo. Demuestra que lo que se escribe es lo que
después se lee. Su README también anota qué piezas de lambda-hdl se usaron y
qué se vio al usarlas: es la tercera parte de esta revisión. Está en
[`../lambda-hdl-i2c/`](../lambda-hdl-i2c/).

Y un sexto, también en carpeta aparte y con su propio Docker: **una trama
WiFi** (un emisor, el aire y un receptor), del 23 dic 2026. Hace lo que el
WiFi le hace a un paquete antes de mandarlo: le agrega el control de errores
y mezcla los bits. Demuestra que sin ruido llega lo que se mandó y que un bit
cambiado en el aire se nota siempre. Adentro usa una pieza de lambda-hdl con
el teorema que trae. Su README también anota qué piezas de lambda-hdl se
usaron y qué se vio al usarlas: es la cuarta parte de esta revisión. Está en
[`../lambda-hdl-wifi/`](../lambda-hdl-wifi/).

Y un séptimo, también en carpeta aparte y con su propio Docker: **una guardia
contra la doble firma**, del 30 dic 2026. Es un caso donde lo que se gana es
seguridad. Toma de ethlambda la regla que impide que un validador firme dos
cosas que se contradigan, y la hace circuito. Demuestra que el circuito nunca
manda firmar dos cosas que se contradigan y que no rechaza de más. Y alcanza
el Verilog con herramientas de afuera. Su README también anota qué piezas de
lambda-hdl se usaron y qué se vio al usarlas: es la quinta parte de esta
revisión. Está en [`../lambda-hdl-guardia/`](../lambda-hdl-guardia/).

Y un octavo, también en carpeta aparte y con su propio Docker: **un filtro de
ruido rehecho para ir más rápido**, del 30 dic 2026. Es un caso donde lo que
se gana es velocidad. El filtro está armado dos veces, una simple y otra
partida en etapas. Demuestra que las dos sacan lo mismo y mide cuánto más
rápido va la segunda. Usa por primera vez las partes de lambda-hdl hechas
para eso: las piezas para partir un cálculo en etapas, la que lo parte sola,
la estimación de velocidad y el evaluador de variantes. Su README también
anota qué piezas de lambda-hdl se usaron y qué se vio al usarlas: es la sexta
parte de esta revisión. Está en [`../lambda-hdl-filtro/`](../lambda-hdl-filtro/).

## Qué es lambda-hdl

Un lenguaje para describir circuitos digitales, escrito **dentro de Lean 4**.

Son **circuitos electrónicos**: chips y placas FPGA. No son circuitos de ZK
(los sistemas de ecuaciones de una prueba de conocimiento cero); para eso
lambda-hdl no tiene nada. La relación con ZK es indirecta: con esto se puede
diseñar el hardware que acelera las cuentas de un probador, por ejemplo sus
hashes.

- El circuito es un dato de Lean: una lista de entradas, registros, reglas y
  salidas (`HModule`). Se escribe con un constructor cómodo (`ModuleM`).
- El comportamiento se describe con **reglas atómicas con guarda**, al estilo
  de Bluespec y Kôika: "cuando pasa tal cosa, cambian estos registros, todos
  juntos".
- Hay una **semántica de referencia** en Lean: la función `stepModule` dice qué
  hace el circuito en un ciclo de reloj. Sirve para simular y para demostrar.
- Del mismo dato salen varios archivos: SystemVerilog, FIRRTL (que después
  compila `firtool`, de CIRCT), un simulador en C++, pedidos para el
  demostrador Z3 (SMT-LIB2) y formas de onda (VCD).
- Trae una biblioteca: colas, árbitro, bloques AXI4, UART, SPI, una caché, una
  cola de dos relojes.
- Encima hay una parte más nueva, de **búsqueda de diseños**
  (`lambda-hdl explore`): dada una referencia, prueba variantes, demuestra en
  Lean que son equivalentes y mide cuánto cuestan después de sintetizar.

El propio README de ellos lo llama "prototipo de investigación".

## Qué revisamos y qué tan maduro está

| Dato | Valor |
|---|---|
| Edad | 141 commits en 10 días: del 27 nov al 6 dic 2026. Sin commits desde entonces. |
| Autores | Uno solo: 140 commits de Federico Carrone y 1 de dependabot. 44 fusiones de ramas. |
| Uso externo | 0 estrellas, 0 forks, 0 PR abiertos. Un solo issue: el que abrimos nosotros el 28 dic 2026 (límite 24). |
| Tamaño | 69 archivos de Lean, unas 21.600 líneas. 356 teoremas. Versión del paquete: 0.18.0. |
| Pruebas sin terminar | Ninguna: no hay `sorry`, ni axiomas propios, ni `native_decide`. |
| Auditoría de axiomas | `Proofs/Audit.lean` lista 165 teoremas y exige que dependan solo de los tres axiomas normales de Lean. |
| CI | Tres flujos en GitHub Actions. Los últimos de `main` (6 dic 2026) dieron bien. |
| Lean | `v4.32.1`. Una dependencia: LambdaSat, de `lambdaclass/truth_research`, fijada por revisión. |
| Herramientas de afuera | Todas por Nix: firtool 1.163.0, Verilator, Yosys, Z3, nextpnr y otras. |
| Documentación | README largo y franco, `CHANGELOG.md`, `docs/ROADMAP.md`, `docs/RESEARCH.md`, `docs/TACTICS.md`. No hay tutorial de "primer circuito". |
| Licencia | MIT o Apache 2.0, a elección. |

**Lo compilamos entero en esta Mac**, con `lake build` y sin Nix: 64 módulos,
4 minutos 34 segundos, sin errores. Lo demás de su `Makefile` (simular,
sintetizar, armar el chip) no lo corrimos: pide Nix y muchas herramientas.
Después usamos sueltos, dentro de Docker, dos de sus guiones: el comparador
de Verilog, en las demos de la guardia y del filtro, y el evaluador de
variantes, en la del filtro.

La parte física es más de lo que uno espera en 10 días: el README dice que
corrieron el Verilog en una FPGA de AWS y que tienen un diseño listo para Tiny
Tapeout (sky130), todavía sin mandar a fabricar. Eso lo leímos; no lo
reprodujimos.

## Qué está demostrado y qué no

Esto es lo más importante para saber cuánto confiar. Ellos lo dicen con
claridad en su sección "Trust model"; acá va resumido.

| Afirmación | Cómo se sostiene |
|---|---|
| Las pasadas del compilador no cambian el comportamiento (optimizar expresiones, sacar cables muertos, compartir subexpresiones) | **Demostrado en Lean**, con las hipótesis que dice cada teorema. |
| El simulador rápido da lo mismo que `stepModule` | **Demostrado en Lean**, sin hipótesis. |
| El planificador nunca dispara dos reglas que escriben el mismo registro | **Demostrado en Lean.** |
| Algunos circuitos concretos hacen lo que deben (serializador Manchester, verificador de sumas) | **Demostrado en Lean**, para cualquier ancho. |
| El Verilog, el FIRRTL, el C++ y el SMT se comportan como `stepModule` | **Solo probado**: se simulan lado a lado, ciclo por ciclo, sobre diseños fijos y al azar. No hay teorema. |
| El Verilog directo equivale al que saca firtool | Comprobado con herramientas de equivalencia (Yosys y ABC), no en Lean. |
| La caché y la cola de dos relojes son correctas | Demostrado con Z3 sobre el SMT generado, no en Lean. |

Lo que la semántica de Lean **no** modela: la entrada de reset durante la
corrida (se arranca de los valores iniciales y nada más), las cajas negras de
fabricante (leen cero) y, en los teoremas de las pasadas, más de un reloj.

En una frase: **una prueba en Lean sobre un circuito habla del circuito según
Lean; que el Verilog haga lo mismo está probado con muchos casos, no
demostrado.** Ellos lo ponen primero en su lista de pendientes.

## Ejemplo 1: un contador que da una vuelta cada 5 pasos

Un registro `cuenta` de 3 bits. Con 3 bits entran los valores 0 a 7, pero el
circuito usa solo 0 a 4: al llegar a 4 vuelve a 0 y avisa con la salida
`pulso`. Tiene una entrada, `habilitar`: si está en 0, la cuenta se queda
quieta.

Son dos reglas ([`Ejemplo/Contador/Circuito.lean`](Ejemplo/Contador/Circuito.lean)):

```lean
whenRule "avanzar" (habilitar &&& ~~~enTope) do
  cuenta <== cuenta.val + .litBV (1#3)
whenRule "volver" (habilitar &&& enTope) do
  cuenta <== .litBV (0#3)
```

Elegimos 5 a propósito. Con 8 la propiedad "la cuenta no pasa del tope" sería
trivial, porque en 3 bits no entra nada más grande. Con 5 hay que demostrarla.

### Qué se hace con el contador

1. **Lo demuestra en Lean** ([`Ejemplo/Contador/Teoremas.lean`](Ejemplo/Contador/Teoremas.lean)),
   para todas las entradas y todos los ciclos:
   - `paso`: un ciclo del circuito hace lo que dice una especificación de una
     línea (`siguiente`).
   - `siempre_en_rango`: la cuenta nunca pasa de 4.
   - `cuenta_es_n_mod_5`: si está siempre habilitado, en el ciclo `n` la
     cuenta vale `n mod 5`.
   - `pulso_cada_cinco`: el pulso sale en los ciclos 4, 9, 14, ... y en ningún
     otro.
   - `pasa_el_chequeador`: el chequeador de lambda-hdl acepta el diseño.
2. **Lista de qué axiomas depende cada teorema** ([`Auditoria/Contador.lean`](Auditoria/Contador.lean)).
3. **Lo simula en Lean** 12 ciclos y compara con la cuenta esperada.
4. **Genera los archivos** en [`salida/`](salida/): SystemVerilog, FIRRTL,
   tres pedidos para Z3 y la forma de onda.

### En qué se diferencia el contador de los ejemplos del repo

- **Es más chico y entra por la puerta de un usuario.** Los ejemplos de ellos
  viven dentro del repo (`LambdaHDL/Examples/`). El nuestro es un proyecto
  aparte que pide lambda-hdl como dependencia, fijada por revisión. Sirve de
  prueba de que se puede usar como biblioteca: se pudo, sin tocar nada.
- **Junta en un circuito cosas que en el repo están repartidas.** El circuito
  está escrito con el constructor (`ModuleM`), tiene teoremas en Lean sobre
  todos los ciclos y además pasa por Z3. En el repo, la cola `GuardedFIFO4`
  tiene su propiedad comprobada por Z3 pero no demostrada en Lean, y los
  circuitos demostrados en Lean (`manchesterTx`, `foldChecker`) están escritos
  como listas a mano, sin el constructor. El teorema `contador_eq` muestra que
  el constructor arma exactamente la lista escrita a mano.
- **La misma propiedad, por dos caminos.** "La cuenta no pasa de 4" está como
  teorema de Lean y como `assertProp` que resuelve Z3.
- **No hay contador en el repo.** Lo más parecido es la cuenta de elementos
  dentro de las colas.
- **Corre sin Nix.** Todo va en una imagen de Docker. Sin Docker, la parte de
  Lean corre con elan.

La técnica de la prueba sí es la de ellos: `paso` copia la forma de
`manchesterTx_step` (`Protocols/Streaming.lean`) y usa su lema
`stepModule_plain`.

## Ejemplo 2: la función de mezcla de BLAKE2s

### Por qué esta pieza

BLAKE2s es un hash. Según el código de ethlambda (revisión `db13562`, archivo
`crates/common/crypto/src/signature.rs`), es el que usan hoy sus firmas: leanVM
pasó de "Poseidon sobre KoalaBear" a "BLAKE2s sobre cuerpos binarios". Nuestra
primera idea era un sumador para KoalaBear; al ir a confirmar el dato vimos que
ya no es lo que usan, y cambiamos.

Por dentro, BLAKE2s repite una y otra vez una operación chica llamada `G`, la
**función de mezcla**: toma cuatro palabras de 32 bits del estado y dos del
mensaje, y las revuelve con sumas, "o exclusivos" y giros de bits. Para un
bloque de mensaje la llama 80 veces. Si uno quisiera hacer BLAKE2s en
hardware, `G` es el ladrillo.

Usamos el BLAKE2s del RFC 7693. No revisamos si leanVM lo usa tal cual o con
algún cambio.

### Qué hay

- [`Ejemplo/Blake2s/Especificacion.lean`](Ejemplo/Blake2s/Especificacion.lean):
  BLAKE2s escrito como funciones comunes de Lean, siguiendo el RFC. **No es un
  circuito**: es la vara para medir. Cubre mensajes de hasta 64 bytes.
- [`Ejemplo/Blake2s/Circuito.lean`](Ejemplo/Blake2s/Circuito.lean): `G` como
  circuito de lambda-hdl. Seis entradas, cuatro salidas, ocho cables
  intermedios (uno por línea de `G` en el RFC). No tiene registros ni reglas:
  es pura lógica entre la entrada y la salida.
- [`Ejemplo/Blake2s/Teoremas.lean`](Ejemplo/Blake2s/Teoremas.lean): las pruebas.

El circuito:

```lean
let a1 ← wire "a1" (a + b + x)
let d1 ← wire "d1" (girar16 (d ^^^ a1))
let c1 ← wire "c1" (c + d1)
let b1 ← wire "b1" (girar12 (b ^^^ c1))
let a2 ← wire "a2" (a1 + b1 + y)
let d2 ← wire "d2" (girar8 (d1 ^^^ a2))
let c2 ← wire "c2" (c1 + d2)
let b2 ← wire "b2" (girar7 (b1 ^^^ c2))
```

Un detalle lindo de hardware: girar los bits de una palabra **no cuesta
nada**. No hace falta ninguna compuerta; es conectar los cables corridos.

### Qué está demostrado

| Teorema | Qué dice |
|---|---|
| `circuito_calcula_G` | Para **cualquier** entrada, las cuatro salidas del circuito son las que da `G`. Son 2^192 entradas posibles; probando casos no se cubren. |
| `abc_oficial`, `vacio_oficial` | La especificación da el BLAKE2s publicado de `"abc"` (RFC 7693, apéndice B) y del mensaje vacío. Lo calcula el núcleo de Lean. |
| `abc_con_el_circuito` | BLAKE2s armado con el circuito en lugar de `G` da el hash oficial de `"abc"`. Junta los dos anteriores. |

Además, al correr, el programa calcula tres hashes completos usando el
circuito simulado y los compara con valores conocidos. El tercero
(`"ethlambda"`) lo calculamos aparte con `hashlib.blake2s` de Python.

### Lo que este ejemplo NO es

- **No es BLAKE2s en hardware.** Es una de sus piezas. El hash completo
  necesita registros para el estado, un control que recorra las 10 rondas y
  elegir cuántas `G` poner en paralelo. Eso sería el paso siguiente.
- **No es un circuito de ZK**, ni hace más rápido a ethlambda. Es hardware.
- **No está medido.** No lo sintetizamos: no sabemos cuánto ocupa ni a qué
  velocidad anda.
- El alcance de la prueba es el de siempre: habla del circuito según Lean.

### En qué se diferencia de los ejemplos del repo

- El repo no tiene nada de criptografía. Lo más cercano es un "hash" de juguete
  (multiplicar y hacer "o exclusivo") dentro de `foldChecker`.
- Es un circuito combinacional con cables intermedios, demostrado contra una
  especificación escrita aparte. Los dos circuitos demostrados que tomamos de
  modelo (`manchesterTx` y `foldChecker`) no usan cables; para este hizo falta
  otro lema de ellos (`stepModule_flat`).
- La especificación está atada a un valor publicado, no solo a nuestro
  criterio.

## Cómo correrlo

### Con Docker (la forma recomendada)

Hace falta Docker y red. Nada más: Lean y las demás herramientas van adentro
de la imagen.

```bash
cd tooling/lambda-hdl
```

```bash
bash correr-en-docker.sh
```

Ese comando hace dos cosas:

1. **Arma una imagen** (`lambda-hdl-ejemplos`) con Lean, Z3, firtool e Icarus
   Verilog, y una copia de esta carpeta adentro. La primera vez tarda unos
   minutos. La imagen ocupa unos 3,5 GB según el Docker de esta Mac. El
   número cambia de una instalación de Docker a otra.
2. **Corre el recorrido** dentro de un contenedor. Son 10 pasos y tarda cerca
   de un minuto y medio en esta Mac. No escribe nada en la máquina.

El recorrido es **solo del ejemplo 2, la mezcla de BLAKE2s**. El contador no
entra: es el "hola mundo" y se comprueba aparte (ver más abajo).

El recorrido **va explicando lo que hace**. En cada paso dice qué se ejecuta
("Que"), sobre qué archivos ("Donde"), muestra el comando con un `$` adelante y
después la salida real, con `|` adelante. Si un paso falla, lo marca con
`FALLO` y el comando termina con error.

Los 10 pasos:

| Paso | Qué hace |
|---|---|
| 1 | Muestra las versiones de las herramientas. |
| 2 | Muestra qué revisión de lambda-hdl está fijada. |
| 3 | Muestra la especificación de `G` y el circuito. |
| 4 | Baja lambda-hdl y compila. Acá Lean revisa todas las demostraciones. |
| 5 | Lista los axiomas de cada teorema. |
| 6 | Simula el circuito en Lean y genera Verilog, FIRRTL y pedidos para Z3. |
| 7 | Muestra el Verilog generado. |
| 8 | Z3 resuelve los pedidos. |
| 9 | firtool compila el FIRRTL; Icarus Verilog simula y compara con Lean. |
| 10 | Compara lo recién generado con lo versionado en [`salida/`](salida/). |

Un paso de muestra, tal como sale (21 dic 2026):

```text
==============================================================================
 PASO 8 de 10: Z3 revisa los pedidos (herramienta que no es Lean)
==============================================================================
 Que:    Z3 es un demostrador automatico. Arma su propia version del circuito
         y se le pregunta: 'existe algun caso donde tus salidas sean distintas
         de las que dio Lean?'
           unsat = no existe ninguno: coinciden.
           sat   = existe: encontro una diferencia.
 Donde:  Los archivos .smt2 de salida/, escritos por lambda-hdl en el paso 6.

 $ z3 salida/Blake2sG_traza.smt2
   | unsat
   BIEN: se esperaba 'unsat'. En 8 mezclas, la version de Z3 del circuito no difiere de Lean.

 $ z3 salida/Blake2sG_traza_rota.smt2
   | sat
   BIEN: se esperaba 'sat'. Control negativo: con una salida cambiada a proposito, Z3 la encuentra.
```

Y la última línea:

```text
 RESULTADO FINAL: TODO BIEN. Ningun paso fallo.
```

Cómo leer los pasos 5 y 8 a 10:

- **Paso 5.** Los axiomas que aparecen (`propext`, `Classical.choice` y
  `Quot.sound`) son los tres normales de Lean. No aparece `sorryAx` (prueba
  sin terminar) ni `Lean.ofReduceBool` (confiar en el compilador).
- **Paso 8.** Z3 arma su propia versión del circuito y no encuentra diferencia
  con las salidas de Lean en 8 mezclas. El **control negativo** es la misma
  pregunta con una salida cambiada a propósito: ahí Z3 tiene que encontrar la
  diferencia, y la encuentra.
- **Paso 9.** firtool 1.163.0, la versión que nombra el `flake.nix` de ellos,
  acepta el FIRRTL. Icarus Verilog simula los dos Verilog con las mismas
  entradas que usó Lean y las salidas coinciden en 82 mezclas (dos casos de
  borde y 80 seguidas, donde la salida de una entra en la siguiente). Son
  casos, no una demostración: la misma clase de evidencia que el
  `make difftest` de ellos, en chiquito.
- **Paso 10.** Los 6 archivos generados son idénticos a los del repo. Lo que
  se lee en GitHub es lo que sale de correr esto.

Probado solo en esta Mac (Intel). La imagen es para `linux/amd64`; en una Mac
con chip Apple corre por emulación. Ahí no lo probamos. La receta baja Lean
igual que la de la demo de la trama WiFi
([`../lambda-hdl-wifi/`](../lambda-hdl-wifi/)). Esa sí se armó y corrió bien
en una M3: lo cuenta su README.

### El contador, aparte

La misma imagen sirve para comprobar el contador. No explica paso a paso:
compila, genera y pasa lo generado por Z3, firtool e Icarus Verilog.

```bash
bash correr-en-docker.sh contador
```

Qué comprueba: Z3 llega por su lado a lo mismo que el teorema
`siempre_en_rango` (el arranque más el paso de inducción dan la propiedad para
siempre) y encuentra el error en un contador roto a propósito, que suma sin
mirar el tope. firtool acepta el FIRRTL. El Verilog simulado coincide con Lean
en 12 ciclos.

### Sin Docker (solo la parte de Lean)

Con [elan](https://github.com/leanprover/elan) instalado se puede correr lo
que hace Lean, sin Z3, firtool ni Icarus, para los dos ejemplos:

```bash
bash correr.sh
```

Desde cero tardó 1 minuto 25 segundos: baja lambda-hdl y compila solo los
módulos que los ejemplos usan, no los 64.

### El Verilog que sale

Está en [`salida/ContadorCiclico5.sv`](salida/ContadorCiclico5.sv) y
[`salida/Blake2sG.sv`](salida/Blake2sG.sv). La parte central del contador:

```systemverilog
// rule: avanzar
if (((habilitar) & ((!(((cuenta) == (3'd4))))))) begin
  cuenta <= ((cuenta) + (3'd1));
end
// rule: volver
if (((habilitar) & (((cuenta) == (3'd4))))) begin
  cuenta <= 3'd0;
end
```

Y dos líneas de la mezcla, donde se ve que el giro es solo reordenar bits:

```systemverilog
assign a1 = ((((a) + (b))) + (x));
assign d1 = {_sl_0[15:0], _sl_1[31:16]};
```

Probamos aparte que los bancos de prueba detectan una diferencia: les
cambiamos un número a las trazas y avisaron.

## Qué se puede hacer hoy

- Escribir circuitos síncronos de un reloj con registros, vectores, memorias,
  jerarquía de módulos y reglas con guarda, con tipos que Lean revisa.
- Simularlos en Lean y sacar formas de onda.
- Generar SystemVerilog y FIRRTL que herramientas reales aceptan.
- Declarar propiedades (`assertProp`, `assumeProp`, `coverProp`) y dárselas a
  Z3: hasta cierta cantidad de ciclos, o para siempre por inducción.
- Demostrar teoremas en Lean sobre un circuito, a mano.
- Reusar la biblioteca de protocolos (AXI, UART, SPI, colas). Lo hicimos con
  el transmisor serie, metido adentro de un circuito nuestro
  ([`../lambda-hdl-serie/`](../lambda-hdl-serie/)).
- Conectar dos circuitos en los dos sentidos, como hace falta para un cable
  que manejan las dos puntas. Lo hicimos con I2C
  ([`../lambda-hdl-i2c/`](../lambda-hdl-i2c/)). Tiene sus vueltas: límites 19
  y 23.
- Reusar una pieza de la biblioteca con el teorema que trae, y apoyar en ese
  teorema una demostración propia. Lo hicimos con su verificador genérico,
  que en una trama WiFi hace la cuenta del control de errores
  ([`../lambda-hdl-wifi/`](../lambda-hdl-wifi/)). Tiene una vuelta: límite 25.
- Demostrar una propiedad de seguridad de un circuito, para cualquier
  entrada y para siempre, y alcanzar el Verilog con herramientas de afuera:
  su comparador de Verilog, usado contra un Verilog escrito a mano. Lo
  hicimos con una guardia contra la doble firma
  ([`../lambda-hdl-guardia/`](../lambda-hdl-guardia/)). Tiene sus
  vueltas: límites 27 a 29.
- Rehacer un circuito para que vaya más rápido y demostrar que sigue sacando
  lo mismo. Se parte un cálculo en etapas, a mano con sus piezas de tubería
  o con la pieza que lo parte sola. Se comparan las dos versiones con Z3,
  con su comparador de Verilog y con su evaluador de variantes. Y se mide la
  velocidad con herramientas de afuera, sin Nix. Lo hicimos con un filtro de
  ruido ([`../lambda-hdl-filtro/`](../lambda-hdl-filtro/)). Tiene sus
  vueltas: límites 30 a 35.
- Con Nix y las herramientas: sintetizar para FPGA y para sky130, comparar
  variantes de un circuito combinacional y medir área y demora.

## Límites

Los que ellos declaran (`docs/ROADMAP.md`):

1. Los emisores no están demostrados (ver la tabla de arriba).
2. El reset no existe en la semántica de Lean; varios relojes, a medias.
3. Faltan cosas de lenguaje: registros con campos, enumerados, división,
   métodos con guarda entre módulos, memorias con dos puertos de escritura,
   patas de dos sentidos (las que hacen falta para un cable que manejan las
   dos puntas, como el de datos de I2C). Ese cable se puede modelar igual: lo
   hicimos en [`../lambda-hdl-i2c/`](../lambda-hdl-i2c/).
4. Las propiedades son de un solo ciclo. No hay "todo pedido recibe respuesta
   en N ciclos".
5. La búsqueda de diseños cubre solo circuitos combinacionales de una salida.

Los que vimos nosotros armando los ejemplos:

6. **El análisis de reglas mira nombres, no guardas.** A nuestras dos reglas las
   marca en conflicto (`C=1`) porque escriben el mismo registro, aunque sus
   guardas nunca valen juntas. No distingue un conflicto real de uno imposible.
7. **Si dos reglas escriben el mismo registro en el mismo ciclo, gana la que
   está después en la lista**, sin aviso. El chequeador lo acepta. Nos pasó: la
   primera versión de nuestro circuito roto no estaba rota, por esto. En
   Bluespec dos reglas en conflicto no se disparan juntas; acá sí, salvo que
   uno pase el módulo por `autoScheduleModule`.
8. **Demostrar algo de un circuito propio es artesanal.** No hay una táctica ni
   un lema general del tipo "si esto vale al arrancar y se conserva en un
   paso, vale siempre". Los lemas que hay para un ciclo de reloj
   (`Support.stepModule_flat` y `Streaming.stepModule_plain`) sirven solo
   para módulos sin memorias ni submódulos. Para un circuito con otros
   adentro no hay ninguno: en la demo serie hubo que escribirlos.
9. **`assertProp` y los teoremas de Lean no están conectados.** Z3 resuelve la
   propiedad sobre el SMT generado; Lean demuestra sobre `stepModule`. Que el
   SMT represente a `stepModule` es, otra vez, algo probado y no demostrado.
10. **El camino oficial es solo Nix, y en Mac no anda tal cual**: el `flake.nix`
    trae Lean solo para Linux x86-64 (para otro sistema tira "Unsupported
    system"). Esto lo leímos en el archivo; no instalamos Nix para probarlo.
    Con elan compiló sin problema.
11. **Detalle:** los archivos generados dicen versiones distintas (el Verilog
    "v0.1", el SMT "v0.15") y el paquete dice 0.18.0.
12. **Es solo digital.** No hay forma de escribir una resistencia, un
    transistor o la parte analógica de un sensor: un aparato se modela de la
    pata digital para adentro. El porqué está explicado en
    [`../lambda-hdl-alarma/`](../lambda-hdl-alarma/README.md).
13. **Detalle:** el Verilog directo repite cuentas. En la mezcla, cada giro
    calcula dos veces el mismo "o exclusivo" (`_sl_0` y `_sl_1`). No cambia el
    resultado y una herramienta de síntesis lo junta, pero ensucia la lectura.

Los que vimos armando la demo serie (23 dic 2026). El detalle, con los
números, está en
[`../lambda-hdl-serie/README.md`](../lambda-hdl-serie/README.md#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo):

14. **Trae transmisor serie pero no receptor, y sobre el transmisor no hay
    ningún teorema.** El repo le revisa con Z3 que la línea descanse en 1 y
    que los contadores no se pasen. Nada dice que mande el byte correcto.
15. **Los teoremas de comportamiento del repo son todos sobre módulos sin
    otros adentro.** Es el límite 8, visto de cerca: para un circuito armado
    con dos adentro hubo que escribir unas 250 líneas de lemas.
16. **Falta el lema que une simular con demostrar.** Se simula con `runDesign`
    y los teoremas se escriben con `outN`; el repo no demuestra que sean lo
    mismo.
17. **Los pedidos para Z3 dependen de la versión de Z3.** Con el 5.4.1 (el que
    trae su Nix) tardan segundos. Con el 4.8.12 que trae Debian, los largos
    no responden: uno llenó 4 GB de memoria en 6 minutos. El repo no dice qué
    versión hace falta. Con pedidos más grandes tampoco responde el 5.4.1:
    límite 21.
18. **Detalle:** el contador con que el transmisor serie mide cuánto dura
    cada bit ocupa siempre 16 bits, aunque cuente de 0 a 3.

Los que vimos armando la demo de I2C (23 dic 2026). El detalle, con los
números, está en
[`../lambda-hdl-i2c/README.md`](../lambda-hdl-i2c/README.md#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo):

19. **Dos circuitos que se alimentan entre sí: los generadores de pedidos
    para Z3 los rechazan.** El chequeador, la semántica y los generadores de
    Verilog y FIRRTL aceptan la conexión de ida y vuelta, y está bien que la
    acepten. Los seis generadores de pedidos para diseños con piezas adentro
    ordenan las piezas enteras y la toman por un lazo. En cuatro de ellos lo
    que se ve es un símbolo sin definir, no un mensaje que lo explique.
20. **No hay una pasada que escriba un diseño en un solo módulo.** Hubo que
    escribirla para poder pedirle algo a Z3 sobre el bus completo.
21. **Los pedidos grandes, tal como los escribe lambda-hdl, Z3 no los
    responde. Ni siquiera el 5.4.1.** Completa el límite 17. Hacen falta dos
    ajustes juntos: escribirlos como ecuaciones e indicarle a Z3 la
    estrategia. Con los dos, un pedido que no respondía en más de 7 minutos
    responde en 0,2 segundos.
22. **Dejar como teorema que un diseño pasa el chequeador no sale como dice
    el repo.** Con circuitos de este tamaño `rfl` no termina, y a
    `decide +kernel` le falta una instancia. Hay que dar una vuelta por un sí
    o no.
23. **Para conectar dos circuitos en los dos sentidos hay que escribir
    nombres de señal a mano.** `submodTyped` da las salidas de un circuito
    recién después de declararlo. El chequeador revisa los nombres después.
24. **Un pedido rechazado puede responder `sat`.** Cuando el autochequeo de
    los generadores rechaza un pedido, lo deja reducido a `(assert true)`. En
    un pedido de "existe un caso" (`emitDesignCoverBMC`), `sat` es la
    respuesta buena: quien mire solo lo que dice Z3 toma el rechazo por un
    éxito. El comentario de esa función dice que al rechazar da `unsat`. La
    demo de I2C lo muestra en el paso 8 de su recorrido: le pasa a Z3 el
    pedido rechazado y Z3 responde `sat`. Dentro de lambda-hdl está
    contenido: su generador se niega a escribir un pedido rechazado
    (`writeSMT2`). Aparece cuando se usa la función suelta. Avisado en su
    repo el 28 dic 2026:
    [issue 37](https://github.com/lambdaclass/lambda-hdl/issues/37).

Los que vimos armando la demo de WiFi (23 dic 2026). El detalle, con los
números, está en
[`../lambda-hdl-wifi/README.md`](../lambda-hdl-wifi/README.md#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo):

25. **La condición que pide su verificador genérico sale sola solo con pasos
    cortos.** Para usar su teorema hay que mostrar que el circuito de la
    cuenta calcula lo mismo que la función de Lean. Con un bit por tic sale
    por definición, como en sus ejemplos. Con un byte por tic (ocho pasos,
    uno tras otro) Lean se queda sin tiempo. Tiene salida: demostrarla un
    paso por vez, por inducción sobre la tira de pasos. Son unas veinte
    líneas y vale para datos de cualquier ancho: están el de a un byte y el
    de cuatro bytes por tic. La idea de demostrarla así salió de la revisión
    de la demo (24 dic 2026). Está en
    [`../lambda-hdl-wifi/herramientas/paso_de_a_un_byte.lean`](../lambda-hdl-wifi/herramientas/paso_de_a_un_byte.lean).
    Sus ejemplos muestran solo el camino corto (`rfl`); vendría bien uno que
    muestre este otro.
26. **Con un CRC adentro, Z3 llega muy poco.** El aparato completo quedó
    revisado hasta 52 tics, donde entran tramas de 2 bits. Cada 4 tics que
    se agregan, el tiempo se multiplica varias veces: 10 segundos a 52 tics,
    casi 3 minutos a 56, sin respuesta en 5 minutos a 60. Los dos ajustes
    del límite 21 ganan unos pocos tics. Completa los límites 17 y 21.

Y un dato a favor: con las piezas en fila, los generadores de pedidos para
diseños con piezas adentro sí aceptan la caja. El límite 19 vale solo para
piezas que se alimentan entre sí.

Los que vimos armando la demo de la guardia (30 dic 2026). El detalle está en
[`../lambda-hdl-guardia/README.md`](../lambda-hdl-guardia/README.md#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo):

27. **El modo en que Z3 busca solo la razón (`emitCHC`) no evitó escribir las
    ayudas.** Ese modo le pide a Z3 que encuentre por su cuenta por qué una
    afirmación vale siempre. Con una afirmación de un solo tic lo hace al
    instante. Con "nunca dos firmas que se contradigan", que habla de dos
    momentos, lo hace solo si además se le escriben a mano dos afirmaciones
    de ayuda. Sin ellas no contestó en cinco minutos. Son las mismas ayudas
    que pide la inducción de un paso.
28. **En `emitCHC` las respuestas van al revés.** En los demás generadores
    `unsat` es lo bueno; en este, lo bueno es `sat`. Lo dice el encabezado
    del archivo que genera, pero con los dos modos juntos es fácil leerlo
    mal.
29. **Yosys no lee las afirmaciones del Verilog generado.** Están escritas
    como llamadas a `$fatal`, para el simulador. El Yosys 0.23 da error al
    leerlas: hay que sacarlas con `-DSYNTHESIS`. Para demostrar algo sobre el
    Verilog con Yosys hubo que escribir las afirmaciones a mano, en otro
    archivo.

Y tres datos a favor. Su comparador de Verilog (`scripts/lec.py`) sirvió tal
cual contra un Verilog que no salió de lambda-hdl. El análisis de reglas acá
no marca ningún conflicto, y es cierto: cada regla escribe sus registros. Y
los números de 64 bits se comparan sin signo igual en el Verilog, en el
FIRRTL y en los pedidos para Z3.

Los que vimos armando la demo del filtro (30 dic 2026). El detalle está en
[`../lambda-hdl-filtro/README.md`](../lambda-hdl-filtro/README.md#qué-usamos-de-lambda-hdl-y-qué-vimos-al-usarlo):

30. **La descripción de una tubería de etapas y las piezas que la arman no
    están unidas por un teorema.** `Core/Pipeline.lean` trae las dos cosas:
    la descripción de un cálculo partido en etapas, con su teorema, y las
    piezas que ponen los registros. Ningún teorema dice que el circuito
    armado hace lo que dice la descripción. En su ejemplo, el teorema habla
    de la descripción y el circuito se arma aparte. Hubo que escribir ese
    paso. Va con el límite 8.
31. **Un registro de espera que falta pasa todos sus chequeos.** Al partir
    en etapas, un valor que se usa más tarde tiene que esperar en un
    registro. Con una espera de 0 tics (`delayMatch` con 0) no se arma
    ningún registro, y el circuito mezcla valores de tics distintos. El
    chequeador lo acepta: no mira si las ramas de un cálculo llegan con la
    misma demora. Su hoja de ruta anota ese chequeo como pendiente (fila
    "Pipelines"). El filtro roto de la demo es ese error. Lo descubren los
    teoremas, Z3, el comparador y el evaluador. Una prueba con una rampa,
    no.
32. **El teorema de la pieza que parte sola no alcanza al módulo que
    genera.** `autoPipe_retiming_sound` pide como hipótesis cómo se mueven
    los registros, y esas hipótesis no salen del módulo generado. Lo
    declaran su README y su hoja de ruta. Para el módulo de la demo se
    demostró directo. Un detalle: para leer en Lean lo que generó no alcanza
    un `rfl` común; hace falta `with_unfolding_all rfl`.
33. **El evaluador de variantes compara tic a tic y por nombre, y su medida
    de velocidad es para un solo chip.** Tres cosas a saber. La referencia y
    la variante tienen que tener el mismo nombre de módulo. Para un cambio
    que demora la salida, la referencia tiene que llevar la misma demora. Y
    su medida usa `nextpnr-ecp5`, que Debian no trae: sin esa herramienta
    rechaza todo, que es lo prudente. Va con el límite 10.
34. **Detalle:** no hay generador de pedidos "con los valores del caso" para
    diseños con piezas adentro. Para módulos sueltos sí
    (`emitBMCWithModel`). Para ver el caso que encontró Z3 hubo que agregar
    un `(get-value ...)` a mano.
35. **Detalle:** el comparador, contra las piezas de un chip iCE40, es lento
    si se le da el archivo entero de modelos que trae Yosys: 93 segundos una
    comparación. Con solo los modelos de las piezas que aparecen tarda 1
    segundo.

Y cinco datos a favor. Las piezas de tubería (`delayMatch` y `Pipe4Spec`)
anduvieron bien; `delayMatch` no se usa en ningún otro archivo de código del
repo, así que esta demo es, hasta donde vimos, su primer uso. La pieza que
parte sola eligió los mismos cortes que hicimos a mano. La estimación de
velocidad se acercó a la proporción que después se midió. El evaluador de
variantes sirvió tal cual para comparar dos circuitos con memoria, con el
Yosys de Debian. Y el comparador dio por iguales dos circuitos con los
registros en lugares distintos, y un circuito con sus piezas de un chip que
no es el que usa lambda-hdl.

## Qué podríamos aportar

Ideas, de la más chica a la más grande. Ninguna de estas seis está hecha.

1. **Guía de primer circuito, sin Nix.** Lo que falta en la documentación. Esta
   carpeta es casi eso: habría que pasarla a inglés y ofrecerla.
2. **Un lema general de invariantes.** "Vale al arrancar y se conserva en un
   paso, entonces vale en todo ciclo", para cualquier módulo, y usarlo para
   demostrar en Lean lo que hoy se declara con `assertProp`. Ataca los límites
   8 y 9. Nuestro `siempre_en_rango` es el caso particular.
3. **Que el análisis de reglas reconozca guardas que no pueden valer juntas**,
   y que el chequeador avise cuando dos reglas pueden pisarse. Ataca 6 y 7.
4. **BLAKE2s completo en hardware, demostrado contra su especificación.** El
   ejemplo 2 es el primer ladrillo. Falta el estado en registros, el control
   de las 10 rondas y la prueba de que, ciclo a ciclo, llega al mismo hash.
   Antes hay que confirmar qué variante de BLAKE2s usa leanVM.
5. **El reset en la semántica de Lean.** Es la prioridad 1 de su hoja de ruta.
6. **La prueba de refinamiento de la caché.** Es su prioridad 3: relacionar el
   circuito con una memoria abstracta, paso por paso. Es trabajo de prueba en
   Lean del mismo tipo que el de `mini-stf`.

De la demo serie salieron tres cosas que ya están hechas acá, en
[`../lambda-hdl-serie/`](../lambda-hdl-serie/), y se podrían ofrecer (habría
que pasarlas a inglés y al estilo del repo):

7. **Un receptor serie**, que el repo no tiene, con sus teoremas.
8. **El teorema que le falta al transmisor del repo**: por el cable va la
   trama correcta, para cualquier byte (`paso_tx` y `enlace_trama`).
9. **El lema que une `runDesign` con `outN`** (`runDesign_eq_outN`). Vale para
   cualquier diseño y son pocas líneas.

Y dos que no están hechas:

10. **Avisar qué versión de Z3 hace falta**, o escribir los pedidos como
    ecuaciones, que también resuelve un Z3 viejo. Ataca el límite 17. Acá
    está la medición y un guion de una línea que hace esa reescritura.
11. **Lemas generales para circuitos con otros adentro**, para no repetir a
    mano lo del límite 15 en cada diseño.

De la demo de I2C salieron otras dos que ya están hechas acá, en
[`../lambda-hdl-i2c/`](../lambda-hdl-i2c/):

12. **Un controlador y un periférico I2C**, que el repo no tiene, con sus
    teoremas: el bus se comporta como una variable de un byte.
13. **Una función que escribe un diseño en un solo módulo** (`aplanar`).
    Cubre el caso de este bus: un solo nivel de piezas, sin cables internos
    ni memorias. Está comprobada con casos; no tiene su demostración.

Y cuatro más. Tres no están hechas; la última ya está avisada:

14. **Generalizar y demostrar esa función**, o hacer que los pedidos para Z3
    de diseños con piezas adentro ordenen señal por señal. Ataca los límites
    19 y 20.
15. **Escribir los pedidos para Z3 como ecuaciones** e indicar la estrategia.
    Ataca el límite 21. Acá está la medición.
16. **Poder declarar primero los circuitos y conectarlos después**, para no
    escribir nombres a mano. Ataca el límite 23.
17. **Que un pedido de "existe un caso" rechazado responda `unsat`**, como
    dice su comentario. Ataca el límite 24. Avisada el 28 dic 2026, con un
    arreglo posible de pocas líneas:
    [issue 37](https://github.com/lambdaclass/lambda-hdl/issues/37).

De la demo de WiFi salieron dos cosas que ya están hechas acá, en
[`../lambda-hdl-wifi/`](../lambda-hdl-wifi/):

18. **Un CRC-32 de a un bit por tic, con sus teoremas**, montado sobre su
    verificador genérico: la cuenta es lineal, una trama con su control da
    siempre el mismo número, y un bit cambiado se nota siempre. Es un primer
    tramo del estudio de CRC que su hoja de ruta anota como pendiente.
19. **Un emisor y un receptor con el mezclador de WiFi**, con sus teoremas y
    comprobados contra los ejemplos de la norma.

Y una que no está hecha:

20. **Lo que falta de ese estudio:** el CRC de a un byte por tic y la
    interfaz de "listo/válido" (ready/valid) que su hoja de ruta pide para
    los dos. Para el de a un byte, la condición que pide el verificador ya
    está demostrada (límite 25). Falta armar el circuito.

De la demo de la guardia salieron dos cosas que ya están hechas acá, en
[`../lambda-hdl-guardia/`](../lambda-hdl-guardia/):

21. **Una guardia contra la doble firma, con sus teoremas.** Es un ejemplo de
    propiedad de seguridad: habla de dos momentos distintos y usa números de
    64 bits.
22. **Una forma de alcanzar el Verilog mientras falta el teorema del
    límite 1:** escribir el circuito otra vez a mano en Verilog, comparar los
    dos con su comparador y demostrar la propiedad sobre el escrito a mano
    con Yosys y Z3.

Y una que no está hecha:

23. **Que Yosys pueda leer las afirmaciones del Verilog generado**, para
    demostrar sobre el Verilog sin escribirlas de nuevo. Ataca el límite 29.

De la demo del filtro salieron cuatro cosas que ya están hechas acá, en
[`../lambda-hdl-filtro/`](../lambda-hdl-filtro/):

24. **Un ejemplo de tubería con el teorema completo.** Un filtro de mediana
    partido en etapas con `delayMatch`, demostrado igual al filtro sin
    partir. Es el uso que le falta a esa pieza en el repo.
25. **El paso que une la descripción de una tubería con un circuito**
    (`paso_etapas` y `sigue_a_la_tuberia`). Cubre el caso de la demo: una
    ventana de tres registros adelante. No es general. Ataca el límite 30.
26. **La demostración directa de un módulo que generó la pieza que parte
    sola** (`la_pieza_automatica_mantiene_el_comportamiento`), sin
    hipótesis. Es un caso: no reemplaza al teorema general que falta
    (límite 32).
27. **Un camino para medir velocidad sin Nix, con un chip iCE40.** Pasar a
    piezas, demostrar con su comparador que las piezas sacan lo mismo que el
    Verilog, medir con el nextpnr que trae Debian y comprobar que una
    compuerta cambiada se nota. Es su `make pnr`, con otras herramientas.

Y tres que no están hechas:

28. **El chequeo de demoras que anota su hoja de ruta.** El filtro roto de
    la demo sirve de caso de prueba: hoy pasa. Ataca el límite 31.
29. **Que el evaluador acepte nombres distintos y una demora fija** entre la
    referencia y la variante. Ataca el límite 33.
30. **Un generador de pedidos "con los valores del caso" para diseños con
    piezas adentro.** Ataca el límite 34.

Antes de elegir conviene preguntarles qué les sirve: la hoja de ruta tiene
muchos frentes y un solo autor.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Ejemplo/Contador/Circuito.lean`](Ejemplo/Contador/Circuito.lean) | El contador. |
| [`Ejemplo/Contador/Teoremas.lean`](Ejemplo/Contador/Teoremas.lean) | Sus pruebas. |
| [`Ejemplo/Blake2s/Especificacion.lean`](Ejemplo/Blake2s/Especificacion.lean) | BLAKE2s como funciones de Lean (no es circuito). |
| [`Ejemplo/Blake2s/Circuito.lean`](Ejemplo/Blake2s/Circuito.lean) | La mezcla `G` como circuito. |
| [`Ejemplo/Blake2s/Teoremas.lean`](Ejemplo/Blake2s/Teoremas.lean) | Sus pruebas. |
| [`Auditoria/`](Auditoria/) | Lista los axiomas de cada teorema, un archivo por ejemplo. |
| [`Generacion/`](Generacion/) | Chequea, simula y escribe `salida/`, un archivo por ejemplo. El del contador define el contador roto. |
| [`Generar.lean`](Generar.lean), [`GenerarBlake2s.lean`](GenerarBlake2s.lean) | Los dos programas: `generar` (los dos ejemplos) y `generar_blake2s` (el que usa Docker). |
| [`correr-en-docker.sh`](correr-en-docker.sh) | El comando único: arma la imagen y corre el recorrido. |
| [`Dockerfile`](Dockerfile) | La receta de la imagen: Lean, Z3, firtool e Icarus Verilog. |
| [`herramientas/recorrido.sh`](herramientas/recorrido.sh) | El guion que corre adentro y explica cada paso (BLAKE2s). |
| [`herramientas/comprobar-contador.sh`](herramientas/comprobar-contador.sh) | La comprobación aparte del contador. |
| [`herramientas/banco.sv`](herramientas/banco.sv), [`banco_g.sv`](herramientas/banco_g.sv) | Los bancos de prueba para simular el Verilog. |
| [`correr.sh`](correr.sh) | Solo la parte de Lean, sin Docker. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión de lambda-hdl. |
