# lambda-hdl: revisión y dos ejemplos básicos

Pablo pidió revisar bien [`lambdaclass/lambda-hdl`](https://github.com/lambdaclass/lambda-hdl),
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
| Uso externo | 0 estrellas, 0 forks, 0 issues abiertos, 0 PR abiertos. |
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
2. **Lista de qué axiomas depende cada teorema** ([`Auditoria.lean`](Auditoria.lean)).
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
- **Corre sin Nix.** Lean con elan; lo demás en Docker.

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

## Cómo correr los dos ejemplos

Hace falta [elan](https://github.com/leanprover/elan) (trae Lean) y red la
primera vez. Nada más.

```bash
cd tooling/lambda-hdl
```

```bash
bash correr.sh
```

Desde cero tardó 1 minuto 25 segundos en esta Mac: baja lambda-hdl y compila
solo los módulos que los ejemplos usan, no los 64.

Salida real (21 dic 2026), sin las líneas de avance de la compilación:

```text
### Compilar (Lean revisa todas las pruebas)
Build completed successfully (27 jobs).

### Axiomas de los que depende cada teorema
'Ejemplo.pasa_el_chequeador' depends on axioms: [propext, Quot.sound]
'Ejemplo.contador_eq' does not depend on any axioms
'Ejemplo.paso' depends on axioms: [propext, Quot.sound]
'Ejemplo.siempre_en_rango' depends on axioms: [propext, Quot.sound]
'Ejemplo.cuenta_es_n_mod_5' depends on axioms: [propext, Quot.sound]
'Ejemplo.pulso_cada_cinco' depends on axioms: [propext, Quot.sound]
'Ejemplo.Blake2s.pasa_el_chequeador' depends on axioms: [propext, Quot.sound]
'Ejemplo.Blake2s.circuito_calcula_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ejemplo.Blake2s.mezclaDelCircuito_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ejemplo.Blake2s.abc_oficial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ejemplo.Blake2s.vacio_oficial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ejemplo.Blake2s.abc_con_el_circuito' depends on axioms: [propext, Classical.choice, Quot.sound]

### Simular y generar
#### Contador
== C1. Chequeo estatico (Check.checkDesign) ==
  bien: el diseno pasa el chequeador
== C2. Reglas ==
  regla avanzar: escribe [cuenta]
  regla volver: escribe [cuenta]
=== LambdaHDL Rule Schedule Analysis: ContadorCiclico5 ===
  Atomic Rules: 2 | Rule Pairs: 1 (CF=0, SB=0, SA=0, C=1)
== C3. Simulacion en Lean (runDesign), 12 ciclos ==
  ciclo  habilitar  cuenta  pulso
   0     1          0       0
   1     1          1       0
   2     1          2       0
   3     1          3       0
   4     1          4       1
   5     1          0       0
   6     1          1       0
   7     0          2       0
   8     0          2       0
   9     1          2       0
  10     1          3       0
  11     1          4       1
  bien: coincide con la cuenta esperada
== C4. Archivos generados ==
  escrito salida/ContadorCiclico5.sv (951 caracteres)
  escrito salida/ContadorCiclico5.fir (699 caracteres)
  escrito salida/ContadorCiclico5_bmc.smt2 (6217 caracteres)
  escrito salida/ContadorCiclico5_induccion.smt2 (916 caracteres)
  escrito salida/ContadorCiclico5_alcanza_tope.smt2 (6198 caracteres)
  escrito salida/ContadorCiclico5.vcd (749 caracteres)
  escrito salida/traza_lean.txt (72 caracteres)
  escrito salida/ContadorRoto_bmc.smt2 (5165 caracteres)

#### BLAKE2s: la funcion de mezcla G
== B1. Chequeo estatico (Check.checkDesign) ==
  bien: el diseno pasa el chequeador
== B2. BLAKE2s completo, usando el circuito simulado como mezcla ==
  "abc" -> 508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982
  "" -> 69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9
  "ethlambda" -> 621e36e8d313abd5c77d4cfeae7d8af26212ba8a039ef057198817ff0083c516
  bien: los tres coinciden con los valores conocidos
== B3. Mezclas sueltas: el circuito contra la funcion G ==
  bien: 82 mezclas iguales a G
== B4. Archivos generados ==
  escrito salida/Blake2sG.sv (1364 caracteres)
  escrito salida/Blake2sG.fir (1111 caracteres)
  escrito salida/traza_g_lean.txt (7380 caracteres)
  escrito salida/Blake2sG_traza.smt2 (12486 caracteres)
  escrito salida/Blake2sG_traza_rota.smt2 (12486 caracteres)
```

Los axiomas `propext`, `Classical.choice` y `Quot.sound` son los tres normales
de Lean. No aparece `sorryAx` (prueba sin terminar) ni `Lean.ofReduceBool`
(confiar en el compilador).

El Verilog que sale está en [`salida/ContadorCiclico5.sv`](salida/ContadorCiclico5.sv)
y [`salida/Blake2sG.sv`](salida/Blake2sG.sv). La parte central del contador:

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

### Comprobación con herramientas de afuera (opcional)

Lean genera los archivos, pero no los usa. Este segundo paso los pasa por
herramientas que no son Lean, dentro de Docker. La primera vez arma una imagen
de unos 500 MB (`lambda-hdl-herramientas`).

```bash
bash comprobar-con-herramientas.sh
```

Salida real (21 dic 2026), con los ciclos del medio recortados:

```text
Z3 version 4.8.12 - 64 bit
CIRCT firtool-1.163.0

#### Contador
== A. Z3 sobre los pedidos que genero lambda-hdl ==
  bien   z3 ContadorCiclico5_bmc.smt2 -> unsat   (12 ciclos desde el arranque: la cuenta no pasa de 4)
  bien   z3 ContadorCiclico5_induccion.smt2 -> unsat   (paso de induccion: si no paso de 4, en el ciclo siguiente tampoco)
  bien   z3 ContadorCiclico5_alcanza_tope.smt2 -> sat   (la cuenta llega a 4 de verdad)
  bien   z3 ContadorRoto_bmc.smt2 -> sat   (control negativo: en el circuito roto Z3 encuentra el error)
== B. firtool (CIRCT) compila el FIRRTL a SystemVerilog ==
  bien   escrito salida/ContadorCiclico5_firtool.sv
== C. El Verilog directo, simulado, contra la traza de Lean ==
  ciclo 0: cuenta=0 pulso=0  igual que Lean
  ...
  ciclo 11: cuenta=4 pulso=1  igual que Lean
RESULTADO: BIEN (12 ciclos iguales)
== D. El Verilog que saco firtool, simulado, contra la traza de Lean ==
  ciclo 0: cuenta=0 pulso=0  igual que Lean
  ...
  ciclo 11: cuenta=4 pulso=1  igual que Lean
RESULTADO: BIEN (12 ciclos iguales)

#### BLAKE2s: la funcion de mezcla G
== E. Z3: su version del circuito contra las salidas de Lean ==
  bien   z3 Blake2sG_traza.smt2 -> unsat   (8 mezclas: Z3 no encuentra diferencia con Lean)
  bien   z3 Blake2sG_traza_rota.smt2 -> sat   (control negativo: con una salida cambiada, Z3 la encuentra)
== F. firtool (CIRCT) compila el FIRRTL a SystemVerilog ==
  bien   escrito salida/Blake2sG_firtool.sv
== G. El Verilog directo, simulado, contra la traza de Lean ==
RESULTADO: BIEN (82 mezclas iguales)
== H. El Verilog que saco firtool, simulado, contra la traza de Lean ==
RESULTADO: BIEN (82 mezclas iguales)

TODO BIEN: las herramientas de afuera coinciden con Lean.
```

Qué comprueba cada parte:

- **A.** Z3 llega por su lado a lo mismo que el teorema `siempre_en_rango`: el
  arranque más el paso de inducción dan la propiedad para siempre. El **control
  negativo** es un circuito roto a propósito (suma sin mirar el tope): ahí Z3
  tiene que encontrar el error, y lo encuentra.
- **B y F.** firtool 1.163.0, la versión que nombra el `flake.nix` de ellos,
  acepta los dos FIRRTL.
- **C, D, G y H.** Icarus Verilog simula los Verilog con las mismas entradas
  que usó Lean. Las salidas coinciden: 12 ciclos del contador y 82 mezclas
  (dos casos de borde y 80 seguidas, donde la salida de una entra en la
  siguiente). Probamos aparte que los bancos de
  prueba detectan una diferencia: les cambiamos un número a las trazas y
  avisaron.
- **E.** Z3 arma su propia versión del circuito de mezcla y no encuentra
  diferencia con las salidas de Lean en 8 mezclas. Con una salida cambiada a
  propósito, la encuentra.

De C a H son casos, no una demostración. Es la misma clase de evidencia que el
`make difftest` de ellos, en chiquito.

## Qué se puede hacer hoy

- Escribir circuitos síncronos de un reloj con registros, vectores, memorias,
  jerarquía de módulos y reglas con guarda, con tipos que Lean revisa.
- Simularlos en Lean y sacar formas de onda.
- Generar SystemVerilog y FIRRTL que herramientas reales aceptan.
- Declarar propiedades (`assertProp`, `assumeProp`, `coverProp`) y dárselas a
  Z3: hasta cierta cantidad de ciclos, o para siempre por inducción.
- Demostrar teoremas en Lean sobre un circuito, a mano.
- Reusar la biblioteca de protocolos (AXI, UART, SPI, colas).
- Con Nix y las herramientas: sintetizar para FPGA y para sky130, comparar
  variantes de un circuito combinacional y medir área y demora.

## Límites

Los que ellos declaran (`docs/ROADMAP.md`):

1. Los emisores no están demostrados (ver la tabla de arriba).
2. El reset no existe en la semántica de Lean; varios relojes, a medias.
3. Faltan cosas de lenguaje: registros con campos, enumerados, división,
   métodos con guarda entre módulos, memorias con dos puertos de escritura.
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
   paso, vale siempre". El lema que usamos está dentro de un archivo de
   ejemplos y sirve solo para módulos sin cables, memorias ni submódulos.
9. **`assertProp` y los teoremas de Lean no están conectados.** Z3 resuelve la
   propiedad sobre el SMT generado; Lean demuestra sobre `stepModule`. Que el
   SMT represente a `stepModule` es, otra vez, algo probado y no demostrado.
10. **El camino oficial es solo Nix, y en Mac no anda tal cual**: el `flake.nix`
    trae Lean solo para Linux x86-64 (para otro sistema tira "Unsupported
    system"). Esto lo leímos en el archivo; no instalamos Nix para probarlo.
    Con elan compiló sin problema.
11. **Detalle:** los archivos generados dicen versiones distintas (el Verilog
    "v0.1", el SMT "v0.15") y el paquete dice 0.18.0.
12. **Detalle:** el Verilog directo repite cuentas. En la mezcla, cada giro
    calcula dos veces el mismo "o exclusivo" (`_sl_0` y `_sl_1`). No cambia el
    resultado y una herramienta de síntesis lo junta, pero ensucia la lectura.

## Qué podríamos aportar

Ideas, de la más chica a la más grande. Ninguna está hecha.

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

Antes de elegir conviene preguntarle a Pablo qué les sirve: la hoja de ruta
tiene muchos frentes y un solo autor.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Ejemplo/Contador/Circuito.lean`](Ejemplo/Contador/Circuito.lean) | El contador. |
| [`Ejemplo/Contador/Teoremas.lean`](Ejemplo/Contador/Teoremas.lean) | Sus pruebas. |
| [`Ejemplo/Blake2s/Especificacion.lean`](Ejemplo/Blake2s/Especificacion.lean) | BLAKE2s como funciones de Lean (no es circuito). |
| [`Ejemplo/Blake2s/Circuito.lean`](Ejemplo/Blake2s/Circuito.lean) | La mezcla `G` como circuito. |
| [`Ejemplo/Blake2s/Teoremas.lean`](Ejemplo/Blake2s/Teoremas.lean) | Sus pruebas. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | Chequea, simula y escribe `salida/`. Define el contador roto. |
| [`correr.sh`](correr.sh) | El comando único. |
| [`comprobar-con-herramientas.sh`](comprobar-con-herramientas.sh) | El paso opcional con Docker. |
| [`herramientas/`](herramientas/) | La imagen de Docker, los dos bancos de prueba y el guion que corre adentro. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión de lambda-hdl. |
