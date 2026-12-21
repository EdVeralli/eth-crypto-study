# lambda-hdl: revisión y un ejemplo básico

Pablo pidió revisar bien [`lambdaclass/lambda-hdl`](https://github.com/lambdaclass/lambda-hdl),
armar un ejemplo básico y entender qué se puede hacer. Esta carpeta es la
respuesta: la revisión, un circuito chico nuestro que corre de punta a punta, y
una lista de límites e ideas.

Revisión hecha el 21 dic 2026 sobre la revisión `f262f06` de lambda-hdl (6 dic
2026, la última de `main` a esa fecha). No tocamos ese repo: nuestro ejemplo lo
usa como biblioteca.

## Qué es lambda-hdl

Un lenguaje para describir circuitos digitales, escrito **dentro de Lean 4**.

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

## El ejemplo: un contador que da una vuelta cada 5 pasos

Un registro `cuenta` de 3 bits. Con 3 bits entran los valores 0 a 7, pero el
circuito usa solo 0 a 4: al llegar a 4 vuelve a 0 y avisa con la salida
`pulso`. Tiene una entrada, `habilitar`: si está en 0, la cuenta se queda
quieta.

Son dos reglas ([`Ejemplo/Circuito.lean`](Ejemplo/Circuito.lean)):

```lean
whenRule "avanzar" (habilitar &&& ~~~enTope) do
  cuenta <== cuenta.val + .litBV (1#3)
whenRule "volver" (habilitar &&& enTope) do
  cuenta <== .litBV (0#3)
```

Elegimos 5 a propósito. Con 8 la propiedad "la cuenta no pasa del tope" sería
trivial, porque en 3 bits no entra nada más grande. Con 5 hay que demostrarla.

### Qué hace el ejemplo con el circuito

1. **Lo demuestra en Lean** ([`Ejemplo/Teoremas.lean`](Ejemplo/Teoremas.lean)),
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

### Cómo correrlo

Hace falta [elan](https://github.com/leanprover/elan) (trae Lean) y red la
primera vez. Nada más.

```bash
cd tooling/lambda-hdl
```

```bash
bash correr.sh
```

Desde cero tardó 1 minuto 17 segundos en esta Mac: baja lambda-hdl y compila
solo los módulos que el ejemplo usa, no los 64.

Salida real (21 dic 2026), sin las líneas de avance de la compilación:

```text
### Compilar (Lean revisa todas las pruebas)
Build completed successfully (24 jobs).

### Axiomas de los que depende cada teorema
'Ejemplo.pasa_el_chequeador' depends on axioms: [propext, Quot.sound]
'Ejemplo.contador_eq' does not depend on any axioms
'Ejemplo.paso' depends on axioms: [propext, Quot.sound]
'Ejemplo.siempre_en_rango' depends on axioms: [propext, Quot.sound]
'Ejemplo.cuenta_es_n_mod_5' depends on axioms: [propext, Quot.sound]
'Ejemplo.pulso_cada_cinco' depends on axioms: [propext, Quot.sound]

### Simular y generar
== 1. Chequeo estatico (Check.checkDesign) ==
  bien: el diseno pasa el chequeador
== 2. Reglas ==
  regla avanzar: escribe [cuenta]
  regla volver: escribe [cuenta]
=== LambdaHDL Rule Schedule Analysis: ContadorCiclico5 ===
  Atomic Rules: 2 | Rule Pairs: 1 (CF=0, SB=0, SA=0, C=1)
== 3. Simulacion en Lean (runDesign), 12 ciclos ==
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
== 4. Archivos generados ==
  escrito salida/ContadorCiclico5.sv (951 caracteres)
  escrito salida/ContadorCiclico5.fir (699 caracteres)
  escrito salida/ContadorCiclico5_bmc.smt2 (6217 caracteres)
  escrito salida/ContadorCiclico5_induccion.smt2 (916 caracteres)
  escrito salida/ContadorCiclico5_alcanza_tope.smt2 (6198 caracteres)
  escrito salida/ContadorCiclico5.vcd (749 caracteres)
  escrito salida/traza_lean.txt (72 caracteres)
  escrito salida/ContadorRoto_bmc.smt2 (5165 caracteres)
```

Los axiomas `propext` y `Quot.sound` son dos de los tres normales de Lean. No
aparece `sorryAx` (prueba sin terminar) ni `Lean.ofReduceBool` (confiar en el
compilador).

El Verilog que sale, completo, está en
[`salida/ContadorCiclico5.sv`](salida/ContadorCiclico5.sv). La parte central:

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

### Comprobación con herramientas de afuera (opcional)

Lean genera los archivos, pero no los usa. Este segundo paso los pasa por
herramientas que no son Lean, dentro de Docker. La primera vez arma una imagen
de unos 500 MB (`lambda-hdl-herramientas`).

```bash
bash comprobar-con-herramientas.sh
```

Salida real (21 dic 2026), con los ciclos del medio recortados:

```text
== A. Z3 sobre los pedidos que genero lambda-hdl ==
Z3 version 4.8.12 - 64 bit
  bien   z3 ContadorCiclico5_bmc.smt2 -> unsat   (12 ciclos desde el arranque: la cuenta no pasa de 4)
  bien   z3 ContadorCiclico5_induccion.smt2 -> unsat   (paso de induccion: si no paso de 4, en el ciclo siguiente tampoco)
  bien   z3 ContadorCiclico5_alcanza_tope.smt2 -> sat   (la cuenta llega a 4 de verdad)
  bien   z3 ContadorRoto_bmc.smt2 -> sat   (control negativo: en el circuito roto Z3 encuentra el error)
== B. firtool (CIRCT) compila el FIRRTL a SystemVerilog ==
  LLVM version 24.0.0git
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

TODO BIEN: las herramientas de afuera coinciden con Lean.
```

Qué comprueba cada parte:

- **A.** Z3 llega por su lado a lo mismo que el teorema `siempre_en_rango`: el
  arranque más el paso de inducción dan la propiedad para siempre. El **control
  negativo** es un circuito roto a propósito (suma sin mirar el tope): ahí Z3
  tiene que encontrar el error, y lo encuentra.
- **B.** firtool 1.163.0, la versión que nombra el `flake.nix` de ellos, acepta
  el FIRRTL.
- **C y D.** Icarus Verilog simula los dos Verilog con las mismas entradas que
  usó Lean. Las salidas coinciden en los 12 ciclos. Probamos aparte que el
  banco de prueba detecta una diferencia: le cambiamos un número a la traza y
  avisó.

C y D son 12 ciclos de un circuito: un caso, no una demostración. Es la misma
clase de evidencia que el `make difftest` de ellos, en chiquito.

### En qué se diferencia de los ejemplos del repo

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

Los que vimos nosotros armando el ejemplo:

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
4. **Un circuito de interés para Ethereum, demostrado contra su
   especificación.** Por ejemplo una ronda de una función de hash. El repo ya
   tiene el molde (`foldChecker`). Se apoya en lo que hicimos con `mini-stf`.
5. **El reset en la semántica de Lean.** Es la prioridad 1 de su hoja de ruta.
6. **La prueba de refinamiento de la caché.** Es su prioridad 3: relacionar el
   circuito con una memoria abstracta, paso por paso. Es trabajo de prueba en
   Lean del mismo tipo que el de `mini-stf`.

Antes de elegir conviene preguntarle a Pablo qué les sirve: la hoja de ruta
tiene muchos frentes y un solo autor.

## Archivos

| Archivo | Qué es |
|---|---|
| [`Ejemplo/Circuito.lean`](Ejemplo/Circuito.lean) | El circuito. |
| [`Ejemplo/Teoremas.lean`](Ejemplo/Teoremas.lean) | Las pruebas. |
| [`Auditoria.lean`](Auditoria.lean) | Lista los axiomas de cada teorema. |
| [`Generar.lean`](Generar.lean) | Chequea, simula y escribe `salida/`. Define el circuito roto. |
| [`correr.sh`](correr.sh) | El comando único. |
| [`comprobar-con-herramientas.sh`](comprobar-con-herramientas.sh) | El paso opcional con Docker. |
| [`herramientas/`](herramientas/) | La imagen de Docker, el banco de prueba y el guion que corre adentro. |
| [`salida/`](salida/) | Lo generado. Está versionado para poder leerlo sin correr nada. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Fijan Lean `v4.32.1` y la revisión de lambda-hdl. |
