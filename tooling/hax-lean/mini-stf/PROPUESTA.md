# La transición de estado de ethlambda, en Lean

Este crate es un ejemplo que funciona de punta a punta. Contiene la función de
transición de estado de `crates/blockchain/state_transition`, y al correrle la
cadena de herramientas de Rust a Lean produce un proyecto Lean que chequea: las
doce funciones traducidas, cero `sorry`.

Es una copia adaptada de la STF, hecha para poder traducirla; no es el código
de producción. Desde dic 2026 es la copia de su código **con el parche que nos
mandaron** aplicado; contra qué versión exacta está en **Contra qué versión
está**. Siete de las doce funciones están sin cambios salvo comentarios; las
otras cinco se reescribieron, y este documento dice exactamente qué necesitó
cada una y por qué. Alrededor de ellas hay sustitutos nuestros: los
tipos copiados, las listas SSZ, el mapa de votos, el hash y el logging. Todo lo
que sigue está demostrado sobre esa copia, y lo que la separa del código de
ustedes está en **Límites honestos**. Que la copia hace lo mismo que el
original no está demostrado, pero está comparado ejecutando los dos: 16.009
transiciones sobre las mismas entradas, sin ninguna diferencia.

Trae además teoremas, porque una traducción que chequea es sólo la mitad de la
pregunta — la otra mitad es si se puede demostrar algo sobre lo que sale. No son
un reclamo de cobertura contra ningún catálogo. Lo que sí cubren son las
proposiciones que ese catálogo tiene sobre la transición de estado, que son
siete de treinta y cinco. Dos van de punta a punta y son las que más dicen. Una:
ningún slot de checkpoint retrocede a lo largo de la transición de un bloque —
la propiedad que un test de ustedes afirma por ejemplo después del congelamiento
del devnet en el slot 27984. La otra: ningún checkpoint cambia de raíz sin subir
de slot. La primera pide que, si el último header está en el slot 0, los dos
checkpoints también lo estén; la segunda, que el justificado esté en el
historial. Las dos condiciones se cumplen en todo estado al que se llega desde
el génesis, la segunda a partir del primer bloque, y está demostrado. De las
otras cinco, una no se enuncia porque es trivial; está dicho cuál.

Fuera del catálogo hay cuatro más, sobre la ventana de slots justificados: los
que nos propusimos al mirar su código por primera vez. El último dice que cuando
la finalidad avanza y la ventana se corre, ningún slot justificado se pierde.
Para ese módulo está además la condición exacta bajo la que dos de sus funciones
devuelven un error, donde antes del parche abortaban. Y un comentario de su
código sobre esa ventana queda verificado, con la hipótesis que le hacía falta.

Y hay un tercer resultado de punta a punta: la transición entera, tal como
queda traducida, no entra en pánico ni se cuelga en ningún estado al que se
llegue desde el génesis. Es una afirmación sobre el programa traducido: dice que
devuelve un valor, no cuánta memoria usa ni cuánto tarda. Lo que sigue pidiendo
está escrito: `usize` de 64 bits, que la lista de attestations del bloque
respete la capacidad de su tipo, y algo que este paquete no puede demostrar,
que el hash devuelva.

Y dos resultados sobre un comentario de su código, el que explica por qué
`serialize_justifications` ordena las raíces. El ordenamiento escrito a mano
con que reemplazamos su `.sort()` ordena. Y lo que esa función escribe en el
estado no depende del orden en que el mapa de votos tenía sus entradas.

Después de la revisión que nos devolvieron el 26 nov se sumó lo que pedía y
faltaba. Qué devuelve o qué deja cada función, exacto. Una comparación
demostrada contra el modelo en Lean de la especificación: para
`process_attestations`, el código acepta exactamente lo que acepta la
especificación y deja el estado que ella dice; para la transición entera, todo
lo que el código acepta es una transición de la especificación. Y una
especificación de la transición entera que no nombra ninguna estructura de
datos y determina el resultado y el estado, acepte o rechace el bloque. Qué
se hizo con cada punto de la revisión, y qué quedó abierto, está en
[`RESPUESTA_REVISION.md`](RESPUESTA_REVISION.md).

Y después del parche, todo lo anterior se rehízo sobre el código nuevo. De los
puntos donde su código se apartaba de la especificación, el parche cierra dos:
el empate de slots y el slot de los checkpoints en el primer bloque.

Cada número de acá salió de una corrida.

## Qué afirma este paquete y qué no

Hay dos cosas distintas, y conviene no mezclarlas.

**La traducción es completa.** Las doce funciones de la STF están en Lean, y
Lean las acepta sin `sorry`. Eso dice que el programa quedó escrito en Lean. No
dice que sea correcto.

**Las demostraciones son de propiedades puntuales.** Un programa no "se
demuestra": se demuestran afirmaciones sobre él. Acá hay trescientas
veintinueve, listadas en **Qué recibe**. Cada una dice una cosa precisa, con
sus hipótesis a la vista.

Lo que **no** está demostrado, dicho de una vez:

- **Que el código nunca entre en pánico, sin condiciones.** La ausencia de
  pánico está demostrada para las doce funciones de la transición (`stf.rs`) y
  para las cuatro de la ventana (`justified_slots_ops.rs`), y para la
  transición entera en todo estado alcanzable desde el génesis. Sigue habiendo
  hipótesis escritas. Una no se puede demostrar en este paquete y queda pedida:
  que el hash devuelva. Otra habla del bloque y es el límite de su tipo: que
  la lista de attestations no tenga más de 4096 elementos. En Rust el tipo lo
  garantiza; la traducción a Lean no lo conserva, y hay que pedirlo.
- **Que el código sea equivalente a la especificación.** Sobre estados
  arbitrarios no lo es. Encontramos cinco puntos donde se comportaban distinto;
  el parche cerró dos —el empate de slots y el slot de los checkpoints al
  anclar— y los que quedan están contados más abajo. Lo que sí está demostrado,
  contra el modelo en Lean de la especificación, es más acotado: para
  `process_attestations`, que aceptan lo mismo y dejan el estado
  correspondiente; para la transición entera, sólo que lo que el código acepta
  la especificación lo acepta. Está en **El puente contra el modelo en Lean de
  la especificación**.
- **Que `ST-7` valga sin condiciones.** Sobre los estados alcanzables desde el
  génesis vale a partir del primer bloque aceptado, que es como la enuncia el
  catálogo: en ese primer bloque la raíz cambia en el slot 0 a propósito. Sobre
  un estado cualquiera nuestro enunciado pide además que el justificado esté en
  el historial. Con el código de antes del parche eso hacía falta; con la
  comparación estricta ya no debería, y no rehicimos la demostración para
  sacarlo. Lo demás —los tres invariantes, la cota
  de validadores, `ST-4` y la ausencia de pánico— está demostrado sobre todo
  estado alcanzable, sin excepción.
- **Que el Lean sea fiel al Rust de ustedes.** Son dos eslabones. Que nuestras
  funciones reescritas hacen lo mismo que las originales lo respaldan los tests,
  que corren sobre este crate: los de ustedes, incluidos los que trae el parche,
  y los nuestros. Revisando contra su código encontramos además un punto donde
  no hacían lo mismo, con una raíz pendiente repetida, y lo arreglamos. Las dos
  cosas están en **Un bug que la reescritura introdujo**. Aparte hay una
  comparación ejecutada: un crate al lado de éste corre estos mismos fuentes y
  el crate de ustedes sobre las mismas entradas, y exige el mismo resultado y el
  mismo estado final. Está en **La comparación ejecutada contra su crate**. Que
  la cadena de herramientas traduce bien se le cree a la cadena de herramientas.
- **Que valga sobre el código de producción.** Los teoremas hablan de las
  definiciones que salen de traducir este crate. Entre este crate y el de
  ustedes hay sustitutos. Que se comportan igual lo respaldan los tests y esa
  comparación; una demostración no hay. Lo exacto es "demostrado sobre la copia
  adaptada". Lo que hay del lado de Lean es una especificación de la
  transición entera que no nombra ninguna estructura de datos y determina el
  resultado y el estado: cualquier implementación que la cumpla hace lo mismo
  que la copia. Que la de ustedes la cumple no está demostrado.

"Cero `sorry`" quiere decir que no hay ningún hueco en lo que sí se afirma. No
quiere decir que esté todo afirmado.

## Contra qué versión está

`lambdaclass/ethlambda`, MIT, en `db13562` *(fix(rpc): validate sync committee
API requests, #1093)*, **con el parche que nos mandaron en dic 2026 aplicado
encima**. El parche no está publicado como commit, así que no hay un hash de
ustedes al que apuntar. Lo que queda fijado es el commit base y el parche byte
por byte: está sin tocar en
[`../mini-stf-diferencial/parche/`](../mini-stf-diferencial/parche/), y
`../mini-stf-diferencial/ethlambda-con-parche.sh` baja el commit, controla el
SHA-256 del parche, lo aplica y controla el resultado.

De ahí salen siete archivos. De `state_transition/src/`, `lib.rs` y
`justified_slots_ops.rs`, que son los dos que el parche toca. De
`common/types/src/`, las definiciones de tipos de `src/tipos.rs`. Con el
principio de su SHA-256:

| Archivo | En `db13562` | Con el parche |
|---|---|---|
| `state_transition/src/lib.rs` | `259d780d00000a31` | `de38f5889af2129f` |
| `state_transition/src/justified_slots_ops.rs` | `90f45203810beb6c` | `20d5b0428478c393` |
| `common/types/src/state.rs` | `248a46a211fcf623` | igual |
| `common/types/src/checkpoint.rs` | `28071a1625d86c28` | igual |
| `common/types/src/attestation.rs` | `d9047c0d23f8aacf` | igual |
| `common/types/src/block.rs` | `8d47131e83fb540a` | igual |
| `common/types/src/primitives.rs` | `209c800350add960` | igual |

Hasta dic 2026 este paquete estaba contra `35c074b`. Entre ese commit y
`db13562`, seis de los siete archivos no cambiaron. `primitives.rs` sí, dos
veces: el `HashTreeRoot` de `H256` pasó de derivado a escrito a mano, y `H256`
se escribe en hexadecimal sin un `String` intermedio. La definición de `H256`,
que es lo que copiamos, es la misma. O sea que lo que cambió de una entrega a
la otra es el parche.

**Qué cambia el parche en estos dos archivos.** El empate de slots se decide
con `>` estricto. El primer bloque ancla los dos checkpoints con slot 0. El
header chequea todo antes de modificar el estado. `set_justified` y
`extend_to_slot` devuelven un error donde antes abortaban. Y las sumas y las
conversiones a `usize` que podían desbordar o truncar están chequeadas.

`chequear-copia.sh` baja los siete archivos en `db13562` y en `main`, los
compara contra los hashes completos de `copia-esperada.txt`, y sale con 0 sólo
si cada uno está igual o tiene un cambio ya revisado y anotado ahí. Corrido el
14 dic 2026, `main` era el mismo `db13562`. No entra en `verificar.sh`: depende
de la red y de lo que pase en `main`. Si `lib.rs` o `justified_slots_ops.rs`
cambian ahí, por ejemplo porque publican el parche, hay que comparar lo
publicado con los hashes de la tercera columna. Si son los mismos, todo lo de
abajo vale sin tocar nada.

Cadena de herramientas: `cargo-hax 0.4.2`, `charon nightly-2026.09.02`,
`aeneas build-183e4f0`, y `elan` para Lean. Corrimos todo en x86-64 Linux; la
cadena de herramientas no soporta macOS Intel, así que usamos un contenedor `linux/amd64`.

La imagen base del contenedor va fijada por digest en el `Dockerfile`:
`ubuntu:24.04` en `noble-20261110`, la que tenía la etiqueta cuando se
construyó la imagen con la que está medido todo. Los binarios de Charon y de
Aeneas que baja hax tienen su SHA-256 en `herramientas-esperadas.txt`, y
`regenerar.sh` corta si no son esos. El 10 dic 2026 la imagen se reconstruyó
desde cero con la base fijada, y `verificar.sh` pasó con ella: los binarios
bajados ese día son byte a byte los mismos, y la extracción salió igual, así
que `lake` no recompiló nada. No quedan fijados los paquetes de `apt`, ni las
versiones de Rust estable y de `elan` que el `Dockerfile` instala al
construir: en la imagen original son Rust 1.100.0 y `elan` 4.2.4, y en la
reconstruida, 1.100.1 y 4.5.0. La traducción no usa ese Rust sino la nightly
que fija Charon; el Lean lo fija `lean-toolchain`.

## Háganle el diff ustedes

El crate está en `tooling/hax-lean/mini-stf/` en
[`EdVeralli/eth-crypto-study`](https://github.com/EdVeralli/eth-crypto-study).
Comparen `src/stf.rs` contra su `lib.rs` con el parche aplicado:

```bash
diff -u ethlambda/crates/blockchain/state_transition/src/lib.rs \
        mini-stf/src/stf.rs
```

De ahí salen cuatro clases de diferencia:

1. el bloque de `use` — nuestros tipos vienen de este crate y no del de ustedes;
2. cuarenta y una funciones auxiliares, nuevas y nuestras, que las funciones
   reescritas llaman, directamente o a través de otra auxiliar;
3. las cinco funciones de la tabla de **Qué cambió de su código**;
4. el módulo de tests, que vive en este archivo: los seis de ustedes de antes
   del parche, doce nuestros y nueve de los que el parche agrega. Los demás que
   el parche agrega son versiones de ustedes de los nuestros.

Los comentarios difieren en todo el archivo, así que para chequear
específicamente la afirmación de "siete de doce sin cambios", saquen primero
comentarios y líneas en blanco:

```bash
plain() { sed 's://.*::' "$1" | grep -v '^[[:space:]]*$'; }
diff -u <(plain ethlambda/.../lib.rs) <(plain mini-stf/src/stf.rs)
```

Es un instrumento tosco — también cortaría un `//` dentro de un literal de
texto, aunque no hay ninguno en ninguno de los dos archivos. Sirve para leer,
no para CI.

## Cómo correrlo

### De cero a los teoremas

Lo único que hay que tener instalado es **Docker** y `git`. Rust, Lean, hax,
Charon y Aeneas no se instalan en la máquina: van adentro de la imagen. La
secuencia completa, desde una terminal:

```bash
# 1. bajar el repo
git clone https://github.com/EdVeralli/eth-crypto-study.git
cd eth-crypto-study/tooling/hax-lean

# 2. armar la imagen (una sola vez; tarda y ocupa varios GB)
docker build --platform linux/amd64 -t hax-lean .

# 3. entrar al contenedor, con el crate montado en /work
docker run --platform linux/amd64 -it \
  -v "$PWD/mini-stf:/work" \
  -v hax-cargo:/root/.cargo/registry \
  -v hax-cache:/root/.cache/hax \
  -v hax-elan:/root/.elan \
  hax-lean bash
```

Adentro del contenedor el prompt pasa a `root@…` y ya quedan parados en `/work`,
que es la raíz del crate:

```bash
# 4. los tests de Rust
cargo test

# 5. traducir a Lean y compilar los teoremas
bash regenerar.sh 2>&1 | tee /tmp/build.log

# 6. contar lo que salió
grep -c "depends on axioms" /tmp/build.log
grep -c sorryAx /tmp/build.log
```

Qué tiene que dar cada paso:

| Paso | Resultado |
|---|---|
| 4 | `test result: ok. 30 passed` |
| 5 | `Build completed successfully (1772 jobs).`, después `chequeo de axiomas: ok (329 resultados, 15 axiomas, ninguno fuera de lo esperado)` y `=== listo ===` (un job más la primera vez sobre un checkout limpio) |
| 6 | `329` — un bloque de axiomas por resultado — y `0` |

No hay un paso aparte de "correr las pruebas". Los teoremas están en
los catorce módulos de `teoremas/ProofObligations/` y en
`teoremas/ContraLeanSpec.lean`; el paso 5 copia esos archivos adentro del
proyecto Lean y `lake build` los chequea enteros. Si el build termina en verde,
Lean aceptó las trescientas veintinueve demostraciones. Al final imprime de
qué axiomas depende cada una, y el mismo paso 5 compara esa salida contra
`axiomas-esperados.txt`: si aparece un axioma que no estaba, o un resultado
cambia de qué depende, falla. El paso 6 cuenta lo mismo a mano.

Para convencerse de que el chequeo es real, rompan un enunciado a mano. En
`proofs/lean/MiniStf/Verification/ProofObligations/Checkpoints.lean`, dentro de
`ST3.state_transition_no_retrocede`, cambien el `≤` de `latest_justified.slot`
por un `<` y corran:

```bash
cd /work/proofs/lean && lake build
```

Falla con `Type mismatch` en ese teorema. `bash regenerar.sh` desde `/work`
vuelve a copiar el archivo bueno y deja todo en verde otra vez.

El resto de esta sección explica cada paso y qué hacer si ya tienen las
herramientas instaladas.

### El entorno

La cadena de herramientas no tiene build para macOS Intel, así que la corrimos
en un contenedor. El `Dockerfile` está un nivel arriba de este crate, en
`tooling/hax-lean/`, y fija `cargo-hax` en **0.4.2** — la versión contra la que
se midió cada número de este documento.

Ese pin importa más de lo que parece: `0.5.0` ya está publicada, así que un
build sin versión fija hoy la instalaría y no reproduciría este entorno. Las
versiones de Charon y de Aeneas se desprenden de la de hax, que las baja sola;
la de Lean la fija el `lean-toolchain` de cada proyecto, que sí está en control
de versiones.

```bash
cd tooling/hax-lean
docker build --platform linux/amd64 -t hax-lean .
docker run --platform linux/amd64 -it \
  -v "$PWD/mini-stf:/work" \
  -v hax-cargo:/root/.cargo/registry \
  -v hax-cache:/root/.cache/hax \
  -v hax-elan:/root/.elan \
  hax-lean bash
```

El primer build tarda: compila `cargo-hax` y después precalienta Charon, Aeneas
y la nightly de Rust que Charon pide — varios GB en total. Los volúmenes con
nombre hacen que las corridas siguientes no bajen nada. Si ya tienen las tres
herramientas en esas versiones, saltéenlo y vayan derecho al comando de abajo.

### Un comando

Desde la raíz del crate:

```bash
bash regenerar.sh
```

Hace cinco cosas en orden, y **la segunda no es opcional**:

1. extraer — `cargo hax into lean`, con los dos flags de abajo — y chequear
   que Charon y Aeneas sean los binarios de `herramientas-esperadas.txt`;
2. restaurar el Lean escrito a mano;
3. agregar al proyecto Lean el modelo de la especificación, `formal-leanSpec`,
   fijado a un commit — ver **El puente contra el modelo en Lean de la
   especificación**. La primera vez lo baja de GitHub;
4. `lake build`, guardando la salida en `proofs/lean/build.log`;
5. `chequear-axiomas.sh` sobre esa salida — ver **La base de confianza**.

El paso 2 existe porque `proofs/` es salida generada y no está en control de
versiones, mientras el Lean que escribimos a mano sí. En un checkout limpio hax
siembra `Assumptions/` desde sus propias plantillas — esqueletos, no nuestros
modelos de `HashMap::get`, `U64::isqrt`, `mem::take` y el resto — así que la
extracción seguida directo de `lake build` falla con identificadores
desconocidos. Lo mismo pasa después de cualquier extracción fallida, que borra
esos archivos. Las tres copias que importan están versionadas:

```
supuestos/TypesExternal.lean    →  proofs/lean/MiniStf/Assumptions/
supuestos/FunsExternal.lean     →  proofs/lean/MiniStf/Assumptions/
teoremas/ProofObligations.lean  →  proofs/lean/MiniStf/Verification/
teoremas/ProofObligations/      →  proofs/lean/MiniStf/Verification/
```

`regenerar.sh` copia además `supuestos/RevisarAxiomas.lean` al lado del
lakefile. Ese no es parte del build: es el script que imprime los axiomas de
cada función traducida, y se corre a mano con
`lake env lean RevisarAxiomas.lean`.

A mano, los mismos cuatro pasos son:

```bash
cargo hax into lean \
  --charon-args="--opaque '{impl core::fmt::Debug for _}' \
                 --opaque '{impl core::fmt::Display for _}' \
                 --opaque '{impl mini_stf::tipos::HashTreeRoot for _}'"
cp supuestos/TypesExternal.lean supuestos/FunsExternal.lean \
   proofs/lean/MiniStf/Assumptions/
cp teoremas/ProofObligations.lean proofs/lean/MiniStf/Verification/
cp -R teoremas/ProofObligations proofs/lean/MiniStf/Verification/
(cd proofs/lean && lake build 2>&1 | tee build.log)
bash chequear-axiomas.sh proofs/lean/build.log
```

Los dos primeros `--opaque` son imprescindibles: sin ellos cada
`#[derive(Debug)]` falla con `[Error] Unreachable`, y sacar el derive no es
salida porque `.expect()` lo necesita. El tercero deja el hash sin traducir, a
propósito: está en **Límites honestos**. El primer `lake build` compila además Aeneas, `CoreModels` y la
biblioteca de tácticas de hax, lo que tarda un rato; los siguientes no.

Una corrida exitosa termina en `Build completed successfully`, sin `sorry` y
con las doce funciones presentes como `def` en
`proofs/lean/MiniStf/Extraction/Funs.lean`. La cuenta de jobs es 1772: los 1742 de este paquete, catorce de los módulos de teoremas, quince del modelo de la
especificación y uno del puente. El primer build sobre un checkout limpio da
uno más que todos los que le siguen.

Los tests — sus seis, diez que trae el parche y catorce nuestros:

```bash
cargo test
```

Pasan treinta.

### Todo junto

La revisión pidió dos cosas sobre el chequeo de axiomas: que frene el build, y
que corra en CI junto con lo demás, como una sola operación. Lo primero está
desde el 27 nov. De lo segundo está la operación única, y no la CI.

```bash
bash verificar.sh
```

Corre los tests de Rust y después `regenerar.sh`, que extrae, compila y
chequea la base de confianza. Corta en el primer paso que falle y devuelve
distinto de cero. No hace nada que no hagan esos dos comandos; los junta para
que "está todo bien" sea un solo código de salida.

No lo pusimos en CI. Este paquete es un producto mínimo: una CI no agrega nada
a lo demostrado, y cada corrida tendría que armar la imagen y bajar Mathlib de
cero. Si lo quieren en la suya es un paso: armar la imagen del `Dockerfile` y
correr ese comando adentro.

Lo que se comprobó, el 2 dic: el mismo comando sobre un clon limpio del
repositorio, sin `proofs/` ni dependencias de Lean bajadas. Dio dieciocho
tests, `Build completed successfully (1759 jobs).`, el chequeo de axiomas en
`ok` con 277 resultados, y salida 0. Con un test de Rust roto a propósito, el
comando sale con error y no llega a compilar Lean.

Desde el 11 dic hay además un comando que se corre afuera del contenedor y
junta esa operación con todo lo demás que se entrega. Arma la imagen si no
está, corre `verificar.sh`, la comparación contra su crate, los mismos casos
por la especificación en Python y por su modelo en Lean, el ejemplo mínimo de
la raíz pendiente repetida y el chequeo de los siete archivos copiados. Desde
`tooling/hax-lean`:

```bash
bash ejecutar-todo.sh
```

Pide Docker y red, nada más. Termina con un renglón por paso y un solo código
de salida: 0 si los siete dieron bien. No agrega ningún chequeo: cada paso es
un comando que ya estaba, y el script mira su código de salida. Corrido sobre
un clon limpio y con volúmenes de Docker nuevos: los siete en `ok`, salida 0,
45 minutos y medio con la imagen ya armada. Repetido el 15 dic con el parche,
armando también la imagen de cero: los siete en `ok`, 51 minutos. Sigue sin
ser una CI: no corre solo, lo corre quien quiera comprobarlo. Los pasos, los tiempos y el disco que
pide están en [`../README.md`](../README.md).

Y hay una imagen con todo eso adentro, para no clonar ni montar nada:

```bash
docker run --rm --platform linux/amd64 mini-stf-todo
```

La arma `bash armar-paquete.sh` desde `tooling/hax-lean`. Trae las
herramientas, el código y Python; lo pesado que es de otros lo baja al
ejecutarse, así que pide red. Corrida recién armada: los siete pasos en `ok`,
salida 0, 28 minutos y medio. No está publicada en un registro. El 13 dic la
corrieron ustedes en otra máquina: los siete pasos en `ok`.

### La comparación contra su crate

Es un comando aparte, porque necesita red y mucho más disco. Desde
`tooling/hax-lean`, fuera del contenedor:

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" \
  -v dif-target:/target -e CARGO_TARGET_DIR=/target \
  -v dif-cargo-registry:/root/.cargo/registry \
  -v dif-cargo-git:/root/.cargo/git \
  -v dif-rustup:/root/.rustup \
  hax-lean bash /hax/mini-stf-diferencial/correr.sh
```

Tiene que terminar en `test result: ok. 39 passed`. La primera vez baja el
compilador que ustedes fijan, su repo en `db13562` y sus dependencias, le aplica
el parche, y compila todo: unos diez minutos y alrededor de 15 GB en esos cuatro
volúmenes. Las siguientes tardan un minuto y medio. Qué compara está en **La
comparación ejecutada contra su crate**.

Las mediciones de costo se corren igual, con `medir.sh` en lugar de
`correr.sh`. Están en **Qué les cuesta**.

## Qué contiene el crate

Todo, con las líneas tal como se entrega.

| Archivo | Líneas | Origen |
|---|---|---|
| `src/stf.rs` | 2910 | **de ustedes** — `state_transition/src/lib.rs`: siete de doce funciones sin cambios, cinco reescritas, cuarenta y una auxiliares nuestras, y el módulo de tests: seis de ustedes de antes del parche, nueve que trae el parche y doce nuestros. |
| `src/justified_slots_ops.rs` | 170 | **de ustedes** — tres de seis funciones sin cambios, tres reescritas, una auxiliar nuestra (`a_usize`) y el test que trae el parche. |
| `src/tipos.rs` | 529 | **sus definiciones de tipos**, sin los derives de serialización, más nuestro `hash_tree_root` sustituto, que corre en los tests y no se traduce a Lean, y `State::from_genesis`, copiada sin cambios. Las cinco implementaciones del sustituto llevan un `#[cfg(not(hash_real))]`, que es por donde la comparación enchufa el hash de ustedes. |
| `src/ssz.rs` | 154 | nuestro — sustitutos de `SszList` y `SszBitlist`. |
| `src/mapa.rs` | 362 | nuestro — una lista de asociación que reemplaza un `HashMap`. |
| `src/stubs.rs` | 49 | nuestro — `tracing` y métricas que no hacen nada. |
| `src/lib.rs` | 54 | nuestro — cableado de módulos. |
| `Cargo.toml` | 15 | nuestro. |
| `Cargo.lock` | 65 | nuestro, y versionado a propósito — fija las versiones de las dependencias, la misma preocupación que el pin de `cargo-hax` en el Dockerfile. |
| `regenerar.sh` | 95 | nuestro — extraer, chequear Charon y Aeneas, restaurar, agregar el modelo de la especificación, compilar, chequear la base de confianza. |
| `verificar.sh` | 26 | nuestro — una sola operación: los tests de Rust y `regenerar.sh`. |
| `herramientas-esperadas.txt` | 8 | nuestro — el SHA-256 de los binarios de Charon y Aeneas. `regenerar.sh` corta si no son esos. |
| `chequear-copia.sh` | 81 | nuestro — compara los siete archivos copiados contra ethlambda, en `db13562` y en `main`. Necesita red; va aparte de `verificar.sh`. |
| `copia-esperada.txt` | 26 | nuestro — el SHA-256 de esos siete archivos, y el de cada cambio posterior ya revisado. |
| `oraculo.sh` | 26 | nuestro — corre `teoremas/Oraculo.lean` sobre un archivo de casos. No lo llama ninguno de los dos de arriba. |
| `supuestos/TypesExternal.lean` | 49 | **nuestro, imprescindible** — modelos de `HashMap` y `RandomState`. |
| `supuestos/FunsExternal.lean` | 465 | **nuestro, imprescindible** — modelos de las operaciones de `core`/`std` que `CoreModels` no cubre, más diecisiete firmas de `fmt` corregidas a mano y las cinco del hash, declaradas sin definición. |
| `supuestos/RevisarAxiomas.lean` | 26 | nuestro — imprime los axiomas de los que depende cada función traducida, sin teorema de por medio. |
| `teoremas/ProofObligations/` | 27703 | nuestro — los teoremas, en catorce módulos por tema: `Base.lean` (242): sin namespace: la regla de los números pronic y una herramienta; `Checkpoints.lean` (2745): `ST3`, `ST3F`, `ST3H`, `ST3T`, `ST7`, `ST1`, `ST2`, `ST4`, `ST6`; `Ventana.lean` (3058): `JS`, `NP`, `VC`, `VI`, `HC`; `TerminacionPiezas.lean` (1297): `NP2`, `NP3`, `NP4`; `MapaDeVotos.lean` (1208): `MV`; `Terminacion.lean` (3395): `NP5`, `NP6`, `NP7`, `NP8`; `Genesis.lean` (931): `RV`, `GEN`, `G7`, `GZ`; `Ordenamiento.lean` (679): `ORD`; `Raices.lean` (1461): `RZ`; `Exactas.lean` (5888): `CAN`, `EX`, `FIN`, `PS`, `SER`, `VOT`, `ATA`, `MVX`, `HDR`, `CMP`, `DAT`, y el comienzo de `RAP`; `Lazo.lean` (3609): `SEG`, `IDA`, `ESP`, `UNI`, `DIC`, `RTS`, `JB`; `Especificacion.lean` (1434): `ABS`, `RAP`, `TRA`; `OrdenamientoPorMezcla.lean` (1141): `MZ`; `RaicesRepetidas.lean` (615): `REP`. |
| `teoremas/ProofObligations.lean` | 291 | nuestro — el índice: importa los catorce módulos y trae los `#print axioms`. |
| `teoremas/ContraLeanSpec.lean` | 3950 | nuestro — el puente contra el modelo en Lean de la especificación. Importa `formal-leanSpec`, que no está en este repositorio. |
| `teoremas/Oraculo.lean` | 462 | nuestro — un programa, no teoremas: corre los casos de la comparación ejecutada por el modelo en Lean de la especificación y compara. No entra en el build ni en el chequeo de axiomas. |
| `axiomas.txt` | 3884 | nuestro — la salida de `#print axioms`, para poder leer la base de confianza sin compilar. En los dos sentidos: cada teorema con los axiomas que utiliza, y cada axioma con los teoremas donde aparece. |
| `axiomas.py` | 215 | nuestro — arma `axiomas.txt` a partir del log del build. |
| `chequear-axiomas.sh` | 185 | nuestro — frena el build si la base de confianza no es la esperada. Lo corre `regenerar.sh`. |
| `axiomas-esperados.txt` | 382 | nuestro — lo esperado: los quince axiomas, las veinte declaraciones `axiom` y las cinco `opaque` escritas a mano, y cada resultado con los axiomas de los que depende. |
| `r2.log`, `r3.log`, `r4.log`, `resultado.log` | 16 KB | nuestros — salida cruda de los primeros intentos de extracción, guardada para el registro. Las reglas que salieron de ahí están escritas en el `README.md`. |
| `README.md` | 4135 | nuestro — la bitácora: cada obstáculo en el orden en que lo encontramos. |
| `PROPUESTA.md` | — | nuestro — este documento. |
| `PROPOSAL.md` | — | nuestro — el mismo documento en inglés; los dos se mantienen al día juntos. |
| `RESPUESTA_REVISION.md` | — | nuestro — la revisión del 26 nov, punto por punto: qué objetaba, qué se hizo y qué quedó abierto. |
| `../mini-stf-diferencial/` | 1766 | nuestro, y fuera de este crate — la comparación ejecutada contra el crate de ustedes y las mediciones de costo: nueve archivos de Rust, con su propio `README.md`. No se traduce a Lean. Aparte, un programa en Python de 374 líneas que corre los mismos casos por leanSpec, y en `raiz-repetida/` un ejemplo mínimo de la diferencia con el modelo en Lean, que se corre con un comando, y el informe de esa comparación en `INFORME_MODELO_LEAN.md`. |
| `../ejecutar-todo.sh` | 411 | nuestro, y fuera de este crate — un solo comando, afuera del contenedor, que corre todo lo de arriba en orden y arma el resumen. No agrega chequeos. |
| `../Dockerfile.paquete` | 36 | nuestro, y fuera de este crate — la imagen `mini-stf-todo`: las herramientas, esta carpeta y Python. Ejecutarla corre `ejecutar-todo.sh` adentro. La arma `../armar-paquete.sh` (25 líneas). |
| `../QUE-SE-EJECUTA.md` | — | nuestro, y fuera de este crate — el mapa de lo que corre `ejecutar-todo.sh`: por cada paso, qué script lo lanza, qué código ejecuta y dónde está. |

Los dos archivos marcados **imprescindible** no son extras opcionales; ver
**Cómo correrlo**.

## Qué cambió de su código

Contado sobre las doce funciones, sin comentarios ni líneas en blanco;
*quitadas* y *agregadas* salen de un diff unificado por función contra
`db13562` con el parche.

| Función | Suyas | Nuestras | Quitadas | Agregadas |
|---|---|---|---|---|
| `state_transition` | 13 | 13 | — | — |
| `process_slots` | 16 | 16 | — | — |
| `process_block` | 6 | 6 | — | — |
| `is_valid_vote` | 28 | 28 | — | — |
| `slot_is_justifiable_after` | 11 | 11 | — | — |
| `is_proposer` | 3 | 3 | — | — |
| `current_proposer` | 3 | 3 | — | — |
| `attestation_data_matches_chain` | 27 | 29 | 5 | 7 |
| `process_block_header` | 85 | 109 | 13 | 37 |
| `try_finalize` | 48 | 55 | 17 | 24 |
| `serialize_justifications` | 28 | 21 | 16 | 9 |
| `process_attestations` | 114 | 103 | 83 | 72 |
| **total** | **382** | **397** | **134** | **149** |

Más cuarenta y una funciones auxiliares nuestras, 496 líneas en total.

En `justified_slots_ops.rs`, que hasta el parche era una copia sin cambios,
ahora hay tres funciones reescritas de seis:

| Función | Suyas | Nuestras | Quitadas | Agregadas |
|---|---|---|---|---|
| `relative_index` | 3 | 3 | — | — |
| `out_of_range` | 7 | 7 | — | — |
| `shift_window` | 17 | 17 | — | — |
| `is_slot_justified` | 13 | 16 | 4 | 7 |
| `set_justified` | 14 | 17 | 5 | 8 |
| `extend_to_slot` | 25 | 30 | 6 | 11 |

Lo nuevo es por dos construcciones que el parche usa y que no traducen:
`usize::try_from` y los closures de `map_err`, `and_then` y `ok_or_else`. La
primera es ahora `a_usize`, una auxiliar de siete líneas que compara contra
`usize::MAX` antes del `as`; las otras son `match` escritos. Por eso el header
y `attestation_data_matches_chain` difieren más que antes: es el mismo chequeo
con más renglones.

Fuera de la STF hay una función más de ustedes: `State::from_genesis`, de
`crates/common/types/src/state.rs`, copiada sin cambios. Es el estado del que
la transición parte, y hace falta para enunciar los resultados "desde el
génesis". Se tradujo sin tocar nada.

### Las reglas detrás de cada cambio

Ninguna de éstas está en el manual de hax. Cada una costó una corrida.

**Los closures de iteradores no traducen.** Cualquier cosa con `.iter().map()`,
`.filter()`, `.any()`, `.find()`, `.enumerate()` o `.retain()` pasa a ser un
loop con índices. `.find()` es el peor de todos: falla *adentro de `core`*, con
un error de lifetimes que aborta la extracción entera y no escribe ningún
archivo.

**`return` adentro de un `for` no está soportado.** `process_attestations` tenía
dos `return Err(...)` literales adentro del loop, más el `?` de `is_valid_vote`,
que propaga de la misma forma. Convertirlos en `break` tampoco alcanza: un loop
con cuatro salidas —el final normal más tres breaks— falla con "Could not match
the contexts". El loop ahora tiene una sola salida y lleva el error en una
bandera.

**Un loop adentro de otro loop no traduce**, pero el mismo loop movido a su
propia función sí. De ahí que haya tantas funciones auxiliares chicas.

**Un loop que muta una colección no puede atar una referencia tomada de otra.**
Cualquiera de las dos por separado está bien; juntas producen "Internal error".
De ahí que cada lectura pase por una auxiliar que devuelve una copia. Lo mismo
pasa, sin mutar nada, en un `while` con dos condiciones unidas por `&&`: atar
adentro el `Some(c)` de un `.get()` da el mismo error. Por eso `posicion`
compara a través de `clave_es`.

**`HashMap` no se puede iterar.** `justifications` se lee con `.retain()`,
`.keys()` e indexando, y un `HashMap` no tiene orden por el cual indexar, así
que pasó a ser una lista de asociación (`src/mapa.rs`). `root_to_slot` sigue
siendo un `HashMap`: se construye con hasta `HISTORICAL_ROOTS_LIMIT` entradas y
sólo se consulta con `get`, nunca se itera.

**`std::iter::repeat_n` y `Vec::extend` no tienen modelo**: en
`process_block_header` hay un loop con `push` en su lugar.

**`usize::try_from` sobre un `u64` tampoco**, ni los closures con que se
encadenan sus errores. Es lo que usa el parche para no truncar, y lo que obligó
a reescribir tres funciones de la ventana y dos de la transición.

### Un bug que la reescritura introdujo, y cómo lo encontramos

Lo que sigue es de antes del parche, cuando el módulo de ustedes tenía seis
tests. Sus seis tests pasaban antes y después de cada reescritura. Ésa era la
evidencia que teníamos, y es más débil de lo que parece.

`process_attestations` tiene tres salidas de error adentro de su loop: el `?` de
`is_valid_vote`, `EmptyAggregationBits` y `AggregationBitsOutOfBounds`. Como
Aeneas rechaza los early returns adentro de loops, la nuestra junta el error en
una bandera — y la primera versión de esa reescritura llenaba la bandera y nunca
la leía. Devolvía `Ok(())` sobre un bloque que su código rechaza, y llamaba a
`serialize_justifications`, al que su código nunca llega cuando corta. Dos
divergencias.

Los seis tests pasaron igual. Los dos que chequean errores
(`process_attestations_rejects_justification_votes_length_mismatch`,
`process_attestations_rejects_empty_validator_registry`) cubren las salidas de **antes** del loop;
ninguno cubre las tres de adentro. Así que agregamos dos que sí:

| Test | Qué fuerza |
|---|---|
| `process_attestations_rejects_empty_aggregation_bits` | el voto válido de su test de regresión, sin ningún bit prendido → `EmptyAggregationBits` |
| `process_attestations_rejects_an_out_of_range_bit` | bits de largo 6 con el índice 5 prendido sobre 4 validadores → `AggregationBitsOutOfBounds { index: 5, validator_count: 4 }` |

Los dos se chequearon contra el defecto: sacando el arreglo, sus seis pasan y
estos dos fallan.

El tercer test nuestro es de otra clase: no cubre nuestra reescritura sino un
comportamiento del código de ustedes. Está en **El reemplazo de checkpoint**,
más abajo.

**`process_block_header` no tenía test, y ahora tiene.** Sus seis tests llaman a
`process_attestations` o a `attestation_data_matches_chain`. Eso cubría tres de
las cuatro funciones reescritas hasta entonces, porque `try_finalize` y
`serialize_justifications` sólo se llaman desde `process_attestations`. La
cuarta es `process_block_header`, donde un loop con `push` reemplaza a
`extend(repeat_n(...))`, y ninguno la llama. Agregamos
`process_block_header_fills_empty_slots_with_zero_hashes`: un bloque dos slots
después del último header, y otro sin slots vacíos en el medio. El historial
tiene que quedar como estaba, más la raíz del padre, más un cero por cada slot
vacío.

Lo chequeamos contra el defecto de dos maneras: con el loop dando una vuelta de
menos, y con el loop agregando otra raíz en lugar del cero. En los dos casos
falla ese test y los demás pasan.

El parche agrega cuatro tests más sobre el header, que también corren acá: el
anclaje en el slot 0, el hueco que no entra y deja el estado sin tocar, el que
desborda, y el límite exacto del historial.

Dos límites. El valor esperado sale de leer qué hace su `extend(repeat_n(...))`,
no de correrlo: el original no se puede ejecutar dentro de este crate. Y sigue
sin haber un test que llame a `state_transition`, a `process_block` o a
`process_slots`; esas tres están sin cambios salvo comentarios.

Sobre ese loop hay además dos teoremas: que sólo agrega al final del historial
y que deja exactamente el largo esperado. Que lo agregado son ceros no está
demostrado; es lo que mira el test.

**Una segunda diferencia, que encontramos revisando contra su código y
arreglamos.** Ustedes arman el mapa de votos con `.collect()` sobre los pares
(raíz, votos) del estado. Si `justifications_roots` trae una raíz repetida, un
`HashMap` armado así se queda con los votos de la **última** aparición. La
primera versión de `construir_mapa_de_votos` usaba `poner_si_falta` y se
quedaba con los de la **primera**. Con raíces sin repetir las dos hacen lo
mismo, y en todo estado alcanzable desde el génesis no se repiten
(`RZ.alcanzable_raices`). Pero ustedes tratan como entrada posible un estado
con invariantes rotas, y sobre un estado así divergían. Ningún test lo notaba.

Ahora usa `poner`, que hace lo que `HashMap::insert`: si la raíz ya estaba, le
reemplaza los votos. El test
`process_attestations_keeps_the_last_votes_of_a_repeated_justification_root` lo
fija: un estado con la misma raíz dos veces, cada una con su tramo de votos, y
tienen que quedar los del segundo. Con la versión anterior ese test falla y los
demás pasan. El valor esperado, otra vez, sale de leer su código y no de
correrlo.

En Lean el cambio costó poco: tres lemas para `poner`, gemelos de los de
`poner_si_falta`, y las tres demostraciones que pasan por
`construir_mapa_de_votos` cambiaron de lema sin cambiar de enunciado.

**Cinco tests más, por caminos que ninguno ejercitaba.** Los señalaron una
revisión de ustedes y una comparación nuestra contra su código, las dos
posteriores a la entrega:

| Test | Qué fuerza |
|---|---|
| `process_attestations_rejects_a_slot_past_the_justified_window` | la tercera salida de error del loop, el `?` de `is_valid_vote`: `JustifiedSlotOutOfRange`, con el target fuera de la ventana y con el source fuera de la ventana |
| `process_attestations_error_keeps_what_earlier_attestations_changed` | un error en la segunda attestation, después de que la primera justificó y finalizó: lo que hizo la primera queda en el estado, y las raíces pendientes no se reescriben |
| `process_attestations_finalizes_shifts_the_window_and_prunes` | el camino en que `try_finalize` finaliza: la ventana se corre, y se podan una raíz que quedó en un slot finalizado y otra que no está en el historial |
| `process_attestations_writes_pending_roots_sorted_with_their_votes` | `serialize_justifications` con tres raíces: salen ordenadas, cada una con sus votos en el tramo que le toca |
| `process_attestations_counts_distinct_attestation_data` | el reemplazo del `HashSet`: ocho datos distintos, cada uno dos veces, pasan; nueve se rechazan con `count: 9`; nueve más tres repetidos, también con `count: 9` |

Los chequeamos contra el defecto con seis cambios hechos a propósito: contar
todas las attestations en vez de las distintas, tragarse el error de
`is_valid_vote`, no podar la raíz que falta del historial, podar de menos, no
avanzar el tramo al escribir los votos, y serializar aunque haya error. Cada
uno hace fallar al menos uno de estos cinco. Los trece tests anteriores pasan
con los seis: esos caminos no estaban cubiertos.

Los valores esperados, otra vez, salen de leer su código. Correr las dos
versiones sobre la misma entrada es lo que hace la sección que sigue.

### La comparación ejecutada contra su crate

Todo lo anterior ejercita esta copia. `../mini-stf-diferencial/` hace lo que
faltaba: corre estos mismos fuentes al lado de `ethlambda-state-transition`,
en `db13562` con el parche aplicado, y compara.

**El hash era la traba, y se resuelve con cinco líneas.** Con el hash
sustituto las dos versiones calculan raíces distintas y no hay nada que
comparar. En `src/tipos.rs` las cinco implementaciones del sustituto llevan
ahora `#[cfg(not(hash_real))]`. En este crate esa marca nunca se prende. La
prende el arnés, que incluye estos archivos con `#[path]`, sin copiarlos, y
pone en su lugar cinco implementaciones que convierten el valor a su tipo y le
piden la raíz a su código. El atributo ocupa un renglón que estaba en blanco,
así que la traducción no se entera: `Funs.lean` y `Types.lean` salen byte a
byte iguales que antes.

Con el mismo hash se compara `state_transition` entera, que es pública en los
dos crates y pasa por las cinco funciones reescritas. Se pide igualdad: el
mismo resultado —aceptar, rechazar con el mismo error y los mismos campos, o
entrar en pánico— y el mismo estado final, campo por campo, también cuando
rechaza.

| Test | Qué compara | Casos |
|---|---|---|
| `el_genesis_es_el_mismo` | `State::from_genesis` de los dos lados | 5 |
| `guion_desde_el_genesis` | una cadena de bloques armada a mano hasta el slot 60, con slots salteados, y ocho bloques inválidos sobre cada estado | 486 transiciones |
| `bloques_al_azar_desde_el_genesis` | 300 cadenas de bloques al azar desde el génesis, de 1 a 9 validadores | 11.784 transiciones |
| `estados_mal_formados` | 600 estados alcanzables con un invariante roto, y bloques al azar encima | 3.734 transiciones |
| `el_limite_del_historial` | un bloque que llena el historial justo, y dos que lo pasarían | 3 transiciones |
| `la_poda_en_el_borde` | la finalidad avanza con una raíz pendiente en el slot finalizado y otra en el siguiente | 1 transición |
| `la_poda_con_raices_repetidas_en_el_historial` | la misma finalización sobre un historial que repite dos raíces: una las dos veces en el slot finalizado o antes, y otra una vez antes y otra después | 1 transición |
| `funciones_publicas_sin_cambios` | `slot_is_justifiable_after`, `is_proposer` y `attestation_data_matches_chain`, llamadas directo | 450.000 llamadas |
| `ventana_de_slots_justificados` | las cuatro operaciones de `justified_slots_ops`, en secuencias al azar; 14.414 de los pedidos no caben en la ventana y tienen que dar el mismo error | 80.000 operaciones |

Son 16.009 transiciones: 9.579 aceptadas y 6.430 rechazadas. **En ninguna hubo
diferencia.** Lo mismo en las llamadas directas. Los treinta tests de este
crate pasan también con el hash real.

Aparte están las mediciones de costo. Arman a mano estados de hasta 262.100
raíces pendientes, que el generador no produce, y además de medir exigen el
mismo resultado y el mismo estado final: veintidós bloques más, sin
diferencia. Están en **Qué les cuesta**.

Tres cosas sobre qué tan lejos llega:

- De los catorce errores que puede devolver `state_transition` aparecen trece.
  El que falta, `SlotMismatch`, no se alcanza desde ahí: `process_slots` deja
  el slot del estado igual al del bloque antes de que se lo compare.
- De los 6.430 rechazos, 5.116 dejan el estado distinto de como estaba. Ese
  estado a medio modificar también coincide.
- Los estados mal formados son los de un ancla de checkpoint-sync rota: doce
  clases, entre ellas las raíces pendientes repetidas, desordenadas o en cero,
  y el justificado apuntando a una raíz que no está en el historial. Sobre
  ellos tampoco hubo diferencia, ni pánicos: las guardas rechazan antes.

**Confirma por otro camino lo que dice `ST-7`.** En las 11.784 transiciones
sobre estados alcanzables el justificado nunca cambió de raíz sin cambiar de
slot. En los estados mal formados tampoco: antes del parche pasaba 87 veces,
en las dos versiones, y ahora el test exige que no pase nunca.

**Controles.** Son de antes del parche y no se repitieron. Sembramos catorce
diferencias en estos fuentes, una por vez, y corrimos la comparación: detectó
las catorce. Cuatro no las detectaba ninguno de los tests que este crate tenía
entonces: la supermayoría con `>` estricto, no ver
nunca un slot justificable entre el source y el target, informar el último bit
fuera de rango en vez del primero, y podar también el slot siguiente al
finalizado. Y tres sólo aparecen sobre estados mal formados: el empate de
slots con `>`, quedarse con la primera aparición de una raíz repetida, y no
podar una raíz que falta del historial. La primera versión del generador
dejaba pasar dos de las catorce; por eso hay un caso armado a mano para la
poda en el borde, y votos con varios bits fuera de rango a la vez. El 4 dic
sembramos una más, en el mapa de raíces a slots: quedarse con el primer slot
de una raíz repetida en el historial. La detecta sólo el caso de la poda con
raíces repetidas, que se sumó ese día porque estaba en la lista de la
revisión y faltaba.

Los casos al azar salen de un generador con semilla fija, así que cada corrida
compara exactamente lo mismo y las cifras de arriba son las que imprime. El
detalle, y lo que esta comparación no dice, está en
[`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md) y en
**Límites honestos**.

**Los mismos casos, por la especificación.** Desde el 10 dic los casos de esta
comparación se corren también por la especificación en Python (leanSpec en
`cce7955`) y por el modelo en Lean de `formal-leanSpec`, el del puente. Son
26.144 casos. Contra el Python, ethlambda con el parche acepta 16.176 bloques
con la misma raíz del estado final y rechaza los otros 9.968: 9.967 con el
mismo motivo, y uno, el del historial que no entra, donde el Python corta con
una excepción de su tipo de lista. **No queda ninguna diferencia.** Antes del
parche eran 87, todas por el empate de slots. Contra el Python, el modelo en
Lean deja el mismo estado en 16.132 bloques aceptados y otro en 44.

Esos 44 son un hallazgo sobre el modelo, no sobre el código de ustedes: con
una raíz pendiente repetida en el estado de entrada, el Python la deja una vez
y el modelo dos. ethlambda hace lo que hace el Python. No se da en un estado
alcanzable y no toca lo demostrado, que ya pide raíces pendientes sin repetir.
Es una prueba sobre esos casos, no una demostración. Cómo se corre y el
detalle de cada diferencia están en el `README.md` de la comparación.

## Qué recibe

Entre `teoremas/ProofObligations/` y `teoremas/ContraLeanSpec.lean` hay
trescientos veintinueve resultados con nombre:

| Resultado | Qué es |
|---|---|
| `pronic_iff_cuadrado` | la identidad que afirma su propio comentario |
| `chequeo_de_paridad_redundante` | su corolario: el chequeo de paridad de al lado nunca puede fallar |
| `try_finalize_no_retrocede` | la finalidad no retrocede |
| `try_finalize_no_toca_justified` | `try_finalize` no toca `latest_justified` |
| `ST3.process_attestations_loop_no_retrocede` | la justificación no retrocede, sobre el loop de attestations entero |
| `ST3.process_attestations_no_retrocede` | lo mismo, sobre la función entera |
| `ST3F.process_attestations_fin_no_retrocede` | la finalidad tampoco retrocede, sobre `process_attestations` entera |
| `ST3.process_slots_no_toca_checkpoints` | `process_slots` no toca ninguno de los dos checkpoints |
| `ST3H.process_block_header_no_mueve_slots` | `process_block_header` conserva los dos slots de checkpoint; en el primer bloque, si ya estaban en 0 |
| `ST3T.process_block_no_retrocede` | ningún slot retrocede a lo largo de `process_block` |
| `ST3.state_transition_no_retrocede` | **ningún slot retrocede a lo largo de `state_transition`** — la transición de un bloque entera —, si con el último header en el slot 0 los checkpoints también lo están |
| `ST7.h256_eq_true` | la igualdad traducida de `H256` es la igualdad |
| `ST7.process_attestations_adelante` | ningún checkpoint cambia de raíz sin subir de slot, sobre `process_attestations` entera |
| `ST7.process_block_header_no_toca_checkpoints` | fuera del anclaje del génesis, `process_block_header` deja los dos checkpoints enteros y sólo agrega al final del historial |
| `ST7.state_transition_adelante` | **ningún checkpoint cambia de raíz sin subir de slot a lo largo de `state_transition`**, si el justificado está en el historial |
| `ST1.process_slots_avanza` | si `process_slots` acepta, el estado queda en el slot pedido |
| `ST1.process_slots_rechaza` | si el slot pedido no está en el futuro, rechaza sin tocar el estado |
| `ST2.process_block_header_slot` | si `process_block_header` acepta, el último header queda en el slot del bloque |
| `ST2.state_transition_conserva_no_genesis` | si el último header no era el del génesis, sigue sin serlo después de `state_transition` |
| `ST4.state_transition_justificado_ge_finalizado` | **si el slot finalizado no supera al justificado antes de `state_transition`, tampoco después** |
| `ST6.finalizacion_irreversible` | la finalización no retrocede a lo largo de `state_transition` — la mitad de `ST-3`, con nombre propio |
| `JS.set_luego_is_justified` | después de `set_justified(s)`, `is_slot_justified(s)` devuelve `Ok(true)` |
| `JS.extend_to_slot_no_pierde_bits` | `extend_to_slot` no cambia ningún bit de valor ni de lugar |
| `JS.extend_to_slot_conserva_respuestas` | lo que `is_slot_justified` respondía antes de extender, lo responde después |
| `JS.shift_window_corre` | tras `shift_window`, el bit en `i` es el que estaba en `i + delta` |
| `JS.finalizar_conserva_justificados` | **al avanzar la finalidad y correr la ventana, todo slot por encima del límite nuevo se reporta igual** |
| `NP.is_slot_justified_total` | `is_slot_justified` nunca entra en pánico |
| `NP.set_justified_total` | si `is_slot_justified` responde `Ok`, `set_justified` devuelve |
| `NP.set_justified_rechaza` | si responde `Err`, `set_justified` devuelve un error y no toca la lista |
| `NP.set_justified_devuelve` | `set_justified` nunca entra en pánico |
| `VC.extend_to_slot_error` | si `extend_to_slot` da error, la lista queda como estaba |
| `NP.set_justified_tras_voto_valido` | después de un voto válido, `set_justified` sobre su target devuelve |
| `NP.extend_to_slot_devuelve` | `extend_to_slot` devuelve, si el slot pedido no está a más de 262144 del finalizado |
| `NP.shift_window_devuelve` | `shift_window` devuelve, si la lista no pasa de 262144 bits |
| `NP.finalizar_conserva_justificados_total` | **el compuesto, sin condicional de pánico** |
| `VC.tras_header_cubre` | después de `process_block_header`, `is_slot_justified` responde `Ok` sobre todo slot anterior al del bloque |
| `VC.tras_header_rechaza` | y responde `Err` del slot del bloque en adelante, si la ventana de entrada no era más larga de lo debido |
| `VI.state_transition_conserva_ventana` | la transición conserva que la ventana no pasa del último slot materializado |
| `VI.state_transition_ventana_justa` | **tras un bloque aceptado, la ventana termina exactamente en el slot anterior al del bloque** |
| `VI.tras_header_rechaza_inv` | el "exactly" del comentario de `is_valid_vote`, con ese invariante en lugar de la hipótesis suelta |
| `HC.header_acepta_slot_acotado` | **`process_block_header` no acepta ningún bloque con slot mayor que 262144** |
| `HC.state_transition_conserva_acotado` | la transición conserva los dos invariantes: dónde termina la ventana, y un hash por slot con el slot acotado |
| `HC.shift_window_no_falla` | con esos invariantes, `shift_window` sobre la ventana del estado devuelve |
| `NP2.current_proposer_eq` | `current_proposer` devuelve siempre: `None` sin validadores, `Some(slot % n)` con validadores |
| `NP2.is_proposer_total` | `is_proposer` nunca entra en pánico |
| `NP2.slot_is_justifiable_total` | `slot_is_justifiable_after` nunca entra en pánico |
| `NP2.matches_chain_total` | `attestation_data_matches_chain` nunca entra en pánico |
| `NP2.is_valid_vote_total` | **`is_valid_vote` nunca entra en pánico, para cualquier estado y cualquier voto** |
| `NP3.process_slots_devuelve` | `process_slots` no entra en pánico, si el hash del estado devuelve |
| `NP3.process_block_header_devuelve` | **`process_block_header` no entra en pánico**, con un hash por slot en el historial y si sus dos hashes devuelven |
| `NP4.h256_cmp_devuelve` | la comparación de dos `H256` devuelve siempre |
| `NP4.claves_ordenadas_devuelve` | el ordenamiento de raíces escrito a mano termina y no cambia cuántas hay |
| `NP4.serialize_justifications_devuelve` | **`serialize_justifications` no entra en pánico**, con el mapa de votos dentro de los límites |
| `MV.construir_mapa_acotado` | el mapa de votos que se arma desde el estado no tiene listas más largas que `validator_count` |
| `MV.loop_conserva_acotado` | el loop de attestations conserva esa cota |
| `MV.serialize_tras_attestations_devuelve` | con el mapa que deja `process_attestations`, `serialize_justifications` devuelve con una hipótesis menos |
| `NP5.filtrado_devuelve` | `filtrado`, el reemplazo del `retain`, no entra en pánico |
| `NP5.try_finalize_devuelve` | **`try_finalize` no entra en pánico**, con el source anterior al target y la ventana en capacidad |
| `NP5.try_finalize_devuelve_inv` | lo mismo, con la capacidad de la ventana sacada de los invariantes de la transición |
| `NP6.contar_datos_devuelve` | contar los datos distintos de un bloque no entra en pánico |
| `NP6.hay_raiz_cero_devuelve` | buscar la raíz cero no entra en pánico |
| `NP6.primer_bit_devuelve` | buscar el primer bit fuera de rango no entra en pánico |
| `NP6.votos_vacios_devuelve` | `votos_vacios(n)` devuelve, y devuelve `n` votos |
| `NP6.poner_si_falta_devuelve` | agregar una raíz al mapa no entra en pánico si hay lugar, y agrega a lo sumo una |
| `NP6.marcar_votos_devuelve` | marcar los votos de una agregación no entra en pánico ni cambia cuántas entradas hay |
| `NP6.cuenta_votos_devuelve` | contar los votos de una raíz no entra en pánico |
| `NP6.sin_devuelve` | sacar una raíz del mapa no entra en pánico ni deja más entradas |
| `NP6.construir_mapa_devuelve` | armar el mapa de votos desde el estado no entra en pánico, si `raíces * validator_count` no desborda |
| `NP6.hashmap_devuelve` | las tres operaciones del `HashMap` de raíces a slots devuelven siempre |
| `NP6.construir_rts_devuelve` | armar el `HashMap` de raíces a slots no entra en pánico |
| `NP7.process_attestations_devuelve` | **`process_attestations` no entra en pánico**, con los límites de sus tipos |
| `NP7.process_attestations_devuelve_inv` | lo mismo, con la ventana y la finalidad sacadas de los invariantes de la transición |
| `NP8.process_block_devuelve` | `process_block` no entra en pánico, con las hipótesis juntas |
| `NP8.state_transition_devuelve` | **la transición de estado entera no entra en pánico**, bajo hipótesis escritas |
| `RV.state_transition_no_toca_validadores` | la transición no cambia los validadores, acepte el bloque o lo rechace |
| `RV.state_transition_conserva_hipotesis` | las tres hipótesis sobre el estado se conservan de un bloque al siguiente |
| `GEN.genesis_devuelve` | `from_genesis` devuelve si hay a lo sumo 4096 validadores, y devuelve el estado inicial |
| `GEN.genesis_exige_validadores` | al revés: si `from_genesis` devuelve, había a lo sumo 4096 validadores |
| `GEN.genesis_cumple_hipotesis` | el estado inicial cumple los dos invariantes, la cota de validadores y el caso base de `ST-4` |
| `GEN.alcanzable_cumple` | en todo estado alcanzable desde el génesis valen los dos invariantes, la cota de validadores y `ST-4` |
| `GEN.st4_alcanzable` | `ST-4`, completa: paso inductivo y caso base |
| `GEN.state_transition_devuelve_alcanzable` | **la transición no entra en pánico en ningún estado alcanzable desde el génesis** |
| `G7.aceptar_saca_del_genesis` | si `process_block_header` acepta, el último header deja de ser el del génesis |
| `G7.state_transition_conserva_inv7` | la transición conserva el invariante de `ST-7`: o no se aceptó ningún bloque todavía, o el justificado está en el historial |
| `G7.alcanzable_inv7` | ese invariante vale en todo estado alcanzable desde el génesis |
| `G7.justificado_en_el_historial` | la hipótesis que le faltaba a `ST-7`, establecida: pasado el anclaje, el justificado está en el historial |
| `G7.st7_alcanzable` | **`ST-7` sobre todo estado alcanzable desde el génesis**, con la hipótesis del catálogo y ninguna más sobre el estado |
| `ORD.comparacion_es_lexicografica` | el `<` traducido entre dos `H256` es el orden lexicográfico de sus bytes |
| `ORD.claves_ordenadas_ordena` | **el ordenamiento de raíces escrito a mano ordena**: devuelve las mismas raíces, en orden |
| `ORD.claves_ordenadas_canonica` | dos mapas con las mismas raíces, en cualquier orden, dan la misma lista ordenada |
| `ORD.serialize_escribe_ordenado` | lo que `serialize_justifications` deja en `justifications_roots` está ordenado y son las raíces del mapa |
| `ORD.serialize_raices_canonicas` | `justifications_roots` no depende del orden en que el mapa tenía las raíces |
| `RZ.h256_eq_iff` | la igualdad traducida de `H256` es la igualdad, en los dos sentidos |
| `RZ.poner_si_falta_no_repite` | `poner_si_falta` no repite claves |
| `RZ.state_transition_conserva_raices` | la transición conserva el invariante de las raíces pendientes: no se repiten y están en el historial |
| `RZ.alcanzable_raices` | ese invariante vale en todo estado alcanzable desde el génesis |
| `RZ.raices_pendientes_acotadas` | en todo estado alcanzable hay a lo sumo 262144 raíces pendientes |
| `RZ.process_attestations_devuelve_con_invariante` | `process_attestations` no entra en pánico, con ese invariante en lugar de la cota por bloque |
| `RZ.state_transition_devuelve_con_invariante` | lo mismo para la transición entera |
| `RZ.state_transition_devuelve_desde_genesis` | **la transición no entra en pánico en ningún estado alcanzable, y del bloque sólo se pide el límite de su tipo** |
| `CAN.volcar_votos_mismas` | volcar los votos de una raíz da lo mismo desde dos mapas con las mismas entradas |
| `CAN.serialize_no_depende_del_orden` | **`serialize_justifications` no depende del orden de las entradas del mapa**: es la misma cuenta |
| `CAN.serialize_canonica` | dos mapas con las mismas entradas, en cualquier orden, dejan el mismo estado |
| `EX.slot_is_justifiable_exacta` | **qué devuelve `slot_is_justifiable_after`**: `true` exactamente cuando el slot no está antes del finalizado y la distancia cumple la regla |
| `EX.slot_is_justifiable_regla` | por debajo de `2^62` slots de distancia, esa regla es la del comentario y la de la especificación |
| `EX.slot_is_justifiable_pronic_grande` | por encima no: hay una distancia pronic sobre la que el código responde `false` |
| `EX.matches_chain_exacta` | **qué devuelve `attestation_data_matches_chain`**: `true` exactamente cuando ninguna raíz es cero y los tres checkpoints coinciden con el historial |
| `EX.coincide_64` | con `usize` de 64 bits, "coincide" se lee directo sobre el slot |
| `EX.is_valid_vote_guardas` | lo que devuelve `is_valid_vote`, a partir de lo que responden sus cinco guardas |
| `EX.is_slot_justified_exacta` | qué responde la ventana sobre un slot, en sus tres casos, con el error que corresponde |
| `EX.is_valid_vote_acepta_iff` | **`is_valid_vote` responde `Ok(true)` exactamente cuando el voto cuenta** |
| `EX.is_valid_vote_error_iff` | devuelve un error exactamente cuando un slot cae fuera de la ventana, y dice cuál error |
| `EX.is_valid_vote_rechaza_iff` | lo mismo, sin el contenido del error |
| `EX.is_valid_vote_descarta_iff` | en todos los demás casos descarta el voto sin rechazar el bloque |
| `FIN.hay_slot_justificable_exacta` | `hay_slot_justificable` responde `true` exactamente cuando hay un slot justificable en el rango |
| `FIN.quedaB_iff` | una herramienta: la bandera de "la raíz queda" dice lo mismo que su enunciado |
| `FIN.try_finalize_no_finaliza` | **cuando no finaliza, `try_finalize` no toca nada**: ni el estado ni el mapa de votos |
| `FIN.try_finalize_finaliza` | **cuando finaliza, qué deja**: el finalizado es el source, la ventana pierde los bits que quedaron atrás, el resto del estado no cambia, y del mapa quedan las raíces posteriores al source con sus votos |
| `FIN.try_finalize_raices` | las raíces que quedan son las del mapa que `root_to_slot` pone después del source, en el mismo orden |
| `FIN.try_finalize_exacta` | todo junto, con la función devolviendo |
| `PS.process_slots_exacta` | **qué deja `process_slots`**: el estado de antes con el slot pedido y la raíz del estado guardada en el header, y nada más |
| `PS.process_slots_es_el_lazo` | **`process_slots` hace lo mismo que el lazo de la especificación**, si el hash del estado no es cero |
| `PS.process_slots_no_es_el_lazo` | y esa condición hace falta: con el hash en cero, el lazo y el código dejan estados distintos |
| `SER.voto_exacta` | una herramienta: la lectura de un voto es el bit de su lista, y `false` si no hay tal bit |
| `SER.serialize_exacta` | **qué escribe `serialize_justifications`**: las raíces ordenadas y, por cada una, un tramo con sus votos, bit por bit |
| `VOT.cuenta_votos_exacta` | `cuenta_votos` devuelve la cantidad de votos en uno de la lista |
| `VOT.marcar_votos_exacta` | `marcar_votos` le suma a una lista de votos los participantes de la attestation, y no toca nada más |
| `VOT.agregar_bit` | esa suma, bit por bit: el "o" del voto que había y el bit de participación |
| `VOT.agregar_y_contar` | después de sumar una attestation, el conteo es la cantidad de validadores que ya habían votado o que votan ahora |
| `VOT.vuelta_sin_supermayoria` | **por debajo de la supermayoría, la vuelta del lazo no toca el estado** |
| `VOT.vuelta_con_supermayoria` | **con la supermayoría, la vuelta justifica el target y prueba finalizar**, y el justificado que queda es el target salvo que su slot sea menor |
| `ATA.poner_es_agregar` | una herramienta: si la raíz no está en el mapa, `poner` es el mismo programa que `agregar` |
| `ATA.construir_mapa_directo_es_buscando` | con las raíces pendientes sin repetir, armar el mapa sin buscar es el mismo programa que armarlo buscando |
| `ATA.posiciones_de_es_posicion` | con el mapa sin raíces repetidas, averiguar las posiciones de una vez da lo mismo que buscar cada raíz |
| `MVX.ne_h256_exacta` | una herramienta: la desigualdad traducida de `H256` es la desigualdad |
| `MVX.poner_si_falta_exacta` | **qué hace `poner_si_falta`**: si la raíz estaba, nada, y devuelve dónde; si no, la agrega al final con su lista de votos |
| `MVX.sin_exacta` | **qué hace `sin`**: quedan las raíces distintas de la que se saca, en orden y con sus votos, y la que se sacó no queda |
| `HDR.process_block_header_exacta` | **qué hace `process_block_header`**, rama por rama: con qué error rechaza y qué estado deja en cada caso |
| `HDR.process_block_header_acepta_iff` | **`process_block_header` acepta exactamente los bloques que cumplen siete condiciones**, en los dos sentidos |
| `HDR.process_block_header_deja` | cuando acepta, qué deja: el header nuevo, los checkpoints anclados si el padre era el del génesis, el historial con la raíz del padre y los ceros, y la ventana extendida |
| `HDR.process_block_header_rechaza` | cuando rechaza, el estado queda como estaba |
| `CMP.vuelta_fin` | cuando no quedan attestations, el lazo devuelve lo que tenía |
| `CMP.vuelta_ya_fallo` | con un error ya anotado, la vuelta no hace nada |
| `CMP.vuelta_voto_descartado` | si el voto no cuenta, la vuelta no toca nada |
| `CMP.vuelta_voto_invalida` | si `is_valid_vote` devuelve un error, la vuelta lo anota y nada más cambia |
| `CMP.vuelta_bits_vacios` | un voto que cuenta y no trae participantes anota `EmptyAggregationBits` |
| `CMP.vuelta_bit_fuera` | un voto que cuenta y trae un bit fuera de rango anota `AggregationBitsOutOfBounds`, con el primero |
| `CMP.lazo_tras_error` | **el primer error corta**: una vez anotado, el resto del lazo no toca nada |
| `CMP.hay_raiz_cero_exacta` | `hay_raiz_cero` responde `true` exactamente cuando la raíz cero está entre las pendientes |
| `CMP.process_attestations_exacta` | **qué hace `process_attestations` entera**: cuatro rechazos antes de mirar un voto, cada uno con su condición, y después el lazo, que o anota un error o termina y se serializa |
| `DAT.attdata_eq_iff` | una herramienta: la igualdad traducida de `AttestationData` es la igualdad |
| `DAT.dato_es_exacta` | una herramienta: la comparación con el dato de una posición de la lista |
| `DAT.dato_visto_exacta` | la búsqueda entre los datos ya vistos responde `true` exactamente cuando el dato está |
| `DAT.contar_datos_exacta` | **qué devuelve `contar_datos_distintos`**: el largo de una lista sin repetidos que tiene exactamente los datos del bloque |
| `DAT.contar_datos_cualquiera` | y es el largo de cualquier lista así: la cantidad de datos distintos del bloque |
| `SEG.votos_del_segmento_exacta` | los votos que se leen del estado para una raíz pendiente son su tramo de la lista plana |
| `SEG.construir_mapa_exacta` | **qué hay en el mapa de votos que se arma desde el estado**, con las raíces pendientes en orden y sin repetir: esas raíces en ese orden, cada una con su tramo |
| `SEG.construir_mapa_votos` | lo mismo entrada por entrada |
| `SEG.construir_mapa_alcanzable` | y en todo estado alcanzable desde el génesis, sin esas hipótesis |
| `IDA.state_transition_conserva_orden` | la transición conserva el orden de las raíces pendientes, acepte o rechace |
| `IDA.alcanzable_orden` | en todo estado alcanzable desde el génesis las raíces pendientes están en orden |
| `IDA.ida_y_vuelta` | **armar el mapa de votos desde el estado y volver a serializarlo devuelve el mismo estado**, con las raíces en orden y sin repetir y la lista plana del largo que corresponde |
| `IDA.ida_y_vuelta_alcanzable` | lo mismo en todo estado alcanzable, pidiendo sólo el largo de la lista plana |
| `IDA.sin_attestations_no_cambia` | **en todo estado alcanzable, un bloque sin attestations sale de `process_attestations` con el estado igual** |
| `ESP.votos_vacios_exacta` | `votos_vacios` devuelve `n` votos en `false` |
| `ESP.bits_en_uno_exacta` | `bits_en_uno_en` devuelve la cantidad de bits prendidos de la attestation |
| `ESP.primer_bit_exacta` | `primer_bit_fuera_de_rango` devuelve el primer bit prendido desde una posición, o nada si no hay |
| `ESP.bit_del_target` | con un voto que cuenta, `set_justified` prende exactamente el bit del target |
| `ESP.vuelta_es_paso` | **toda vuelta del lazo de attestations es un `Paso`**: uno de ocho casos, con sus condiciones escritas sin `RustM` |
| `ESP.lazo_corre` | **lo que devuelve el lazo es lo que deja correr las attestations una por una** |
| `ESP.process_attestations_acepta_es_correr` | **qué estado deja un bloque que `process_attestations` acepta**: armar el mapa, correr las attestations, serializar |
| `ESP.poner_si_falta_primera` | cuando la raíz ya estaba, la posición que devuelve `poner_si_falta` es la primera donde está |
| `UNI.paso_unico` | **lo que deja una attestation está determinado**: dos `Paso` desde lo mismo llegan a lo mismo |
| `UNI.corre_unico` | y lo que deja el lazo entero también |
| `UNI.deja_unico` | la descripción del estado que deja un bloque aceptado la cumple a lo sumo un estado |
| `UNI.acepta_deja` | **si `process_attestations` acepta el bloque, el estado que deja es el único que cumple la descripción** |
| `DIC.dic_voto` | un voto que cuenta, sobre el diccionario: el target queda con sus votos y los participantes sumados, y las demás raíces como estaban |
| `DIC.dic_sacada` | sacar una raíz, sobre el diccionario: esa raíz deja de estar y las demás quedan |
| `DIC.dic_finalizado` | finalizar, sobre el diccionario: quedan las raíces que cumplen `Queda` |
| `DIC.paso_a_dic` | **todo `Paso` sobre el mapa es un `PasoD` sobre su diccionario** |
| `DIC.corre_a_dic` | y el lazo entero también |
| `DIC.dic_inicial` | el diccionario del que parte el lazo: cada raíz pendiente con su tramo, y nada más |
| `DIC.serializa_dic` | lo que se escribe, dicho con el diccionario |
| `DIC.acepta_deja_dic` | **un bloque aceptado, con el mapa de votos como diccionario de punta a punta** |
| `DIC.acepta_deja_dic_alcanzable` | lo mismo en todo estado alcanzable, sin hipótesis sobre las raíces |
| `RTS.hm_buscar_exacta` | `get` del `HashMap`, exacto, sobre la lista de pares con que está modelado |
| `RTS.hm_poner_exacta` | `insert` del `HashMap`, exacto |
| `RTS.construir_rts_exacta` | **qué tiene el mapa de raíces a slots**: para cada raíz, el último slot posterior al finalizado donde aparece en el historial |
| `RTS.queda_pura` | **qué raíces sobreviven a una finalización, dicho sobre el historial** y no con una consulta al `HashMap` |
| `RTS.acepta_deja_puro` | un bloque aceptado por `process_attestations`, sin nombrar ninguna llamada |
| `RTS.acepta_deja_puro_alcanzable` | lo mismo en todo estado alcanzable |
| `JB.paso_conserva` | una attestation conserva que el slot del justificado vigente está marcado como justificado |
| `JB.corre_conserva` | y el lazo entero también |
| `JB.state_transition_conserva_just` | la transición de un bloque lo conserva, acepte o rechace |
| `JB.alcanzable_just` | vale en todo estado alcanzable desde el génesis |
| `JB.sin_empate_alcanzable` | **en un estado alcanzable no hay empate de slots**: un voto que cuenta no tiene el target en el slot del justificado vigente |
| `MOD.indice_modelo` | el índice de un slot en la ventana de slots justificados es, en el modelo de la especificación, el mismo número que usa el crate |
| `MOD.consulta_modelo` | **la consulta a esa ventana, en el modelo, sobre la misma lista de bits del crate** |
| `MOD.justificado_modelo` | la consulta del modelo responde `true` exactamente cuando el slot está `Justificado` |
| `MOD.sin_justificar_modelo` | responde `false` exactamente cuando está `SinJustificar` |
| `MOD.fuera_modelo` | y da error exactamente cuando está `FueraDeLaVentana` |
| `MOD.aRaiz_inj` | raíces distintas del crate son distintas en el modelo |
| `MOD.aRaiz_beq` | la igualdad de raíces del modelo es la del crate |
| `MOD.aRaiz_zero` | la raíz cero del crate es la del modelo |
| `MOD.coincide_modelo` | `liesOnChain` del modelo responde `true` exactamente cuando el voto coincide con el historial |
| `MOD.regla_modelo` | la regla de justificabilidad del modelo es la del crate, por debajo de `2^62` |
| `MOD.voto_cuenta_modelo` | **con un voto que cuenta, el modelo pasa las cinco guardas** |
| `MOD.voto_descartado_modelo` | **si el crate descarta el voto, el modelo deja el acumulador como estaba** |
| `MOD.voto_invalida_modelo` | **si el voto invalida el bloque para el crate, el modelo también lo rechaza** |
| `MOD.sumar_modelo` | sumar los participantes, en el modelo, es `agregar` |
| `MOD.contar_modelo` | el conteo de votos del modelo es la cantidad de votos en `true` |
| `MOD.rep_buscar` | consultar el diccionario de votos del modelo es consultar el nuestro |
| `MOD.rep_insertar` | poner una entrada en el del modelo es cambiar esa raíz en el nuestro |
| `MOD.paso_sin_participantes_modelo` | en el caso `sin_participantes` de `PasoD`, el modelo rechaza el bloque |
| `MOD.paso_bit_fuera_modelo` | en el caso `bit_fuera`, el modelo rechaza el bloque |
| `MOD.paso_suma_modelo` | **en el caso `suma`, el modelo hace lo mismo**: guarda los votos sumados y nada más |
| `MOD.sin_justificable_modelo` | "no hay slot justificable entre el source y el target", en el modelo, es lo que dice el crate, por debajo de `2^62` |
| `MOD.rep_borrar` | sacar una raíz del diccionario del modelo es sacarla del nuestro |
| `MOD.sin_empate` | si el justificado vigente está marcado como justificado, un voto que cuenta no tiene el target en su mismo slot |
| `MOD.justificar_modelo` | `applyJustification` del modelo deja lo que deja el crate al justificar sin finalizar, si no hay empate de slots |
| `MOD.paso_justifica_modelo` | **en el caso `justifica`, el modelo hace lo mismo, si no hay empate de slots** |
| `MOD.rootToSlot_exacta` | `rootToSlot` del modelo da el último slot desde una posición donde la raíz aparece en el historial |
| `MOD.queda_modelo` | el criterio con que el modelo deja una raíz tras finalizar es `QuedaPura` |
| `MOD.rep_filtrar` | quedarse con las entradas del diccionario del modelo que cumplen un criterio es quedarse con las del nuestro |
| `MOD.finalizar_modelo` | `applyJustification` del modelo deja lo que deja el crate al justificar y finalizar |
| `MOD.paso_finaliza_modelo` | en el caso `finaliza`, el modelo hace lo mismo |
| `MOD.paso_modelo` | **una attestation, en el crate y en el modelo**: si el crate no anota error el modelo acepta y deja lo mismo; si anota un error, el modelo rechaza |
| `MOD.att_en` | lo que el crate lee de la attestation `i` es lo que tiene la del modelo |
| `MOD.paso_historial` | una attestation no toca el historial de hashes |
| `MOD.corre_modelo` | **el lazo de attestations entero, en el crate y en el modelo**: si el crate no anota error el modelo acepta y deja lo mismo; si anota un error, el modelo rechaza |
| `MOD.aDatos_beq` | la igualdad de datos de attestation del modelo, sobre los datos traducidos, es la del crate |
| `MOD.distintos_modelo` | la cantidad de datos distintos que cuenta el modelo es la que cuenta el crate |
| `MOD.tramo_modelo` | el tramo de votos que el modelo saca de la lista plana para cada raíz es el del crate |
| `MOD.rep_inicial` | el diccionario con que arranca el modelo representa al que arma el crate desde el estado |
| `MOD.arranque_modelo` | **la primera punta: si el crate pasa sus cuatro guardas previas al lazo, el modelo pasa las suyas, y arranca de un acumulador que corresponde al estado** |
| `MOD.lexLe_modelo` | el orden con que el modelo ordena las raíces, sobre raíces traducidas, es el orden con que las ordena el crate |
| `MOD.ordenadas_modelo` | el `mergeSort` del modelo sobre las raíces de su diccionario da la lista de raíces que escribe el crate |
| `MOD.exacto_inicial` | el mapa que el crate arma desde el estado tiene, por raíz, exactamente tantos votos como validadores |
| `MOD.corre_exacto` | el lazo entero conserva que cada lista tenga exactamente tantos votos como validadores |
| `MOD.corre_validadores` | el lazo no toca los validadores |
| `MOD.empaquetar_modelo` | pegar los votos de cada raíz en ese orden da la lista plana que escribe el crate |
| `MOD.cierre_modelo` | **la segunda punta: el estado que escribe el modelo al final corresponde al que escribe el crate** |
| `MOD.process_attestations_modelo` | **`process_attestations` entera contra el modelo: si el crate acepta, el modelo acepta y los estados se corresponden; si el crate rechaza, el modelo rechaza** |
| `MOD.acepta_modelo` | si el crate acepta el bloque, el modelo lo acepta, y los estados que quedan se corresponden |
| `MOD.rechaza_modelo` | si el crate rechaza el bloque, el modelo lo rechaza |
| `MOD.modelo_acepta` | **si el modelo acepta y el crate devuelve, el crate acepta, y deja un estado que corresponde al del modelo** |
| `MOD.process_attestations_modelo_alcanzable` | lo mismo sobre un estado alcanzable, sin hipótesis sobre el estado |
| `MOD.modelo_acepta_crate_acepta` | **lo que el modelo acepta, el crate lo acepta, y deja un estado que corresponde al del modelo** |
| `MOD.acepta_sii_modelo` | **el crate acepta exactamente lo que acepta el modelo** |
| `MOD.modelo_acepta_crate_acepta_alcanzable` | lo que el modelo acepta, el crate lo acepta, sobre un estado alcanzable |
| `MOD.acepta_sii_modelo_alcanzable` | el crate acepta exactamente lo que acepta el modelo, sobre un estado alcanzable |
| `MOD.extender_modelo` | extender la ventana de justificados en el modelo es extenderla en el crate |
| `MOD.anclado_checkpoints` | el anclaje de los dos checkpoints en el primer bloque es el del modelo, si antes los dos estaban en el slot 0 |
| `MOD.header_modelo` | **`process_block_header` contra el modelo: si el crate acepta el header, el modelo lo acepta, y los estados que quedan se corresponden** |
| `MOD.process_block_acepta` | cuando `process_block` acepta, el header aceptó y las attestations aceptaron, una atrás de la otra |
| `MOD.state_transition_acepta` | cuando `state_transition` acepta, aceptaron `process_slots`, el header y las attestations, y el estado que queda es el que dejan las attestations |
| `MOD.atts_no_toca` | un bloque que `process_attestations` acepta deja el slot y el último header como estaban |
| `MOD.slots_modelo` | `process_slots` contra el modelo: los estados que quedan se corresponden |
| `MOD.bloque_modelo` | `process_block` contra el modelo: si el crate acepta, el modelo acepta y los estados se corresponden |
| `MOD.transicion_modelo` | **la transición entera contra el modelo: si el crate acepta el bloque, el modelo lo acepta, y los estados que quedan se corresponden** |
| `MOD.transicion_modelo_alcanzable` | lo mismo sobre un estado alcanzable |
| `MOD.process_block_hizo` | qué estado deja `process_block`, acepte o rechace: el del header, o el de las attestations si el header aceptó |
| `MOD.state_transition_hizo` | qué estado deja `state_transition`, acepte o rechace: el de `process_slots`, o el de `process_block` corrido después |
| `MOD.header_ancla` | el header conserva `AnclaBien`, acepte o rechace; y si acepta, el último header queda en un slot mayor que 0 |
| `MOD.transicion_ancla` | la transición de un bloque conserva `AnclaBien`, acepte el bloque o lo rechace |
| `MOD.alcanzable_ancla` | **en todo estado alcanzable, si el último header está en el slot 0, los dos checkpoints están en el slot 0** |
| `MOD.transicion_modelo_desde_genesis` | **la transición entera contra el modelo, sobre un estado alcanzable, sin hipótesis sobre el estado** |
| `MOD.genesis_modelo` | el génesis del crate corresponde al del modelo |
| `MOD.secuencia_modelo` | desde un estado alcanzable, toda secuencia de bloques que el crate acepta, el modelo la acepta, y los estados finales se corresponden |
| `MOD.desde_genesis_modelo` | **toda secuencia de bloques que el crate acepta desde el génesis, el modelo la acepta desde el suyo, y los estados finales se corresponden** |
| `ABS.pasoD_a_abstracto` | la descripción de una attestation que tenía un `HashMap` de testigo cumple la que no nombra ninguna estructura de datos |
| `ABS.pasoA_unico` | lo que deja una attestation está determinado, dicho sin estructuras de datos |
| `ABS.correA_unico` | lo que deja el lazo de attestations está determinado, dicho sin estructuras de datos |
| `ABS.escribeD_unico` | dado el estado y el diccionario con que se sale del lazo, lo que se escribe es uno solo |
| `ABS.dejaA_unico` | **la especificación de un bloque aceptado determina el estado: a lo sumo uno la cumple** |
| `ABS.acepta_dejaA` | **el crate cumple la especificación sin estructuras de datos, y cualquier otra implementación que la cumpla deja el mismo estado** |
| `ABS.acepta_dejaA_alcanzable` | lo mismo en todo estado alcanzable |
| `RAP.raices_en_orden_exacta` | la función que elige el camino responde que sí exactamente cuando cada raíz pendiente es menor que la que le sigue |
| `RAP.camino_rapido` | con las raíces pendientes en orden y sin repetir, armar el mapa de votos es la versión de una pasada |
| `RAP.camino_rapido_alcanzable` | **en todo estado alcanzable desde el génesis se toma el camino de una pasada: el cuadrático no corre** |
| `RAP.camino_lento_no_alcanzable` | si no se toma el camino de una pasada, el estado no es alcanzable |
| `GZ.h256_default_cero` | lo que da `H256::default()`, traducido, es `H256::ZERO`: treinta y dos bytes en cero |
| `GZ.checkpoint_default_cero` | el checkpoint por defecto tiene la raíz cero y el slot 0 |
| `GZ.genesis_raiz` | **en el estado de génesis, el justificado y el finalizado tienen la raíz cero** |
| `ABS.cumple_haceA` | el crate cumple la especificación entera de `process_attestations`, sin estructuras de datos, acepte o rechace |
| `ABS.haceA_unico` | esa especificación determina el resultado y el estado |
| `ABS.process_attestations_haceA` | **el crate cumple la especificación entera, también al rechazar, y cualquier otra implementación que la cumpla da el mismo resultado y el mismo estado** |
| `ABS.process_attestations_haceA_alcanzable` | lo mismo en todo estado alcanzable |
| `SEG.construir_mapa_entradas` | **el mapa de votos sin el caso cuadrático**: con las raíces pendientes sin repetir, por cualquiera de los tres caminos, el mapa tiene una entrada por raíz pendiente, con su tramo, y nada más |
| `SEG.construir_mapa_desde_orden_exacta` | lo mismo para el camino que arma el mapa desde un orden, si el orden cumple `OrdenBien` |
| `NP6.orden_valido_total` | `orden_valido` no entra en pánico, y si responde que sí el orden cumple `OrdenBien`: nombra cada índice una vez y recorre las raíces sin bajar |
| `NP6.ordenar_indices_total` | el ordenamiento por mezcla no entra en pánico y devuelve tantos índices como raíces |
| `NP6.construir_mapa_desde_orden_total` | armar el mapa desde un orden con los índices en rango no entra en pánico |
| `MV.poner_al_final_formas_spec` | `poner_al_final` agrega la entrada al final, con el mapa vacío o la última clave menor, o deja las claves como estaban |
| `MV.construir_mapa_desde_orden_acotados_spec` | el mapa armado desde un orden cumple la cota de votos por raíz |
| `RZ.construir_mapa_desde_orden_buenas` | y no repite claves, y todas son raíces pendientes |
| `MZ.construir_mapa_sin_buscar` | **el ordenamiento por mezcla ordena**: armar el mapa de votos es, en cualquier estado, la versión de una pasada o la que arma desde el orden; el camino que busca, el cuadrático, no corre nunca |
| `MZ.orden_valido_de_ordenar` | el chequeo responde que sí a lo que devuelve el ordenamiento, siempre |
| `MZ.ordenar_indices_ordena` | lo que devuelve el ordenamiento por mezcla tiene todos los índices, una vez cada uno, en orden: por raíz, y a igual raíz por índice |
| `MZ.orden_valido_si` | a un orden así, `orden_valido` le responde que sí; `NP6.orden_valido_total` es la otra dirección: qué vale cuando responde que sí |
| `MZ.pasada_exacta` | una pasada del ordenamiento mezcla los bloques de a pares |
| `MZ.mezclar_exacta` | `mezclar` agrega a la salida la mezcla de los dos tramos, que es `List.merge` |
| `MZ.mezcla_ordenada` | la mezcla de dos tramos ordenados está ordenada, si los índices del primero son menores que los del segundo |
| `TRA.state_transition_transicionA` | **la transición entera, especificada sin estructuras de datos**: el crate cumple la especificación, acepte o rechace, y cualquier otra implementación que la cumpla da el mismo resultado y el mismo estado |
| `TRA.state_transition_transicionA_alcanzable` | lo mismo en todo estado alcanzable, sin hipótesis sobre las raíces |
| `TRA.cumple_transicionA` | la transición entera cumple la especificación |
| `TRA.transicionA_unico` | esa especificación determina el resultado y el estado |
| `TRA.state_transition_exacta` | qué devuelve `state_transition` en términos de lo que llama, en sus cuatro ramas |
| `TRA.process_block_exacta` | qué devuelve `process_block` en términos de lo que llama, en sus tres ramas |
| `TRA.headerHaceA_unico` | la especificación del header determina el resultado y el estado |
| `TRA.header_haceA` | `process_block_header` cumple su especificación con la ventana dicha como lista |
| `TRA.extiende_pura` | la ventana que deja `extend_to_slot` es la de entrada con ceros al final, hasta el largo que hace falta |
| `DAT.contar_corridas_exacta` | **con un orden que pasó el chequeo, contar corridas es contar datos distintos** |
| `DAT.corridas_nodup` | si cada elemento va después del anterior o es igual, las corridas son los elementos distintos |
| `DAT.datoAntes_estricto` | el orden de los datos es transitivo y ningún dato va antes que sí mismo |
| `DAT.dato_antes_da` | si `dato_antes` responde que sí, el primero va antes en ese orden |
| `DAT.contar_buscando_exacta` | el camino que busca devuelve la cantidad de datos distintos: el enunciado de antes, ahora sobre `contar_buscando` |
| `NP6.orden_de_datos_valido_total` | el chequeo del orden de los datos no entra en pánico, y si dice que sí, los índices están en rango, cada attestation aparece, y cada dato va después del anterior o es igual |
| `NP6.ordenar_datos_total` | ordenar los datos no entra en pánico y devuelve tantos índices como attestations hay |
| `NP6.contar_corridas_total` | contar las corridas no entra en pánico |
| `NP6.pasa_el_tope_total` | preguntar si los datos distintos pasan de ocho no entra en pánico |
| `REP.construir_mapa_ultima` | **en cualquier estado, el mapa de votos no repite claves, sus claves son las raíces pendientes, y los votos de cada raíz son el segmento de su última aparición** |
| `REP.construir_mapa_desde_orden_ultima` | lo mismo para el camino que recorre las raíces en un orden dado, si ese orden va por raíz y a igual raíz por índice |
| `REP.entradas_de_ultima` | sin raíces repetidas, ese enunciado es el de antes (`SEG.Entradas`) |
| `REP.construir_mapa_desde_orden_loop_ultima` | el invariante del lazo: después de cada vuelta, los votos de cada clave son los de la última vuelta en la que esa raíz apareció |
| `REP.poner_al_final_exacta_spec` | qué hace `poner_al_final`, exacto: agrega la clave si es mayor que la última, le reemplaza los votos si es la última, y si no, no toca nada |
| `bind_da_ok` | una herramienta: abre un bind de `RustM` |

No se eligieron por cantidad. Entre todos cubren aritmética, ramificación y
actualización de registros, inducción sobre un loop, composición a lo largo de
una función entera con salidas tempranas y un `match`, composición de cinco
funciones hasta el punto de entrada, una propiedad que depende del contenido
de una lista y no sólo de guardas y asignaciones, enunciados exactos sobre dos
loops de copia, corrección total —que la función devuelve, con terminación
incluida— para la transición entera, invariantes llevados desde el génesis,
que dos ordenamientos escritos a mano ordenan, qué devuelve o qué deja cada
función, exacto, la comparación con un modelo de la especificación que no
escribimos nosotros, una especificación que no nombra estructuras de datos, e
igualdades entre programas.

### La aritmética

Su comentario en `slot_is_justifiable_after` afirma una identidad:

```rust
// Mathematical insight: For pronic delta = n(n+1), we have:
//   4*delta + 1 = 4n(n+1) + 1 = (2n+1)^2
```

Ahora es un teorema, apoyado en los tres axiomas estándar de Lean y nada más:

```lean
theorem pronic_iff_cuadrado (n : ℕ) :
    (∃ m, m * m = 4 * n + 1) ↔ (∃ k, n = k * (k + 1))
```

Escribirlo destapó algo chico: el chequeo de paridad de al lado (`m % 2 == 1`)
**nunca puede fallar**, porque `4·delta + 1` siempre es impar y su raíz también.
No es un bug, pero es una condición que no hace nada.

### La finalidad no retrocede

```lean
theorem try_finalize_no_retrocede
    (state state' : tipos.State) (source target : tipos.Checkpoint) ... :
    stf.try_finalize state source target j rts = ok (state', j') →
    state.latest_finalized.slot ≤ state'.latest_finalized.slot
```

La demostración es corta porque su guarda **es** la propiedad:

```rust
if source.slot <= state.latest_finalized.slot { return; }
...
state.latest_finalized = source;
```

Va acompañado de un resultado que la otra mitad necesita:

```lean
theorem try_finalize_no_toca_justified
    ... :
    stf.try_finalize state source target j rts = ok (state', j') →
    state'.latest_justified = state.latest_justified
```

`try_finalize` se llama desde adentro del loop que mueve `latest_justified`, así
que demostrar que ese campo no retrocede ahí exige saber que esta función no lo
toca.

### La justificación no retrocede

`latest_justified` se mueve adentro del loop, así que éste necesitó inducción
sobre el loop. Está demostrado no sólo sobre el loop sino sobre la función que
ustedes llaman:

```lean
theorem ST3.process_attestations_no_retrocede
    (state state' : tipos.State) (atts : ...) (res : ...) :
    stf.process_attestations state atts = ok (res, state') →
    state.latest_justified.slot ≤ state'.latest_justified.slot
```

Atención a la hipótesis: estos enunciados son **condicionales a que la llamada
devuelva `ok`** — y ese `ok` es el de la cadena de herramientas, no el de Rust.
Aeneas envuelve cada función traducida en `RustM`, que tiene tres resultados:
`ok`, `fail` (un pánico — un desborde aritmético, un índice fuera de rango) y
`div` (no terminación). `process_attestations` se traduce a
`RustM (Result<(), Error> × State)`, así que un bloque que el código de ustedes
rechaza es `ok (Err e, state')` y **está cubierto**: el slot justificado tampoco
retrocede por ese camino.

Lo que los enunciados dejan afuera son las corridas que entran en pánico o que
no terminan. Ése es un límite real y no una cuestión de forma: un pánico en la
STF no rechaza un bloque, tira el nodo. La ausencia de pánico es un teorema
aparte y mucho más grande. Está más abajo: para la ventana de slots
justificados en **La ventana no entra en pánico**, y para las doce funciones de
la transición en las secciones que siguen a ésa, hasta **La transición entera
no entra en pánico**.

Ésta es la propiedad que su propio test afirma por ejemplo, en
`latest_justified_does_not_regress_within_block`. Su comentario dice por qué
existe: en el devnet, en el slot 27984, un bloque llevó tres attestations con
supermayoría apuntando a los slots 27978, 27981 y 27974 en ese orden, la
asignación sin guarda se quedó con la última, y la cadena de bloques se congeló.
El test cubre ese escenario; el teorema cubre toda entrada con la que la
función devuelve algo, acepte el bloque o lo rechace.

### La transición entera

Las dos mitades de arriba hablan cada una del componente donde se mueve un
campo. Tres lemas más las suben a la función que ustedes llaman por bloque:

- `process_slots` no toca ninguno de los dos checkpoints;
- `process_block_header` conserva los dos **slots** de checkpoint, si en el
  primer bloque ya estaban en 0;
- la finalidad, demostrada arriba para `try_finalize` suelta, llevada a través
  del loop de attestations y del resto de `process_attestations`.

Compuestos a través de `process_block`, dan:

```lean
theorem ST3.state_transition_no_retrocede
    (state state' : tipos.State) (block : tipos.Block) (res : ...)
    (hgen : ST3T.EnGenesisEnCero state) :
    stf.state_transition state block = ok (res, state') →
    state.latest_justified.slot ≤ state'.latest_justified.slot ∧
    state.latest_finalized.slot ≤ state'.latest_finalized.slot
```

Vale el mismo condicional: el `ok` es el de `RustM`, así que los bloques
rechazados están cubiertos y los pánicos no.

**La hipótesis `hgen` es nueva, y la trajo el parche.** En el primer bloque
después del génesis el código de ustedes ancla los dos checkpoints:

```rust
if is_genesis_parent {
    state.latest_justified = Checkpoint { slot: 0, root: parent_root };
    state.latest_finalized = Checkpoint { slot: 0, root: parent_root };
}
```

Antes escribía sólo la raíz y dejaba el slot, y el enunciado valía para
cualquier estado. Ahora pone también el slot en 0, como la especificación. Si
un estado tiene el último header en el slot 0 y un checkpoint más adelante, el
primer bloque lo hace retroceder, y el enunciado desnudo es falso. `hgen` deja
afuera esos estados:

```lean
def EnGenesisEnCero (state : tipos.State) : Prop :=
  state.latest_block_header.slot = 0#u64 →
    state.latest_justified.slot = 0#u64 ∧ state.latest_finalized.slot = 0#u64
```

No es un defecto del parche: es la misma condición que el catálogo llama
`AnchorWF` y pide en su propio teorema, por este mismo motivo. Vale en todo
estado alcanzable desde el génesis (`MOD.alcanzable_ancla`).

### El reemplazo de checkpoint

`ST-3` acota sólo los slots. Deja pasar una transición que le cambie la **raíz**
a un checkpoint sin moverlo de slot. El catálogo lo cierra con `ST-7`: a lo
largo de una transición, cada checkpoint queda igual entero —raíz incluida— o
pasa a un slot estrictamente mayor.

En el modelo del catálogo eso vale para cualquier estado posterior al génesis,
porque la especificación compara con `>` estricto:

```python
# leanSpec, state_transition.py
if target.slot > latest_justified.slot:
    latest_justified = target
```

Con el parche, el código de ustedes hace lo mismo:

```rust
if target.slot > state.latest_justified.slot {
    state.latest_justified = target;
}
```

**Antes del parche no, y ahí `ST-7` era falsa.** Usaba `max_by_key`, que
devuelve el **segundo** argumento cuando las claves empatan: ante un target en
el mismo slot que el justificado se quedaba con el target, y la raíz cambiaba
sin que el slot se moviera. Lo mostraba un test nuestro, sobre un estado que
no se alcanza desde el génesis pero que un ancla de checkpoint-sync mal formada
puede traer. Ese test ahora comprueba lo contrario y se llama
`a_same_slot_tie_keeps_the_current_justified_root`. El parche trae el suyo,
`same_slot_supermajority_preserves_the_current_justified_checkpoint`, que
también corre acá.

El enunciado que está demostrado:

```lean
theorem ST7.state_transition_adelante
    (state state' : tipos.State) (block : tipos.Block) (res : ...)
    (hnz : state.latest_block_header.slot ≠ 0#u64)
    (hhist : ST7.EnElHistorial state.historical_block_hashes
               state.latest_justified) :
    stf.state_transition state block = ok (res, state') →
    (state'.latest_justified = state.latest_justified ∨
       state.latest_justified.slot < state'.latest_justified.slot) ∧
    (state'.latest_finalized = state.latest_finalized ∨
       state.latest_finalized.slot < state'.latest_finalized.slot) ∧
    ST7.EnElHistorial state'.historical_block_hashes state'.latest_justified
```

`hnz` es la hipótesis del catálogo: deja afuera el anclaje del génesis, el único
lugar donde la raíz cambia a propósito. `hhist` es la nuestra:
`EnElHistorial hist c` dice que `hist[c.slot] = c.root`, o sea que el checkpoint
justificado es el bloque que el historial tiene en ese slot. La tercera parte
de la conclusión dice que `hhist` se conserva.

**`hhist` quedó de más, y no la sacamos.** Con `max_by_key` hacía falta: lo que
salvaba al código en un empate era que `is_valid_vote` sólo deja pasar un
target que coincide con el historial, y entonces el target y el justificado
eran el mismo checkpoint. Con `>` un empate no asigna nada, y el enunciado
debería salir sin esa hipótesis, como en el catálogo. El teorema de arriba vale
tal como está escrito; pide más de lo necesario. Rehacerlo sin `hhist` no está
hecho.

La mitad de la finalidad no necesita `hhist`: `try_finalize` asigna sólo si
`source.slot > latest_finalized.slot`.

Tres cosas que hicieron falta y que sirven fuera de este teorema:

- **La igualdad traducida de `H256` es la igualdad.** `==` sobre `[u8; 32]` se
  traduce a un loop de `CoreModels` que compara byte a byte.
  `ST7.h256_eq_true` demuestra que si devuelve `true` los dos valores son
  iguales. Sin eso no se pasa de "el código comparó y dio igual" a una igualdad
  en Lean.
- **`mem::take` dejó de ser un axioma.** `process_block_header` saca
  `historical_block_hashes` del estado con `std::mem::take`, le agrega la raíz
  del padre y lo vuelve a guardar. Con `take` como firma sin contenido era
  imposible demostrar que el historial viejo sigue ahí. Ahora es una definición
  —devuelve lo que había y deja el `Default`— y es una de las cinco
  afirmaciones de modelado que hacemos, junto a `isqrt`, `bool::then`, la
  comparación de arrays y el `HashMap`.
- **`process_block_header` sólo agrega al final del historial**, y fuera del
  anclaje deja los dos checkpoints enteros
  (`ST7.process_block_header_no_toca_checkpoints`).

Lo que este teorema solo no dice: que `hhist` empiece a valer alguna vez. En el
estado inicial es falsa. Que el primer bloque aceptado la establece, y que por
eso vale en todo estado alcanzable desde el génesis, está demostrado más abajo,
en **`ST-7` desde el génesis**. La otra hipótesis también se conserva: que
`hnz` pasa de un bloque al siguiente está demostrado con `ST-2`.

### Las otras cuatro de transición de estado

El catálogo tiene siete proposiciones sobre la transición de estado. Con las dos
de arriba, éstas completan la lista.

**`ST-1`, el avance de slots.** El catálogo la enuncia con `slot ≤ target`,
porque su modelo de `process_slots` devuelve un estado y no rechaza. La
especificación en Python y el código de ustedes rechazan los dos cuando
`slot >= target`, así que acá son dos enunciados: si acepta, el estado queda en
el slot pedido (`ST1.process_slots_avanza`); y si el slot pedido no está en el
futuro, devuelve `StateSlotIsNewer` y el estado sin tocar
(`ST1.process_slots_rechaza`). El segundo no es condicional: dice qué devuelve.

**`ST-2`, el header.** Si `process_block_header` acepta, el último header queda
en el slot del bloque. Del mismo lema sale lo que le faltaba a `ST-7`: si el
último header no era el del génesis, sigue sin serlo, acepte o rechace. Eso
está subido a la transición entera (`ST2.state_transition_conserva_no_genesis`),
para lo que hubo que demostrar que el resto de `state_transition` no toca
`latest_block_header`.

**`ST-4`, justificado ≥ finalizado.**

```lean
theorem ST4.state_transition_justificado_ge_finalizado
    (state state' : tipos.State) (block : tipos.Block) (res : ...)
    (hinv : state.latest_finalized.slot ≤ state.latest_justified.slot) :
    stf.state_transition state block = ok (res, state') →
    state'.latest_finalized.slot ≤ state'.latest_justified.slot
```

En el catálogo es un invariante de los estados alcanzables. Esto es su paso
inductivo, y vale para cualquier estado: si se cumple antes de la transición,
se cumple después. La razón está a la vista en el código de ustedes.
`try_finalize` sólo corre justo después de justificar un target; lo que
finaliza es el `source` de ese voto; y `is_valid_vote` exige
`target.slot > source.slot`. El finalizado nuevo queda entonces por debajo del
target, que a su vez no supera al justificado nuevo. No hizo falta razonar
sobre la lista de bits `justified_slots`.

Como control negativo corrimos el mismo script con un lema de `is_valid_vote`
que no dice nada. Quedan abiertos exactamente los dos casos en que la finalidad
pasa al `source`, pidiendo `source.slot ≤` el justificado nuevo.

El caso base está más abajo, en **El génesis y los estados alcanzables**:
`GEN.st4_alcanzable` es `ST-4` completa, sobre todo estado al que se llega
desde el génesis.

**`ST-6`, la finalización es irreversible.** El catálogo mismo dice que es la
mitad `latest_finalized` de `ST-3`. `ST6.finalizacion_irreversible` le pone
nombre.

**`ST-5`, la pureza, no está enunciada.** En el catálogo es
`transition s b = transition s b`, demostrada con `rfl`. Vale igual para
cualquier función de Lean, la de ustedes traducida incluida, y agregarla no
diría nada sobre el código.

### La ventana de slots justificados

`justified_slots_ops` es la lista de bits que guarda qué slots están
justificados, con índices relativos al slot finalizado. Los resultados de arriba
la esquivaron: salen de guardas, de asignaciones y del historial. Éstos entran.

No vienen del catálogo. Son los cuatro que nos propusimos el 22 de octubre, al
mirar su código por primera vez y antes de traducir nada:

| | Enunciado |
|---|---|
| ida y vuelta | después de `set_justified(s)`, `is_slot_justified(s)` devuelve `Ok(true)` |
| `extend_to_slot` | la lista nueva es la vieja más ceros al final: ningún bit cambia de valor ni de lugar |
| `shift_window` | la lista nueva es la vieja sin sus primeros `delta` bits |
| el compuesto | cuando la finalidad avanza de `f` a `f'` y la ventana se corre `f' − f`, todo slot por encima de `f'` se reporta igual que antes |

El último es el que justificaba el ejercicio:

```lean
theorem JS.finalizar_conserva_justificados
    (slots slots' : ssz.SszBitlist ...) (f f' s : U64) (delta : Usize) (b : Bool)
    (hff : f.val ≤ f'.val) (hfs : f'.val < s.val)
    (hdelta : delta.val = f'.val - f.val)
    (hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    is_slot_justified slots f s = ok (Ok b) →
    shift_window slots delta = ok slots' →
    is_slot_justified slots' f' s = ok (Ok b)
```

Involucra tres funciones y dos sistemas de índices. El slot `s` está en la
posición `s − f − 1` antes y en `s − f' − 1` después, y `shift_window` tiene que
haber movido exactamente ese bit. No es algo que se verifique leyendo.

Cuatro cosas son distintas de todo lo anterior.

**Los enunciados son exactos.** No dicen "no retrocede" sino qué lista queda:
`slots ++ ceros` para `extend_to_slot`, `slots.drop delta` para `shift_window`.

**Dos de las conclusiones no son condicionales.** La ida y vuelta y el compuesto
concluyen que `is_slot_justified` *devuelve* `Ok`. Para eso hubo que demostrar,
como ecuaciones, qué devuelven `get`, `set`, `len` y `relative_index` —por
ejemplo `get s i = ok (s.bits[i]?)`— bajando por los modelos de `core` hasta el
fondo: índices de slice, `vec![false; n]`, la resta con desborde. La primera
llamada de cada enunciado (`set_justified`, `shift_window`) sigue siendo
condicional, como en el resto.

**Los loops de copia tienen su invariante en Lean puro.** `Copiado` y
`Desplazado` son predicados sobre listas, y sus lemas de paso no mencionan nada
de Rust. El loop traducido deja tres objetivos —bit en uno, bit en cero, fin del
rango— y cada uno es un lema de paso.

**El compuesto pide que la distancia entre en un `usize`.** La hipótesis
`hfit` viene de antes del parche, cuando `relative_index` hacía `idx as usize`:
en 32 bits ese cast truncaba, y dos slots a distancia 2³² compartían bit. Con
el parche el índice es un `u64` y la conversión está chequeada: si no entra, es
un error. En 64 bits `hfit` vale siempre.

Este módulo tenía tres `.expect()` y un `.unwrap()`. El parche cambió por
errores los que dependían de la entrada. Es el tema de la sección que sigue.

### La ventana no entra en pánico

Todo lo de arriba dice "si la función devuelve, entonces…". Esto es lo otro: que
**devuelve**. Está hecho para las cuatro funciones de `justified_slots_ops`.

| Función | Qué está demostrado |
|---|---|
| `is_slot_justified` | devuelve siempre |
| `set_justified` | devuelve siempre; `Ok` exactamente cuando `is_slot_justified` responde `Ok` sobre ese slot |
| `extend_to_slot` | con `usize` de 64 bits devuelve siempre; da error exactamente cuando la ventana no cabe |
| `shift_window` | devuelve si la lista no pasa de 262144 bits |

**Esto cambió con el parche.** Antes `set_justified` abortaba si el slot estaba
fuera de la ventana, y había un teorema que demostraba que ese pánico ocurría.
Ahora el mismo caso da un error:

```lean
theorem NP.set_justified_total ... :
    is_slot_justified slots f t = ok (Ok b) →
    ∃ slots', set_justified slots f t = ok (Ok (), slots')

theorem NP.set_justified_rechaza ... :
    is_slot_justified slots f t = ok (Err e) →
    ∃ e' slots', set_justified slots f t = ok (Err e', slots') ∧
      slots'.bits.val = slots.bits.val
```

`NP.set_justified_devuelve` lo dice sin hipótesis: para toda lista y todo par
de slots, devuelve.

Con `extend_to_slot` pasa lo mismo. "No cabe" quiere decir que el slot pedido
está por encima del finalizado, que harían falta más bits de los que la lista
tiene, y más de 262144. En ese caso da `JustifiedSlotOutOfRange` y no toca la
lista (`TRA.extiende_no_cabe`); en cualquier otro, devuelve `Ok`
(`TRA.extiende_cabe`).

**En el punto de uso el error de `set_justified` no aparece.** El loop de
`process_attestations` la llama sobre el target de un voto recién
después de que `is_valid_vote` lo aceptó, y con el mismo estado entre las dos
llamadas. `NP.set_justified_tras_voto_valido` demuestra que eso alcanza:
`is_valid_vote` sólo devuelve `Ok(true)` si `is_slot_justified` respondió
`Ok(false)` sobre el target, o sea que el target está dentro de la ventana.

**El compuesto queda sin condicional.** Con `shift_window` devolviendo,
`NP.finalizar_conserva_justificados_total` dice que al avanzar la finalidad la
ventana se corre *y* todo slot por encima del límite nuevo se reporta igual.

Cómo cambia la técnica. Las ternas de antes usan `PostCond.mayThrow`, que tolera
el pánico y la divergencia. Éstas usan `⇓`, que no tolera ninguna de las dos, y
entonces cada punto donde el código podría abortar aparece como un objetivo a
demostrar: que el índice está en rango, que la suma no desborda, que lo pedido
entra en la capacidad. Al loop hay que darle una medida de terminación de verdad
(`end − start`) en vez de la constante que alcanzaba antes. El resto es lo
mismo: los mismos invariantes sobre listas y los mismos lemas de paso.

Como control negativo corrimos la demostración de `shift_window` sin la
hipótesis de capacidad. Se detiene en un objetivo, el del `expect` de
`with_length`: no puede mostrar que lo que queda entra en 262144.

**Lo que no está acá.** Que las hipótesis de capacidad valgan en todo estado
alcanzable: que la ventana nunca pase de 262144 bits y que ningún slot quede más
lejos que eso del finalizado. Son invariantes del estado entero, no de este
módulo, y están en **Dónde termina la ventana** y **La ventana no pasa de su
capacidad**. Las otras funciones de la STF tienen su sección más abajo.

### Un comentario de ustedes sobre la ventana, verificado

El comentario de `is_valid_vote` dice:

```rust
/// After `process_block_header` the window covers up to
/// `block.slot - 1`, so this is exactly a vote whose source or target slot is
/// at or beyond the importing block's own slot.
```

Es una afirmación sobre lo que hacen juntas `process_block_header`,
`extend_to_slot` e `is_slot_justified`. Ahora son dos teoremas, uno por cada
mitad de la frase.

**"Covers up to `block.slot − 1`".** Si `process_block_header` acepta, sobre todo
slot anterior al del bloque `is_slot_justified` responde `Ok`
(`VC.tras_header_cubre`). Vale para cualquier estado de entrada.

**"Exactly".** Del slot del bloque en adelante responde `Err`, que es el
`JustifiedSlotOutOfRange` (`VC.tras_header_rechaza`). Esta mitad **no vale para
cualquier estado**: pide que la ventana de entrada no llegara ya más allá del
slot anterior al bloque.

```lean
(hlen : state.justified_slots.bits.val.length +
          state.latest_finalized.slot.val + 1 ≤ block.slot.val)
```

Con una ventana más larga de lo debido, un voto con slot posterior al bloque no
se rechazaría por fuera de rango. O sea que el "exactly" del comentario es
cierto bajo un invariante que el comentario no menciona: que la ventana termina
justo en el último slot materializado. Que ese invariante se conserva a lo
largo de la transición está demostrado en la sección que sigue.

Como control negativo corrimos la segunda demostración sin `hlen`. Falla en los
dos lugares donde se la usa, y en ninguno más.

Lo que hizo falta fue el largo exacto que deja `extend_to_slot` —el máximo
entre el que tenía y el pedido—, que no estaba entre los resultados de la
ventana, y qué ventana deja `process_block_header`: la de entrada pasada por
`extend_to_slot` hasta `block.slot − 1`, con el mismo slot finalizado.

Que `hlen` se conserva de un bloque al siguiente es el tema de la sección que
sigue.

### Dónde termina la ventana

La sección anterior dejó una hipótesis suelta: que la ventana de entrada no
llegara más allá del slot anterior al bloque. Acá está como invariante de la
transición entera.

Son dos predicados sobre el estado:

- `VentanaNoPasa`: el largo de la ventana más el slot finalizado no supera el
  slot del último header. Vale en el génesis, donde la ventana está vacía y el
  finalizado es cero.
- `VentanaJusta`: largo + finalizado + 1 es exactamente el slot del último
  header. O sea que la ventana cubre del finalizado + 1 al slot del header − 1,
  ni un bit más ni uno menos.

```lean
theorem VI.state_transition_conserva_ventana ...
    (h64 : UScalarTy.Usize.numBits = 64) :
    VentanaNoPasa state →
    stf.state_transition state block = ok (res, state') →
    VentanaNoPasa state'

theorem VI.state_transition_ventana_justa ...
    (h64 : UScalarTy.Usize.numBits = 64) :
    VentanaNoPasa state →
    stf.state_transition state block = ok (Ok (), state') →
    VentanaJusta state'
```

El primero vale acepte o rechace el bloque. El segundo dice que después de un
bloque aceptado la ventana queda justa. Como `VentanaJusta` implica
`VentanaNoPasa`, el invariante se sostiene de un bloque al siguiente, y con él
el "exactly" del comentario de `is_valid_vote` queda sin hipótesis suelta
(`VI.tras_header_rechaza_inv`).

Por qué vale. `process_block_header` extiende la ventana hasta `block.slot − 1`,
y con eso la deja justa. Después, en el loop de attestations, `set_justified` no
cambia el largo, y `try_finalize` mueve las dos cosas a la vez: la finalidad
avanza `source.slot − finalizado`, y `shift_window` acorta la ventana esa misma
cantidad. La suma no cambia. Para que la cuenta cierre hace falta que el source
esté dentro de la ventana, y eso lo garantiza `is_valid_vote`, que sólo acepta
el voto si `is_slot_justified` respondió `Ok(true)` sobre el source.

Como control negativo corrimos el loop sin ese dato sobre el source. Los casos
en que no se finaliza cierran igual; quedan abiertos exactamente los dos en que
sí.

**Todo este resultado supone `usize` de 64 bits.** Con el parche las
conversiones están chequeadas y ya no truncan, pero en 32 bits las que no
entran dan un error o un valor tope, y la cuenta de arriba no está hecha para
esos casos.

Que la ventana no pasa de 262144 bits es el tema de la sección que sigue.

### La ventana no pasa de su capacidad

La sección anterior deja la ventana acotada por el slot del último header. Falta
acotar ese slot, y sale de un segundo invariante, sobre el historial de hashes:

- `HistorialAcotado`: `historical_block_hashes` tiene exactamente un hash por
  slot —su largo es el slot del último header— y ese slot no pasa de 262144, que
  es `HISTORICAL_ROOTS_LIMIT`.

Vale en el génesis y se conserva por `state_transition`, acepte el bloque o lo
rechace. `process_block_header` le agrega al historial la raíz del padre y un
cero por cada slot vacío entre el padre y el bloque: en total
`block.slot − parent.slot` elementos, así que si había uno por slot, sigue
habiendo uno por slot. Y antes de agregarlos chequea que el total no pase de
`HISTORICAL_ROOTS_LIMIT`. Ese total **es** el slot del bloque.

De ahí salen dos cosas.

**Ningún bloque con slot mayor que 262144 se acepta.**

```lean
theorem HC.header_acepta_slot_acotado ...
    (h64 : UScalarTy.Usize.numBits = 64)
    (hlen : state.historical_block_hashes.items.val.length =
              state.latest_block_header.slot.val) :
    stf.process_block_header state block = ok (Ok (), state') →
    block.slot.val ≤ 262144
```

Esto no es una diferencia con la especificación: el tope es el mismo en leanSpec
(`2**18`) y en su código. Es una consecuencia de ese tope, y conviene tenerla
escrita: con un hash por slot desde el génesis, la cadena de bloques no pasa
del slot 262144. El chequeo
que ustedes agregaron para evitar un pedido de memoria desmedido
(`SlotGapTooLarge`) es el que la hace cumplir.

**La ventana no pasa de 262144 bits.** Con los dos invariantes, el de esta
sección y el de la anterior, `HC.ventana_en_capacidad` da la cota, y
`HC.shift_window_no_falla` la usa: sobre la ventana de un estado así,
`shift_window` devuelve. Es la hipótesis de capacidad de **La ventana no entra
en pánico**, descargada. `HC.state_transition_conserva_acotado` dice que los dos
invariantes juntos pasan de un bloque al siguiente.

Como control negativo corrimos la cota del slot sin la hipótesis de un hash por
slot. Falla en la cuenta final.

Hizo falta el largo exacto que deja el loop que rellena los slots vacíos —antes
sólo estaba que agrega al final— y que `process_attestations` no toca el
historial, sin ninguna hipótesis.

**Dónde se usa.** En la ausencia de pánico de `try_finalize` y de
`process_block_header`, que están más abajo: son las dos funciones que llaman
a `shift_window` y a `extend_to_slot`.

### Cinco funciones de la transición no entran en pánico

**La ventana no entra en pánico** lo hizo para el módulo auxiliar. Acá empieza la
transición propiamente dicha, por las cinco funciones chicas de `stf.rs`:

| Función | Resultado |
|---|---|
| `current_proposer` | devuelve siempre: `None` sin validadores, `Some(slot % n)` con validadores |
| `is_proposer` | devuelve siempre |
| `slot_is_justifiable_after` | devuelve siempre |
| `attestation_data_matches_chain` | devuelve siempre |
| `is_valid_vote` | devuelve siempre, para cualquier estado y cualquier voto |

Ninguna lleva hipótesis: valen para toda entrada.

Dónde podía haber un pánico y por qué no lo hay:

- `current_proposer` divide por la cantidad de validadores. El `(n > 0).then(…)`
  de ustedes es lo que lo impide, y el enunciado lo dice entero: con cero
  validadores devuelve `None`, no aborta.
- `slot_is_justifiable_after` eleva al cuadrado una raíz entera, dos veces. No
  desborda porque el cuadrado de la raíz entera no supera al número original. El
  resto de sus cuentas ya usan `checked_mul` y `checked_add`.
- `attestation_data_matches_chain` lee tres posiciones del historial. Las tres
  se chequean contra el largo antes de leer.
- `is_valid_vote` junta las anteriores con dos `?`. Cuando el `?` corta, lo que
  propaga es un `Err`, y eso alcanza para que no aborte.

Como control negativo corrimos `slot_is_justifiable_after` con un lema de
`isqrt` que dice que devuelve pero no cuánto vale. Quedan abiertos exactamente
los dos cuadrados.

**`bool::then` dejó de ser un axioma.** `current_proposer` es
`(n > 0).then(|| slot % n)`, y con `then` como firma sin contenido no se podía
demostrar ni que devuelve. Ahora es una definición —llama al closure sólo si el
booleano es verdadero y envuelve el resultado en `Some`— y es la tercera
afirmación de modelado que hacemos.

**Estos cinco resultados dependen sólo de los tres axiomas de Lean.** Ni un
axioma nativo ni una declaración sin contenido: son los primeros resultados
sobre el código traducido de este paquete en que `#print axioms` no lista nada
más. Eso no quiere decir que no supongan nada. Siguen apoyándose en dos de
nuestras afirmaciones de modelado, `bool::then` e `isqrt`, que son definiciones
y por eso no aparecen como axiomas.

### `process_slots` y `process_block_header` no entran en pánico

Siguen las dos funciones de `stf.rs` que hashean.

| Función | Resultado | Hipótesis |
|---|---|---|
| `process_slots` | devuelve siempre | que el hash del estado devuelva |
| `process_block_header` | devuelve siempre | `usize` de 64 bits; un hash por slot en el historial; que el hash del header anterior y el del cuerpo del bloque devuelvan |

**El hash va como hipótesis, a propósito.** El `hash_tree_root` de este crate es
un sustituto del de ustedes, y del lado de Lean ni siquiera está definido: es
una función declarada. Cada enunciado lleva escrito "esta llamada al hash
devuelve", una vez por llamada. Es lo único que estos dos resultados le piden
al hash, y no hay otra cosa que le puedan pedir.

Dónde podía haber un pánico y por qué no lo hay:

- En `process_slots`, la resta `target_slot - state.slot`. El chequeo de arriba
  ya descartó `state.slot >= target_slot`.
- En `process_block_header`, `block.slot - parent_header.slot - 1`. El chequeo
  de `ParentSlotIsNewer` garantiza que la diferencia es al menos uno.
- `current_len + 1 + num_empty_slots`. Con el parche son sumas chequeadas: si
  desbordan, el resultado es `SlotGapTooLarge`.
- Los `push` y el loop que rellena los slots vacíos. El loop termina —ahora con
  medida de terminación— y deja exactamente `new_total` entradas.
- El `expect("pre-validated: total does not exceed limit")`. El comentario
  tiene razón: a esa altura el vector mide `new_total`, que ya pasó el chequeo
  contra `HISTORICAL_ROOTS_LIMIT`, y el `try_from` da `Ok`.
- `block.slot - 1`. El slot del bloque es mayor que el del header anterior.
- `extend_to_slot`. Si la ventana no cabe devuelve un error, y el header
  rechaza el bloque.

**Una precondición que el código daba por sentada, y ya no.** Antes del parche
`new_total` se sumaba sin chequear antes de compararlo contra el límite, y con
un historial más largo que el slot del header anterior podía desbordar. Lo
anotamos acá y el parche lo cerró con `checked_add`. La hipótesis "un hash por
slot", que era lo que lo impedía, sigue escrita en el enunciado: la
demostración se rehízo sin buscar cuáles de sus hipótesis habían dejado de
hacer falta.

`NP3.process_slots_devuelve` depende sólo de los tres axiomas de Lean.
`NP3.process_block_header_devuelve` depende de seis: esos tres, dos nativos,
y la firma de `fmt` del error que formatea el `expect`.

### `serialize_justifications` no entra en pánico

Es la función que vuelve a escribir el mapa de votos en los dos campos del
estado. Ordena las raíces, pide un bitlist de `raíces * validator_count` bits,
vuelca los votos de cada raíz en su tramo, y guarda las raíces.

Tiene tres `expect`, y cada uno queda atado a una hipótesis del enunciado:

| `expect` | Qué lo hace cierto |
|---|---|
| `"maximum validator justifications reached"` | a lo sumo 262144 raíces y a lo sumo 4096 validadores: son los dos límites de sus tipos, y su producto es justo la capacidad del bitlist |
| `"we just updated the capacity"` | que ninguna lista de votos sea más larga que `validator_count`: así el bit de cada voto cae adentro del tramo de su raíz |
| `"justifications_roots limit exceeded"` | a lo sumo 262144 raíces |

Con los dos límites tampoco desborda `raíces * validator_count`, ni el `base`
que avanza de a un tramo por raíz.

**La comparación de `H256` dejó de ser una hipótesis.** El ordenamiento compara
raíces con `<`, y `H256` es `[u8; 32]`. La comparación de arrays era una firma
sin contenido, así que no se podía demostrar ni que devolviera, y el enunciado
lo pedía. Ahora es una definición: el orden lexicográfico de los elementos, que
es lo que la documentación de `core` dice que hace. Con eso
`NP4.h256_cmp_devuelve` demuestra que comparar dos `H256` devuelve siempre, y
la hipótesis desapareció de este resultado y de los tres que lo usan
(`process_attestations`, `process_block` y `state_transition`). Es la cuarta
afirmación de modelado que hacemos.

**El ordenamiento escrito a mano termina.** `claves_ordenadas` reemplaza al
`sort()` de ustedes por una inserción escrita con loops explícitos.
`NP4.claves_ordenadas_devuelve` dice que termina, que no aborta y que
devuelve tantas raíces como claves tiene el mapa, sin ninguna hipótesis. Que
además las deja ordenadas está demostrado más abajo, en **El ordenamiento de
raíces ordena**; hizo falta que la comparación fuera una definición.

Controles negativos, dos. Sin la hipótesis sobre las listas de votos aparece
una meta que no cierra: que el voto entre en su tramo. Sin la cota de
validadores quedan abiertas la capacidad del bitlist y el producto.

`NP4.h256_cmp_devuelve` y `NP4.claves_ordenadas_devuelve` dependen sólo de los
tres axiomas de Lean. `NP4.serialize_justifications_devuelve` depende de siete:
esos tres, tres nativos, y la firma de `fmt` del error que formatean los
`expect`.

**Lo que no está acá.** Que el mapa que arma `process_attestations` cumpla
esas hipótesis. La de las listas de votos está en la sección que sigue; la de
las raíces, en **La cota de raíces sale de un invariante**; y la de los
validadores sale del génesis.

### El mapa de votos cumple una de esas hipótesis

De las tres hipótesis de `serialize_justifications`, una habla de las listas
de votos: que ninguna sea más larga que `validator_count`. El mapa lo arma
`process_attestations`, y acá queda demostrado que lo arma así.

| Resultado | Qué dice |
|---|---|
| `MV.construir_mapa_acotado` | el mapa que sale de `construir_mapa_de_votos` cumple la cota |
| `MV.loop_conserva_acotado` | el loop de attestations la conserva |
| `MV.serialize_tras_attestations_devuelve` | con ese mapa, `serialize_justifications` devuelve pidiendo sólo las otras dos hipótesis |

Por qué vale:

- `construir_mapa_de_votos` arma cada lista con el tramo de una raíz, que mide
  exactamente `validator_count`.
- En el loop, lo único que agrega una lista es un voto nuevo, y la agrega con
  `validator_count` votos en falso.
- Marcar un voto cambia un bit, no el largo.
- Sacar una raíz ya justificada, y filtrar al finalizar, sólo pasan al mapa
  nuevo listas que ya estaban.

Son resultados del tipo "si devuelve": no dicen que el loop termine, dicen qué
mapa deja cuando termina. Es lo que hace falta para descargar una hipótesis.

Como control negativo le sacamos al loop el dato de que la lista nueva mide
`validator_count`. La prueba deja de cerrar.

**Lo que se sigue pidiendo.** Dos hipótesis:

- A lo sumo 4096 validadores. `validator_count` es `state.validators.len()` y
  4096 es el límite de ese tipo, pero el `SszList` de este crate no lleva el
  límite como invariante.
- A lo sumo 262144 raíces en el mapa. Esta es la difícil. El loop puede agregar
  una raíz por attestation, así que la cuenta fácil da "las raíces del estado
  más las attestations", que no alcanza. La cota de verdad sale de otro lado:
  las raíces del mapa son todas distintas y todas están en el historial, que
  tiene a lo sumo 262144 entradas. Ese invariante está demostrado más abajo, en
  **La cota de raíces sale de un invariante**.

`MV.construir_mapa_acotado` depende sólo de los tres axiomas de Lean.
`MV.loop_conserva_acotado` depende de diez y
`MV.serialize_tras_attestations_devuelve` de trece; el detalle está en la tabla
de **La base de confianza**.

### `try_finalize` no entra en pánico

Es la función que, cuando una justificación cierra un tramo sin slots
justificables en el medio, avanza la finalidad, corre la ventana y saca del
mapa de votos las raíces que quedaron atrás.

| Hipótesis | Para qué |
|---|---|
| el `source` es anterior al `target` | antes del parche, que `source.slot + 1` no desborde |
| la ventana no pasa de 262144 bits | que `shift_window` no aborte |

**`source.slot + 1` ya no puede desbordar.** Estaba en **Límites honestos**
desde el principio: con `source.slot = u64::MAX` el incremento entraba en
pánico. El parche lo cambió por `checked_add`, y en ese caso no finaliza. La
hipótesis de que el source sea anterior al target quedó en el enunciado. En el
único lugar donde se llama a `try_finalize` ya está garantizada, porque
`is_valid_vote` la chequea.

**La capacidad de la ventana sale de los invariantes.**
`NP5.try_finalize_devuelve_inv` es el mismo resultado, pidiendo en vez de la
capacidad los dos invariantes que la transición conserva.

**El `HashMap` dejó de ser una hipótesis.** La consulta era una firma sin
contenido, y el enunciado pedía que devolviera. Ahora el `HashMap` está
modelado como una lista de pares clave-valor, y que la consulta devuelve está
demostrado. El detalle del modelo, y lo que cuesta creerle, está en **La base
de confianza**.

Lo que hubo que demostrar de nuevo:

- `filtrado`, el reemplazo de su `retain`, termina y no aborta, sin ninguna
  hipótesis. Es `NP5.filtrado_devuelve`.
- Copiar una lista de votos termina y no aborta. En la traducción `Vec::clone`
  es un loop.
- El avance de un rango de `u64`. La biblioteca de hax trae ese lema para
  `usize` y para `i32`, no para `u64`, y acá se recorren slots.

Control negativo: sin la capacidad queda abierta la precondición de
`shift_window`.

Los dos resultados sobre `try_finalize` dependen de diez axiomas: los tres de
Lean, tres nativos y cuatro declaraciones. `NP5.filtrado_devuelve` depende sólo
de los tres de Lean.

### Las piezas de `process_attestations` no entran en pánico

`process_attestations` es la función grande, y es la que más reescribimos: sus
iteradores y closures quedaron como funciones auxiliares con loops explícitos.
Antes de recorrerla entera hace falta saber que cada una de esas auxiliares
devuelve. Son diez resultados:

| Función | Hipótesis |
|---|---|
| `contar_datos_distintos` | ninguna |
| `hay_raiz_cero` | ninguna |
| `primer_bit_fuera_de_rango` | ninguna |
| `votos_vacios` | ninguna |
| `marcar_votos` | ninguna |
| `cuenta_votos` | ninguna |
| `sin` (sacar una raíz del mapa) | ninguna |
| `poner_si_falta` (agregar una raíz) | que haya lugar para una entrada más |
| `construir_mapa_de_votos` | que `raíces * validator_count` no desborde |
| `construir_root_to_slot` | que `finalizado + 1` no desborde |

Siete no piden nada. Las que cuentan llevan un contador, o una lista, que nunca
pasa de lo recorrido, y por eso su `+ 1` y su `push` no desbordan. Las que leen lo hacen con `get`, que
devuelve `None` fuera de rango en vez de abortar.

**El `HashMap`, entero y demostrado.** `try_finalize` sólo lo consulta.
`construir_root_to_slot` lo crea y lo llena, así que usa las tres operaciones:
`new`, `get` e `insert`. Las tres eran firmas sin contenido y que devolvieran
era una hipótesis. Ahora son definiciones sobre una lista de pares, y
`NP6.hashmap_devuelve` demuestra que devuelven, para todo mapa.

**Varios resultados dicen además cuánto mide lo que devuelven**: cuántas
entradas quedan en el mapa, cuántos votos tiene una lista. Es lo que hace falta
para encadenarlos en el loop, donde cada `push` necesita saber que hay lugar.

Controles negativos, tres. Sin el producto acotado queda abierto el desborde
de `(i + 1) * validator_count`. Sin `finalizado + 1` acotado queda abierto ese
desborde. Sin lugar en las claves no cierra el `push`.

Nueve de los diez dependen sólo de los tres axiomas de Lean. El de
`construir_root_to_slot` depende de seis: esos tres y tres declaraciones que el
`HashMap` recibe como argumento y no usa.

**Dónde se usan.** En la sección que sigue, que las junta.

### `process_attestations` no entra en pánico

Es la función grande de la transición: recorre las attestations del bloque,
cuenta votos, justifica y finaliza, y al final vuelve a escribir el mapa de
votos en el estado.

| Hipótesis | Para qué |
|---|---|
| a lo sumo 4096 validadores | que `3 * votos` y `2 * validator_count` no desborden, y que el bitlist de votos entre en su capacidad |
| las raíces del estado más las attestations del bloque no pasan de 262144 | que haya lugar en el mapa de votos y en `justifications_roots` |
| la ventana no pasa de 262144 bits | que `shift_window` no aborte |
| `finalizado + 1` no desborda | lo usa `construir_root_to_slot` |

`NP7.process_attestations_devuelve_inv` es el mismo resultado, con las dos
últimas sacadas de los invariantes que la transición conserva.

**Qué se lleva a lo largo del loop.** Cuatro cosas: la ventana no crece; ninguna
lista de votos es más larga que `validator_count`; el mapa crece a lo sumo una
entrada por vuelta; y el contador de attestations procesadas no pasa de las
recorridas.

**El punto delicado es `set_justified`.** Da error si el target cae fuera de la
ventana (antes del parche, abortaba). No pasa, porque sólo se llama después de
un `is_valid_vote` que dio `true` sobre el mismo estado, y ese chequeo ya leyó
ese slot. Es un resultado de **La ventana no entra en pánico**, usado acá. Del
mismo voto sale que el source es anterior al target, que es lo que pide
`try_finalize`.

**La cota de raíces es más fuerte de lo necesario, y lo decimos.** "Raíces del
estado más attestations del bloque" es una condición suficiente sobre lo que
entra a la función: el loop agrega a lo sumo una raíz por attestation. No es un
invariante de los estados alcanzables. Un estado con muchas raíces pendientes y
un bloque lleno queda afuera de este resultado, lo cual no quiere decir que
aborte: quiere decir que acá no está demostrado. La cota fina, que las raíces
del mapa son distintas y están en el historial, está más abajo, en **La cota de
raíces sale de un invariante**.

El cuerpo del loop deja 170 condiciones que verificar, una por cada punto donde
algo podría fallar en cada camino posible. Son de ocho clases y se cierran por
clase.

Controles negativos, tres. Sin la cota de validadores quedan abiertos los dos
productos. Sin la cota de raíces quedan el producto `raíces * validator_count`,
el lugar en el mapa y el límite de raíces. Sin lo que dice `is_valid_vote`
quedan `set_justified` y el orden entre source y target.

Los dos resultados dependen de trece axiomas: los tres de Lean, seis
nativos y cuatro declaraciones.

**Dónde se usa.** En la sección que sigue, que cierra la transición.

### La transición entera no entra en pánico

`process_block` y `state_transition` son las dos últimas de las doce. Con ellas
el resultado es sobre la función que ustedes exportan:

> Para todo estado y todo bloque que cumplan las hipótesis de abajo,
> `state_transition` devuelve.

"Devuelve" incluye devolver un error. Un bloque inválido se rechaza con `Err`.
Lo que el resultado descarta es el pánico y que la función no termine.

| Hipótesis | Qué es |
|---|---|
| `usize` de 64 bits | la plataforma |
| la ventana no pasa del último header; un hash por slot en el historial | dos invariantes, que la transición conserva |
| a lo sumo 4096 validadores | el límite de su tipo |
| las raíces pendientes más las attestations del bloque no pasan de 262144 | una condición suficiente sobre lo que entra |
| los tres `hash_tree_root` devuelven | el hash no está definido del lado de Lean |

Las dos funciones sólo encadenan otras que ya estaban. Lo nuevo es el
pegamento, que lo que pide cada paso siga valiendo después del anterior:

- `process_slots` y `process_block_header` no tocan los validadores ni las
  raíces pendientes. Con eso, las hipótesis de `process_attestations` sobre el
  registro valen sobre el estado que le llega.
- Las dos conservan los invariantes de la ventana y del historial. De ahí saca
  `process_block_header` que el historial está alineado, y
  `process_attestations` la capacidad de la ventana.

**Qué no dice.** Que se pueda prescindir de todas las hipótesis. Las tres que
hablan del estado se conservan de un bloque al siguiente y valen en el génesis
(las dos secciones que siguen), así que sobre estados alcanzables ya no hay que
pedirlas. La cota de raíces, en este resultado, es una condición sobre las
entradas y no un invariante; más abajo se la reemplaza por uno. Y que el hash
devuelva no se puede demostrar acá.

Controles negativos, dos. Sin el invariante del historial queda abierta la
precondición del header. Si el header no dice que deja el registro como estaba,
quedan abiertas las dos hipótesis de `process_attestations` sobre validadores y
raíces.

Los dos resultados dependen de quince axiomas, exactamente los mismos que la
definición de `state_transition` sin ningún teorema de por medio.

### Las hipótesis sobre el estado se conservan

El resultado de arriba pide tres cosas del estado de entrada: los dos
invariantes y que haya a lo sumo 4096 validadores. Si hubiera que suponerlas de
nuevo en cada bloque, el resultado serviría de poco. No hace falta:

| Resultado | Qué dice |
|---|---|
| `RV.state_transition_no_toca_validadores` | después de la transición los validadores son los mismos, acepte el bloque o lo rechace |
| `RV.state_transition_conserva_hipotesis` | si las tres hipótesis valen antes del bloque, valen después |

Los dos invariantes ya se sabía que se conservan. Faltaba la tercera, y sale por
el camino más corto: ninguna función de la transición escribe en `validators`.
`try_finalize` cambia la finalidad y la ventana; `serialize_justifications`
cambia las raíces pendientes y la lista plana de votos. Ojo con ese nombre:
`justifications_validators` es la lista de votos, no el registro de
validadores.

**Para qué sirve.** Para encadenar bloques. Alcanza con suponer las tres
hipótesis una vez, sobre el estado del que se parte, y siguen valiendo bloque
tras bloque.

**Lo que este encadenamiento no cubre.** La cota de raíces pendientes más
attestations, que depende de cada bloque y no es un invariante; se reemplaza en
**La cota de raíces sale de un invariante**. El punto de partida, el génesis,
está en la sección que sigue.

Son resultados del tipo "si devuelve". Como control negativo le sacamos al loop
de attestations lo que sabe de `try_finalize`: quedan abiertas justo las metas
sobre los validadores.

Los dos dependen de los mismos quince axiomas.

### El génesis y los estados alcanzables

Hasta acá casi todo decía "si valía antes del bloque, vale después". Faltaba el
punto de partida. Agregamos al crate `State::from_genesis`, copiada sin cambios
de `crates/common/types/src/state.rs`, y se tradujo sin tocar nada.

Sobre el génesis:

| Resultado | Qué dice |
|---|---|
| `GEN.genesis_devuelve` | devuelve si hay a lo sumo 4096 validadores, y lo que devuelve es el estado inicial: slot cero, sin historial, sin ventana, sin raíces pendientes |
| `GEN.genesis_exige_validadores` | al revés: si devuelve, había a lo sumo 4096 validadores |
| `GEN.genesis_cumple_hipotesis` | el estado inicial cumple los dos invariantes, la cota de validadores y el caso base de `ST-4` |

**El `unwrap` del génesis.** `from_genesis` hace
`SszList::try_from(validators).unwrap()`. Con más de 4096 validadores eso
aborta, y los dos primeros resultados lo dicen de los dos lados. No lo
presentamos como defecto: es una función de arranque y el límite es el de su
tipo. Pero es un pánico alcanzable con una entrada mal armada, y queda escrito.

Sobre lo que se alcanza desde ahí. Un estado es *alcanzable* si es el que da
`from_genesis`, o el que deja `state_transition` aplicada a un estado
alcanzable. Cuenta también el estado que queda cuando un bloque se rechaza,
porque la transición modifica el estado en el lugar. Es la lectura más
exigente.

| Resultado | Qué dice |
|---|---|
| `GEN.alcanzable_cumple` | en todo estado alcanzable valen los dos invariantes, la cota de validadores y `ST-4` |
| `GEN.st4_alcanzable` | `ST-4`, completa |
| `GEN.state_transition_devuelve_alcanzable` | la transición no entra en pánico en ningún estado alcanzable |

**Lo que cambia.** El resultado de la transición entera pedía tres cosas del
estado. Sobre estados alcanzables ya no hay que pedirlas: salen del génesis. Lo
que sigue pidiendo son tres cosas: `usize` de 64 bits; que el hash devuelva; y
que las raíces pendientes más las attestations del bloque no pasen de 262144.
Las dos primeras no hablan del estado. La tercera sí, junto con el bloque, y se
va más abajo, en **La cota de raíces sale de un invariante**.

**`ST-7` va aparte.** Su hipótesis, que el checkpoint justificado esté en el
historial, es falsa en el estado inicial, que no tiene historial. No sale del
génesis como las otras: la establece el primer bloque aceptado. Es la sección
que sigue.

Como control negativo le sacamos a `from_genesis` la cota de validadores. Queda
abierta exactamente esa cota.

Los tres resultados sobre el génesis dependen de cuatro axiomas: los tres de
Lean y la firma de `fmt` del error del `unwrap`. Los tres sobre estados
alcanzables dependen de los quince de `state_transition`.

### `ST-7` desde el génesis

`ST-7` pedía dos cosas del estado. Una es del catálogo: que el último header no
sea el del génesis (`hnz`). La otra era nuestra: que el checkpoint justificado
esté en el historial (`hhist`). Estaba demostrado que `hhist` se conserva, y no
que alguna vez empiece a valer. En el estado inicial es falsa, porque no hay
historial.

La establece el primer bloque que se acepta. En `process_block_header`, si el
último header es el del génesis, su código hace el anclaje: le pone al
justificado y al finalizado la raíz de ese header. Unas líneas más abajo agrega
**esa misma raíz** al historial, que estaba vacío. Queda en la posición 0, y el
justificado está en el slot 0. Eso es `hhist`.

El invariante que se demuestra tiene por eso dos casos:

| Caso | Qué dice del estado |
|---|---|
| inicial | el último header es el del génesis, el historial está vacío y el justificado está en el slot 0 |
| anclado | el último header no es el del génesis y el justificado está en el historial: las dos hipótesis de `ST-7` |

Se pasa del primero al segundo en un solo lugar, y no se vuelve.

| Resultado | Qué dice |
|---|---|
| `G7.aceptar_saca_del_genesis` | si `process_block_header` acepta, el último header deja de ser el del génesis |
| `G7.state_transition_conserva_inv7` | la transición conserva el invariante, acepte o rechace |
| `G7.alcanzable_inv7` | el invariante vale en todo estado alcanzable |
| `G7.justificado_en_el_historial` | `hhist`, establecida: en todo estado alcanzable que ya pasó el anclaje, el justificado está en el historial |
| `G7.st7_alcanzable` | `ST-7` sobre los estados alcanzables |

```lean
theorem G7.st7_alcanzable (st st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st)
    (hnz : st.latest_block_header.slot ≠ 0#u64)
    (h : stf.state_transition st block = ok (res, st')) :
    (st'.latest_justified = st.latest_justified ∨
      st.latest_justified.slot < st'.latest_justified.slot) ∧
    (st'.latest_finalized = st.latest_finalized ∨
      st.latest_finalized.slot < st'.latest_finalized.slot)
```

**`hnz` queda, y tiene que quedar.** En el bloque que ancla, la raíz del
justificado cambia en el slot 0 a propósito. `ST-7` es falsa para ese paso, y
el catálogo la enuncia fuera del génesis por eso mismo. Desde cuándo vale `hnz`
también está dicho: desde el primer bloque aceptado
(`G7.aceptar_saca_del_genesis`) y de ahí en más siempre
(`ST2.state_transition_conserva_no_genesis`).

**Qué cambió con el parche.** Los estados alcanzables eran los únicos donde
`ST-7` valía sobre su código, y esta sección era la que lo demostraba. Ahora el
empate está resuelto en la comparación misma. Lo demostrado acá sigue en pie.

Y el anclaje se hace después de todos los chequeos. Antes el primer bloque
podía rechazarse por `SlotGapTooLarge` con las raíces de los checkpoints ya
cambiadas; era el único rechazo del header que no dejaba el estado como estaba.
Ya no hay ninguno.

Como controles negativos cambiamos el enunciado del anclaje de dos maneras:
comparando contra la raíz que el justificado tenía *antes*, y sacando la
hipótesis de que el último header sea el del génesis. En los dos casos queda
abierta la misma meta: que esa raíz sea la que se agregó al historial. Y sin la
condición "si acepta", `aceptar_saca_del_genesis` queda abierta en las ramas
que rechazan.

Los cuatro resultados sobre la transición piden `usize` de 64 bits, por el
invariante del historial, y dependen de los quince axiomas de
`state_transition`. `G7.aceptar_saca_del_genesis` depende de seis: los tres de
Lean, dos nativos y la firma de `fmt`.

### El ordenamiento de raíces ordena

`serialize_justifications` ordena las raíces antes de escribirlas en el estado,
y el comentario de su código dice para qué: *"Sorting ensures that every node
produces identical state representation"*. Ahí ustedes llaman a `.sort()`.
Nosotros lo reemplazamos por una inserción escrita a mano, `claves_ordenadas`,
porque `sort` no tiene modelo. Estaba demostrado que el reemplazo termina.
Faltaba que ordenara, y un ordenamiento escrito a mano que no ordena es justo
el error que una reescritura puede meter sin que ningún test lo note.

| Resultado | Qué dice |
|---|---|
| `ORD.comparacion_es_lexicografica` | el `<` traducido entre dos `H256` da `true` exactamente cuando el primero es menor en el orden lexicográfico de sus bytes |
| `ORD.claves_ordenadas_ordena` | lo que devuelve está en orden, y es una permutación de las claves del mapa |
| `ORD.claves_ordenadas_canonica` | dos mapas con las mismas raíces, en cualquier orden, dan la misma lista |
| `ORD.serialize_escribe_ordenado` | lo que queda en `state.justifications_roots` está ordenado y son las raíces del mapa |
| `ORD.serialize_raices_canonicas` | y no depende del orden en que el mapa las tenía |

```lean
theorem ORD.claves_ordenadas_ordena (m : mapa.MapaVotos)
    (r : alloc.vec.Vec tipos.H256)
    (h : mapa.MapaVotos.claves_ordenadas m = ok r) :
    r.val.Pairwise MenorIgual ∧ r.val.Perm m.claves.val
```

**Las dos mitades hacen falta.** "Está en orden" sola también la cumple una
función que devuelve la lista vacía. "Es una permutación" dice que no se
perdió, no se inventó y no se repitió ninguna raíz. Y `Pairwise` es la forma
fuerte de "en orden": cada elemento es menor o igual que *todos* los que vienen
después, no sólo que su vecino.

**El orden no lo definimos nosotros.** `MenorIgual a b` quiere decir que los
bytes de `b`, como lista de naturales, no son menores que los de `a` con el `<`
que Lean trae para listas, que es el lexicográfico. No inventamos un orden para
después demostrar que ordenamos según él.

**El último resultado es el comentario de ustedes, para ese campo.** Dos nodos
que llegan a las mismas raíces pendientes habiéndolas insertado en distinto
orden escriben la misma `justifications_roots`. Sale de que una lista ordenada
con los mismos elementos es única, y eso pide que el orden sea antisimétrico:
dos `H256` que no son menores uno que el otro son el mismo.

**De qué depende, dicho con cuidado.** Los tres primeros resultados dependen
sólo de los tres axiomas de Lean. Pero se apoyan en una afirmación de modelado
nuestra: que el `Ord` de `[u8; 32]` es el orden lexicográfico. Es una
definición, y `#print axioms` no la lista. Hasta acá esa definición se usaba
sólo para decir que la comparación devuelve; éste es el primer resultado que
usa *qué* devuelve. Si el `Ord` real de los arrays fuera otro, estos teoremas
hablarían de un programa que no es el de ustedes. La documentación de `core`
dice que es el lexicográfico.

**Lo que no está acá.** Que `justifications_validators` —los votos, volcados en
el mismo orden que las raíces— también coincida entre dos nodos, y por lo tanto
que coincida el estado entero. Está dos secciones más abajo, en
**`serialize_justifications` no depende del orden del mapa**.

Como controles negativos, dos. Sin la hipótesis de que el prefijo ya estaba
ordenado, el invariante de la inserción no arranca: queda abierta
`MenorIgual a b` para dos posiciones cualesquiera del prefijo. Y con la
comparación enunciada al revés no cierra ninguno de los tres casos de
`Ordering`.

Los dos resultados sobre `serialize_justifications` dependen de siete axiomas:
los tres de Lean, tres nativos y la firma de `fmt`.

### La cota de raíces sale de un invariante

La ausencia de pánico pedía una cosa de cada bloque: que las raíces pendientes
del estado más las attestations del bloque no pasaran de 262144. Era una
condición suficiente y gruesa, y había que suponerla bloque por bloque. Acá se
reemplaza por un invariante.

**El invariante.** Las raíces pendientes del estado (`justifications_roots`) no
se repiten, y todas están en el historial de hashes. De ahí sale la cota por
palomar: no puede haber más raíces pendientes que hashes en el historial, y el
historial tiene a lo sumo 262144.

**Por qué vale sobre su código.** Al mapa de votos le entran raíces por dos
lados: las que el estado ya tenía, y la raíz del target de cada voto válido. Y
`is_valid_vote` sólo acepta un voto si
`historical_block_hashes[target.slot] == target.root`. Todo lo que entra, entra
por `poner` o por `poner_si_falta`, y ninguna de las dos repite. Lo demás (`sin`, y el `filtrado` de
`try_finalize`) sólo saca. Al final `serialize_justifications` escribe en el
estado exactamente las claves del mapa, que es lo que dice la sección anterior:
por eso hacía falta primero.

| Resultado | Qué dice |
|---|---|
| `RZ.h256_eq_iff` | la igualdad traducida de `H256` es la igualdad, en los dos sentidos |
| `RZ.poner_si_falta_no_repite` | `poner_si_falta` no repite claves |
| `RZ.state_transition_conserva_raices` | la transición conserva el invariante, acepte o rechace |
| `RZ.alcanzable_raices` | el invariante vale en todo estado alcanzable |
| `RZ.raices_pendientes_acotadas` | en todo estado alcanzable hay a lo sumo 262144 raíces pendientes |
| `RZ.process_attestations_devuelve_con_invariante` | `process_attestations` no entra en pánico, con el invariante en lugar de la cota por bloque |
| `RZ.state_transition_devuelve_con_invariante` | lo mismo para la transición entera |
| `RZ.state_transition_devuelve_desde_genesis` | la transición no entra en pánico en ningún estado alcanzable |

```lean
theorem RZ.state_transition_devuelve_desde_genesis (st : tipos.State)
    (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64) (hd : HashDevuelve)
    (ha : Alcanzable st)
    (hatts : block.body.attestations.items.val.length ≤ 4096) :
    ∃ r, stf.state_transition st block = ok r
```

**Lo que queda pedido del bloque, y por qué no es lo mismo que antes.** Una
sola cosa: que su lista de attestations no tenga más de 4096 elementos. Ése es
el límite de su tipo. En el Rust no hace falta pedirlo: el campo de `SszList`
es privado, y una lista sólo se construye vacía o con `try_from`, que chequea
la capacidad. La traducción a Lean no conserva esa garantía —ahí `SszList` es
una estructura con un campo libre— y por eso aparece como hipótesis. Se usa
para que el contador del loop de attestations no desborde. La hipótesis vieja
hablaba del contenido del estado y del bloque juntos; ésta es un límite de tipo
que el Rust ya cumple.

**La igualdad de `H256`, del otro lado.** Para `ST-7` habíamos demostrado que si
la igualdad traducida devuelve `true`, los dos valores son iguales. Para saber
que `poner_si_falta` no repite hace falta lo contrario: que dos raíces iguales
den `true`, o sea que la búsqueda lineal las encuentre. `RZ.h256_eq_iff` junta
las dos mitades.

**Lo que no cambia.** Sigue pidiendo `usize` de 64 bits y que el hash devuelva.
Y los resultados anteriores, con la cota por bloque, siguen ahí: sirven para un
estado que no salió del génesis pero cumple sus hipótesis.

Controles negativos, dos. Sin saber que el target de un voto válido está en el
historial, el loop de attestations no cierra. Y sin saber que la búsqueda que
no encuentra la clave es porque no está, `poner_si_falta` queda con una meta
abierta: que la clave no estaba.

Los dos primeros resultados dependen sólo de los tres axiomas de Lean. El de
`process_attestations`, de trece. Los otros cinco, de los quince de
`state_transition`.

### `serialize_justifications` no depende del orden del mapa

La sección del ordenamiento dejó una mitad: `justifications_roots` no depende
del orden en que el mapa tenía las raíces. `serialize_justifications` escribe
un campo más, `justifications_validators`: la lista plana de votos, volcada
raíz por raíz siguiendo las raíces ya ordenadas. Faltaba ése.

En su código `justifications` es un `HashMap`, y un `HashMap` se recorre en un
orden que no está fijado. Ordenar las raíces es lo que hace que dos nodos
escriban el mismo estado, que es lo que dice su comentario. Acá el mapa es una
lista de pares, y el enunciado es el mismo: dos listas con las mismas entradas,
en cualquier orden, dan el mismo estado.

| Resultado | Qué dice |
|---|---|
| `CAN.volcar_votos_mismas` | volcar los votos de una raíz da lo mismo desde cualquiera de los dos mapas, cada uno con la posición donde la tiene |
| `CAN.serialize_no_depende_del_orden` | `serialize_justifications` sobre los dos mapas es la misma cuenta |
| `CAN.serialize_canonica` | el estado que queda es el mismo, entero |

```lean
theorem CAN.serialize_no_depende_del_orden {m1 m2 : mapa.MapaVotos}
    (he : MismasEntradas m1 m2) (s : tipos.State) (vc : Std.Usize) :
    stf.serialize_justifications s m1 vc = stf.serialize_justifications s m2 vc
```

**Es una igualdad entre programas.** No dice "si los dos devuelven, devuelven
lo mismo". Dice que las dos llamadas son la misma cuenta: si una aborta, la
otra también.

**Qué pide de los dos mapas.** `MismasEntradas m1 m2` dice que representan el
mismo diccionario: las listas de pares (raíz, votos) son permutación una de la
otra, las raíces no se repiten, y hay tantas raíces como listas de votos. Las
dos últimas son lo que hace que una lista de pares sea un diccionario; sin
ellas, "el mismo mapa en otro orden" no quiere decir nada.

**Cómo, porque se puede reusar.** No describimos bit por bit lo que se escribe.
`voto` y `largo_votos` sólo miran la lista de votos de la posición que les
pasan, así que el loop que vuelca una raíz depende nada más que de esa lista; y
la lista de votos de una raíz es la misma en los dos mapas. Con eso los dos
loops son el mismo programa, sin invariantes y sin aritmética de índices. La
técnica sirve cada vez que una función mira una colección sólo a través de una
búsqueda.

**De qué depende.** De la misma afirmación de modelado que el ordenamiento: usa
que las raíces ordenadas coinciden, y eso se apoya en que el `Ord` de
`[u8; 32]` sea el lexicográfico.

**Lo que no está.** Dos cosas. Que el mapa que arma `process_attestations`
tenga tantas raíces como listas de votos: que las raíces no se repiten sí está,
en la sección anterior. Y la relación entre nuestra lista de pares y el
`HashMap` de ustedes, que es lo que haría falta para decir algo sobre un
recorrido concreto de ese `HashMap`.

Controles negativos, dos. Sin usar que las dos posiciones tienen la misma lista
de votos, los cuerpos de los dos loops no coinciden. Y si la búsqueda
devolviera la posición siguiente a la de la clave, el lema de la búsqueda no
cierra.

`CAN.volcar_votos_mismas` depende de cinco axiomas: los tres de Lean, uno
nativo y la firma de `fmt`. Los otros dos, de siete.

### Qué devuelven tres funciones, exacto

Casi todo lo de arriba es de dos clases: un invariante que se conserva, o que
una función no entra en pánico. Las dos las cumple también un código que
rechaza todos los bloques. Para hablar de corrección funcional hay que decir
**qué devuelve** cada función. Acá están las tres primeras, las más chicas.

**`slot_is_justifiable_after`.** Devuelve siempre, y responde `true`
exactamente cuando el slot no está antes del finalizado y la distancia cumple
la regla:

```lean
def Regla (delta : ℕ) : Prop :=
  delta ≤ 5 ∨ (∃ k, delta = k * k) ∨ (delta < 2 ^ 62 ∧ ∃ k, delta = k * (k + 1))

theorem EX.slot_is_justifiable_exacta (s f : Std.U64) :
    ∃ b, stf.slot_is_justifiable_after s f = ok b ∧
      (b = true ↔ f.val ≤ s.val ∧ Regla (s.val - f.val))
```

Son las tres reglas de su comentario —hasta 5, cuadrado perfecto, pronic— con
un tope en la tercera. Por debajo de `2^62` slots de distancia el tope no
cambia nada, y el código responde lo que dice el comentario
(`EX.slot_is_justifiable_regla`).

**Por encima, el código y la especificación responden distinto.** La tercera
regla se chequea con `delta.checked_mul(4).and_then(|v| v.checked_add(1))`.
Cuando `4·delta` no entra en 64 bits eso da `None`, y la función responde
`false`. `EX.slot_is_justifiable_pronic_grande` lo muestra sobre un caso: la
distancia `2^31 · (2^31 + 1)` es pronic, y el código dice que no es
justificable. `is_justifiable_after` de leanSpec convierte la distancia a un
entero de Python, sin tope, y ahí responde `True`; eso lo leímos de su código
en `0b7d33e`, no lo corrimos. No es un bug vivo: `2^62` slots de cuatro
segundos son más de cinco mil millones de siglos. Pero es el comportamiento
ante desborde, y hasta ahora no estaba escrito en ningún lado. La comparación
contra su crate mira ese caso sobre el Rust de los dos lados, y coincide con
el teorema.

**`attestation_data_matches_chain`.** Devuelve siempre, y responde `true`
exactamente cuando ninguna de las tres raíces —source, target, head— es cero y
cada uno de los tres checkpoints coincide con el historial en su slot
(`EX.matches_chain_exacta`). "Coincide" es una sola condición: el slot tiene
entrada en el historial y esa entrada es la raíz del checkpoint. Un slot más
allá del historial no coincide con nada.

**`is_valid_vote`.** Tiene tres salidas —el voto cuenta, el voto se descarta,
el bloque entero se invalida— y las tres quedan caracterizadas. Primero, sin
ninguna hipótesis, lo que devuelve en función de lo que responden sus cinco
guardas (`EX.is_valid_vote_guardas`):

```lean
def veredicto (rs rt : Result Bool stf.Error) (historial orden regla : Bool) :=
  match rs with
  | .Err e => .Err e                  -- el source cae fuera de la ventana
  | .Ok false => .Ok false            -- el source no está justificado
  | .Ok true =>
    match rt with
    | .Err e => .Err e                -- el target cae fuera de la ventana
    | .Ok true => .Ok false           -- el target ya está justificado
    | .Ok false => .Ok (historial && orden && regla)
```

Después, lo mismo dicho sobre el estado:

| Devuelve | Exactamente cuando | Resultado |
|---|---|---|
| `Ok(true)` | el source está justificado, el target está en la ventana sin justificar, los tres checkpoints coinciden con el historial, el target es posterior al source, y la distancia del target al finalizado cumple la regla | `EX.is_valid_vote_acepta_iff` |
| `Err(e)` | el source cae fuera de la ventana, o el source está justificado y es el target el que cae fuera; `e` es `JustifiedSlotOutOfRange` con ese slot, el finalizado y el largo de la ventana | `EX.is_valid_vote_error_iff` |
| `Ok(false)` | en todos los demás casos | `EX.is_valid_vote_descarta_iff` |

"Justificado" es lo que dice su comentario: el slot no supera al finalizado, o
su bit en la ventana está prendido (`EX.is_slot_justified_exacta`).

El orden queda dicho, y no es obvio. Si el source no está justificado el voto
se descarta **aunque el target caiga fuera de la ventana**: el error del target
sólo aparece cuando el source pasó. Un voto con el source sin justificar y el
target en el futuro no invalida el bloque.

Controles negativos, tres. Con la regla diciendo "hasta 4" en vez de "hasta
5", la demostración de `slot_is_justifiable_after` no cierra. Pidiendo dos
veces la coincidencia del target en lugar de la del head, la de
`attestation_data_matches_chain` tampoco. Y con un veredicto que acepta un
target ya justificado, falla la de las guardas.

Los once resultados dependen sólo de los tres axiomas de Lean.

**Lo que no está.** Esto dice qué devuelve el código, no que eso sea lo que
pide la especificación: salvo el punto de `2^62`, esa comparación sigue siendo
por lectura.

### Qué hace `try_finalize`, exacto

Las tres funciones de arriba no tocan el estado. `try_finalize` sí, y es la
primera de ésas con una especificación exacta. Lo que había sobre ella eran
invariantes: que la finalidad no retrocede, que no toca el justificado. Eso no
dice **cuándo** finaliza ni **qué deja**.

**Cuándo finaliza.** Exactamente cuando el source está por encima del
finalizado y no hay ningún slot justificable entre el source y el target:

```lean
def Finaliza (state : tipos.State) (source target : tipos.Checkpoint) : Prop :=
  state.latest_finalized.slot.val < source.slot.val ∧
  ¬ HayJustificable (source.slot.val + 1) target.slot.val
      state.latest_finalized.slot.val
```

`HayJustificable a b f` dice que hay un slot en `[a, b)` que cumple la regla
de la sección anterior, contando desde `f`. Que el lazo que lo busca responde
eso, en los dos sentidos, es `FIN.hay_slot_justificable_exacta`.

**Qué deja.**

| Caso | Qué devuelve | Resultado |
|---|---|---|
| no finaliza | el estado y el mapa de votos, tal como estaban | `FIN.try_finalize_no_finaliza` |
| finaliza | el finalizado pasa a ser el source; la ventana de slots justificados pierde exactamente los bits de los slots que quedaron atrás; **todos los demás campos del estado quedan igual**; del mapa de votos quedan las raíces que `root_to_slot` pone después del source, en su orden y cada una con su lista de votos | `FIN.try_finalize_finaliza` |

Sobre las raíces, sin hablar de posiciones (`FIN.try_finalize_raices`):

```lean
r.2.claves.val = j.claves.val.filter (quedaB rts source.slot)
```

donde "queda" quiere decir que `root_to_slot` le da a la raíz un slot
posterior al finalizado nuevo. Una raíz que `root_to_slot` no tiene no queda:
es la rama de su `warn!`.

`FIN.try_finalize_exacta` junta todo con la función devolviendo, bajo las dos
hipótesis con que `try_finalize` no entra en pánico: que el source sea anterior
al target y que la ventana esté en capacidad. Desde el parche los otros tres
también piden que el source sea anterior al target: con `source.slot =
u64::MAX` el código ahora no finaliza, y `Finaliza` no contempla ese caso.

**Cómo.** Son tres lazos, y cada uno necesitó su invariante exacto: el que
busca un slot justificable, el que decide qué raíces quedan y el de `filtrado`.
Para los votos, `filtrado` saca cada lista del mapa viejo con `tomar_votos`, y
su lazo lleva además que las posiciones todavía no recorridas conservan las suyas.

Controles negativos, tres. Con `Finaliza` pidiendo "finalizado ≤ source" en
vez de "<", la demostración no cierra. Con "queda" aceptando un slot igual al
finalizado, tampoco. Y con la ventana corrida un lugar de más, falla la parte
de la ventana.

`FIN.hay_slot_justificable_exacta` depende de los tres axiomas de Lean. Los
cuatro resultados sobre `try_finalize`, de los mismos diez que su `def`.

**Lo que no está.** "Queda" está dicho sobre lo que responde la búsqueda
traducida, `slot_de_raiz`, sin abrir el modelo del `HashMap`. Piden `usize` de
64 bits.

### `process_slots` es el lazo de la especificación

De `process_slots` había dos enunciados, los de `ST-1`: si acepta, el estado
queda en el slot pedido; y si el slot pedido no está en el futuro, rechaza sin
tocar el estado. Faltaba decir qué estado deja.

**Qué deja.** `PS.process_slots_exacta`: el estado de antes con dos cambios y
nada más. El slot pasa a ser el pedido, y el último header queda con la raíz
del estado guardada: el hash del estado si el header no la tenía, y la que ya
tenía si la tenía.

**Un comentario de ustedes, verificado.** La especificación avanza de a un
slot, en un `while`. Su código salta directo al slot pedido, y el comentario de
arriba de la función dice que es equivalente y da tres razones. Escribimos ese
`while` en Lean, tal como está en leanSpec en `0b7d33e`:

```lean
def lazo (H : tipos.State → tipos.H256) : ℕ → tipos.State → Std.U64 → tipos.State
  | 0, s, _ => s
  | k + 1, s, t => if h : s.slot.val < t.val then lazo H k (paso H s t h) t else s
```

donde `paso` guarda el hash en el header si el header no tiene raíz, y le suma
uno al slot. `PS.process_slots_es_el_lazo` dice que lo que devuelve
`process_slots` es lo que devuelve ese lazo. Pide una condición que el
comentario no menciona: que, si el header no tenía guardada la raíz, **el hash
del estado no sea cero**.

**La condición hace falta** (`PS.process_slots_no_es_el_lazo`). Tanto el código
como la especificación saben si la raíz ya está guardada preguntando si es
cero. Si el hash del estado diera cero, guardarlo deja el header igual que
antes; en la vuelta siguiente la especificación vuelve a calcular el hash,
ahora sobre el estado con el slot ya incrementado, y el código de ustedes no.
Quedan dos estados distintos. Con SHA-256 eso no pasa en la práctica. Pero la
primera de las tres razones del comentario —que la raíz sólo se guarda en la
primera vuelta— lo está suponiendo.

El hash entra como una función cualquiera, con una sola hipótesis: que el hash
del estado de partida devuelva ese valor. No se usa nada más de él, ni se
podría: del lado de Lean el hash no tiene definición.

Controles negativos, dos. Con los dos campos del error cambiados de lugar, la
especificación exacta no cierra. Y con un lazo que guarda el hash en todas las
vueltas, la equivalencia tampoco.

Los tres resultados dependen sólo de los tres axiomas de Lean.

### La serialización, exacta

De `serialize_justifications` había tres cosas: que las raíces salen ordenadas,
que el resultado no depende del orden del mapa y que no entra en pánico.
Ninguna dice **qué bits** se escriben.

`SER.serialize_exacta` lo dice. Del estado sólo cambian los dos campos de las
justificaciones pendientes. Las raíces quedan ordenadas y son las del mapa. Y
la lista plana de votos tiene un tramo de `vc` bits por raíz, en ese mismo
orden:

```lean
def TramoBien (bits : List Bool) (m : mapa.MapaVotos) (vc i : ℕ)
    (root : tipos.H256) : Prop :=
  ∀ p k, m.claves.val[p]? = some root → k < vc →
    bits[i * vc + k]? = some (decide ((votosDe m p)[k]? = some true))
```

El bit `k` del tramo `i` es el voto `k` de la raíz que quedó en el lugar `i`, y
`false` si esa raíz no tiene voto `k`.

Pide dos cosas del mapa: que las raíces no se repitan y que ninguna lista de
votos sea más larga que `vc`. Las dos están demostradas para el mapa que arma
`process_attestations`. Sin la segunda, los votos de una raíz se pisarían con
el tramo de la siguiente.

Control negativo: con el tramo corrido un bit, la demostración del lazo no
cierra. `SER.serialize_exacta` depende de los mismos siete axiomas que el
`def`.

### El voto: agregación, conteo y justificación

Es el corazón de `process_attestations`: qué hace una vuelta del lazo cuando el
voto cuenta.

**Agregar y contar.** Sobre las operaciones del mapa había cotas y ausencia de
pánico. Ahora está lo que hacen:

| Resultado | Qué dice |
|---|---|
| `VOT.cuenta_votos_exacta` | `cuenta_votos` devuelve la cantidad de votos en uno de la lista |
| `VOT.marcar_votos_exacta` | la lista de votos del target pasa a ser la que había, sumados los participantes de la attestation; las claves y las demás listas no cambian |
| `VOT.agregar_bit` | esa suma es, bit por bit, el "o" del voto que había y el bit de participación; un bit de participación más allá del largo de la lista no agrega nada |
| `VOT.agregar_y_contar` | las dos juntas: el conteo es la cantidad de validadores que ya habían votado o que votan ahora |

**La justificación.** `VotoQueCuenta` le pone nombre a los pasos previos de la
vuelta: el voto pasa las guardas de `is_valid_vote`, tiene al menos un
participante y ningún bit fuera de rango; se busca o se crea la entrada del
target, se le suman los votos y se cuentan. Con `c` ese conteo y `vc` la
cantidad de validadores, la vuelta hace una de dos cosas, y lo decide una sola
comparación:

| Si | La vuelta | Resultado |
|---|---|---|
| `3 · c < 2 · vc` | no toca el estado: quedan los votos sumados en el mapa y nada más | `VOT.vuelta_sin_supermayoria` |
| `3 · c ≥ 2 · vc` | el justificado pasa a ser el target si su slot es mayor que el del que había, y si no queda; se prende el bit del target en la ventana; la raíz del target sale del mapa de votos; y sobre eso corre `try_finalize` | `VOT.vuelta_con_supermayoria` |

El umbral es con enteros, y dos tercios exactos alcanzan: con 3 validadores
alcanzan 2 votos, con 4 hacen falta 3.

El justificado nuevo se elige con `>`: ante un target en el mismo slot que el
justificado, queda el que estaba, como en la especificación. Antes del parche
era `≥`, y lo contaba **El reemplazo de checkpoint**.

Con esto las piezas encajan: `is_valid_vote` dice si el voto cuenta, estos
resultados dicen qué pasa cuando cuenta, y `try_finalize` dice qué pasa
después.

Controles negativos, tres. Contando los votos apagados en vez de los prendidos,
la demostración del conteo no cierra. Eligiendo el justificado con la otra
comparación, falla la reducción de la vuelta. Y afirmando que en el umbral
exacto no se justifica, falla el caso sin supermayoría.

Los cuatro resultados de agregar y contar dependen sólo de los tres axiomas de
Lean. Los dos de la vuelta, de los mismos diez que el cuerpo del lazo.

**Lo que no estaba acá, y dónde está ahora.** Las vueltas donde el voto no
cuenta y un enunciado sobre la función entera están en
**`process_attestations` entera**. Las exactas de `poner_si_falta` y `sin`, en
**`poner_si_falta` y `sin`, exactas**. La de `process_block_header`, en **Qué
hace `process_block_header`, exacto**. Lo que sigue sin estar: esto dice qué
hace el código, y que sea lo que pide la especificación sigue siendo por
lectura.

### Los atajos de costo no cambian lo que se calcula

Dos reescrituras eran cuadráticas en la cantidad de raíces pendientes, y ahora
tienen un atajo cada una. Las mediciones están en **Qué les cuesta**. Acá está
lo que hace falta para confiar en el atajo: que da lo mismo que el camino
largo.

**Armar el mapa de votos.** `construir_mapa_de_votos` buscaba cada raíz del
estado en el mapa antes de ponerla. Ahora mira primero si las raíces vienen en
orden estrictamente creciente, y si vienen así las agrega sin buscar. El
código de antes quedó sin tocar con el nombre `construir_mapa_buscando`.

```lean
theorem ATA.construir_mapa_directo_es_buscando (st : tipos.State) (vc : Std.Usize)
    (hnd : st.justifications_roots.items.val.Nodup) :
    stf.construir_mapa_directo st vc = stf.construir_mapa_buscando st vc
```

Es una igualdad entre programas: con las raíces sin repetir, agregar sin
buscar y buscar antes de poner son la misma cuenta. El atajo se toma sólo
cuando las raíces están en orden, y en orden no se repiten. Qué corre cuando
no vienen en orden está en **El mapa de votos sin el caso cuadrático**.

**Volver a escribirlo.** `serialize_justifications` buscaba en el mapa cada
raíz ordenada para volcar sus votos. Ahora `posiciones_de` averigua de una vez
dónde está cada una: prueba primero una posición, que avanza con cada acierto,
y sólo si falla busca de punta a punta. `ATA.posiciones_de_es_posicion` dice
que, con el mapa sin raíces repetidas, devuelve para cada raíz lo mismo que
`posicion`. Que el mapa de `process_attestations` no las repite está en **La
cota de raíces sale de un invariante**.

| Resultado | Qué dice |
|---|---|
| `ATA.poner_es_agregar` | si la raíz no está en el mapa, `poner` y `agregar` son el mismo programa |
| `ATA.construir_mapa_directo_es_buscando` | con las raíces pendientes sin repetir, armar el mapa sin buscar es el mismo programa que armarlo buscando |
| `ATA.posiciones_de_es_posicion` | con el mapa sin raíces repetidas, `posiciones_de` devuelve para cada raíz lo que devuelve `posicion` |

**Las búsquedas que ahora cortan no necesitaron enunciados nuevos.** Los que
había sobre `posicion` y `hay_slot_justificable` —si encuentra una posición
ahí está la raíz, si no encuentra es que no está, y responde `true` exactamente
cuando hay un slot justificable en el rango— están vueltos a demostrar sobre
el código que corta, sin cambiar una letra. Lo mismo los de
`serialize_justifications`: qué bits escribe, y que no depende del orden del
mapa.

**Cómo, porque se puede reusar.** Los dos lazos que arman el mapa tienen el
mismo estado y difieren en una llamada. Dos lazos son el mismo programa si sus
cuerpos coinciden sobre los estados que cumplen un invariante, el invariante
se conserva y algo baja en cada vuelta (`ATA.loop_igual_bajo_invariante`). El
invariante es que las raíces del mapa son las ya recorridas.

**De qué depende.** Que en orden creciente no hay repetidas sale del orden
lexicográfico de los bytes: la misma afirmación de modelado que el
ordenamiento.

**Lo que no está.** Nada de esto habla de tiempo: que el atajo es más rápido
está medido, no demostrado. `hay_raiz_cero` y `primer_bit_fuera_de_rango`
también cambiaron, y de ellas sigue habiendo sólo que no entran en pánico:
que encuentran lo mismo que antes lo respaldan los tests y la comparación
ejecutada. `contar_datos_distintos` también cambió, y qué devuelve está en
**Cuántos datos distintos trae el bloque**. Y cuando las raíces del estado
no vienen en orden corre otro camino, que tiene su sección: **El mapa de
votos sin el caso cuadrático**.

Controles, seis, sobre el Rust y no sobre las demostraciones. Sembramos seis
diferencias en el código nuevo, una por vez, y corrimos la comparación contra
su crate: detecta las seis. Entre ellas, aceptar raíces iguales seguidas como
si estuvieran en orden, tomar siempre el camino sin búsqueda, y no buscar
cuando la pista falla. Están en
[`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md). Y
dos sobre las demostraciones: sin la hipótesis de que las raíces no se
repiten, en las dos igualdades queda abierta exactamente esa.

Los tres resultados dependen sólo de los tres axiomas de Lean.

### En un estado alcanzable se toma el camino rápido

Esto responde a lo que quedaba del segundo hallazgo de la revisión, el costo,
en la parte que se puede demostrar.

`construir_mapa_de_votos` elige el camino mirando las raíces pendientes del
estado. Si vienen en orden estricto, arma el mapa de una pasada. Si no, toma
otro, que cuando se escribió esto era buscar cada raíz antes de ponerla, y
costaba el cuadrado. Faltaba decir cuándo corre cada uno.

```lean
theorem camino_rapido_alcanzable (st : tipos.State) (vc : Std.Usize)
    (halc : GEN.Alcanzable st) :
    stf.construir_mapa_de_votos st vc = stf.construir_mapa_directo st vc
```

| Resultado | Qué dice |
|---|---|
| `RAP.camino_rapido_alcanzable` | **en todo estado alcanzable desde el génesis se toma el camino de una pasada** |
| `RAP.camino_lento_no_alcanzable` | si no se toma el camino de una pasada, el estado no es alcanzable |
| `RAP.camino_rapido` | con las raíces pendientes en orden y sin repetir, armar el mapa es la versión de una pasada |
| `RAP.raices_en_orden_exacta` | la función que elige el camino responde que sí exactamente cuando cada raíz es menor que la que le sigue |

Dice qué camino corre, no cuánto tarda. El costo no está modelado en Lean, y
los tiempos siguen saliendo de las mediciones contra el crate de ustedes. Lo
que queda demostrado es que los otros caminos de esta función están
confinados a estados que la transición nunca escribe, como un ancla de
checkpoint-sync mal formada.

Controles negativos, seis. Sin pedir que las raíces no se repitan, o sin pedir
que estén en orden, el camino rápido no sale. Con el orden al revés, la
relación entre raíces consecutivas no sale. Decir que en un estado alcanzable
se toma el camino que busca no sale. Y la función que elige no responde que sí
con raíces en orden no estricto.

`raices_en_orden_exacta` y `camino_rapido` dependen sólo de los tres axiomas de
Lean; los otros dos, de quince.

**Lo que no está.** Lo mismo para el ordenamiento por inserción y para la
búsqueda de posiciones al serializar: no tienen dos caminos, sino un costo que
depende de la entrada. El caso desordenado dejó de ser cuadrático después de
esto: está en **El mapa de votos sin el caso cuadrático**.

### `poner_si_falta` y `sin`, exactas

Son las dos operaciones del mapa de votos que usa una vuelta del lazo cuando
el voto cuenta: buscar o crear la entrada del target, y sacarla cuando se
justifica. Había cotas, ausencia de pánico y que no repiten raíces. Faltaba
qué hacen.

| Resultado | Qué dice |
|---|---|
| `MVX.poner_si_falta_exacta` | si la raíz ya estaba, el mapa no cambia y la posición devuelta es una donde está; si no estaba, la raíz y su lista de votos van al final y la posición devuelta es la última |
| `MVX.sin_exacta` | quedan las raíces distintas de la que se saca, en el mismo orden, cada una con su lista de votos; y la que se sacó no queda |
| `MVX.ne_h256_exacta` | una herramienta: la desigualdad traducida de `H256` es la desigualdad |

`sin` es el mismo lazo que `filtrado` con otra condición, y la demostración es
la de **Qué hace `try_finalize`, exacto** con otro criterio.

Controles negativos, dos. Diciendo que la posición nueva es una más que la
última, `poner_si_falta_exacta` no cierra. Y afirmando que la raíz sacada
queda, tampoco `sin_exacta`.

Los tres dependen sólo de los tres axiomas de Lean.

**Lo que no está.** En `sin_exacta` las raíces que quedan están dichas por
posición, no como un filtro de la lista.

### Qué hace `process_block_header`, exacto

Del header había que no retrocede, que conserva los invariantes y que no entra
en pánico. Faltaba cuándo acepta, con qué error rechaza y qué estado deja.

**Cuándo acepta.** Con `pr` la raíz del último header del estado, exactamente
cuando el bloque cumple siete condiciones:

```lean
def HeaderAcepta (state : tipos.State) (block : tipos.Block) (pr : tipos.H256) : Prop :=
  block.slot = state.slot ∧
  state.latest_block_header.slot.val < block.slot.val ∧
  state.validators.items.val.length ≠ 0 ∧
  block.proposer_index.val = block.slot.val % state.validators.items.val.length ∧
  block.parent_root = pr ∧
  state.historical_block_hashes.items.val.length +
    (block.slot.val - state.latest_block_header.slot.val) ≤ 262144 ∧
  VentanaEntra state block
```

La última es del parche: `VentanaEntra` dice que `extend_to_slot` hasta el slot
anterior al del bloque devuelve `Ok`. Antes, ese caso era un pánico.

`HDR.process_block_header_acepta_iff` lo dice en los dos sentidos: si acepta,
las cumple; si las cumple, acepta.

**Qué deja cuando acepta** (`HDR.process_block_header_deja`). El header nuevo,
con el slot, el proponente y la raíz del padre que trae el bloque, la raíz del
cuerpo y `state_root` en cero. Los dos checkpoints con la raíz del padre y slot
0, si el padre era el header del génesis; si no, como estaban. El historial con
la raíz del padre agregada y un cero por cada slot salteado. La ventana
extendida hasta el slot anterior al del bloque. Y nada más.

**Con qué error rechaza** (`HDR.process_block_header_exacta`). En el orden en
que chequea:

| Si | Error | Estado |
|---|---|---|
| el slot del bloque no es el del estado | `SlotMismatch` | sin tocar |
| el header anterior no es de un slot menor | `ParentSlotIsNewer` | sin tocar |
| no hay validadores | `NoValidators` | sin tocar |
| el proponente no es `slot % validadores` | `InvalidProposer`, con el que tocaba y el que vino | sin tocar |
| la raíz del padre no es la del header anterior | `InvalidParent`, con las dos raíces | sin tocar |
| el historial más el hueco de slots pasa de 262.144 | `SlotGapTooLarge` | sin tocar |
| la ventana de slots justificados no cabe | `JustifiedSlotOutOfRange` | sin tocar |

**Un header rechazado deja el estado como estaba, siempre**
(`HDR.process_block_header_rechaza`). Su revisión había señalado la excepción
que había: el anclaje del génesis ocurría antes del chequeo de
`SlotGapTooLarge`. El parche lo movió al final, y el teorema ya no la lleva.

Pide `usize` de 64 bits, por las dos conversiones entre `u64` y `usize`. El
hash entra como lo que devuelve: los enunciados nombran la raíz del header
anterior y la del cuerpo, y no dicen nada de ellas.

Controles negativos, dos. Sin la condición del proponente, el "si las cumple,
acepta" no cierra: queda abierta la rama de `InvalidProposer`. Y antes del
parche, afirmar que un rechazo siempre deja el estado como estaba fallaba
exactamente en la rama de `SlotGapTooLarge`; con el parche, cierra.

Los cuatro resultados dependen de los mismos seis axiomas que el `def`.

**Lo que no está.** La ventana que queda está dicha como lo que devuelve
`extend_to_slot`, no bit por bit: eso está en **La ventana de slots
justificados**. Y esto dice qué hace el código: que las siete condiciones
sean las de la especificación es por lectura.

### `process_attestations` entera

**El voto** dice qué hace una vuelta del lazo cuando el voto cuenta. Faltaban
las demás vueltas y un enunciado sobre la función entera.

**Toda vuelta es una de ocho.** Cada una es una igualdad sobre el cuerpo del
lazo:

| Vuelta | Qué hace | Resultado |
|---|---|---|
| no quedan attestations | el lazo devuelve lo que tenía | `CMP.vuelta_fin` |
| ya había un error anotado | nada | `CMP.vuelta_ya_fallo` |
| el voto no cuenta | nada | `CMP.vuelta_voto_descartado` |
| `is_valid_vote` devuelve un error | lo anota, y nada más cambia | `CMP.vuelta_voto_invalida` |
| el voto cuenta y no trae participantes | anota `EmptyAggregationBits` | `CMP.vuelta_bits_vacios` |
| el voto cuenta y trae un bit fuera de rango | anota `AggregationBitsOutOfBounds`, con el primero | `CMP.vuelta_bit_fuera` |
| el voto cuenta, sin supermayoría | suma los votos | `VOT.vuelta_sin_supermayoria` |
| el voto cuenta, con supermayoría | justifica y prueba finalizar | `VOT.vuelta_con_supermayoria` |

**El primer error corta.** `CMP.lazo_tras_error`: una vez anotado un error, el
resto del lazo no toca nada, queden las attestations que queden. Es lo que
hace que el estado de un bloque rechazado sea el que dejaron las attestations
anteriores a la que falló, ni más ni menos.

**La función entera** (`CMP.process_attestations_exacta`). Antes de mirar un
voto hay cuatro rechazos, cada uno con su condición exacta y con el estado sin
tocar:

| Si | Error |
|---|---|
| los datos distintos del bloque son más de 8 | `TooManyAttestationData`, con la cuenta |
| no hay validadores | `NoValidators` |
| la lista plana de votos no mide `raíces × validadores` | `JustificationVotesLengthMismatch`, con los dos largos |
| hay una raíz pendiente en cero | `ZeroHashInJustificationRoots` |

Después corre el lazo. Si anotó un error, la función devuelve ese error y el
estado es el del lazo, sin serializar. Si no, serializa, y lo que escribe está
en **La serialización, exacta**. `CMP.hay_raiz_cero_exacta` es la cuarta
condición: `hay_raiz_cero` responde `true` exactamente cuando la raíz cero está
entre las pendientes.

Controles negativos, tres. Afirmando que un voto descartado anota un error, la
igualdad de esa vuelta no cierra. Sin el error anotado, `lazo_tras_error` no
vale: la vuelta puede cambiar el estado. Y con `hay_raiz_cero` respondiendo al
revés, su demostración falla en las dos salidas.

Las siete del lazo dependen de los mismos diez axiomas que el cuerpo;
`hay_raiz_cero_exacta`, de los tres de Lean; y la función entera, de los
trece de `process_attestations`.

**Lo que no está acá, y dónde está.** El lazo entra en este enunciado como lo
que devuelve; qué devuelve, attestation por attestation, está en **El lazo de
attestations, attestation por attestation**. La cantidad de datos distintos y
el mapa del que parte el lazo entran como lo que devuelven
`contar_datos_distintos` y `construir_mapa_de_votos`; qué son, está en las dos
secciones que siguen a ésta.

### Cuántos datos distintos trae el bloque

**`process_attestations` entera** dice que el bloque se rechaza con
`TooManyAttestationData` cuando lo que devuelve `contar_datos_distintos` pasa
de 8. Faltaba qué es ese número.

```lean
theorem contar_datos_cualquiera (atts) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c)
    (l : List tipos.AttestationData) (hl : l.Nodup)
    (hm : ∀ d, d ∈ l ↔ d ∈ datosDe atts) : c.val = l.length
```

`datosDe atts` son los `data` de las attestations del bloque, en orden.

| Resultado | Qué dice |
|---|---|
| `DAT.contar_datos_exacta` | hay una lista sin repetidos que tiene exactamente los datos de las attestations del bloque, y lo que la función devuelve es su largo |
| `DAT.contar_datos_cualquiera` | y es el largo de cualquier lista sin repetidos con exactamente esos datos: la cantidad de datos distintos, se la cuente como se la cuente |
| `DAT.dato_visto_exacta` | la búsqueda entre los datos ya vistos responde `true` exactamente cuando el dato está |
| `DAT.dato_es_exacta` | una herramienta: la comparación con el dato de una posición |
| `DAT.attdata_eq_iff` | una herramienta: la igualdad traducida de `AttestationData` es la igualdad |

El lazo lleva la lista de los datos ya vistos. El invariante dice que no tiene
repetidos y que sus elementos son los de las attestations recorridas. El
segundo resultado sale del primero porque dos listas sin repetidos con los
mismos elementos son permutación una de la otra. Desde el 4 dic la función
cuenta por dos caminos, y el enunciado vale por los dos: **Contar los datos
distintos de un bloque rechazado**.

Leído junto con `CMP.process_attestations_exacta`, el primer rechazo queda
dicho sobre la lista: `TooManyAttestationData` sale exactamente cuando el
bloque trae más de ocho datos distintos. No está escrito como un teorema
aparte; son dos resultados que se leen juntos.

Controles negativos, tres. Con la búsqueda respondiendo al revés, su
demostración falla en las dos salidas. Sin pedir que la lista no tenga
repetidos, `contar_datos_cualquiera` no cierra. Y afirmando que los vistos son
tantos como las attestations —contar con repetidos—, el lazo no cierra.

Los cinco dependen sólo de los tres axiomas de Lean.

**Lo que no está.** El número está dicho como el largo de una lista sin
repetidos, no con una función que cuente. Y que la función siempre devuelve es
otro resultado, `NP6.contar_datos_devuelve`.

### Qué hay en el mapa de votos que se arma desde el estado

`process_attestations` empieza armando el mapa de votos a partir de dos listas
del estado: las raíces pendientes y la lista plana de votos. De
`construir_mapa_de_votos` había que no repite raíces, que cumple la cota y que
agregar sin buscar es el mismo programa que buscar (**Los atajos de costo no
cambian lo que se calcula**). Faltaba qué hay adentro.

```lean
def segmento (bits : List Bool) (i vc : ℕ) : List Bool :=
  (List.range vc).map (fun j => decide (bits[i * vc + j]? = some true))
```

Es el tramo de la raíz `i`: `vc` bits de la lista plana a partir de `i * vc`.
Un lugar que no existe cuenta como `false`.

| Resultado | Qué dice |
|---|---|
| `SEG.construir_mapa_exacta` | si las raíces pendientes del estado están en orden y no se repiten, el mapa tiene esas raíces, en el orden del estado, y por votos, en el mismo orden, el tramo de cada una |
| `SEG.construir_mapa_votos` | lo mismo entrada por entrada: los votos de la posición `k` son el tramo `k` |
| `SEG.construir_mapa_alcanzable` | en todo estado alcanzable desde el génesis las dos hipótesis sobran: ahí las raíces pendientes están en orden y no se repiten |
| `SEG.votos_del_segmento_exacta` | los votos que se leen para la raíz `i` son su tramo |

Se demuestra sobre el camino que agrega sin buscar, con un invariante que dice
las dos listas del mapa después de `i` raíces. Con las raíces en orden y sin
repetir ese es el camino que toma `construir_mapa_de_votos`. Sin pedir el
orden vale un enunciado que no nombra posiciones, en **El mapa de votos sin
el caso cuadrático**.

Controles negativos, tres. Con el tramo corrido un lugar, la lectura no
cierra. Sin la hipótesis de que las raíces no se repiten,
`construir_mapa_exacta` no cierra: no se puede pasar al camino que agrega sin
buscar. Y afirmando que las raíces quedan en el orden inverso, el lazo no
cierra.

Tres dependen sólo de los tres axiomas de Lean. `construir_mapa_alcanzable`
depende de los quince, porque usa el invariante de las raíces pendientes
sobre los estados alcanzables.

**Lo que no está.** El caso con raíces pendientes repetidas: ahí gana la
última aparición, igual que en el `collect` del original, y eso no está
enunciado. Ningún estado alcanzable desde el génesis las tiene repetidas.
Que armar el mapa y volver a serializarlo devuelve el estado del que se partió
está en la sección que sigue.

### Armar el mapa y volver a serializarlo deja el estado igual

**La serialización, exacta** dice qué escribe `serialize_justifications` a
partir del mapa, y la sección anterior, qué mapa sale del estado. Faltaba
ponerlas una después de la otra.

```lean
theorem ida_y_vuelta (st st' : tipos.State) (vc : Std.Usize) (m : mapa.MapaVotos)
    (hm : stf.construir_mapa_de_votos st vc = ok m)
    (hs : stf.serialize_justifications st m vc = ok st')
    (hnd : st.justifications_roots.items.val.Nodup)
    (hord : RaicesOrdenadas st)
    (hlen : st.justifications_validators.bits.val.length =
              st.justifications_roots.items.val.length * vc.val) :
    st' = st
```

| Resultado | Qué dice |
|---|---|
| `IDA.ida_y_vuelta` | con las raíces pendientes en orden y sin repetir, y la lista plana de votos del largo que corresponde, serializar el mapa recién armado devuelve el mismo estado |
| `IDA.ida_y_vuelta_alcanzable` | en un estado alcanzable desde el génesis las dos hipótesis sobre las raíces sobran; queda la del largo |
| `IDA.sin_attestations_no_cambia` | **en todo estado alcanzable, un bloque sin attestations sale de `process_attestations` con el estado igual**, lo acepte o lo rechace |
| `IDA.alcanzable_orden` | en todo estado alcanzable las raíces pendientes están en orden |
| `IDA.state_transition_conserva_orden` | la transición conserva ese orden, acepte o rechace |

El orden es un invariante nuevo. Sigue el molde del de las raíces sin repetir
(**La cota de raíces sale de un invariante**) y es más fácil: lo que escribe la
serialización está en orden sea cual sea el mapa, y lo demás no toca las raíces
pendientes.

Para las raíces: las que quedan son permutación de las que había y las dos
listas están en orden, así que son la misma. Para los bits: el lugar `j` es
`i * vc + k`, el tramo `i` lleva los votos de la raíz `i`, y esos votos son el
tramo `i` de la lista de la que se partió.

`sin_attestations_no_cambia` es el primer enunciado que da el estado final de
`process_attestations` a partir de la lista de attestations, y sólo para la
lista vacía. No pide nada del largo de la lista plana: lo chequea la tercera
guarda de la función.

Controles negativos, cuatro. Sin pedir que las raíces estén en orden, la ida y
vuelta no cierra. Sin el largo de la lista plana, tampoco. Sin pedir que el
bloque venga vacío, el lazo no se reduce. Y afirmando que la serialización
escribe en orden decreciente, su lema no cierra.

`ida_y_vuelta` depende de los siete axiomas de `serialize_justifications`. Los
otros cuatro, de los quince.

**Lo que no está.** Que la lista plana mida `raíces × validadores` en todo
estado alcanzable: no está demostrado como invariante. Con las raíces
desordenadas o repetidas la ida y vuelta no vale, porque la serialización las
ordena. Para un bloque con attestations, lo que hay está en la sección que
sigue.

### El lazo de attestations, attestation por attestation

**`process_attestations` entera** describe la función, pero el lazo entraba
como lo que devuelve. Y cada vuelta estaba dicha en función de lo que
devolvieron las llamadas de adentro. Faltaba un enunciado sobre el lazo entero
que no nombre ninguna llamada: es el paso que faltaba hacia lo que la revisión
de ustedes pide como especificación del estado final.

**Una attestation es un `Paso`.** `Paso` relaciona lo que lleva el lazo antes
y después de una attestation: el estado, el mapa de votos y el error anotado.
Tiene ocho casos, y las condiciones de cada uno están escritas sobre listas y
números, sin `RustM`:

| Caso | Cuándo | Qué deja |
|---|---|---|
| `ya_fallo` | ya había un error anotado | todo igual |
| `descartado` | el voto no cuenta y no invalida el bloque | todo igual |
| `invalida` | el source o el target caen fuera de la ventana | anota `JustifiedSlotOutOfRange` |
| `sin_participantes` | el voto cuenta y no trae ningún bit prendido | anota `EmptyAggregationBits` |
| `bit_fuera` | el voto cuenta y trae un bit prendido que no es de un validador | anota `AggregationBitsOutOfBounds`, con el primero |
| `suma` | el voto cuenta y con él no se llega a los dos tercios | los votos del target, con los participantes sumados |
| `justifica` | se llega a los dos tercios y no se finaliza | además: el justificado nuevo, el bit del target prendido en la ventana, y la raíz del target fuera del mapa |
| `finaliza` | se llega a los dos tercios y no hay slot justificable entre el source y el target | además: el source finalizado, la ventana corrida, y fuera del mapa las raíces que quedaron atrás |

"El voto cuenta" es `VotoCuenta`, las cinco guardas de **Qué devuelven tres
funciones, exacto**.

**El lazo es un `Paso` por attestation.** `Corre` encadena un `Paso` por cada
attestation del bloque, en orden.

```lean
theorem process_attestations_acepta_es_correr (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    ∃ vc j0 rts stL jL,
      vc.val = state.validators.items.val.length ∧
      stf.construir_mapa_de_votos state vc = ok j0 ∧
      stf.construir_root_to_slot state = ok rts ∧
      Corre atts vc rts (state, j0, none) atts.items.val.length (stL, jL, none) ∧
      stf.serialize_justifications stL jL vc = ok st'
```

Un bloque aceptado deja el estado que sale de tres tramos, y de los tres hay
ahora una descripción exacta: armar el mapa (**Qué hay en el mapa de votos que
se arma desde el estado**), correr las attestations (`Corre`) y serializar
(**La serialización, exacta**).

| Resultado | Qué dice |
|---|---|
| `ESP.process_attestations_acepta_es_correr` | si la función acepta el bloque, el estado que deja es el de armar el mapa, correr las attestations una por una sin que ninguna anote un error, y serializar |
| `ESP.lazo_corre` | lo que devuelve el lazo es lo que deja `Corre` |
| `ESP.vuelta_es_paso` | toda vuelta del lazo con una attestation por delante es un `Paso` |
| `ESP.bit_del_target` | con un voto que cuenta, `set_justified` prende exactamente el bit del target |
| `ESP.votos_vacios_exacta` | `votos_vacios` devuelve `n` votos en `false` |
| `ESP.bits_en_uno_exacta` | `bits_en_uno_en` devuelve la cantidad de bits prendidos de la attestation |
| `ESP.primer_bit_exacta` | `primer_bit_fuera_de_rango` devuelve el primer bit prendido desde una posición, o nada si no hay |

Cómo. Cada vuelta se separa por casos con lo que ya estaba: las llamadas del
principio devuelven siempre, y lo que devuelven decide cuál de las igualdades
de **El voto** y de **`process_attestations` entera** aplica. En el caso del
voto que cuenta, que las llamadas siguientes devolvieron sale de que la vuelta
devolvió. Cada resultado se pasa a su enunciado exacto. El lazo, por inducción
sobre lo que queda del rango. Pide `usize` de 64 bits, como los enunciados de
`is_valid_vote`.

Controles negativos, siete. Con los votos vacíos en `true`, contando los bits
apagados, o pidiendo que el primer bit prendido tampoco esté prendido, las tres
piezas chicas no cierran. Con el bit del target corrido un lugar, tampoco su
lema. Afirmando que el justificado nuevo es siempre el target, o que al sumar
quedan los votos de antes, `vuelta_es_paso` no cierra. Y tomando los bits de
la attestation siguiente, no cierra el lazo.

Las tres piezas chicas dependen sólo de los tres axiomas de Lean;
`bit_del_target`, también; `vuelta_es_paso` y `lazo_corre`, de los diez del
cuerpo del lazo; y el del bloque aceptado, de los trece de
`process_attestations`.

**Lo que no está.** Esto dice qué estado deja un bloque aceptado, sobre el
modelo de este crate. No es todavía el refinamiento que piden. Que `Paso`
determina un único resultado está en la sección que sigue. Falta, en orden:

- El mapa como diccionario está en **El mapa de votos, como diccionario**, y
  qué raíces sobreviven a una finalización sin el `HashMap`, en **Qué raíces
  sobreviven a una finalización, sin el `HashMap`**.
- Que `Paso` sea lo que pide leanSpec es por lectura.
- La otra mitad: que un bloque válido según la especificación se acepta.

### Lo que deja una attestation está determinado

La sección anterior describe el lazo con una relación, `Paso`. Una relación
puede admitir varios resultados para la misma entrada, y entonces "el estado
especificado" no sería un estado. Acá se demuestra que admite uno solo.

```lean
theorem acepta_deja (h64 : UScalarTy.Usize.numBits = 64) (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    Deja state atts st' ∧ ∀ st'', Deja state atts st'' → st'' = st'
```

`Deja state atts st'` junta los tres tramos de un bloque aceptado —armar el
mapa, correr las attestations, serializar— en una sola descripción.

| Resultado | Qué dice |
|---|---|
| `UNI.paso_unico` | dos `Paso` desde lo mismo, con la misma attestation, llegan a lo mismo |
| `UNI.corre_unico` | lo mismo para el lazo entero |
| `UNI.deja_unico` | a lo sumo un estado cumple `Deja` |
| `UNI.acepta_deja` | si `process_attestations` acepta el bloque, el estado que deja cumple `Deja`, y es el único que la cumple |
| `ESP.poner_si_falta_primera` | cuando la raíz ya estaba, la posición que devuelve `poner_si_falta` es la primera donde está |

Cómo. Cada pieza de un `Paso` determina lo que deja, y dos casos distintos no
pueden darse a la vez: las condiciones de uno niegan las del otro.

**Hizo falta corregir la sección anterior.** `Paso` decía que la entrada del
target queda en "una posición donde está la raíz", que es lo que
**`poner_si_falta` y `sin`, exactas** demostraba. Con una raíz repetida en el
mapa eso admite dos respuestas, y la relación no determinaba el resultado. El
mapa no repite raíces, pero un enunciado que depende de eso sin decirlo está
mal escrito. Ahora `Paso` pide la primera posición, y
`poner_si_falta_primera` demuestra que es la que devuelve el código.

Controles negativos, cinco. Con "una posición donde está" en lugar de la
primera, la entrada no sale única. Sin pedir que dos mapas tengan la misma
cantidad de entradas, no alcanza con que coincidan los votos de cada
posición. Partiendo de dos estados distintos, `Deja` no da el mismo
resultado. Pidiendo que tampoco la posición devuelta tenga la raíz, la
búsqueda no cierra. Y si sumar y justificar se pisan en el borde de los dos
tercios, `paso_unico` no cierra.

`poner_si_falta_primera` depende sólo de los tres axiomas de Lean;
`paso_unico` y `corre_unico`, de seis; `deja_unico`, de diez; y
`acepta_deja`, de los trece de `process_attestations`.

**Lo que no está.** `Deja` sigue nombrando tres llamadas. De
`construir_mapa_de_votos` y de `serialize_justifications` hay descripción
exacta; de `construir_root_to_slot`, no. No dice que el bloque se acepte: dice
qué estado deja si se acepta. El mapa como diccionario está en la sección que
sigue.

### El mapa de votos, como diccionario

Las tres descripciones del mapa de votos —de dónde sale, qué le hace cada
attestation, qué se escribe a partir de él— hablaban de las dos listas
paralelas de este crate: raíces y listas de votos, por posición. La
especificación habla de un diccionario. Acá se dice lo mismo sobre el
diccionario.

`dic m k` son los votos de la raíz `k` en el mapa `m`, o nada si no está.

**Cada operación, sobre el diccionario.**

| Operación | Qué le hace al diccionario | Resultado |
|---|---|---|
| un voto que cuenta | el target queda con los votos que tenía, o `vc` en `false` si no tenía entrada, y los participantes sumados; las demás raíces, como estaban | `DIC.dic_voto` |
| justificar | la raíz del target sale; las demás quedan | `DIC.dic_sacada` |
| finalizar | quedan las raíces que cumplen `Queda`, con lo que tenían | `DIC.dic_finalizado` |

**El lazo, sobre el diccionario.** `PasoD` es `Paso` con el mapa como
diccionario: los mismos ocho casos, y el mapa aparece sólo como "los votos de
tal raíz". Sale una simplificación que con las listas no se veía: al
justificar, el diccionario que queda es el de antes sin la raíz del target.
Los votos sumados sólo cuentan para decidir si se llega a los dos tercios.

**Las dos puntas.**

```lean
def EscribeD (stL : tipos.State) (D : Dic) (vc : ℕ) (st' : tipos.State) : Prop :=
  st' = { stL with justifications_roots := st'.justifications_roots,
                   justifications_validators := st'.justifications_validators } ∧
  st'.justifications_roots.items.val.Pairwise ORD.MenorIgual ∧
  st'.justifications_roots.items.val.Nodup ∧
  (∀ r, r ∈ st'.justifications_roots.items.val ↔ D r ≠ none) ∧
  st'.justifications_validators.bits.val.length =
    st'.justifications_roots.items.val.length * vc ∧
  ∀ i r v, st'.justifications_roots.items.val[i]? = some r → D r = some v →
    ∀ k, k < vc →
      st'.justifications_validators.bits.val[i * vc + k]? =
        some (decide (v[k]? = some true))
```

| Resultado | Qué dice |
|---|---|
| `DIC.acepta_deja_dic` | **un bloque aceptado, de punta a punta sobre el diccionario**: de dónde parte, `CorreD`, y `EscribeD`; pide que las raíces pendientes no se repitan |
| `DIC.acepta_deja_dic_alcanzable` | lo mismo en todo estado alcanzable desde el génesis, sin esa hipótesis |
| `DIC.dic_inicial` | el diccionario del que parte el lazo tiene cada raíz pendiente con su tramo de la lista plana, y nada más |
| `DIC.serializa_dic` | lo que se escribe cumple `EscribeD`: las raíces que tienen entrada, en orden y sin repetir, y por cada una un tramo con sus votos |
| `DIC.paso_a_dic` | todo `Paso` sobre el mapa es un `PasoD` sobre su diccionario, y deja un mapa bien formado |
| `DIC.corre_a_dic` | lo mismo el lazo entero |

Cómo. Con las raíces sin repetir, los votos de una raíz son los de la
posición donde está. Sacar una raíz y finalizar son el mismo caso: quedarse
con una lista de posiciones. Dos invariantes se llevan a lo largo de `Paso`:
que el mapa no repite raíces y tiene una lista de votos por raíz, y que
ninguna lista pasa de `vc` votos, que es lo que la serialización necesita.

Controles negativos, cinco. Sin pedir que las raíces no se repitan, "los votos
de la posición donde está" no cierra. Afirmando que la raíz sacada queda, o
que una entrada nueva nace con los votos en `true`, tampoco. Sin la cota de
votos no cierra la serialización. Y si al justificar la raíz del target
quedara en el diccionario, no cierra el paso de `Paso` a `PasoD`.

`dic_voto`, `dic_sacada` y `dic_inicial` dependen sólo de los tres axiomas de
Lean; `dic_finalizado`, `paso_a_dic` y `corre_a_dic`, de seis;
`serializa_dic`, de siete; `acepta_deja_dic`, de los trece de
`process_attestations`; y el de los estados alcanzables, de los quince.

**Lo que no está.** `Queda` sigue dicho acá con el `HashMap` `root_to_slot`;
sin él, está en la sección que sigue. `PasoD` no está demostrado funcional por separado: lo es `Paso`, y `PasoD` se
obtiene de él. Y que `PasoD` sea lo que pide leanSpec sigue siendo por
lectura; lo que cambia es que ahora se leen dos cosas que hablan de lo mismo.

### Qué raíces sobreviven a una finalización, sin el `HashMap`

Qué raíces quedan en el mapa de votos después de finalizar estaba dicho con
`Queda`: una consulta al `HashMap` `root_to_slot`. Era lo único de la
descripción del lazo que nombraba una llamada. Acá se dice sobre el historial
del estado.

```lean
def QuedaPura (st : tipos.State) (fs : ℕ) (root : tipos.H256) : Prop :=
  ∃ s, st.latest_finalized.slot.val < s ∧ fs < s ∧
    st.historical_block_hashes.items.val[s]? = some root

theorem queda_pura (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (rts : MapaSlots) (h : stf.construir_root_to_slot st = ok rts)
    (fs : Std.U64) (root : tipos.H256) :
    Queda rts fs root ↔ QuedaPura st fs.val root
```

La raíz queda si aparece en el historial en un slot posterior al finalizado
del estado del que se armó el mapa, y posterior al slot que se finaliza.

| Resultado | Qué dice |
|---|---|
| `RTS.queda_pura` | `Queda`, dicho sobre el historial del estado |
| `RTS.construir_rts_exacta` | **qué tiene el mapa que arma `construir_root_to_slot`**: para cada raíz, el último slot posterior al finalizado donde aparece en el historial; y nada si no aparece |
| `RTS.hm_buscar_exacta` | `get` del `HashMap`, exacto: el valor del primer par con esa clave |
| `RTS.hm_poner_exacta` | `insert` del `HashMap`, exacto: la clave queda con el valor nuevo y las demás con lo que tenían |
| `RTS.acepta_deja_puro` | el bloque aceptado de **El mapa de votos, como diccionario**, sin nombrar ninguna llamada |
| `RTS.acepta_deja_puro_alcanzable` | lo mismo en todo estado alcanzable desde el génesis |

Cómo. El lazo recorre los slots en orden creciente, y el invariante dice, para
cada raíz, lo que el mapa tiene después de los slots recorridos. Como los
slots crecen, el que ya estaba es siempre menor que el nuevo: la rama "me
quedo con el viejo" del código no se toma nunca, y se cierra por
contradicción.

Controles negativos, cuatro. Afirmando que insertar deja igual también la
clave insertada, o que la consulta mira la lista al revés, las dos del
`HashMap` no cierran. Sin pedir que el slot sea posterior al finalizado,
`queda_pura` no cierra. Y con el primer slot en lugar del último, no cierra
el lazo.

`hm_buscar_exacta` y `hm_poner_exacta` dependen sólo de los tres axiomas de
Lean; `construir_rts_exacta` y `queda_pura`, de seis; `acepta_deja_puro`, de
los trece de `process_attestations`; y el de los estados alcanzables, de los
quince.

**Lo que no está.** El `HashMap` sigue apareciendo en el enunciado como
testigo: lo que se sabe de él es la única propiedad que se usa. Y todo esto es
sobre el modelo del `HashMap` como lista de pares, que es un supuesto escrito
a mano: que el `HashMap` de Rust se comporta así no está demostrado. Pide
`usize` de 64 bits.

### Un bloque aceptado, especificado sin estructuras de datos

Esto responde al primer hallazgo de la revisión: la brecha entre lo
demostrado y el Rust de producción, y el pedido de una interfaz abstracta
para mapas con un refinamiento demostrado. Lo responde hasta donde se puede
desde acá, y conviene decir primero dónde está ese límite.

La revisión nombra tres niveles. Entre ellos hay dos eslabones, y esta
sección agrega un tercero.

| Eslabón | En qué se apoya |
|---|---|
| Rust de producción ↔ Rust adaptado | en la comparación ejecutada (`mini-stf-diferencial`): mismos estados y bloques por las dos implementaciones. Es evidencia, no demostración |
| Rust adaptado ↔ definiciones en Lean | en hax, Charon y Aeneas. No se demuestra adentro de Lean; es confianza en las herramientas |
| definiciones en Lean ↔ especificación abstracta | en demostración: es lo que sigue |

El primer eslabón no lo puede cerrar un teorema nuestro: el código de
producción no está en Lean. Cuatro de sus funciones no se traducen, y por eso
se reescribieron. Lo que sí se puede es dejar una especificación que no
dependa de ninguna estructura de datos, y demostrar que determina el
resultado. Así cualquier implementación que la cumpla, con el `HashMap` de
producción o con lo que sea, deja el mismo estado que el crate adaptado.

```lean
def DejaA (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (st' : tipos.State) : Prop :=
  ∃ (vc : Std.Usize) (D0 DL : Dic) (stL : tipos.State),
    vc.val = state.validators.items.val.length ∧
    (∀ i r, state.justifications_roots.items.val[i]? = some r →
       D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
    (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
    CorreA state atts vc (state, D0, none) atts.items.val.length (stL, DL, none) ∧
    EscribeD stL DL vc.val st'

theorem acepta_dejaA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    DejaA state atts st' ∧ ∀ st'', DejaA state atts st'' → st'' = st'
```

`DejaA` no nombra el mapa de votos del crate ni el `HashMap` de la biblioteca
estándar. El mapa de votos es una función de raíces a votos. `CorreA` es el
lazo de attestations dicho así, y qué raíces sobreviven a una finalización se
dice sobre el historial del estado.

| Resultado | Qué dice |
|---|---|
| `ABS.acepta_dejaA` | **el crate cumple la especificación, y la especificación deja un único estado** |
| `ABS.acepta_dejaA_alcanzable` | lo mismo en todo estado alcanzable, sin hipótesis sobre las raíces |
| `ABS.dejaA_unico` | **la especificación determina el estado: a lo sumo uno la cumple** |
| `ABS.pasoA_unico` | lo que deja una attestation está determinado |
| `ABS.correA_unico` | lo que deja el lazo está determinado |
| `ABS.escribeD_unico` | dado el diccionario con que se sale del lazo, lo que se escribe es uno solo |
| `ABS.pasoD_a_abstracto` | la descripción que todavía tenía un `HashMap` de testigo cumple la que no lo tiene |

Los cuatro resultados de unicidad dependen sólo de los tres axiomas de Lean:
no pasan por ninguna declaración del `HashMap`.

Controles negativos, seis. Con otro diccionario, lo que se escribe no es lo
mismo. Con otros bits de participación, el paso no deja lo mismo. Corriendo
una attestation más, el lazo no deja lo mismo. Con otra lista de
attestations, la especificación no da el mismo estado. Sin pedir que las
raíces pendientes no se repitan, o sin la propiedad que reemplaza al
`HashMap`, las demostraciones no salen.

**El rechazo, también.** Lo anterior especifica el bloque aceptado. `HaceA`
especifica la función entera: todo lo que puede devolver y el estado que deja,
acepte o rechace.

```lean
theorem process_attestations_haceA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    HaceA state atts res st' ∧
    ∀ res'' st'', HaceA state atts res'' st'' → res'' = res ∧ st'' = st'
```

`HaceA` tiene cinco ramas, en el orden en que la función chequea. Cuatro son
los rechazos previos al lazo, cada uno con su condición exacta y su error, y
dejan el estado como estaba. La quinta es el lazo: si una attestation anota un
error, se devuelve ese error con el estado como quedó en ese punto; si ninguna
lo anota, se escribe. La cantidad de datos distintos del bloque está dicha
como el largo de cualquier lista sin repetidos con esos datos.

| Resultado | Qué dice |
|---|---|
| `ABS.process_attestations_haceA` | **el crate cumple la especificación entera, y la especificación deja un único resultado y un único estado** |
| `ABS.process_attestations_haceA_alcanzable` | lo mismo en todo estado alcanzable |
| `ABS.cumple_haceA` | el crate cumple la especificación, acepte o rechace |
| `ABS.haceA_unico` | la especificación determina el resultado y el estado |

Cualquier otra implementación que la cumpla acepta y rechaza lo mismo, con el
mismo error, y deja el mismo estado, también cuando rechaza a mitad de camino.
`haceA_unico` depende sólo de los tres axiomas de Lean.

Controles negativos, cinco. Decir que el estado que queda es siempre el de
antes no sale: un rechazo dentro del lazo deja el estado modificado. Con otra
lista de attestations, la especificación no da lo mismo. Sin pedir que las
raíces pendientes no se repitan, o diciendo que el crate siempre acepta, que
la cumple no sale. Y la unicidad no sale si se afirma con el estado de antes.

**Lo que no está, y de quién depende.**

- Que el código de producción cumple `DejaA`. Haría falta ese código en una
  forma que se pueda traducir.
- "Para todo hash". Las funciones de la STF no reciben el hash como
  argumento, así que en Lean no hay sobre qué cuantificar; acá el hash es
  opaco y ningún teorema usa su valor. Enunciarlo pide cambiar el Rust.
- Las listas SSZ. Los teoremas hablan de las listas que hay adentro, no de
  la representación; de la serialización y la merkleización reales no dicen
  nada.
- Los modelos escritos a mano de la biblioteca estándar (`HashMap`, `isqrt`,
  `mem::take`, `bool::then`, la comparación de arreglos). Son definiciones
  nuestras de lo que hace la std; que la std real se comporta así no está
  demostrado.
- Una especificación así para la transición entera no estaba cuando se
  escribió esta sección. Ahora está, en **La transición entera, especificada
  sin estructuras de datos**.

### El puente contra el modelo en Lean de la especificación

Todo lo anterior dice qué hace el código. Que eso sea lo que pide leanSpec era
por lectura. Acá empieza la comparación contra un objeto formal: el modelo en
Lean de leanSpec que mantiene NyxFoundation,
[`formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec), el
mismo del catálogo de proposiciones.

**Cómo entra.** Como dependencia del proyecto Lean, fijada al commit
`ba72845`, que es el que cita la revisión de ustedes. Se importa tal cual: no
se copia ni se toca. Ese proyecto no tiene dependencias, y aunque declara
Lean 4.29.1 compila sin cambios con el 4.31.0 de este paquete. No tiene
licencia, y por eso no hay código suyo en este repositorio: `regenerar.sh` lo
baja. Los teoremas del puente van en un archivo aparte,
`teoremas/ContraLeanSpec.lean`.

**El primer tramo.** `aSlot` y `aRaiz` llevan un slot y una raíz de este crate
a los del modelo.

```lean
theorem consulta_modelo (bits : List Bool) (f t : Std.U64) :
    LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified bits.toArray (aSlot f) (aSlot t) =
      if t.val ≤ f.val then .ok true
      else match bits[t.val - f.val - 1]? with
        | some b => .ok b
        | none => .error (.justifiedSlotOutOfRange (aSlot f) (aSlot t))
```

| Resultado | Qué dice |
|---|---|
| `MOD.consulta_modelo` | la consulta a la ventana de slots justificados del modelo, sobre la misma lista de bits que tiene el crate |
| `MOD.indice_modelo` | el índice de un slot en esa ventana es, en el modelo, el mismo número que usa el crate |
| `MOD.justificado_modelo` | la consulta del modelo responde `true` exactamente cuando el slot está `Justificado` |
| `MOD.sin_justificar_modelo` | responde `false` exactamente cuando está `SinJustificar` |
| `MOD.fuera_modelo` | y da error exactamente cuando está `FueraDeLaVentana` |
| `MOD.aRaiz_inj` | raíces distintas del crate son distintas en el modelo |
| `MOD.aRaiz_beq` | la igualdad de raíces del modelo es la del crate |

`Justificado`, `SinJustificar` y `FueraDeLaVentana` son las condiciones de
**Qué devuelven tres funciones, exacto**: deciden las dos primeras guardas de
`is_valid_vote`. Con esto, esas dos guardas del código y las del modelo
responden lo mismo sobre el mismo estado.

Controles negativos, tres. Con el índice corrido un lugar, la consulta no
cierra. Afirmando que responde `false` cuando el slot está justificado,
tampoco. Y con una traducción de raíces que pierde bits, no se puede demostrar
que raíces distintas siguen distintas.

Los siete dependen sólo de axiomas de Lean: `indice_modelo` y
`consulta_modelo` de dos, los otros cinco de los tres.

**El segundo tramo: las cinco guardas.** Las otras tres guardas de
`is_valid_vote`, y las cinco juntas contra `processAttestation` del modelo.

```lean
theorem voto_cuenta_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData) (acc) (hist) (att) (vc) (rootSlot)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d) :
    LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att =
      cola vc rootSlot acc att
```

`Enlazado` dice que el acumulador del modelo, su historial y su attestation
hablan del mismo estado y del mismo voto que el crate. `cola` es el final de
`processAttestation`: lo que el modelo hace con un voto que ya pasó las
guardas.

| Resultado | Qué dice |
|---|---|
| `MOD.voto_cuenta_modelo` | con `VotoCuenta`, el modelo pasa las cinco guardas y sigue con lo mismo que haría con ese voto |
| `MOD.voto_descartado_modelo` | si el crate descarta el voto, el modelo deja el acumulador como estaba |
| `MOD.voto_invalida_modelo` | si el voto invalida el bloque para el crate, el modelo también lo rechaza |
| `MOD.coincide_modelo` | `liesOnChain` del modelo responde `true` exactamente cuando el voto coincide con el historial |
| `MOD.regla_modelo` | la regla de justificabilidad del modelo es la del crate, por debajo de `2^62` |
| `MOD.aRaiz_zero` | la raíz cero del crate es la del modelo |

**Dos hipótesis, y una de ellas es una diferencia real.** `usize` de 64 bits:
el crate leía el historial con el slot convertido sin chequear (con el parche
la conversión está chequeada, y la hipótesis quedó puesta). Y la distancia
entre el target y el finalizado menor que `2^62`: de ahí para arriba el crate
no acepta los números prónicos, porque `4·δ + 1` desborda, y el modelo sí. Es
la diferencia que ya contaba **Qué devuelven tres funciones, exacto**; acá
aparece como la hipótesis sin la cual la regla del modelo y la del crate no
coinciden.

Controles negativos, tres más. Sin la cota de `2^62`, `regla_modelo` no
cierra. Leyendo el historial un lugar más adelante, tampoco la coincidencia.
Y sin pedir que el voto no invalide el bloque, no se puede concluir que el
modelo lo descarta.

Estos seis dependen sólo de axiomas de Lean: `regla_modelo` de dos, los otros
de los tres.

**El tercer tramo: del voto que cuenta a los dos tercios.** Lo que el modelo
hace con un voto que ya pasó las guardas, hasta decidir si se llega a los dos
tercios, contra tres de los ocho casos de `PasoD`.

```lean
def Rep (D : Dic) (js : List (LeanSpec.Root × Array Bool)) : Prop :=
  (js.map (·.1)).Nodup ∧
  (∀ p ∈ js, ∃ r v, p = (aRaiz r, List.toArray v) ∧ D r = some v) ∧
  (∀ r v, D r = some v → (aRaiz r, List.toArray v) ∈ js)
```

`Rep D js` dice que la lista de pares del modelo representa a nuestro
diccionario: no repite raíces, cada par es una entrada, y cada entrada está.

| Resultado | Qué dice |
|---|---|
| `MOD.paso_suma_modelo` | en el caso `suma`, el modelo acepta el voto, no toca más que su diccionario, y ese diccionario pasa a representar al nuestro después del voto |
| `MOD.paso_sin_participantes_modelo` | en el caso `sin_participantes`, el modelo rechaza el bloque |
| `MOD.paso_bit_fuera_modelo` | en el caso `bit_fuera`, el modelo rechaza el bloque |
| `MOD.rep_buscar` | consultar el diccionario del modelo es consultar el nuestro |
| `MOD.rep_insertar` | poner una entrada en el del modelo es cambiar esa raíz en el nuestro |
| `MOD.sumar_modelo` | sumar los participantes, en el modelo, es `agregar` |
| `MOD.contar_modelo` | el conteo de votos del modelo es la cantidad de votos en `true` |

Controles negativos, cuatro más. Afirmando que sumar deja los votos como
estaban, o que insertar no cambia el diccionario, no cierran. Con el umbral de
los dos tercios al revés, el caso `suma` no cierra. Y con el error del caso
`sin_participantes` puesto en el de `bit_fuera`, tampoco.

Estos siete dependen sólo de axiomas de Lean: `contar_modelo` de dos, los
otros de los tres.

**El cuarto tramo: justificar sin finalizar, y el empate.** El caso
`justifica` de `PasoD`: se llega a los dos tercios, el target queda justificado
y su raíz sale del diccionario.

```lean
def Acum (st : tipos.State) (D : Dic) (acc : LeanSpec.Forks.Lstar.State.JFAcc) : Prop :=
  acc.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  acc.latestFinalized = aCheckpoint st.latest_finalized ∧
  acc.latestJustified = aCheckpoint st.latest_justified ∧
  Rep D acc.justifications
```

`Acum st D acc` dice que el acumulador del modelo corresponde al estado y al
diccionario del crate.

| Resultado | Qué dice |
|---|---|
| `MOD.paso_justifica_modelo` | en el caso `justifica`, el modelo acepta el voto y deja un acumulador que corresponde al estado y al diccionario que deja el crate, **si no hay empate de slots** |
| `MOD.justificar_modelo` | lo mismo, sobre `applyJustification` del modelo |
| `MOD.sin_empate` | si el justificado vigente está marcado como justificado, un voto que cuenta no puede tener el target en su mismo slot |
| `MOD.sin_justificable_modelo` | "no hay slot justificable entre el source y el target" del modelo es lo que dice el crate, por debajo de `2^62` |
| `MOD.rep_borrar` | sacar una raíz del diccionario del modelo es sacarla del nuestro |

**El empate era una diferencia real, y el parche la cerró.** El modelo se queda
con el target sólo si su slot es mayor que el del justificado vigente. El
código de ustedes se lo quedaba también con los dos slots iguales, y por eso el
enunciado lleva la hipótesis de que no haya empate. Ahora las dos comparaciones
son la misma y la hipótesis ya no debería hacer falta; sigue escrita porque no
rehicimos el enunciado sin ella. En un estado alcanzable no cuesta nada: ahí no
hay empate, que es **En un estado alcanzable no hay empate de slots**, más
abajo.

Controles negativos, cuatro más, de antes del parche. Sin la hipótesis del
empate, `justificar_modelo` no cerraba, y fallaba justo en el caso de slots
iguales. Sin la cota de `2^62` no cierra la condición de finalización. Afirmando
que sacar una raíz no cambia el diccionario, tampoco. Y sin pedir que el
justificado vigente esté marcado, no se puede excluir el empate.

Estos cinco dependen sólo de axiomas de Lean: `sin_justificable_modelo` de dos,
los otros de los tres.

**El quinto tramo: finalizar, y los ocho casos juntos.** El caso `finaliza`
era el último. Con él, una attestation queda cubierta entera.

```lean
theorem paso_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (h : PasoD rts vc d bits (st, D, none) (st', D', f'))
    (acc) (att) (rootSlot)
    (hacc : Acum st D acc) (hd : att.data = aDatos d)
    (hb : att.aggregationBits = bits.toArray)
    (hrs : Raices rootSlot rts)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hj : JB.JustBien st) :
    (f' = none → ∃ acc', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .ok acc' ∧
        Acum st' D' acc') ∧
    (∀ e, f' = some e → ∃ e', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .error e')
```

Si el paso del crate no anota error, `processAttestation` del modelo acepta y
deja un acumulador que corresponde a lo que deja el crate. Si anota un error,
el modelo rechaza.

| Resultado | Qué dice |
|---|---|
| `MOD.paso_modelo` | **una attestation, en el crate y en el modelo: los ocho casos de `PasoD`** |
| `MOD.paso_finaliza_modelo` | en el caso `finaliza`, el modelo deja el source finalizado, la ventana corrida y el diccionario filtrado, igual que el crate |
| `MOD.finalizar_modelo` | lo mismo, sobre `applyJustification` del modelo |
| `MOD.queda_modelo` | el criterio con que el modelo deja una raíz tras finalizar es `QuedaPura`: aparece en el historial después del finalizado del estado inicial y del slot que se finaliza |
| `MOD.rootToSlot_exacta` | `rootToSlot` del modelo da el último slot desde una posición donde la raíz aparece en el historial, o nada |
| `MOD.rep_filtrar` | quedarse con las entradas del diccionario del modelo que cumplen un criterio es quedarse con las del nuestro |

`paso_modelo` lleva tres hipótesis. `usize` de 64 bits. La distancia del target
al finalizado menor que `2^62`. Y `JB.JustBien`, que excluye el empate y vale
en todo estado alcanzable. `Raices` dice que la función `rootSlot` del modelo y
el mapa de raíces a slots del crate deciden lo mismo; `queda_modelo` y **Qué
raíces sobreviven a una finalización, sin el `HashMap`** lo dan.

Controles negativos, cuatro más. Sin la hipótesis del empate no cierra
finalizar. Sin pedir que el slot sea posterior al finalizado del estado
inicial, `queda_modelo` no cierra. Afirmando que filtrar no cambia el
diccionario, tampoco. Y sin `JustBien`, no cierra `paso_modelo`.

`rootToSlot_exacta`, `queda_modelo` y `rep_filtrar` dependen sólo de los tres
axiomas de Lean; los otros tres, de seis.

**El sexto tramo: el lazo entero.** `paso_modelo` compara una attestation.
`corre_modelo` lo encadena sobre todas las del bloque, contra el `foldlM` del
modelo.

```lean
theorem corre_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (h : Corre atts vc rts s0 n s) (acc0) (rootSlot)
    (hn : n ≤ atts.items.val.length) (hf0 : s0.2.2 = none)
    (hb0 : Bien s0.2.1) (hacc : Acum s0.1 (dic s0.2.1) acc0)
    (hrs : Raices rootSlot rts) (hj : JB.JustBien s0.1)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62) :
    s.1.historical_block_hashes = s0.1.historical_block_hashes ∧
    Bien s.2.1 ∧ JB.JustBien s.1 ∧
    (s.2.2 = none → ∃ acc,
       ((aAtts atts).take n).foldlM
         (LeanSpec.Forks.Lstar.State.processAttestation vc.val
           (aHist s0.1.historical_block_hashes.items.val) rootSlot) acc0 = .ok acc ∧
       Acum s.1 (dic s.2.1) acc) ∧
    (∀ e, s.2.2 = some e → ∃ e', ... = .error e')
```

Correr las primeras `n` attestations en el crate y plegar `processAttestation`
del modelo sobre las mismas dan lo mismo. Si el crate no anotó error, el
modelo acepta y su acumulador corresponde al estado y al diccionario del
crate. Si anotó un error, el modelo rechaza.

| Resultado | Qué dice |
|---|---|
| `MOD.corre_modelo` | **el lazo de attestations del crate y el `foldlM` del modelo dan lo mismo** |
| `MOD.att_en` | lo que el crate lee de la attestation `i`, sus datos y sus bits de participación, es lo que tiene la del modelo |
| `MOD.paso_historial` | una attestation no toca el historial de hashes; el modelo usa uno solo para todo el lazo |

La hipótesis de `2^62` se simplifica acá: alcanza con pedir que los slots de
los targets del bloque sean menores que `2^62`, porque la distancia al
finalizado no pasa del slot. Con un error ya anotado el crate no hace nada, y
el `foldlM` del modelo ya había cortado: los dos cortan igual.

Controles negativos, cuatro más. Sin la cota sobre los targets, o sin
`JustBien`, el lazo no cierra. Tomando los bits de la attestation siguiente,
tampoco lo que el crate lee. Y afirmando que tras un error el plegado sigue con
la attestation, no cierra el lema del corte.

`att_en` depende sólo de los tres axiomas de Lean; los otros dos, de seis.

**El séptimo tramo: la primera punta.** Lo que el modelo hace antes del lazo:
cuatro guardas, y armar el acumulador con que arranca.

```lean
def Corresponde (st : tipos.State) (s : LeanSpec.Forks.Lstar.State) : Prop :=
  s.validators.size = st.validators.items.val.length ∧
  s.historicalBlockHashes = aHist st.historical_block_hashes.items.val ∧
  s.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  s.latestJustified = aCheckpoint st.latest_justified ∧
  s.latestFinalized = aCheckpoint st.latest_finalized ∧
  s.justificationsRoots = aHist st.justifications_roots.items.val ∧
  s.justificationsValidators = st.justifications_validators.bits.val.toArray
```

`Corresponde` dice que el estado del modelo corresponde al del crate en lo que
mira `process_attestations`.

| Resultado | Qué dice |
|---|---|
| `MOD.arranque_modelo` | **si el crate pasa sus cuatro guardas previas al lazo, el modelo pasa las suyas**, el acumulador con que arranca corresponde al estado y al diccionario del crate, y lo que calcula es plegar las attestations desde ahí y cerrar |
| `MOD.distintos_modelo` | la cantidad de datos distintos que cuenta el modelo es la que cuenta el crate |
| `MOD.rep_inicial` | el diccionario con que arranca el modelo representa al que arma el crate desde el estado |
| `MOD.tramo_modelo` | el tramo de votos que el modelo saca de la lista plana para cada raíz es el del crate |
| `MOD.aDatos_beq` | la igualdad de datos de attestation del modelo, sobre los datos traducidos, es la del crate |

El modelo cuenta los datos distintos con `eraseDups`, y sus datos de
attestation sólo tienen una igualdad booleana derivada, sin las propiedades
que usan los lemas de la biblioteca. Hubo que demostrarlas para lo que sale de
la traducción.

Controles negativos, cinco más. Contando con repetidos, la cuenta no coincide.
Con el tramo de la raíz siguiente, tampoco. Sin pedir que las raíces
pendientes no se repitan, el diccionario inicial no representa al nuestro. Sin
pedir que no haya una raíz en cero, o permitiendo nueve datos distintos, el
modelo no pasa sus guardas.

`arranque_modelo` depende de seis axiomas; los otros cuatro, sólo de los tres
de Lean.

**El octavo tramo: la segunda punta.** Lo que el modelo hace después del lazo:
ordenar las raíces de su diccionario y empaquetar los votos en la lista plana.

```lean
theorem cierre_modelo (stL st' : tipos.State) (D : Dic) (vc : ℕ)
    (s : LeanSpec.Forks.Lstar.State) (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (hval : s.validators.size = stL.validators.items.val.length)
    (hhist : s.historicalBlockHashes = aHist stL.historical_block_hashes.items.val)
    (hacc : Acum stL D acc) (hesc : EscribeD stL D vc st')
    (hex : ∀ r v, D r = some v → v.length = vc) :
    Corresponde st' (cierre s acc)
```

`stL` y `D` son el estado y el diccionario con que el crate sale del lazo;
`st'` es lo que escribe `serialize_justifications`.

| Resultado | Qué dice |
|---|---|
| `MOD.cierre_modelo` | **si el acumulador del modelo corresponde al estado y al diccionario con que el crate sale del lazo, el estado que escribe el modelo corresponde al que escribe el crate** |
| `MOD.lexLe_modelo` | el orden con que el modelo ordena las raíces, sobre raíces traducidas, es el orden con que las ordena el crate |
| `MOD.ordenadas_modelo` | el `mergeSort` del modelo sobre las raíces de su diccionario da la lista de raíces que escribe el crate |
| `MOD.empaquetar_modelo` | pegar los votos de cada raíz en ese orden da la lista plana que escribe el crate |
| `MOD.exacto_inicial` | el mapa que el crate arma desde el estado tiene, por raíz, exactamente tantos votos como validadores |
| `MOD.corre_exacto` | el lazo entero conserva eso |
| `MOD.corre_validadores` | el lazo no toca los validadores |

No se compara un algoritmo de ordenamiento con el otro. Los dos resultados
están ordenados, no repiten y tienen las mismas raíces, y una lista así es
única. Para eso hubo que demostrar que el orden del modelo es transitivo,
total y antisimétrico sobre toda raíz del modelo, no sólo sobre las
traducidas.

El largo exacto de las listas de votos es un hecho nuevo sobre el crate. Hasta
acá estaba sólo la cota, que alcanzaba para serializar. El modelo pega las
listas como vienen, sin rellenar, y con la cota sola el empaquetado no
coincide.

Controles negativos, seis más. Con el orden al revés, `lexLe_modelo` no sale.
Sin pedir que las raíces escritas no se repitan, el ordenamiento no coincide.
Con un voto de más por lista, el largo inicial no sale. Decir que el lazo no
toca la ventana de justificados, en vez de los validadores, falla en el caso
que justifica. Y con la cota en lugar del largo exacto no salen ni el
empaquetado ni el cierre.

`corre_exacto` y `corre_validadores` dependen de seis axiomas; los otros
cinco, sólo de los tres de Lean.

**El noveno tramo: la función entera.** Junta el arranque, el lazo y el
cierre.

```lean
theorem process_attestations_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hco : Corresponde st s)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (h : stf.process_attestations st atts = ok (res, st')) :
    (res = .Ok () → ∃ s',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s' ∧
       Corresponde st' s') ∧
    (∀ e, res = .Err e → ∃ e',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .error e')
```

| Resultado | Qué dice |
|---|---|
| `MOD.process_attestations_modelo` | **sobre estados que se corresponden, lo que hace el crate con las attestations de un bloque es lo que hace el modelo**: si lo acepta, el modelo lo acepta y los estados que quedan se corresponden; si lo rechaza, el modelo lo rechaza |
| `MOD.acepta_modelo` | la primera mitad sola |
| `MOD.rechaza_modelo` | la segunda mitad sola |
| `MOD.modelo_acepta` | **la vuelta**: si el modelo acepta y el crate devuelve, el crate acepta, y deja un estado que corresponde al del modelo |
| `MOD.process_attestations_modelo_alcanzable` | lo mismo sobre un estado alcanzable, donde las dos hipótesis sobre el estado valen solas |

El rechazo cubre los cinco lugares donde el crate puede rechazar: sus cuatro
guardas previas, cada una contra la del modelo, y un voto dentro del lazo.

`modelo_acepta` es el paso hacia lo que pide la revisión. No hizo falta una
demostración aparte: sale de las dos mitades, porque el crate no puede
rechazar algo que el modelo acepta.

Quedan tres hipótesis, las tres conocidas. `usize` de 64 bits. Los targets del
bloque con slot menor que `2^62`: por encima, la regla de justificabilidad del
crate y la del modelo difieren de verdad. Y dos sobre el estado —las raíces
pendientes no se repiten, y el justificado vigente está marcado en la
ventana—, que valen en todo estado alcanzable.

Controles negativos, seis más. Sin cualquiera de las tres hipótesis —las
raíces sin repetir, el justificado marcado, la cota de `2^62`— la
demostración no sale. Tampoco si se dice que el estado que queda corresponde
al de antes, ni si se dice que ante un rechazo del crate el modelo acepta, ni
si lo que el modelo acepta es otro bloque.

Los cuatro primeros dependen de trece axiomas: los tres de Lean, seis
nativos y cuatro declaraciones. El del estado alcanzable, de quince.

**El décimo tramo: lo que el modelo acepta, el crate lo acepta.** Junta el
tramo anterior con el teorema de ausencia de pánico.

```lean
theorem modelo_acepta_crate_acepta_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s s' : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable st)
    (hco : Corresponde st s)
    (hatts : atts.items.val.length ≤ 4096)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (hm : LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s') :
    ∃ st', stf.process_attestations st atts = ok (.Ok (), st') ∧ Corresponde st' s'
```

| Resultado | Qué dice |
|---|---|
| `MOD.modelo_acepta_crate_acepta` | **si el modelo de la especificación acepta las attestations de un bloque, el crate las acepta, y deja un estado que corresponde al que deja el modelo** |
| `MOD.acepta_sii_modelo` | **el crate acepta exactamente lo que acepta el modelo** |
| `MOD.modelo_acepta_crate_acepta_alcanzable` | lo primero sobre un estado alcanzable, sin hipótesis sobre el estado |
| `MOD.acepta_sii_modelo_alcanzable` | lo segundo sobre un estado alcanzable |

Es la forma del enunciado que pide la revisión —"si el bloque cumple las
condiciones de validez de la especificación, la transición lo acepta y produce
exactamente el estado especificado"—, para esta función. El tramo anterior
pedía además que el crate devolviera. Acá eso sale del teorema que dice que
`process_attestations` devuelve siempre, bajo los invariantes del estado.

En la versión sobre un estado alcanzable quedan tres hipótesis: `usize` de 64
bits, que el bloque no traiga más de 4096 attestations, y que los targets
tengan slot menor que `2^62`.

Controles negativos, seis más. Sin la cota de 4096 attestations o sin el
invariante de la ventana, no se puede afirmar que el crate devuelve. Sin la
hipótesis de que el modelo acepta, o sin la cota de `2^62`, tampoco sale. Y no
sale si el estado que queda se dice que corresponde al del modelo de antes, ni
si la equivalencia se enuncia con el modelo mirando otro bloque.

Los dos primeros dependen de trece axiomas; los dos sobre un estado
alcanzable, de quince.

**El undécimo tramo: el header.** La otra mitad de `process_block`.

```lean
theorem header_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (h : stf.process_block_header st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.processBlockHeader s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s'
```

`CorrespondeH` es `Corresponde` más lo que mira el header: el slot del estado
y el slot del último header. `aBloque` es el bloque del crate como bloque del
modelo.

| Resultado | Qué dice |
|---|---|
| `MOD.header_modelo` | **si el crate acepta el header del bloque, el modelo lo acepta, y los estados que quedan se corresponden** |
| `MOD.extender_modelo` | extender la ventana de justificados en el modelo es extenderla en el crate |
| `MOD.anclado_checkpoints` | el anclaje de los dos checkpoints en el primer bloque es el mismo |

Va en una sola dirección, y la otra es falsa. El modelo no calcula ningún
hash, así que su header no chequea que la raíz del padre que trae el bloque
sea la del último header del estado; tampoco tiene el límite de capacidad del
historial. Acepta headers que el crate rechaza. Lo que queda demostrado es
que el crate es por lo menos tan estricto como el modelo, y que cuando acepta
deja lo mismo.

Había una diferencia más entre el código y el modelo, en el anclaje, y el
parche la cerró. En el primer bloque el crate les cambiaba la raíz a los dos
checkpoints y les dejaba el slot; el modelo les pone el slot en 0. Ahora hacen
lo mismo. La hipótesis `AnclaBien` —antes del primer bloque los dos estaban en
el slot 0, la condición que el modelo llama `AnchorWF`— era lo que los hacía
coincidir, y sigue escrita en estos enunciados aunque ya no se usa para eso.

Controles negativos, cinco más, de antes del parche. Sin `AnclaBien` no salía ni
el anclaje ni el header. Tampoco si se dice que el estado que queda corresponde
al de antes, si se extiende la ventana con los dos slots al revés, o si se dice
que extenderla la deja igual.

`header_modelo` depende de seis axiomas; `extender_modelo`, de cinco;
`anclado_checkpoints`, de los tres de Lean.

**El duodécimo tramo: la transición entera.** Junta `process_slots`, el header
y las attestations.

```lean
theorem transicion_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (hnd : st.justifications_roots.items.val.Nodup) (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s'
```

| Resultado | Qué dice |
|---|---|
| `MOD.transicion_modelo` | **si el crate acepta el bloque, el modelo de la especificación lo acepta, y los estados que quedan se corresponden** |
| `MOD.transicion_modelo_alcanzable` | lo mismo sobre un estado alcanzable |
| `MOD.bloque_modelo` | lo mismo para `process_block` |
| `MOD.slots_modelo` | `process_slots` contra el modelo |
| `MOD.state_transition_acepta` | en el crate, una transición aceptada es `process_slots`, el header y las attestations, cada uno aceptando, uno atrás del otro; el chequeo de la raíz del estado no toca el estado |
| `MOD.process_block_acepta` | lo mismo para `process_block` |
| `MOD.atts_no_toca` | un bloque que `process_attestations` acepta deja el slot y el último header como estaban |

Es un refinamiento, en una dirección. Todo lo que el crate acepta es una
transición válida del modelo, con el mismo resultado. La otra dirección es
falsa, por lo dicho en el tramo anterior: el modelo acepta bloques que el
crate rechaza por la raíz del padre, por la raíz del estado o por la
capacidad del historial.

La correspondencia que queda al final es la misma que se pide al principio.
El enunciado se puede aplicar bloque tras bloque.

En el modelo `processSlots` sólo cambia el slot. En el crate además guarda la
raíz del estado en el último header, que la correspondencia no mira.

Controles negativos, siete más. Sin `AnclaBien`, sin el justificado marcado o
sin la cota de `2^62`, la demostración no sale. Tampoco si el estado que queda
se dice que corresponde al de antes; si se dice que `process_slots` deja el
modelo como estaba; si la descomposición se afirma para una transición que
puede haber rechazado; o si se dice que las attestations no tocan el
justificado.

`slots_modelo` depende de los tres axiomas de Lean; `atts_no_toca`, de
trece; los otros cinco, de quince.

**El decimotercer tramo: `AnclaBien` en todo estado alcanzable.** Cierra la
hipótesis que le quedaba al tramo anterior. Es un hecho del crate solo.

```lean
theorem transicion_modelo_desde_genesis (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (halc : GEN.Alcanzable st)
    (hco : CorrespondeH st s)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s'
```

| Resultado | Qué dice |
|---|---|
| `MOD.transicion_modelo_desde_genesis` | **la transición entera contra el modelo, sobre un estado alcanzable, sin hipótesis sobre el estado** |
| `MOD.alcanzable_ancla` | **en todo estado alcanzable, si el último header está en el slot 0, los dos checkpoints están en el slot 0** |
| `MOD.transicion_ancla` | la transición de un bloque conserva eso, acepte el bloque o lo rechace |
| `MOD.header_ancla` | el header lo conserva, acepte o rechace; y si acepta, el último header queda en un slot mayor que 0 |
| `MOD.state_transition_hizo` | qué estado deja `state_transition`, acepte o rechace: el de `process_slots`, o el de `process_block` corrido después |
| `MOD.process_block_hizo` | qué estado deja `process_block`, acepte o rechace: el del header, o el de las attestations si el header aceptó |

No es inmediato. Las attestations, solas, no conservan la condición: con el
último header en el slot 0 pueden justificar un slot mayor. Dentro de
`process_block` corren después de un header aceptado, que deja el último
header en el slot del bloque, mayor que 0; las attestations no tocan el
header, así que la condición queda vacía. Y un header rechazado no mueve los
slots de los checkpoints.

En la versión sobre un estado alcanzable quedan dos hipótesis: `usize` de 64
bits, y los targets del bloque con slot menor que `2^62`.

Controles negativos, seis más. Decir que el header deja siempre el último
header en un slot mayor que 0, también cuando rechaza, no sale. Sin partir de
`AnclaBien` la transición no la da. Decir que en todo estado alcanzable los
dos checkpoints están en el slot 0, sin la condición sobre el header, no
sale. Tampoco si se dice que `process_block` deja o el estado de antes o el de
las attestations; si se dice que `state_transition` siempre deja el estado de
`process_block`; o si el teorema final se enuncia sin pedir que el estado sea
alcanzable.

`header_ancla` depende de seis axiomas; los otros cinco, de quince.

**El último tramo: desde el génesis.** El enunciado deja de partir de dos
estados que ya se corresponden.

```lean
theorem desde_genesis_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) (st0 st' : tipos.State)
    (vsm : LeanSpec.Forks.Lstar.Validators) (blks : List tipos.Block)
    (hvs : vsm.size = vs.val.length)
    (hg : tipos.State.from_genesis t vs = ok st0)
    (hac : Acepta st0 blks st')
    (hcota : ∀ blk ∈ blks, ∀ d ∈ DAT.datosDe blk.body.attestations,
      d.target.slot.val < 2 ^ 62) :
    ∃ s', (blks.map aBloque).foldlM LeanSpec.Forks.Lstar.State.transition
        (LeanSpec.Forks.Lstar.State.generateGenesis (UInt64.ofNat t.val) vsm) = .ok s' ∧
      CorrespondeH st' s'
```

`Acepta st blks st'` dice que el crate acepta los bloques de la lista, uno
atrás del otro, y queda en `st'`.

| Resultado | Qué dice |
|---|---|
| `MOD.desde_genesis_modelo` | **toda secuencia de bloques que el crate acepta desde el génesis, el modelo la acepta desde el suyo, y los estados finales se corresponden** |
| `MOD.secuencia_modelo` | lo mismo desde cualquier estado alcanzable |
| `MOD.genesis_modelo` | el génesis del crate corresponde al del modelo |

En la primera versión de este tramo quedaba una hipótesis: que la raíz del
checkpoint con que arranca el crate es la raíz cero. Ya está demostrada, y el
enunciado de arriba no la pide.

| Resultado | Qué dice |
|---|---|
| `GZ.genesis_raiz` | **en el estado de génesis, el justificado y el finalizado tienen la raíz cero** |
| `GZ.checkpoint_default_cero` | el checkpoint por defecto tiene la raíz cero y el slot 0 |
| `GZ.h256_default_cero` | lo que da `H256::default()`, traducido, es `H256::ZERO` |

La descripción del génesis que tenía el paquete decía el slot y no la raíz. La
raíz sale del arreglo por defecto de 32 bytes, que en la traducción arma la
biblioteca de hax llamando 32 veces a una clausura. Evaluarlo no termina, y la
especificación que trae la biblioteca para esa función tampoco termina de
aplicarse. Lo que sale es una inducción sobre la cantidad de elementos: con
esa clausura, la función auxiliar da `n` ceros, y se la usa con `n` igual a 32
sin desplegarla.

Controles negativos, cinco más. Sin la raíz cero o sin pedir la misma cantidad de
validadores, el génesis no corresponde. Sin pedir que el estado de partida sea
alcanzable, la secuencia no sale. Tampoco con los bloques en el orden inverso,
ni diciendo que el estado final del modelo corresponde al génesis.

`genesis_modelo` depende de cuatro axiomas; los otros dos, de quince.

El puente termina acá. Responde al hallazgo 4 de la revisión hasta donde el
modelo llega: para `process_attestations`, lo que la especificación acepta el
crate lo acepta; para la transición entera, lo que el crate acepta es una
transición de la especificación.

**Lo que no está.** `Corresponde` y `CorrespondeH` hablan de los campos que miran
las funciones, no son una igualdad de estados enteros: quedan afuera la
config, el contenido de los validadores, y las raíces y el proponente del
último header. El modelo es el de `formal-leanSpec`: que sea fiel al leanSpec
en Python no se demuestra acá. Se los corrió a los dos sobre los casos de la
comparación ejecutada y coinciden, salvo cuando el estado de entrada trae una
raíz pendiente repetida. Y el error con que el modelo rechaza no se compara
con el del crate: son tipos distintos, y el del modelo no lleva el índice.

### En un estado alcanzable no hay empate de slots

El puente lleva una hipótesis a la vista: que el target y el justificado
vigente no tengan el mismo slot. Acá se demuestra que en un estado alcanzable
desde el génesis no lo tienen. Antes del parche era lo que decía que la
diferencia con la especificación no se podía dar ahí; con la comparación
estricta la diferencia ya no existe en ningún estado, y esto queda como un
hecho sobre los alcanzables.

```lean
def JustBien (st : tipos.State) : Prop :=
  Justificado st st.latest_justified.slot.val

theorem sin_empate_alcanzable (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (d : tipos.AttestationData) (ha : Alcanzable st) (hc : VotoCuenta st d) :
    st.latest_justified.slot.val ≠ d.target.slot.val
```

`JustBien` dice que el slot del justificado vigente está marcado como
justificado: no pasa del finalizado, o su bit en la ventana está prendido. Un
voto que cuenta tiene el target sin justificar, así que no puede ser ese slot.

| Resultado | Qué dice |
|---|---|
| `JB.sin_empate_alcanzable` | **en un estado alcanzable, un voto que cuenta no tiene el target en el slot del justificado vigente** |
| `JB.alcanzable_just` | `JustBien` vale en todo estado alcanzable desde el génesis |
| `JB.state_transition_conserva_just` | la transición de un bloque lo conserva, acepte o rechace |
| `JB.paso_conserva` | una attestation lo conserva, sea cual sea el caso de `Paso` |
| `JB.corre_conserva` | y el lazo entero también |

Por qué se conserva. Justificar prende el bit del target, o deja el justificado
viejo con su bit. Finalizar corre la ventana, y el lugar del justificado se
corre con ella. El header extiende la ventana sin perder bits, y al anclar deja
los dos checkpoints en el slot 0. `process_slots` y la serialización no tocan
nada de esto. El lazo se razona sobre `Paso`, que no nombra llamadas.

**`ST-7` desde el génesis** ya decía que en un estado alcanzable el empate no
le cambia la raíz al justificado. Esto es más directo: ahí el empate no
ocurre.

Controles negativos, cuatro. Sin pedir que la ventana sea la misma, el
invariante no pasa de un estado a otro. Sin saber qué bit se prendió, no se
conserva al justificar. Sin tenerlo antes de finalizar, no sale después. Y
sin pedir que el voto cuente, no se puede excluir el empate.

`paso_conserva` y `corre_conserva` dependen de seis axiomas; los otros tres,
de los quince.

**Lo que no está.** Dentro del lazo los estados intermedios no son
"alcanzables" en el sentido de `Alcanzable`; para ellos el invariante sale de
`corre_conserva`. Las otras dos hipótesis del puente, la de `2^62` y la de
`usize` de 64 bits, siguen siendo hipótesis.

### El mapa de votos sin el caso cuadrático

Esto saca el último caso que costaba el cuadrado de la cantidad de raíces
pendientes. Lo que sigue costando más que en su código está en **Qué les
cuesta**. Un estado con las raíces pendientes desordenadas costaba el
cuadrado: 38 segundos por bloque con 65.536 raíces. **En un estado alcanzable
se toma el camino rápido** demuestra que la transición nunca escribe un estado
así, pero uno cargado de afuera lo puede traer. Ahora ese estado cuesta lo que
cuesta ordenar.

`construir_mapa_de_votos` tiene tres caminos:

| Cuándo | Qué hace |
|---|---|
| las raíces pendientes vienen en orden estricto | las agrega de una pasada, como antes |
| no vienen en orden | ordena los índices de las raíces por mezcla, chequea ese orden y arma el mapa recorriéndolas de menor a mayor |
| el chequeo dice que no | busca cada raíz antes de ponerla, como antes: es el camino cuadrático, y está demostrado que no ocurre |

En el segundo camino cada raíz se compara sólo con la última clave del mapa:
si es mayor se agrega, y si es igual se reemplazan sus votos
(`poner_al_final`). Las claves quedan en orden creciente, así que lo que viene
después, `posiciones_de` y el ordenamiento por inserción de la serialización,
tampoco paga el cuadrado.

**Que el ordenamiento por mezcla ordena está en la sección que sigue.** Acá
está demostrado el chequeo que corre después:

```lean
def OrdenBien (roots : List tipos.H256) (o : List Std.Usize) : Prop :=
  o.length = roots.length ∧
  (∀ k, k < roots.length → indiceDe o k < roots.length) ∧
  (∀ k1 k2, k1 < k2 → k2 < roots.length → indiceDe o k1 ≠ indiceDe o k2) ∧
  ∀ k, 1 ≤ k → k < roots.length → ∀ x y,
    roots[indiceDe o (k - 1)]? = some x → roots[indiceDe o k]? = some y →
    core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false

theorem orden_valido_total (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.orden_valido roots orden
    ⦃ ⇓ r => ⌜ r = true → OrdenBien roots.items.val orden.val ⌝ ⦄
```

`OrdenBien` dice que el orden nombra cada índice una sola vez y recorre las
raíces sin bajar. El teorema vale para cualquier vector `orden`, venga de
donde venga, así que lo que sigue no depende de que el ordenamiento esté bien
escrito. Que lo está, y que el chequeo nunca responde que no, es **El
ordenamiento por mezcla ordena**.

```lean
theorem construir_mapa_entradas (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup) :
    Entradas st vc.val m
```

`Entradas` dice qué hay en el mapa sin decir en qué orden: las claves no se
repiten, son exactamente las raíces pendientes, y los votos de la raíz que en
el estado está en el lugar `i` son el tramo `i` de la lista plana. Vale por
los tres caminos.

| Resultado | Qué dice |
|---|---|
| `SEG.construir_mapa_entradas` | **con las raíces pendientes sin repetir, por cualquiera de los tres caminos, el mapa tiene una entrada por raíz pendiente, con su tramo, y nada más** |
| `SEG.construir_mapa_desde_orden_exacta` | lo mismo para el camino que arma el mapa desde un orden, si el orden cumple `OrdenBien` |
| `NP6.orden_valido_total` | `orden_valido` no entra en pánico, y si responde que sí el orden cumple `OrdenBien` |
| `NP6.ordenar_indices_total` | el ordenamiento por mezcla no entra en pánico y devuelve tantos índices como raíces |
| `NP6.construir_mapa_desde_orden_total` | armar el mapa desde un orden con los índices en rango no entra en pánico |
| `MV.poner_al_final_formas_spec` | `poner_al_final` agrega la entrada al final, con el mapa vacío o la última clave menor, o deja las claves como estaban |
| `MV.construir_mapa_desde_orden_acotados_spec` | el mapa armado desde un orden cumple la cota de votos por raíz |
| `RZ.construir_mapa_desde_orden_buenas` | y no repite claves, y todas son raíces pendientes |

**Lo que cambió en lo que ya había.** `ATA.construir_mapa_es_buscando` decía
que la función era siempre el programa que busca. Dejó de ser cierto y se fue:
con las raíces desordenadas las claves quedan ahora en otro orden.
`SEG.construir_mapa_exacta` y `SEG.construir_mapa_votos`, que dicen en qué
orden quedan, piden ahora además que las raíces vengan en orden. Los
enunciados sobre estados alcanzables no cambiaron. Tampoco los que se apoyan
en el mapa: que no repite claves, que cumple la cota, que armarlo no entra en
pánico, el diccionario inicial y el puente contra el modelo están vueltos a
demostrar sobre los tres caminos, con el mismo enunciado.

Sobre la ejecución: la comparación contra su crate pasa igual, con los casos
de raíces desordenadas y repetidas que ya tenía el generador, y hay un test
nuevo que compara el mapa del segundo camino con el del tercero. Con las
raíces en orden decreciente, 65.536 pasaron de 38.593 ms a 20,7 ms, y 262.100
de 648.823 ms a 107 ms; su código tarda 27,6 y 144 ms. Y sembramos dos
diferencias en el código nuevo, una por vez: quedarse con la primera aparición
de una raíz repetida, y leer los votos de otro tramo. La comparación detecta
las dos.

Controles negativos, ocho. Si `orden_valido` no hubiera respondido que sí,
`OrdenBien` no sale. Con un índice de más en lo que devuelve el ordenamiento,
no cierra. Diciendo que `poner_al_final` agrega cuando la última clave no es
menor, no cierra. Aflojando en uno el rango de los índices del orden, que las
claves sean raíces pendientes no sale. Sin pedir que las raíces no se repitan
no salen `Entradas` por el camino del orden, `Entradas` por los tres, ni que
el orden chequeado es estricto. Y sin pedir el orden, `construir_mapa_exacta`
no sale.

Los ocho resultados dependen sólo de los tres axiomas de Lean.

**Lo que no está.** Que el ordenamiento por mezcla ordena está aparte, en la
sección que sigue. Nada sobre el costo: que el segundo camino es `n log n` es
lectura del código y medición. Y con raíces pendientes repetidas gana la
última aparición, igual que en el `collect` del original: eso tiene enunciado
desde el 14 dic, en **El mapa de votos con raíces pendientes repetidas**.

### El ordenamiento por mezcla ordena

Es lo que la sección anterior dejaba sin demostrar. Con las raíces pendientes
desordenadas, `construir_mapa_de_votos` ordena sus índices, chequea ese orden
y, si el chequeo dijera que no, armaría el mapa buscando, que es el camino
cuadrático. Estaba demostrado que si el chequeo dice que sí, el orden sirve.
Ahora está demostrado que dice que sí siempre:

```lean
theorem ordenar_indices_ordena (roots : ssz.SszList tipos.H256 262144#usize)
    (o : alloc.vec.Vec Std.Usize) (h : stf.ordenar_indices roots = ok o) :
    o.val.Pairwise (Antes roots.items.val) ∧
    (o.val.map (·.val)).Perm (List.range roots.items.val.length)

theorem orden_valido_de_ordenar (roots : ssz.SszList tipos.H256 262144#usize)
    (o : alloc.vec.Vec Std.Usize) (h : stf.ordenar_indices roots = ok o) :
    stf.orden_valido roots o = ok true
```

`Antes` es el orden que `orden_valido` exige: por raíz, y a igual raíz por
índice. El primer teorema dice que lo que devuelve el ordenamiento tiene todos
los índices, una vez cada uno, en ese orden. El segundo, que entonces el
chequeo responde que sí. No piden nada de las raíces: valen también con raíces
repetidas.

```lean
theorem construir_mapa_sin_buscar (st : tipos.State) (vc : Std.Usize) :
    stf.construir_mapa_de_votos st vc =
      (do
        let b ← stf.raices_en_orden st.justifications_roots
        if b then stf.construir_mapa_directo st vc
        else do
          let orden ← stf.ordenar_indices st.justifications_roots
          stf.construir_mapa_desde_orden st vc orden)
```

Es una igualdad entre programas, sin hipótesis: armar el mapa de votos es, en
cualquier estado, la versión de una pasada o la que recorre las raíces en el
orden que dio el ordenamiento. El camino que busca no corre nunca. **En un
estado alcanzable se toma el camino rápido** decía eso de los estados que
escribe la transición; esto lo dice de todos, también de uno cargado de
afuera.

**Cómo está hecho.** El arreglo de índices se mira como una lista de bloques.
Al empezar cada bloque tiene un índice. Cada pasada mezcla los bloques de a
pares y duplica el ancho, y cuando el ancho cubre todo queda un bloque. De una
pasada a la otra se conservan dos cosas: cada bloque está ordenado, y los
índices de un bloque son menores que los de los bloques que le siguen. La
segunda es la que hace que alcance con comparar raíces: a igual raíz la mezcla
se queda con el de la izquierda, que es el de índice menor. La mezcla de dos
tramos es `List.merge`, de la biblioteca de Lean, y está demostrado que la
función `mezclar` traducida calcula exactamente eso.

| Resultado | Qué dice |
|---|---|
| `MZ.construir_mapa_sin_buscar` | **armar el mapa de votos es, en cualquier estado, la versión de una pasada o la que arma desde el orden: el camino que busca no corre nunca** |
| `MZ.orden_valido_de_ordenar` | **el chequeo responde que sí a lo que devuelve el ordenamiento, siempre** |
| `MZ.ordenar_indices_ordena` | lo que devuelve el ordenamiento por mezcla tiene todos los índices, una vez cada uno, en orden: por raíz, y a igual raíz por índice |
| `MZ.orden_valido_si` | a un orden así, `orden_valido` le responde que sí; `NP6.orden_valido_total` es la otra dirección: qué vale cuando responde que sí |
| `MZ.pasada_exacta` | una pasada mezcla los bloques de a pares |
| `MZ.mezclar_exacta` | `mezclar` agrega a la salida la mezcla de los dos tramos, que es `List.merge` |
| `MZ.mezcla_ordenada` | la mezcla de dos tramos ordenados está ordenada, si los índices del primero son menores que los del segundo |

**El código no cambió**, salvo un comentario. El chequeo y el camino que busca
siguen escritos, y lo demostrado es que ese camino no se toma. Sacarlos del
Rust no cambiaría lo que corre, y la versión que busca es además la referencia
de un teorema y de un test. La comparación contra su crate pasa igual, y no
hay mediciones nuevas porque corre lo mismo que antes.

Controles negativos, once. Sin pedir que los índices del primer tramo sean
menores que los del segundo, la mezcla ordenada no sale. Sin pedir que el
tramo entre en el arreglo, `mezclar` no es la mezcla. Sin pedir que los
bloques tengan el ancho de la pasada, la pasada no es mezclarlos de a pares; y
pidiendo sólo que cada bloque esté ordenado, sin el orden entre bloques, la
pasada no los conserva. Con el orden al revés, lo que devuelve el
ordenamiento no cierra. Sin los índices una vez cada uno, o sin el orden, el
chequeo no responde que sí; adentro, sin pedir que no se repitan no pasa el
lazo que los marca, y pidiendo el orden recién desde el segundo par no pasa el
que compara vecinos. Diciendo que el chequeo responde que no, no cierra. Y con
el camino que busca en lugar del que arma desde el orden, la igualdad no sale.

Los siete resultados dependen sólo de los tres axiomas de Lean.

**Lo que no está.** Nada sobre el costo: que el camino que queda es `n log n`
es lectura del código y medición. Qué contiene el mapa cuando hay raíces
pendientes repetidas se enunció después, el 14 dic: está en **El mapa de
votos con raíces pendientes repetidas**.

### La transición entera, especificada sin estructuras de datos

**Un bloque aceptado, especificado sin estructuras de datos** daba, para
`process_attestations`, una descripción de qué tiene que hacer que no nombra
el mapa de votos ni el `HashMap`. Para la transición entera faltaba. Ahora
está, para el bloque aceptado y para el rechazado:

```lean
theorem state_transition_transicionA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition state block = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    TransicionA state block res st' ∧
    ∀ res'' st'', TransicionA state block res'' st'' → res'' = res ∧ st'' = st'
```

`TransicionA` dice todo lo que `state_transition` puede devolver y el estado
que deja. Sigue el orden en que el código chequea. Primero, el slot del bloque
contra el del estado: si no está en el futuro, rechaza y el estado no cambia.
Después, la raíz que se guarda en el último header: el hash del estado si el
header no la tenía, la que tenía si la tenía. Después el header, con sus siete
rechazos y lo que deja cuando acepta (`HeaderHaceA`). Después las
attestations, con la especificación que ya estaba (`ABS.HaceA`). Y al final
la raíz del estado que trae el bloque contra el hash del estado que quedó. En
cada rechazo dice qué error sale y cómo queda el estado, que a mitad de camino
ya no es el de antes.

No nombra el mapa de votos, ni el `HashMap`, ni ninguna función del crate.
Habla de los campos del estado y del bloque como listas, y de las tres
funciones de hash, que en Lean están declaradas sin definición. Para eso hubo
que decir como lista la ventana de slots justificados que deja el header, que
antes se decía nombrando `extend_to_slot`:

```lean
def ventanaTras (w : List Bool) (f t : Nat) : List Bool :=
  if t ≤ f then w
  else w ++ List.replicate (max w.length (t - f) - w.length) false
```

`w` es la ventana, `f` el slot finalizado y `t` el slot anterior al del
bloque. `extiende_pura` prueba que `extend_to_slot` deja exactamente eso cuando
devuelve `Ok`. El rechazo nuevo, cuando la ventana no cabe, está dicho también
sin nombrar la función, con `NoCabe`: `extiende_no_cabe` y `extiende_cabe`
prueban que es ahí, y sólo ahí, donde da error.

La segunda mitad del teorema es la que sirve de puente: cualquier otra
implementación que cumpla `TransicionA` acepta y rechaza los mismos bloques,
con el mismo error, y deja el mismo estado.
`state_transition_transicionA_alcanzable` dice lo mismo en todo estado
alcanzable, sin pedir nada de las raíces.

| Resultado | Qué dice |
|---|---|
| `TRA.state_transition_transicionA` | **la transición entera cumple su especificación, acepte o rechace, y la especificación deja un único resultado y un único estado** |
| `TRA.state_transition_transicionA_alcanzable` | lo mismo en todo estado alcanzable, sin hipótesis sobre las raíces |
| `TRA.cumple_transicionA` | la transición entera cumple la especificación |
| `TRA.transicionA_unico` | la especificación determina el resultado y el estado |
| `TRA.state_transition_exacta` | qué devuelve `state_transition` en términos de lo que llama, en sus cuatro ramas |
| `TRA.process_block_exacta` | qué devuelve `process_block` en términos de lo que llama, en sus tres ramas |
| `TRA.headerHaceA_unico` | la especificación del header determina el resultado y el estado |
| `TRA.header_haceA` | `process_block_header` cumple su especificación con la ventana dicha como lista |
| `TRA.extiende_pura` | la ventana que deja `extend_to_slot` es la de entrada con ceros al final, hasta el largo que hace falta |
| `TRA.extiende_no_cabe` | si la ventana no cabe, `extend_to_slot` da `JustifiedSlotOutOfRange` y no toca la lista |
| `TRA.extiende_cabe` | si cabe, devuelve `Ok` |

Son once resultados, y se arman con los enunciados exactos de `process_slots`,
del header y de las attestations.

Controles negativos, diez. Con un bit de menos en la ventana, o sin pedir
`usize` de 64 bits, `extiende_pura` no sale. Decir que el header deja siempre
el estado de antes no sale, y su unicidad con dos bloques distintos tampoco.
Con la comparación de la raíz del estado al revés, lo que devuelve
`state_transition` no cierra. Sin pedir que las raíces pendientes no se
repitan, o sin `usize` de 64 bits, que la transición cumple la especificación
no sale. Decir que un bloque rechazado deja el estado de antes no sale. Y la
unicidad no sale con dos bloques distintos, ni afirmada con el estado de
antes.

Las dos unicidades dependen sólo de los tres axiomas de Lean.

**Lo que no está.** Que el código de producción cumple `TransicionA`: ese
código no está en Lean, y lo que hay es la comparación ejecutada. El teorema
habla de lo que la función devuelve cuando devuelve; que devuelve está en
**La transición entera no entra en pánico**. Y la especificación sigue el
código rama por rama: no está comparada con el modelo de leanSpec, que es
otro resultado y sólo para el bloque aceptado.

### Contar los datos distintos de un bloque rechazado

La revisión señalaba que `contar_datos_distintos` comparaba cada dato contra
todos los anteriores. En un bloque válido eso ya no pasaba: los distintos son
a lo sumo ocho. Quedaba el bloque que se rechaza por traer demasiados, porque
el error informa cuántos son y hay que contarlos todos. Ahora la función
tiene dos caminos:

```rust
fn contar_datos_distintos(attestations: &AggregatedAttestations) -> usize {
    if pasa_el_tope(attestations) {
        let orden = ordenar_datos(attestations);
        if orden_de_datos_valido(attestations, &orden) {
            contar_corridas(attestations, &orden)
        } else {
            contar_buscando(attestations)
        }
    } else {
        contar_buscando(attestations)
    }
}
```

`contar_buscando` es el lazo de antes. `pasa_el_tope` es ese mismo lazo, que
corta apenas los distintos pasan de ocho. `ordenar_datos` ordena los índices
de las attestations por el contenido del dato, con el mismo ordenamiento por
mezcla que se usa para las raíces. `orden_de_datos_valido` revisa ese orden y
`contar_corridas` cuenta las posiciones donde el dato difiere del anterior.

El enunciado es el que ya estaba, palabra por palabra, vuelto a demostrar
sobre la función nueva:

```lean
theorem contar_datos_exacta (atts) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c) :
    ∃ vistos : List tipos.AttestationData,
      vistos.Nodup ∧ (∀ d, d ∈ vistos ↔ d ∈ datosDe atts) ∧
      c.val = vistos.length
```

Por eso nada de lo que se apoya en él cambió: `contar_datos_cualquiera`, la
especificación de `process_attestations`, la de la transición entera y el
puente contra el modelo son los mismos enunciados.

| Resultado | Qué dice |
|---|---|
| `DAT.contar_corridas_exacta` | **con un orden que pasó el chequeo, contar corridas es contar datos distintos** |
| `DAT.corridas_nodup` | si cada elemento va después del anterior o es igual, las corridas son los elementos distintos |
| `DAT.datoAntes_estricto` | el orden de los datos es transitivo y ningún dato va antes que sí mismo |
| `DAT.dato_antes_da` | si `dato_antes` responde que sí, el primero va antes en ese orden |
| `DAT.contar_buscando_exacta` | el camino que busca devuelve la cantidad de datos distintos: el enunciado de antes, ahora sobre `contar_buscando` |
| `NP6.orden_de_datos_valido_total` | el chequeo del orden de los datos no entra en pánico, y si dice que sí, los índices están en rango, cada attestation aparece, y cada dato va después del anterior o es igual |
| `NP6.ordenar_datos_total` | ordenar los datos no entra en pánico y devuelve tantos índices como attestations hay |
| `NP6.contar_corridas_total` | contar las corridas no entra en pánico |
| `NP6.pasa_el_tope_total` | preguntar si los datos distintos pasan de ocho no entra en pánico |

Que el ordenamiento ordena no está demostrado, y no hace falta. Lo que se usa
del orden es lo que el chequeo comprueba; si el chequeo dijera que no, se
cuenta por el camino de antes. Un error en el ordenamiento costaría tiempo,
no un número distinto. El orden de los datos tampoco aparece en ningún
enunciado: compara el slot, después los slots de `head`, `target` y `source`
y después sus raíces, y de él se usa sólo que es transitivo y que ningún dato
va antes que sí mismo. Con eso dos datos iguales no pueden quedar separados
por uno distinto.

**El código cambió**, así que la comparación contra su crate se volvió a
correr: veintinueve tests, las mismas 16.009 transiciones, sin diferencias.
Hay un test nuevo en el crate, que compara los dos caminos sobre datos al
azar y verifica que el chequeo rechaza un orden malo. La medición está en
**Qué les cuesta**: el bloque rechazado pasó de 14,5 ms a 8,0, contra 7,8 de
su código.

Controles negativos, nueve. Afirmando un dato distinto de más, el conteo no
sale, y el lazo de corridas tampoco. Sin pedir que nada vaya antes que sí
mismo, o sin el primer par en orden, que las corridas son los elementos
distintos no sale. Con `dato_antes` al revés no sale. Sin pedir el empate en
la comparación por componentes, el orden no resulta transitivo. Sin el
chequeo, o con un chequeo que no pida que aparezca cada attestation, contar
corridas no da el número. Y decir que el chequeo no deja pasar dos datos
iguales seguidos no sale.

Los nueve dependen sólo de los tres axiomas de Lean.

**Lo que no está.** Cuánto tarda: es una medición, no una cota. Que
`ordenar_datos` ordena. Y con ocho datos distintos o menos corre el camino de
antes, que compara cada dato con los distintos ya vistos.

### El mapa de votos con raíces pendientes repetidas

Es lo que la revisión dejaba marcado en el punto 2 y hasta el 14 dic no tenía
enunciado. `SEG.construir_mapa_entradas` dice qué contiene el mapa que la STF
arma desde el estado, pero pide que las raíces pendientes no se repitan. Con
una raíz repetida el original se queda con los votos de la última aparición,
porque arma un `HashMap` con `.collect()`. Que nuestro Rust hace lo mismo lo
cubrían un test y la comparación ejecutada.

Ahora es un teorema, y no tiene hipótesis sobre el estado:

```lean
def EntradasUltima (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.Nodup ∧ m.claves.val.length = m.valores.val.length ∧
  (∀ r, r ∈ m.claves.val ↔ r ∈ st.justifications_roots.items.val) ∧
  ∀ (p i : ℕ) (r : tipos.H256), m.claves.val[p]? = some r →
    st.justifications_roots.items.val[i]? = some r →
    (∀ j, i < j → st.justifications_roots.items.val[j]? ≠ some r) →
    (m.valores.val[p]?).map (·.val) =
      some (segmento st.justifications_validators.bits.val i vc)

theorem construir_mapa_ultima (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m) :
    EntradasUltima st vc.val m
```

En palabras: el mapa no repite claves; sus claves son exactamente las raíces
pendientes del estado; y los votos de cada raíz son el segmento de la
posición `i` tal que ninguna posición posterior tiene esa raíz. Sin raíces
repetidas la última aparición es la única, y el enunciado es el de antes
(`REP.entradas_de_ultima`).

Cómo sale. Con una raíz repetida `raices_en_orden` responde que no, y por el
teorema del ordenamiento por mezcla corre el camino que recorre las raíces en
el orden que dio ese ordenamiento: por raíz y, a igual raíz, por índice. Las
apariciones de una misma raíz quedan juntas y la de índice más alto llega
última. `poner_al_final` le reemplaza los votos a la última clave cuando la
raíz que llega es esa, así que queda la de índice más alto. Hizo falta decir
exactamente qué hace `poner_al_final` (antes alcanzaba con saber qué formas
puede tomar el mapa) y un invariante del lazo que habla de la última vuelta
en la que apareció cada raíz.

| Resultado | Qué dice |
|---|---|
| `REP.construir_mapa_ultima` | **en cualquier estado, el mapa de votos no repite claves, sus claves son las raíces pendientes, y los votos de cada raíz son el segmento de su última aparición** |
| `REP.construir_mapa_desde_orden_ultima` | lo mismo para el camino que recorre las raíces en un orden dado, si ese orden va por raíz y a igual raíz por índice |
| `REP.entradas_de_ultima` | sin raíces repetidas, ese enunciado es el de antes (`SEG.Entradas`) |
| `REP.construir_mapa_desde_orden_loop_ultima` | el invariante del lazo: después de cada vuelta, los votos de cada clave son los de la última vuelta en la que esa raíz apareció |
| `REP.poner_al_final_exacta_spec` | qué hace `poner_al_final`, exacto: agrega la clave si es mayor que la última, le reemplaza los votos si es la última, y si no, no toca nada |

Controles negativos, tres. Diciendo que gana la primera aparición, no sale.
Diciendo que `poner_al_final` deja los votos como estaban cuando la raíz es
la última clave, no sale. Y sin pedir que a igual raíz el orden vaya por
índice, no sale: ahí se usa que el ordenamiento es estable.

Los cinco dependen sólo de los tres axiomas de Lean.

**Lo que no está.** Ningún estado alcanzable tiene raíces pendientes
repetidas, así que este teorema habla de estados que la STF no escribe: dice
qué hace el código si se lo llama con uno. Y es sobre nuestro Rust: que el
`.collect()` del original deja la última aparición es lectura de su código y
lo que muestra la comparación ejecutada.

### Qué es esto contra el catálogo, dicho exacto

`ST-3` en
[`NyxFoundation/formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec)
está enunciada sobre `State.transition` — la transición de un bloque entera — y
acota los dos slots de checkpoint a la vez (`State.checkpoint_monotone`).
`ST3.state_transition_no_retrocede` es ese enunciado, sobre el
`state_transition` de ustedes tal como lo traduce la cadena de herramientas. Dos
diferencias, para que nadie lea más de lo que hay:

**Habla de otro programa.** El catálogo demuestra la proposición sobre su propio
modelo en Lean de la especificación. Esto la demuestra sobre el Rust de este
crate, con los sustitutos que se listan en **Límites honestos**. Misma
proposición, otro objeto: no es una demostración del teorema del catálogo, y el
del catálogo no es una demostración sobre el código de ustedes.

**Pide `AnchorWF`, igual que el catálogo.** El teorema del catálogo lleva la
hipótesis `AnchorWF s` — si el último header está en el slot 0, los dos
checkpoints están en el slot 0 — porque el anclaje de génesis fuerza los
checkpoints a slot 0, lo que hace falso el enunciado desnudo para estados
adversarios. Hasta el parche el código de ustedes asignaba sólo las raíces y la
hipótesis no hacía falta. Ahora hace lo mismo que la especificación, y la
nuestra la lleva también: es `EnGenesisEnCero`. Chequeado contra
`formal-leanSpec` en `ba72845`.

**Sobre un estado cualquiera, nuestra `ST-7` lleva una hipótesis que el
catálogo no tiene.** `State.checkpoint_forward` pide sólo que el último header
no sea el del génesis. `ST7.state_transition_adelante` pide además `hhist`.
Antes del parche sin ella era falsa, por el empate de slots. Con la comparación
estricta la diferencia es nuestra y no de su código: el enunciado sin `hhist`
no está demostrado. Sobre los estados alcanzables no hay diferencia:
`G7.st7_alcanzable` pide lo mismo que el catálogo. La comparación estricta de
la especificación está en `Checkpoint.advance_to`, en
`containers/checkpoint.py`, y en `state_transition.py`, los dos bajo
`src/lean_spec/spec/forks/lstar/`, leídos en `leanSpec` `0b7d33e`.

**`ST-4` está como en el catálogo.** El catálogo demuestra
`justified_ge_finalized` por inducción sobre sus estados alcanzables. Acá
también: `ST4.state_transition_justificado_ge_finalizado` es el paso —si vale
antes de un bloque, vale después— y `GEN.st4_alcanzable` es el invariante sobre
los estados alcanzables desde `from_genesis`.

La cuenta, proposición por proposición. Las tres columnas dicen cosas
distintas y ninguna reemplaza a otra:

| Proposición | En Lean, sobre este crate | En todo estado alcanzable desde el génesis | Sobre el código de producción |
|---|---|---|---|
| `ST-1` | demostrada, en dos enunciados, más el estado exacto que deja | no pide hipótesis sobre el estado | no transferida |
| `ST-2` | demostrada | no pide hipótesis sobre el estado | no transferida |
| `ST-3` | demostrada, sobre la transición entera, con la hipótesis `AnchorWF` del catálogo | la hipótesis vale ahí | no transferida |
| `ST-4` | demostrada: el paso y el invariante | demostrada | no transferida |
| `ST-5` | no enunciada: es `rfl` para cualquier función de Lean | — | no demostrada: que una `def` de Lean sea pura no dice que el Rust sea determinista |
| `ST-6` | demostrada: es la mitad de `ST-3`, con la misma hipótesis | la hipótesis vale ahí | no transferida |
| `ST-7` | demostrada con la hipótesis `hhist` | demostrada, del primer bloque aceptado en adelante | no transferida |

"No transferida" quiere decir lo mismo en todas las filas: el teorema habla de
la copia adaptada, y entre esa copia y el código de ustedes hay tests, una
comparación por lectura y una comparación ejecutada, no una demostración.

Las propiedades no se eligieron porque parecieran demostrables. Ese catálogo
tiene treinta y cinco proposiciones — siete sobre la transición de estado, el
resto sobre fork choice, SSZ, el validador, red, storage y sync — y éstas son
las siete. Los enunciados son anteriores a nuestro trabajo sobre ellos, y eso
importa: elegir las propias propiedades vuelve el ejercicio circular.

### La base de confianza

`#print axioms` sobre cada resultado, con la salida en `axiomas.txt`:

| Resultado | Total | De Lean | Nativos | Declaraciones |
|---|---|---|---|---|
| los dos de aritmética | 3 | 3 | — | — |
| `bind_da_ok` | 1 | 1 | — | — |
| los dos de `try_finalize` | 10 | 3 | 3 | 4 |
| el del loop | 10 | 3 | 3 | 4 |
| `process_attestations`, justificación y finalidad | 13 | 3 | 6 | 4 |
| `process_slots`, los tres resultados | 3 | 3 | — | — |
| `process_block_header`, los tres resultados | 6 | 3 | 2 | 1 |
| `process_block`, `state_transition` (`ST-3`) | 15 | 3 | 8 | 4 |
| la igualdad de `H256` | 3 | 3 | — | — |
| `process_attestations` (`ST-7`) | 13 | 3 | 6 | 4 |
| `state_transition` (`ST-4`, `ST-6`, `ST-7`, conservación del header) | 15 | 3 | 8 | 4 |
| la ventana: ida y vuelta | 3 | 3 | — | — |
| la ventana: `shift_window`, el compuesto | 5 | 3 | 1 | 1 |
| la ventana: `extend_to_slot`, los dos resultados | 5 | 3 | 1 | 1 |
| sin pánico: `is_slot_justified` | 3 | 3 | — | — |
| `set_justified`: devuelve siempre, cuándo acepta, cuándo rechaza y tras un voto válido | 3 | 3 | — | — |
| sin pánico: `shift_window`, el compuesto | 5 | 3 | 1 | 1 |
| sin pánico: `extend_to_slot` | 5 | 3 | 1 | 1 |
| `extend_to_slot`: si da error no toca la lista, y cuándo da error, tres resultados | 5 | 3 | 1 | 1 |
| la ventana después del header, los tres resultados | 6 | 3 | 2 | 1 |
| el invariante de la ventana sobre `state_transition`, los dos | 15 | 3 | 8 | 4 |
| la cota del slot en el header | 6 | 3 | 2 | 1 |
| los dos invariantes juntos sobre `state_transition` | 15 | 3 | 8 | 4 |
| `shift_window` sobre la ventana de un estado con los invariantes | 5 | 3 | 1 | 1 |
| sin pánico: las cinco funciones chicas de `stf.rs` | 3 | 3 | — | — |
| sin pánico: `process_slots` | 3 | 3 | — | — |
| sin pánico: `process_block_header` | 6 | 3 | 2 | 1 |
| la comparación de `H256` devuelve | 3 | 3 | — | — |
| sin pánico: `claves_ordenadas` | 3 | 3 | — | — |
| sin pánico: `serialize_justifications` | 7 | 3 | 3 | 1 |
| el mapa de votos que se arma desde el estado | 3 | 3 | — | — |
| el mapa de votos a lo largo del loop de attestations | 10 | 3 | 3 | 4 |
| `serialize_justifications` con el mapa de `process_attestations` | 13 | 3 | 6 | 4 |
| sin pánico: `filtrado` | 3 | 3 | — | — |
| sin pánico: `try_finalize`, los dos resultados | 10 | 3 | 3 | 4 |
| sin pánico: nueve auxiliares de `process_attestations` | 3 | 3 | — | — |
| las tres operaciones del `HashMap` devuelven | 6 | 3 | — | 3 |
| sin pánico: `construir_root_to_slot` | 6 | 3 | — | 3 |
| sin pánico: `process_attestations`, los dos resultados | 13 | 3 | 6 | 4 |
| sin pánico: `process_block` y `state_transition` | 15 | 3 | 8 | 4 |
| los validadores y las hipótesis a lo largo de `state_transition`, los dos | 15 | 3 | 8 | 4 |
| el génesis, los tres resultados | 4 | 3 | — | 1 |
| los estados alcanzables, los tres resultados | 15 | 3 | 8 | 4 |
| `ST-7` desde el génesis: el header sale del génesis | 6 | 3 | 2 | 1 |
| `ST-7` desde el génesis, los otros cuatro | 15 | 3 | 8 | 4 |
| el ordenamiento ordena: la comparación y `claves_ordenadas`, tres resultados | 3 | 3 | — | — |
| el ordenamiento ordena: lo que escribe `serialize_justifications`, dos | 7 | 3 | 3 | 1 |
| la igualdad de `H256` en los dos sentidos, y `poner_si_falta` no repite | 3 | 3 | — | — |
| el invariante de las raíces pendientes, los tres resultados | 15 | 3 | 8 | 4 |
| sin pánico con ese invariante: `process_attestations` | 13 | 3 | 6 | 4 |
| sin pánico con ese invariante: la transición, los dos resultados | 15 | 3 | 8 | 4 |
| `volcar_votos` desde dos mapas con las mismas entradas | 5 | 3 | 1 | 1 |
| `serialize_justifications` no depende del orden, los dos resultados | 7 | 3 | 3 | 1 |
| qué devuelven `slot_is_justifiable_after`, `attestation_data_matches_chain` e `is_valid_vote`, los once resultados | 3 | 3 | — | — |
| `hay_slot_justificable`, exacta | 3 | 3 | — | — |
| la bandera de "la raíz queda" | 6 | 3 | — | 3 |
| qué hace `try_finalize`, los cuatro resultados | 10 | 3 | 3 | 4 |
| `process_slots`: qué deja y que es el lazo de la especificación, los tres resultados | 3 | 3 | — | — |
| la lectura de un voto; el conteo y la agregación de votos, los cuatro resultados | 3 | 3 | — | — |
| qué escribe `serialize_justifications` | 7 | 3 | 3 | 1 |
| la vuelta del lazo sin y con supermayoría | 10 | 3 | 3 | 4 |
| los atajos de costo: `poner` es `agregar`, armar el mapa sin buscar y las posiciones de una vez, los tres resultados | 3 | 3 | — | — |
| `poner_si_falta` y `sin`, exactas, y la desigualdad de `H256` | 3 | 3 | — | — |
| qué hace `process_block_header`, los cuatro resultados | 6 | 3 | 2 | 1 |
| las seis vueltas que faltaban del lazo de attestations y el corte tras el primer error | 10 | 3 | 3 | 4 |
| `hay_raiz_cero`, exacta | 3 | 3 | — | — |
| `process_attestations` entera | 13 | 3 | 6 | 4 |
| cuántos datos distintos trae el bloque, los cinco resultados | 3 | 3 | — | — |
| qué hay en el mapa de votos armado desde el estado, tres resultados | 3 | 3 | — | — |
| lo mismo en todo estado alcanzable | 15 | 3 | 8 | 4 |
| la ida y vuelta del mapa de votos | 7 | 3 | 3 | 1 |
| el orden de las raíces pendientes como invariante, la ida y vuelta en todo estado alcanzable y el bloque sin attestations, cuatro resultados | 15 | 3 | 8 | 4 |
| los votos vacíos, los bits prendidos y el primer bit fuera de rango, exactos | 3 | 3 | — | — |
| `set_justified` prende el bit del target | 3 | 3 | — | — |
| una vuelta del lazo es un `Paso`, y el lazo entero | 10 | 3 | 3 | 4 |
| qué estado deja un bloque que `process_attestations` acepta | 13 | 3 | 6 | 4 |
| la búsqueda del mapa devuelve la primera posición | 3 | 3 | — | — |
| un `Paso` y el lazo entero determinan lo que dejan | 6 | 3 | — | 3 |
| la descripción del estado que deja un bloque aceptado la cumple a lo sumo uno | 10 | 3 | 3 | 4 |
| un bloque aceptado deja el único estado que cumple la descripción | 13 | 3 | 6 | 4 |
| el voto y sacar una raíz sobre el diccionario, y el diccionario inicial, tres resultados | 3 | 3 | — | — |
| finalizar sobre el diccionario, y `Paso` y el lazo como `PasoD`, tres resultados | 6 | 3 | — | 3 |
| lo que se escribe, dicho con el diccionario | 7 | 3 | 3 | 1 |
| un bloque aceptado, sobre el diccionario | 13 | 3 | 6 | 4 |
| lo mismo en todo estado alcanzable | 15 | 3 | 8 | 4 |
| `get` e `insert` del `HashMap`, exactos | 3 | 3 | — | — |
| qué tiene el mapa de raíces a slots, y qué raíces sobreviven a una finalización | 6 | 3 | — | 3 |
| un bloque aceptado, sin nombrar ninguna llamada | 13 | 3 | 6 | 4 |
| lo mismo en todo estado alcanzable | 15 | 3 | 8 | 4 |
| una attestation y el lazo conservan que el justificado vigente está marcado | 6 | 3 | — | 3 |
| ese invariante a lo largo de la transición y en todo estado alcanzable, y que ahí no hay empate, tres resultados | 15 | 3 | 8 | 4 |
| el puente: el índice y la consulta a la ventana, en el modelo | 2 | 2 | — | — |
| el puente: las tres respuestas de la consulta y la traducción de raíces, cinco resultados | 3 | 3 | — | — |
| el puente: la regla de justificabilidad, en el modelo | 2 | 2 | — | — |
| el puente: la raíz cero, la coincidencia con el historial y las cinco guardas juntas, cinco resultados | 3 | 3 | — | — |
| el puente: el conteo de votos, en el modelo | 2 | 2 | — | — |
| el puente: la suma, el diccionario y tres casos de `PasoD`, seis resultados | 3 | 3 | — | — |
| el puente: la condición de finalización, en el modelo | 2 | 2 | — | — |
| el puente: sacar una raíz, el empate y el caso `justifica`, cuatro resultados | 3 | 3 | — | — |
| el puente: `rootToSlot`, el criterio de qué raíces quedan y el filtrado, tres resultados | 3 | 3 | — | — |
| el puente: el caso `finaliza` y los ocho casos juntos, tres resultados | 6 | 3 | — | 3 |
| el puente: lo que se lee de cada attestation | 3 | 3 | — | — |
| el puente: el historial no cambia en el lazo, y el lazo entero | 6 | 3 | — | 3 |
| el puente: la igualdad de datos, la cuenta de distintos y el diccionario inicial, cuatro resultados | 3 | 3 | — | — |
| el puente: el arranque del modelo | 6 | 3 | — | 3 |
| el puente: el orden de las raíces, el largo inicial, el empaquetado y el cierre, cinco resultados | 3 | 3 | — | — |
| el puente: el largo exacto y los validadores a lo largo del lazo, dos resultados | 6 | 3 | — | 3 |
| el puente: `process_attestations` entera contra el modelo, cuatro resultados | 13 | 3 | 6 | 4 |
| el puente: lo mismo en todo estado alcanzable | 15 | 3 | 8 | 4 |
| el puente: lo que el modelo acepta el crate lo acepta, y la equivalencia | 13 | 3 | 6 | 4 |
| el puente: esos dos en todo estado alcanzable | 15 | 3 | 8 | 4 |
| el puente: extender la ventana, en el modelo | 5 | 3 | 1 | 1 |
| el puente: el anclaje de los checkpoints | 3 | 3 | — | — |
| el puente: el header contra el modelo | 6 | 3 | 2 | 1 |
| el puente: qué es una transición aceptada, en el crate, dos resultados | 15 | 3 | 8 | 4 |
| el puente: las attestations no tocan el slot ni el header | 13 | 3 | 6 | 4 |
| el puente: `process_slots` contra el modelo | 3 | 3 | — | — |
| el puente: `process_block` y la transición entera contra el modelo, tres resultados | 15 | 3 | 8 | 4 |
| qué estado dejan `process_block` y `state_transition`, acepten o rechacen, dos resultados | 15 | 3 | 8 | 4 |
| el header conserva `AnclaBien` | 6 | 3 | 2 | 1 |
| `AnclaBien` a lo largo de la transición y en todo estado alcanzable, y la transición contra el modelo sin hipótesis sobre el estado, tres resultados | 15 | 3 | 8 | 4 |
| el puente: el génesis | 4 | 3 | — | 1 |
| el puente: una secuencia de bloques, desde un estado alcanzable y desde el génesis, dos resultados | 15 | 3 | 8 | 4 |
| la descripción con `HashMap` de testigo cumple la que no nombra estructuras de datos | 6 | 3 | — | 3 |
| la especificación sin estructuras de datos determina el estado, cuatro resultados | 3 | 3 | — | — |
| el crate cumple esa especificación, y es la única | 13 | 3 | 6 | 4 |
| lo mismo en todo estado alcanzable | 15 | 3 | 8 | 4 |
| cuándo se elige el camino de una pasada, y que con raíces en orden se toma, dos resultados | 3 | 3 | — | — |
| en todo estado alcanzable se toma el camino de una pasada, dos resultados | 15 | 3 | 8 | 4 |
| la raíz por defecto y el checkpoint por defecto, dos resultados | 3 | 3 | — | — |
| en el génesis los checkpoints tienen la raíz cero | 4 | 3 | — | 1 |
| la especificación entera, con el rechazo: el crate la cumple, y es la única, dos resultados | 13 | 3 | 6 | 4 |
| esa especificación determina el resultado y el estado | 3 | 3 | — | — |
| el crate la cumple y es la única, en todo estado alcanzable | 15 | 3 | 8 | 4 |
| el mapa de votos sin el caso cuadrático: el chequeo del orden, el camino que arma desde un orden y qué hay en el mapa por los tres caminos, los ocho resultados | 3 | 3 | — | — |
| el ordenamiento por mezcla ordena: la mezcla, la pasada, el orden que devuelve, el chequeo que responde que sí y el mapa sin el camino que busca, los siete resultados | 3 | 3 | — | — |
| la ventana que deja `extend_to_slot`, como lista, y el header con la ventana dicha así, dos resultados | 5 | 3 | 1 | 1 |
| la especificación del header y la de la transición entera determinan el resultado y el estado, dos resultados | 3 | 3 | — | — |
| qué devuelven `process_block` y `state_transition` en términos de lo que llaman, en todas sus ramas, dos resultados | 15 | 3 | 8 | 4 |
| la transición entera cumple su especificación sin estructuras de datos, y es la única, también en todo estado alcanzable, tres resultados | 15 | 3 | 8 | 4 |
| contar los datos distintos ordenando: el ordenamiento, el chequeo, las corridas y el tope no entran en pánico, cuatro resultados | 3 | 3 | — | — |
| contar corridas es contar datos distintos, por los dos caminos, cinco resultados | 3 | 3 | — | — |

Tres categorías, con tres pesos distintos.

**Los tres de Lean** — `propext`, `Classical.choice`, `Quot.sound` — son el piso
de cualquier demostración clásica y no dicen nada sobre este código.

**Los nativos** son los `_native.decide.ax_*`: hechos que el núcleo de Lean no
chequeó, computados por el compilador. Aparecen ocho distintos en las doce
funciones. Los resultados sobre la transición entera dependen de los ocho;
los resultados sobre componentes dependen de menos, como muestra la tabla.
No son nuestros ni de ustedes. Definir una función en Lean puede exigir
demostraciones —un literal escalar carga la prueba de que entra en su tipo,
indexar carga la de que el índice está en rango— y Aeneas genera esas
obligaciones al traducir, y después descarga las de cotas con `native_decide`.
La elección está en su biblioteca de tácticas
(`Tactic/Simproc/BvSimprocs.lean`, `Tactic/Step/StepArraySpec.lean`), y no hay
flag que la apague. Los nombres llevan **sus** funciones adelante porque es
donde apareció cada uno, no porque alguien lo haya puesto ahí.

Llegan con las **definiciones traducidas**, antes de que exista un teorema:

```
#print axioms mini_stf.stf.try_finalize   -- un `def`, sin teorema de por medio
```

devuelve los mismos diez axiomas que nuestro teorema sobre `try_finalize`, uno
por uno. Traduzcan la STF con esta cadena de herramientas y no demuestren nada,
y ya los tienen; demostrar encima no ensancha la base de confianza en una sola
entrada. Lo que no hicimos fue abrir cada uno de los ocho para nombrar el hecho
que representa.

**Las declaraciones** son nuestras, en `supuestos/FunsExternal.lean`:
veinte axiomas que son firma y nada más — el tipo de trait `BuildHasher`, el
hasher por defecto, el `hash` de `[T; N]`, y diecisiete stubs de `fmt` —
catorce de `Debug`, tres de `Display`. Existen para que el Lean generado
compile: Aeneas nombra esas operaciones en la salida, `CoreModels` no tiene
modelo para ellas, y sin la declaración el módulo muere con `Unknown
identifier` y no compila nada.

Aparte hay cinco declaraciones `opaque`, las del hash. No son axiomas y
`#print axioms` no las muestra, pero `chequear-axiomas.sh` las lista igual,
para que agregar una quede a la vista.

Es un agujero más leve que los axiomas nativos. Un axioma que no afirma nada no
rinde nada: no se puede derivar algo falso de él porque no se puede derivar
nada. Lo que cuesta es alcance — cualquier propiedad que dependa de cómo se
comporta lo declarado queda fuera. Modelos **con** contenido compran esas
propiedades al precio de afirmar cosas que podrían estar mal. Ese canje lo
aceptamos cuando la documentación dice sin ambigüedad qué hace la operación, y
cada vez que lo aceptamos está contado acá.

Afirmaciones reales hacemos cinco. Una es `U64::isqrt`, modelado como
`Nat.sqrt`: las dos son el piso de la raíz cuadrada. Otra es `mem::take`,
modelado como "devuelve lo que había y deja `Default::default()`". La tercera es
`bool::then`, modelado como "llama al closure sólo si el booleano es verdadero y
envuelve el resultado en `Some`". La cuarta es la comparación de arrays,
modelada como el orden lexicográfico de sus elementos. La quinta, y la más
grande, es el `HashMap`: una lista de pares clave-valor, donde `get` devuelve
el valor de la clave igual a la que se pide e `insert` reemplaza el valor si la
clave ya estaba y la agrega si no. Las cuatro últimas son lo que dice su
documentación. Les creemos a las cinco, pero son afirmaciones nuestras y no
algo que la cadena de herramientas verificó. Todas menos `isqrt` eran
declaraciones sin contenido al principio; por eso los resultados sobre
`state_transition` dependen ahora de quince axiomas y no de veinticuatro.

Sobre el modelo del `HashMap` hay que decir dos cosas más. No mira el hash:
compara las claves con `Eq` y nada más. Eso coincide con un `HashMap` real
bajo el contrato que `HashMap` les pide a sus claves, que dos claves iguales
tengan el mismo hash. Y no dice nada sobre costo: una lista de pares busca en
tiempo lineal y un `HashMap` no. El modelo sirve para razonar sobre qué
devuelve, no sobre cuánto tarda.

Ninguna de las veinte carga peso en los teoremas de arriba: las propiedades
salen de las guardas, de las asignaciones y del historial de hashes, no de lo
que haga el hasher o el formateador. De las cinco afirmaciones de
modelado, `ST-3` no se apoya en ninguna; `ST-7` sobre la transición entera y los
invariantes del historial se apoyan en la de `mem::take`, porque necesitan que
el historial sobreviva a `process_block_header`; la ausencia de pánico de
`current_proposer` y de `slot_is_justifiable_after` se apoya en las de
`bool::then` e `isqrt`; la de `process_block_header` en las de `mem::take` y
`bool::then`; la de `serialize_justifications`, y todo lo que la llama, en la
de la comparación de arrays; que los dos ordenamientos ordenan, el de
`serialize_justifications` y el de mezcla, que `serialize_justifications` no
depende del orden del mapa, y lo que habla del orden de las raíces pendientes
(en qué orden quedan y qué camino toma el mapa de votos), también, con una
diferencia: usan qué devuelve la comparación y no sólo que devuelve; y la de
`try_finalize`, `process_attestations` y `state_transition` en la del
`HashMap`. Eso es una afirmación sobre las demostraciones, leída de ellas.
`#print axioms` dice de qué depende un teorema, no si se apoya en el
comportamiento de esa dependencia, y esa distinción nos toca argumentarla a
nosotros y no medirla a la herramienta.

**El build frena si esta base cambia.** `#print axioms` informa, no frena: con
un axioma nuevo el build seguiría en verde, la cuenta seguiría en trescientos
veintinueve y no habría ningún `sorryAx`. Por eso `regenerar.sh` termina
corriendo `chequear-axiomas.sh`, que arma tres listas a partir del build y
las compara contra `axiomas-esperados.txt`: los axiomas que usa algún resultado, las
declaraciones `axiom` escritas a mano en `supuestos/` y `teoremas/`, y cada
resultado con los axiomas de los que depende. Falla si aparece un axioma que no
estaba, si un resultado cambia de qué depende, si falta, sobra o se repite un
resultado, o si alguien agrega una declaración `axiom`. Lo probamos agregando
al archivo de teoremas un axioma y un teorema que lo usa: el build compila y
`regenerar.sh` termina en error.

Falla también si el archivo de teoremas declara algo con el nombre de un módulo
traducido —un `def stf.algo`, un `namespace stf`—, que es la manera en que un
teorema podría terminar hablando de una definición nuestra y no de la función
traducida sin que `#print axioms` lo note. Ese chequeo es por texto: cubre
declaraciones y `namespace`, no cualquier forma de tapar un nombre.

Cambiar la base a propósito es correr el script con `--fijar` y commitear
`axiomas-esperados.txt`, así que el cambio queda a la vista en el diff.

## Cómo demostrar sobre lo traducido

Estos teoremas no se escribieron a mano contra ecuaciones peladas. Hay un flujo
de trabajo para demostrar sobre el Lean que genera hax, aterriza en su `.lake`
en cuanto compilan, y de ahí salió la mayor parte de lo que necesitamos —
[hax.cryspen.com/manual/lean/](https://hax.cryspen.com/manual/lean/). Qué hizo
cada pieza acá:

| Pieza | De dónde | Qué hizo |
|---|---|---|
| `hax_mvcgen` | hax | el caballo de batalla. Parte un programa en condiciones de verificación y atraviesa cada llamada que tenga un lema `@[spec]`. Para el loop de attestations deja 52 abiertas en una demostración parcial y 170 en la de corrección total. |
| ternas de Hoare y lemas `@[spec]` | hax, sobre `Std.Do` | el idioma: un lema por función, y la táctica nombra el que falta. |
| `Aeneas.Std.loop_spec` | **Aeneas, no hax** | inducción sobre loops. Ésta es la que hay que usar. |
| `Hax.loop_range_spec_unsigned` | hax | probada, descartada — abajo. |
| `--charon-args="--start-from f"` | hax | probada, descartada — ver **Cómo meterlo en su árbol**. |
| `triple_mayThrow_of`, `of_triple_mayThrow` | nuestros | puentes entre una ecuación y una terna de Hoare. |
| `triple_total_of`, `of_triple_total` | nuestros | los mismos puentes para ternas de corrección total, las que no toleran pánico ni divergencia. |
| `bind_da_ok` | nuestro | abre un bind de `RustM`, para demostraciones hechas por ecuaciones. |

**Conviene el lema de loops de Aeneas antes que el de hax.**
`Hax.loop_range_spec_unsigned` enuncia su obligación del paso con `⇓`, que exige
que el cuerpo **no falle nunca**. Sobre `process_attestations` eso convierte "el
slot justificado no retrocede" en un teorema mucho más grande: ausencia de
pánico en las doce funciones que el cuerpo llama, seis de ellas con loops
propios. `Aeneas.Std.loop_spec` toma una postcondición completa, con ramas de
falla y de divergencia; elegir `PostCond.mayThrow` descarga esas solas, vuelve
irrelevante el desborde de `attestations_processed + 1` y —al tolerar la
divergencia— saca la necesidad de una medida de terminación. De ahí viene la
forma condicional de los enunciados — condicional a que no haya pánico, no a
que el bloque se acepte.

**Dos puentes, y son la parte reutilizable.**

```lean
triple_mayThrow_of : (∀ v, x = ok v → P v) → ⦃True⦄ x ⦃mayThrow (⌜P ·⌝)⦄
of_triple_mayThrow : ⦃True⦄ x ⦃mayThrow (⌜P ·⌝)⦄ → x = ok v → P v
```

`triple_mayThrow_of` es el dual de `bind_da_ok`: convierte un teorema que ya se
tiene **como ecuación** en el lema `@[spec]` que la táctica consume, así un
resultado demostrado por el camino difícil queda usable sin rehacerlo. El otro
sentido devuelve una terna a ecuación, que es como están enunciados los
resultados de arriba. Veintitrés lemas `@[spec]` alimentan las dos primeras
demostraciones sobre el loop, las de `ST-3`; todos menos cuatro tienen una
postcondición trivialmente verdadera, presentes sólo para que la táctica pueda
atravesar una llamada que no puede mover `latest_justified`. Los cuatro con contenido son `is_none_spec`,
`try_finalize_spec`, `serialize_spec` y el propio teorema del loop, reusado como
lema para la función entera.

Subir todo a `state_transition` reusó esa maquinaria y costó poco. La mitad de
la finalidad es la demostración de la justificación otra vez, con otro
invariante y otro lema para `try_finalize` — los dos no pueden estar activos a
la vez, porque la táctica elige un solo lema por llamada. `process_block_header`
llevó catorce lemas triviales más, uno por cada llamada que ni recibe ni
devuelve el estado, y con ellos `hax_mvcgen` cerró solo todas las condiciones de
verificación. `process_block` y `state_transition` cierran igual, a partir de
los lemas de lo que llaman.

`ST-7` pidió dos cosas que `ST-3` no. Lemas con contenido para las operaciones
de `core` y `alloc` por las que pasa el historial —`Vec::push`, `mem::take`, el
`try_from` y el `expect` que lo vuelven a guardar, el `==` de `H256`—, porque
ahí ya no alcanza con atravesar la llamada: hay que saber qué devuelve. Y una
forma de componer lemas que tienen hipótesis: la hipótesis va como antecedente
**dentro** de la postcondición (`⌜ hip → conclusión ⌝`), no como argumento del
lema. Así `hax_mvcgen` lo consume igual que a cualquier otro, y la hipótesis se
descarga donde se usa, con lo que el paso anterior dejó demostrado.

Con eso armado, las otras de transición de estado no pidieron nada nuevo.
`ST-4` es el script del loop otra vez, con otro invariante, un lema de
`is_valid_vote` que dice que el voto va hacia adelante y otro de `try_finalize`
que dice a dónde mueve la finalidad. Las demostraciones nuevas son largas de
escribir y cortas de pensar: el trabajo está en elegir el invariante y en decir
qué devuelve cada llamada.

**`hax_mvcgen` se detiene en silencio.** Decide si queda trabajo por la *forma*
del objetivo: `goalNeedsMvcgen` reconoce un `Triple`, un `entails` que lleva un
`wp`, o un `.down` que lleva un `PredTrans.apply`. Un `.down` que lleva un
`WP.wp` pelado no entra en ninguno de los tres, así que la táctica toma el
objetivo por condición de verificación terminada y reporta éxito — dejando el
cuerpo entero de la función envuelto en un solo `wp`. No reporta que falta un
spec, porque nunca lo intentó. Si un objetivo vuelve con un `wp` adentro, la
próxima jugada es suya.

Dos trampas menores de la misma clase. `core.option.Option.is_none` necesita su
propio lema `@[spec]` — es `let b ← is_some self; ok (b = false)`, y sin el lema
la táctica no lo puede atravesar; el loop de attestations encadena cuatro. Y el
spec del iterador está enunciado para la forma literal
`{ start := i, «end» := e }`, así que un `Range` que llega como variable hay que
desarmarlo antes o `mvcgen` no da el primer paso.

**Un axioma muerto puede pisar una definición real, y nada avisa.**
`Assumptions/FunsExternal.lean` todavía declaraba
`axiom stf.process_attestations` y `axiom stf.serialize_justifications` de
cuando las dos eran `--opaque`, con sus firmas viejas. No chocaban con las
definiciones generadas, porque ese archivo declara `stf.foo` mientras el código
generado declara `mini_stf.stf.foo` —dos nombres distintos— y con
`open mini_stf` el ambiguo `stf.foo` resuelve al axioma. Un teorema escrito así
compila, no prueba nada y parece correcto; sólo lo delata `#print axioms`. Los
dos axiomas ya no están, y ninguno aparece en la base de confianza de ningún
resultado de arriba.

El riesgo es estructural y no un descuido: hax siembra ese archivo una sola vez
y después no lo vuelve a mirar, así que al sacar un `--opaque` su axioma queda.
Cuando saquen un `--opaque`, saquen también su axioma.

## Qué les cuesta

**Tiempo, y ahora está medido.** Las reescrituras cambian estructuras de costo
esperado constante por recorridos. La primera versión que recibieron tenía
varios recorridos cuadráticos y ninguna medición. Ahora hay mediciones contra
su crate, y los dos peores casos tienen un atajo.

Las mediciones corren `process_block` de las dos versiones sobre el mismo
estado y el mismo bloque, armados a mano para que cada reescritura cueste lo
más posible, y exigen además el mismo resultado y el mismo estado final. Los
tiempos dependen de la máquina: lo que importa es la razón entre las columnas
y cómo crece con el tamaño. "Antes" es este crate en esa primera versión.

| Caso | Su código | Acá, antes | Acá, ahora |
|---|---|---|---|
| 1.024 raíces pendientes, bloque vacío | 0,3 ms | 1,7 ms | 0,2 ms |
| 4.096 raíces pendientes, bloque vacío | 1,2 ms | 27,5 ms | 0,8 ms |
| 16.384 raíces pendientes, bloque vacío | 5,7 ms | 516 ms | 3,3 ms |
| 65.536 raíces pendientes, bloque vacío | 32 ms | 8.065 ms | 14,7 ms |
| 262.100 raíces pendientes, bloque vacío | 169 ms | sin medir | 64 ms |
| 65.536 raíces pendientes, ocho votos a raíces nuevas | 33 ms | 8.244 ms | 21,3 ms |
| 16.384 raíces pendientes, ocho justificaciones | 4,9 ms | 515 ms | 4,4 ms |
| 4.096 raíces pendientes y 1.024 validadores, ocho justificaciones | 8,3 ms | 45,4 ms | 8,2 ms |
| historial de 262.100 slots, ocho justificaciones con la fuente lejos del objetivo | 32 ms | 81,5 ms | 36,6 ms |
| 4096 attestations con ocho datos distintos (bloque válido) | 7,9 ms | 16,6 a 22,1 ms | 7,9 ms |
| 4096 attestations con 4096 datos distintos (bloque rechazado) | 7,8 ms | 11,9 ms | 8,0 ms |
| 65.536 raíces pendientes en orden decreciente, bloque vacío | 27,6 ms | 43.504 ms | 20,7 ms |
| 262.100 raíces pendientes en orden decreciente, bloque vacío | 144 ms | sin medir | 107 ms |

**Con el parche, vuelto a medir el 14 dic.** La tabla es de antes del parche. Se
repitieron las mediciones contra su código con el parche aplicado, con el mismo
resultado y el mismo estado final en todos los casos. Los tiempos salieron algo
más altos en las dos columnas y la relación es la misma: con 65.536 raíces
pendientes y el bloque vacío, 42,3 ms su código y 16,3 ms éste; con las raíces
en orden decreciente, 37,3 y 25,4. Donde este crate tarda más es en las ocho
justificaciones con la fuente lejos del objetivo, 35,4 contra 47,5 ms: un 34 %
más, cuando en la tabla era un 15 %. Es una sola corrida, así que no sabemos
cuánto de esa diferencia es ruido.

**Lo que se arregló.** El caso que importaba es el de las primeras filas.
Cualquier bloque, aun vacío, arma el mapa de votos desde el estado y lo vuelve
a escribir, y las dos cosas buscaban cada raíz en una lista. Con 65.536 raíces
pendientes eran ocho segundos por bloque, 256 veces lo de ustedes, y crecía
con el cuadrado. Ahora crece como el de ustedes:

| Dónde | En su código | Acá |
|---|---|---|
| `construir_mapa_de_votos` | `collect()` a un `HashMap` | si las raíces del estado vienen en orden creciente, las agrega sin buscar; si no, ordena sus índices por mezcla y las agrega de menor a mayor |
| `serialize_justifications` | `get` del `HashMap`, una vez por raíz | `posiciones_de` averigua de una vez dónde está cada raíz, y busca de punta a punta sólo por las que agregó el bloque |
| `contar_datos_distintos` | `HashSet` | cada dato se compara con los distintos que hubo antes, no con todos los anteriores: en un bloque válido son a lo sumo ocho; si pasan de ocho, ordena los datos por mezcla y cuenta dónde cambian |
| `posicion`, `hay_raiz_cero`, `hay_slot_justificable`, `primer_bit_fuera_de_rango` | `get`, `any`, `find`: cortan al encontrar | cortan al encontrar |
| `sin`, `filtrado` | `remove` y `retain` en el lugar | arman el mapa de nuevo, pasando cada lista de votos sin copiarla |

Que los dos atajos dan lo mismo que el camino largo está demostrado, en **Los
atajos de costo no cambian lo que se calcula**.

**El estado con las raíces pendientes desordenadas** era lo que quedaba, y
son las dos últimas filas. Hasta la versión anterior costaba 38 segundos por
bloque con 65.536 raíces y casi once minutos cerca del tope de 262.144. La STF
nunca escribe un estado así, pero un nodo que cargue uno que no salió de su
propia STF, como un ancla de checkpoint-sync, lo puede traer. Ahora se ordenan
los índices de las raíces y el mapa se arma con las claves en orden, así que
tampoco se paga el cuadrado al volver a escribirlo. Qué está demostrado de ese
camino, y qué no, está en **El mapa de votos sin el caso cuadrático**. El
camino cuadrático quedó escrito como respaldo, y está demostrado que no corre
en ningún estado: **El ordenamiento por mezcla ordena**.

**Justificar** costaba el doble que en su código, porque `sin` y `filtrado`
armaban el mapa nuevo copiando cada lista de votos. Ahora la sacan del mapa
viejo y la pasan sin copiarla (`tomar_votos`), y en las mediciones tardan lo
mismo que su código. Lo que está demostrado de `sin` y de `filtrado` es lo de
antes, con los mismos enunciados, vuelto a demostrar sobre el código nuevo.
`tomar_votos` se apoya en el modelo que la biblioteca de hax da de
`mem::replace`, que es una definición y no un axioma: los axiomas de los
resultados no cambiaron.

**Un bloque rechazado por traer demasiados datos distintos** era lo que
quedaba de la lista de la revisión, y es la fila que dice bloque rechazado.
El error informa cuántos datos distintos hay, así que hay que contarlos
todos, y contarlos comparando cada uno contra los anteriores eran 8.386.560
comparaciones con 4096 attestations distintas: 14,5 ms contra 7,8 de su
código. Ahora, apenas los distintos pasan de ocho, se ordenan los índices de
los datos por mezcla, un chequeo valida ese orden y se cuentan las posiciones
donde el dato cambia. Tarda 8,0 ms. Que por ese camino el número es el mismo
está demostrado, en **Contar los datos distintos de un bloque rechazado**.

**Lo que sigue costando más que en su código.**

- **Una raíz nueva.** `poner_si_falta` recorre el mapa entero cuando la raíz no
  está. Son a lo sumo ocho por bloque.

Es el precio del subconjunto traducible: no hay `HashMap` ni closures, y el
mapa de votos es una lista.

**Lo que las mediciones no dicen.** Son tiempos de una función, sobre una
máquina, con entradas elegidas por nosotros. No son una cota: los teoremas
dicen que la función devuelve y qué camino toma, no cuánto tarda, y sobre el
costo no hay nada demostrado. Antes de llevar esto a producción habría que medirlo en su entorno
y con sus propias entradas adversarias. El detalle de cada medición, y cómo
correrlas, está en
[`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md).

**Código menos idiomático.** Un `for` con índices donde había
`.iter().filter().count()` es más feo y más fácil de leer mal. Eso es costo de
mantenimiento, y es el precio del ejercicio.

## Cómo meterlo en su árbol

El crate funciona tal como se entrega: lo clonan, corren `bash regenerar.sh`, y
la STF está en Lean. Nada de él queda pendiente de nuestro lado.

Si lo meten en `ethlambda` es decisión suya, y hay dos cosas de empaquetado en
el camino. La tercera es de código y está en la sección anterior: el costo de
las funciones reescritas.

**La clausura de dependencias tiene que estar libre de `dyn`.**
`state_transition` depende de `ethlambda-storage`, y un solo `dyn Error` en esa
dependencia aborta la extracción: 413 errores, cero archivos escritos. Charon
compila el crate *y todas sus dependencias*, pero Aeneas emite definiciones sólo
del crate local, así que se heredan las fallas de una dependencia sin heredar
sus definiciones.

**Los tipos tienen que vivir en el crate que se extrae.** Es la misma asimetría
vista del otro lado, y es la razón por la que `src/tipos.rs` es una copia de sus
definiciones y no un `use`. Chequeamos si la cadena de herramientas ofrece una
forma de evitar la copia, sobre un crate chico que no hacía más que tocar
`State` y `Block` de `ethlambda-types`. El manual de hax documenta
`--charon-args="--start-from <función>"`, que extrae una función *"along with
all its dependencies"* — y eso vale para el grafo de llamadas, no para los
tipos. La función salió traducida, el tipo no, y `TypesExternal_Template.lean`
salió vacío, así que la cadena de herramientas ni siquiera pide el tipo como
externo. El nombre que cuelga aparece en el `lake build`, no en la extracción. `--start-from`
cambia qué ítems emite Charon, no de qué crate define Aeneas, así que la copia
no es un atajo que tomamos: es la única ruta que la cadena de herramientas deja.

El costo de la copia es la deriva. Si `State` cambia, alguien tiene que
sincronizar `src/tipos.rs`. Los dos problemas desaparecen juntos si los tipos y
la STF terminan en un mismo crate, que es además lo que haría que el código
verificado **sea** el código de producción.

## Límites honestos

**Los teoremas valen sobre la copia adaptada, no sobre el código de
producción.** Entre los dos hay ocho funciones reescritas, cinco de la
transición y tres de la ventana, `MapaVotos` en lugar de un `HashMap`, nuestras
`SszList` y `SszBitlist`, un hash que no es SSZ, logging y métricas que no hacen
nada, y cinco modelos escritos a mano del lado de Lean. Lo que respalda que se
comportan igual son los tests, una comparación función por función hecha
leyendo, y la comparación ejecutada contra su crate. Una demostración de
refinamiento —producción, copia adaptada, definiciones traducidas— no existe. Lo
que existe es el eslabón de Lean hacia una especificación abstracta de la
transición entera, que determina el resultado y el estado; está en **La
transición entera, especificada sin estructuras de datos**. Del hash, en cambio,
los teoremas no dependen: del lado de Lean no está definido. Lo cuenta el
párrafo **El hash no es SSZ, y en Lean no está definido**, más abajo.

**La comparación con su crate es ejecutada, no demostrada.** Son 16.009
transiciones sin diferencia, no todas las posibles. Es contra una versión,
`db13562` con el parche, que no está publicada. El generador llega hasta estados
de 9 validadores y unas decenas de slots, salvo un caso que llena el historial.
La poda con raíces repetidas en el historial es un solo caso, armado a mano. Los
estados con miles de raíces pendientes, que es donde pesa el costo de las
reescrituras, están sólo en las mediciones de costo: veintidós bloques armados a
mano. Compara con el hash de ustedes en los dos lados, así que el hash sustituto
no se ejercita ahí. De un pánico compara que ocurra, no su mensaje. Y el puente
que convierte entre los dos juegos de tipos es código nuestro: cada comparación
verifica que convertir de ida y vuelta no cambie nada, pero se le cree.

**"No entra en pánico ni se cuelga" es sobre el programa traducido.** El
resultado final dice que la traducción de `state_transition` devuelve un valor
bajo sus hipótesis. No cubre quedarse sin memoria, ni el tiempo —ver **Qué les
cuesta**—, ni el logging y las métricas reales, ni el hash real, ni un error de
la cadena de herramientas al traducir. Sí cubre el desborde aritmético: en la
traducción una suma que desborda es una falla, así que demostrar que devuelve
es demostrar que no desborda, y ahí un build de debug y uno de release hacen lo
mismo.

**`process_slots` es el lazo de la especificación salvo que el hash del estado
sea cero.** Está demostrado en los dos sentidos: con el hash distinto de cero
coinciden, y con el hash en cero y más de un slot que avanzar dejan estados
distintos. Con SHA-256 no se alcanza en la práctica. Está en **`process_slots`
es el lazo de la especificación**.

**La regla de justificabilidad se corta en `2^62`.** Para distancias al
finalizado de `2^62` slots o más, `slot_is_justifiable_after` deja de reconocer
los pronics, y ahí se aparta de la especificación. Está demostrado y contado en
**Qué devuelven tres funciones, exacto**. No se alcanza en la práctica.

**El puente es contra un modelo de la especificación que no calcula hashes.**
El modelo en Lean de leanSpec no chequea la raíz del padre ni la del estado, y
no tiene el límite del historial. Por eso para la transición entera lo
demostrado va en una dirección: lo que el código acepta, el modelo lo acepta,
y deja el estado correspondiente. Las dos direcciones están sólo para
`process_attestations`. El modelo es de terceros y está fijado a un commit;
que sea fiel al leanSpec en Python no se demuestra acá. Corridos los dos sobre
26.144 casos, dejan el mismo estado salvo en 44, que traen una raíz pendiente
repetida en el estado de entrada: ahí el modelo no hace lo que hace el Python.
No pasa en un estado alcanzable. Vale con `usize` de 64 bits y con los targets
del bloque en slots menores que `2^62`.

**El hash no es SSZ, y en Lean no está definido.** En Rust, `hash_tree_root`
acá es un hash polinomial escrito a mano: mezcla los campos en un acumulador
de 64 bits. Dos estados distintos dan casi siempre raíces distintas, y con eso
alcanza para los tests; no es resistente a colisiones ni interoperable. Ese
sustituto no llega a Lean. Las cinco implementaciones se extraen con
`--opaque` y en `supuestos/FunsExternal.lean` quedan declaradas con `opaque`:
funciones de las que Lean conoce el tipo y nada más. No se pueden desplegar ni
reducir, así que ningún teorema de este paquete depende de qué hash es, y no
por cuidado nuestro sino porque no hay definición que usar. Lo único que los
teoremas le piden al hash es que devuelva, y va como hipótesis
(`HashDevuelve`).

Dos cosas que esto no es. No es un enunciado "para todo hash" adentro de Lean:
las funciones de la STF no reciben el hash como argumento, así que no hay sobre
qué cuantificar. Y no dice nada del hash real: que el `hash_tree_root` de
ustedes devuelve, y qué propiedades tiene, sigue afuera. Un `opaque` tampoco es
un axioma: Lean exige que el tipo tenga algún habitante y después no deja ver
cuál eligió, así que la base de confianza no cambia. Control: tres intentos de
mirar adentro del hash —desplegarlo, reducirlo y simplificarlo— y Lean rechaza
los tres.

**Hay hipótesis que el parche volvió innecesarias y que siguen escritas.** Las
demostraciones se rehicieron para que valgan sobre el código nuevo, no para
que pidan lo mínimo. Las que sabemos que sobran o que probablemente sobran: el
justificado en el historial, en `ST-7`; que no haya empate y `AnclaBien`, en el
puente; un hash por slot, en que el header no entra en pánico; y el source
anterior al target, en que `try_finalize` no entra en pánico. Los teoremas
valen; dicen menos de lo que podrían.

**La base de confianza no está vacía**, y lo que hay en ella está detallado en
**La base de confianza**, arriba: ocho axiomas nativos que vienen con la
traducción, veinte declaraciones nuestras que no afirman nada, y cinco
afirmaciones de modelado que sí hacemos.

**`ST-7` no está demostrada sobre un estado cualquiera.** Lo está sobre los
estados alcanzables desde el génesis, del primer bloque aceptado en adelante, y
sobre los que tienen el checkpoint justificado en el historial. Antes del
parche fuera de ahí era falsa. Ahora no tenemos un contraejemplo ni una
demostración.

**"Ordenado" es según nuestro modelo de la comparación.** Que el ordenamiento
de raíces ordena se apoya en que el `Ord` de `[u8; 32]` sea el orden
lexicográfico, que es una definición nuestra y no algo traducido por la
cadena de herramientas. La igualdad entre nodos está demostrada para lo que
escribe `serialize_justifications`, entre dos listas de pares con las mismas
entradas; no está relacionada con el `HashMap` de su código. Que el resultado
de `process_attestations` no depende de la estructura de datos sí está
demostrado, sobre una especificación que no nombra ninguna.

**Las funciones traducidas no se pueden ejecutar en Lean.** Lean las marca
`noncomputable`; entre otras cosas dependen de los axiomas de `fmt` que usa
`.expect()`. Se demuestra sobre ellas, pero no se las puede correr con `#eval`
para probar un caso concreto: la evidencia de que devuelven lo esperado en una
entrada dada son los tests de Rust.

**La ausencia de pánico es condicional.** Está demostrada para las doce
funciones de `stf.rs` y las cuatro de `justified_slots_ops`. Cinco de las doce
devuelven sin ninguna hipótesis. Las otras siete, `state_transition` entre
ellas, devuelven con las hipótesis de su sección. Una de esas hipótesis no se
puede demostrar en este paquete: que el hash devuelva.

**Del bloque queda pedido el límite de su lista de attestations.** El resultado
final sobre estados alcanzables pide que el bloque no traiga más de 4096
attestations. Es la capacidad del tipo, que el Rust garantiza y la traducción a
Lean no conserva. No es una condición sobre lo que el bloque dice, pero es una
hipótesis escrita y no un teorema.

**El invariante de la ventana supone `usize` de 64 bits.** Los resultados sobre
dónde termina la ventana llevan esa hipótesis explícita. Con el parche las
conversiones a `usize` están chequeadas, pero en 32 bits no están demostrados.
