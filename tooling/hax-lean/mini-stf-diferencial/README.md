# Comparación ejecutada entre `mini-stf` y el crate de ethlambda

Este crate corre los fuentes de [`../mini-stf`](../mini-stf/) al lado del
crate real de ethlambda, sobre las mismas entradas, y exige que hagan lo
mismo. No se traduce a Lean y no forma parte de `regenerar.sh`.

Es una comparación ejecutada, no una demostración. Dice que en los casos que
se generaron las dos versiones coinciden; no dice que coincidan siempre.

## Qué compara

`ethlambda-state-transition` en el commit `db13562` **con el parche que
ethlambda mandó en dic 2026**, contra los archivos de `../mini-stf/src`. El
parche no está publicado como commit: está en [`parche/`](parche/LEEME.md), y
`ethlambda-con-parche.sh` baja el commit, lo aplica y controla que los dos
archivos que cambia den el hash esperado. Queda en `ethlambda/`, que no se
versiona. Esos archivos no se copian: `src/lib.rs` los incluye con `#[path]`,
así que lo que se compara es lo mismo que se traduce a Lean.

Hay una sola diferencia entre lo que se compila acá y lo que se traduce: el
hash. `mini-stf` trae un `hash_tree_root` sustituto, porque el de ethlambda
vive en una dependencia que la cadena de herramientas no traduce. Con hashes
distintos las dos versiones calculan raíces distintas y no hay nada que
comparar. Acá `build.rs` prende `hash_real`, que saca las cinco
implementaciones del sustituto, y [`src/puente.rs`](src/puente.rs) pone otras
cinco que convierten el valor al tipo de ethlambda y le piden la raíz a su
código.

Con el mismo hash en los dos lados se compara `state_transition` entera, que
es pública en los dos crates y pasa por las cinco funciones reescritas. La
comparación pide igualdad, no parecido:

- el mismo resultado: las dos aceptan, o las dos rechazan con el mismo error
  y los mismos campos, o las dos entran en pánico;
- el mismo estado final, campo por campo, **también cuando rechazan**. Un
  bloque rechazado deja el estado a medio modificar, y tiene que quedar a medio
  modificar igual.

## Cómo correrlo

Para correr esto junto con todo lo demás, sin armar nada a mano, está
`bash ejecutar-todo.sh` en `tooling/hax-lean` (ver
[`../README.md`](../README.md)). Lo que sigue es cada comando por separado.

Desde `tooling/hax-lean`, con la imagen `hax-lean` ya armada (ver
[`../README.md`](../README.md)):

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" \
  -v dif-target:/target -e CARGO_TARGET_DIR=/target \
  -v dif-cargo-registry:/root/.cargo/registry \
  -v dif-cargo-git:/root/.cargo/git \
  -v dif-rustup:/root/.rustup \
  hax-lean bash /hax/mini-stf-diferencial/correr.sh
```

Tiene que terminar en `test result: ok. 39 passed`.

La primera vez necesita red y paciencia. Baja el compilador que fija
ethlambda (Rust 1.97.1), el repo de ethlambda y sus dependencias, y las
compila: el crate real arrastra RocksDB, BLS, KZG y un prover. Son unos diez
minutos y alrededor de 15 GB entre los cuatro volúmenes. Las corridas
siguientes tardan un minuto y medio.

`ARNES_CASOS=10` adelante de `bash` corre diez veces más casos al azar.

Las mediciones de costo son otro comando, `medir.sh`, con los mismos
volúmenes. Están más abajo, en "Cuánto tarda cada una".

## Qué corre

Treinta y nueve tests. Treinta son los de `mini-stf`, que acá corren con el
hash real. Los otros nueve son la comparación:

| Test | Qué compara | Casos |
|---|---|---|
| `el_genesis_es_el_mismo` | `State::from_genesis` de los dos lados | 5 |
| `guion_desde_el_genesis` | una cadena de bloques armada a mano hasta el slot 60, con slots salteados; sobre cada estado, ocho bloques que tienen que rechazarse | 486 transiciones |
| `bloques_al_azar_desde_el_genesis` | 300 cadenas de bloques al azar desde el génesis, de 1 a 9 validadores: todos los estados son alcanzables | 11.784 transiciones |
| `estados_mal_formados` | 600 estados alcanzables a los que se les rompe un invariante, y bloques al azar encima | 3.734 transiciones |
| `el_limite_del_historial` | un bloque que llena el historial justo, y dos que lo pasarían | 3 transiciones |
| `la_poda_en_el_borde` | un estado armado a mano donde la finalidad avanza con una raíz pendiente en el slot finalizado y otra en el siguiente: se poda una y queda la otra | 1 transición |
| `la_poda_con_raices_repetidas_en_el_historial` | el mismo estado, con un historial que repite dos raíces: una las dos veces en el slot finalizado o antes, y otra una vez antes y otra después. Se poda la primera y queda la segunda | 1 transición |
| `funciones_publicas_sin_cambios` | `slot_is_justifiable_after`, `is_proposer` y `attestation_data_matches_chain`, llamadas directo | 450.000 llamadas |
| `ventana_de_slots_justificados` | las cuatro operaciones de `justified_slots_ops`, en secuencias al azar sobre la misma ventana; las que no entran tienen que dar el mismo error | 80.000 operaciones |

Son 16.009 transiciones comparadas: 9.579 aceptadas y 6.430 rechazadas. En
ninguna hubo diferencia.

`funciones_publicas_sin_cambios` mira además un caso puntual: la distancia
pronic `2^31 · (2^31 + 1)`, donde `slot_is_justifiable_after` responde `false`
porque `4·delta` no entra en 64 bits. En `mini-stf` eso está demostrado
(`EX.slot_is_justifiable_pronic_grande`); acá se confirma que el Rust de los
dos lados hace eso mismo, y que el pronic anterior, que sí entra, da `true`.

Cada test imprime cuántos casos de cada clase comparó, y falla si no pasó por
lo que dice cubrir. Un test que no llega a ejercitar un error no cuenta como
que lo comparó.

**Los errores.** `state_transition` puede devolver catorce errores. Trece
aparecen en las comparaciones. El que falta, `SlotMismatch`, no se puede
alcanzar desde `state_transition`: `process_slots` deja el slot del estado
igual al del bloque antes de que se lo compare.

**Los rechazos que modifican el estado.** De los 6.430 rechazos, 5.116 dejan
el estado distinto de como estaba. Ese estado a medio modificar también se
compara.

**Los estados mal formados.** Doce clases de rotura: el justificado apuntando
a una raíz que no está en el historial, una raíz pendiente repetida, raíces
pendientes desordenadas, en cero o fuera del historial, un largo de votos que
no cierra, la ventana de slots cambiada, cero validadores, validadores de más,
el finalizado cambiado, el historial de otro largo y el header más nuevo que
el estado.

**Los pánicos.** En las transiciones no apareció ninguno, ni en los estados
mal formados: las guardas rechazan antes. En la ventana de slots tampoco: los
14.414 pedidos que no caben, que antes del parche eran pánicos, ahora dan el
mismo error en los dos lados, y el test exige que no haya ninguno. De un pánico
se compararía que ocurra, no su mensaje.

## Los casos son siempre los mismos

Los números al azar salen de un generador con semilla fija
([`src/azar.rs`](src/azar.rs)), sin dependencias. Cada corrida genera
exactamente los mismos casos, y las cifras de arriba son las que imprime.

## Controles

Una comparación que nunca falla no dice nada si tampoco fallaría con el código
roto. Los controles que siguen son de antes del parche y no se repitieron, así
que las cuentas de tests son las de entonces. Sembramos catorce diferencias en
los fuentes de `mini-stf`, una por vez, y corrimos esto. Las catorce se
detectan:

| Diferencia sembrada | La detecta |
|---|---|
| tragarse el error de `is_valid_vote` | guion, al azar, mal formados |
| el empate de slots con `>` en vez de `>=` | mal formados |
| un cero de menos al rellenar slots vacíos | guion, al azar, mal formados, límite |
| contar todas las attestations y no las distintas | al azar, mal formados |
| no podar la raíz que falta del historial | mal formados |
| no avanzar el tramo al escribir los votos | guion, al azar, mal formados |
| serializar aunque haya error | al azar, mal formados |
| ante una raíz repetida, quedarse con la primera | mal formados |
| no ordenar las raíces | al azar, mal formados |
| no ver nunca un slot justificable en el medio | guion, al azar, mal formados |
| la supermayoría con `>` estricto | al azar, mal formados |
| informar el último bit fuera de rango, no el primero | al azar, mal formados |
| no sacar del mapa la raíz que se justificó | guion, al azar, mal formados, poda |
| podar también el slot siguiente al finalizado | mal formados, poda |

Cuatro de las catorce no las detecta ninguno de los veinte tests de
`mini-stf`: la supermayoría estricta, el slot justificable en el medio, el bit
fuera de rango y la poda del slot siguiente.

El empate de slots sólo se veía sobre estados mal formados, y tenía que ser así:
en `mini-stf` está demostrado que desde el génesis no se da
(`JB.sin_empate_alcanzable`). Antes del parche, sobre los mal formados el
justificado cambió de raíz sin cambiar de slot 87 veces, igual en las dos
versiones. Con el parche no pasa en ninguno, y el test lo exige.

La primera versión del generador dejaba pasar dos de las catorce. Por eso
existe `la_poda_en_el_borde`, y por eso los votos pueden traer varios bits
fuera de rango a la vez.

Cuando se cambiaron las reescrituras para bajar el costo sembramos seis
diferencias más, en el código nuevo. Las seis se detectan:

| Diferencia sembrada | La detecta |
|---|---|
| dar por ordenadas dos raíces pendientes iguales seguidas | mal formados, y un test de `mini-stf` |
| armar siempre el mapa sin buscar, sin mirar el orden | mal formados, y un test de `mini-stf` |
| no buscar la posición de una raíz cuando la pista falla | al azar, mal formados, y un test de `mini-stf` |
| mirar sólo el primer slot entre la fuente y el objetivo | al azar, mal formados |
| comparar cada dato sólo contra el último visto | al azar, mal formados, y un test de `mini-stf` |
| no cortar en el primer bit fuera de rango | al azar, mal formados |

Y cuando se sacó el caso cuadrático de las raíces desordenadas, el 3 dic, dos
más, sobre el camino que ordena. Las dos se detectan:

| Diferencia sembrada | La detecta |
|---|---|
| ante una raíz pendiente repetida, quedarse con los votos de la primera aparición | mal formados, y dos tests de `mini-stf` |
| al armar el mapa desde el orden, leer los votos de otro tramo | mal formados, y dos tests de `mini-stf` |

Y el 4 dic, al sumar la poda con raíces repetidas en el historial, una más,
en el mapa de raíces a slots:

| Diferencia sembrada | La detecta |
|---|---|
| de una raíz repetida en el historial, quedarse con el primer slot y no con el último | `la_poda_con_raices_repetidas_en_el_historial` |

Es el único de los veintinueve tests que falla con esa diferencia. Los otros
veintiocho pasan: hasta ese día nada la detectaba.

## Qué no dice

- **No es una demostración.** Son 16.009 transiciones, no todas. Lo que queda
  demostrado está en Lean, sobre `mini-stf`; esto es evidencia de que
  `mini-stf` hace lo mismo que el original, no una prueba.
- **Es contra una versión.** `db13562` con el parche, la misma de la que sale
  `mini-stf`. Si el código de ethlambda cambia, hay que mover el commit y los
  hashes de `ethlambda-con-parche.sh` y de `../mini-stf/copia-esperada.txt`, y
  volver a correr.
- **El hash sustituto no se ejercita.** Acá las dos versiones usan el hash de
  ethlambda. El sustituto sólo corre en los tests de `mini-stf` y en la
  traducción.
- **El generador llega hasta donde llega.** Estados de hasta 9 validadores y
  unas decenas de slots, salvo el test del límite del historial. Los estados
  grandes, con miles de raíces pendientes, no salen del generador: están
  armados a mano en las mediciones de costo, que también comparan el
  resultado y el estado final.
- **Las raíces repetidas en el historial son un solo caso.** Ninguna de las
  doce clases de rotura repite una raíz en el historial, y en los estados
  alcanzables sólo se repite la raíz cero de los slots salteados, que nunca
  está pendiente cuando se llega a la poda. La poda sobre un historial así
  se compara en un caso armado a mano. Qué hace `mini-stf` con cualquier
  historial está demostrado (`RTS.construir_rts_exacta`).
- **Las conversiones se creen.** `src/puente.rs` copia campo por campo entre
  los dos juegos de tipos. Cada comparación verifica que convertir de ida y
  vuelta no cambie nada, pero el puente es código nuestro.

## Cuánto tarda cada una

La comparación de arriba dice que las dos versiones hacen lo mismo. No dice
cuánto tardan, y las reescrituras de `mini-stf` cambian estructuras de costo
constante por recorridos. [`src/costo.rs`](src/costo.rs) lo mide: arma a mano
estados y bloques elegidos para que cada reescritura cueste lo más posible,
corre `process_block` de las dos versiones sobre lo mismo, y anota el menor
tiempo de cada una.

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" \
  -v dif-target:/target -e CARGO_TARGET_DIR=/target \
  -v dif-cargo-registry:/root/.cargo/registry \
  -v dif-cargo-git:/root/.cargo/git \
  -v dif-rustup:/root/.rustup \
  hax-lean bash /hax/mini-stf-diferencial/medir.sh
```

Compila con optimización, que es otra compilación entera del crate de
ethlambda: la primera vez tarda unos ocho minutos. Después, un minuto.

Son seis tests marcados `#[ignore]`: no corren con `correr.sh` y no cuentan
entre los treinta y nueve. Cada medición exige además el mismo resultado y el
mismo estado final en las dos versiones, así que son también la comparación
sobre estados grandes que el generador no produce.

Se mide `process_block` y no `state_transition` para dejar afuera el hash del
estado, que es el mismo código en los dos lados. Lo que sí queda adentro es el
hash del cuerpo del bloque, que `mini-stf` pide a ethlambda después de
convertir el cuerpo a sus tipos: en los bloques de 4096 attestations esa
conversión es parte de lo que se le cuenta a `mini-stf`.

Los tiempos dependen de la máquina. Lo que importa es la razón entre las dos
columnas y cómo crece con el tamaño.

Las tablas de abajo son de antes del parche de ethlambda. El 14 dic se repitió
todo con el parche: mismo resultado y mismo estado final en cada caso, tiempos
algo más altos en las dos columnas y la misma relación entre ellas. La excepción
son las ocho justificaciones lejanas: 35,4 ms ethlambda y 47,5 `mini-stf`, un
34 % más en lugar de un 15 %. Es una sola corrida.

**Raíces pendientes, que es donde estaba el problema.** El estado tiene `R`
raíces esperando justificación, en orden, con 4 validadores. Cualquier bloque,
aun vacío, arma el mapa de votos desde el estado y lo vuelve a escribir.

| Caso | ethlambda | mini-stf |
|---|---|---|
| 1.024 raíces, bloque vacío | 0,37 ms | 0,19 ms |
| 4.096 raíces, bloque vacío | 1,2 ms | 0,78 ms |
| 16.384 raíces, bloque vacío | 5,7 ms | 3,3 ms |
| 65.536 raíces, bloque vacío | 32,3 ms | 14,7 ms |
| 262.100 raíces, bloque vacío | 169 ms | 63,6 ms |
| 1.024 raíces, ocho votos a raíces nuevas | 0,28 ms | 0,30 ms |
| 4.096 raíces, ocho votos a raíces nuevas | 1,2 ms | 1,1 ms |
| 16.384 raíces, ocho votos a raíces nuevas | 5,8 ms | 4,6 ms |
| 65.536 raíces, ocho votos a raíces nuevas | 33,4 ms | 21,3 ms |
| 262.100 raíces, ocho votos a raíces nuevas | 181 ms | 92,4 ms |
| 4.096 raíces, ocho justificaciones | 1,2 ms | 1,1 ms |
| 16.384 raíces, ocho justificaciones | 4,9 ms | 4,4 ms |
| 4.096 raíces y 1.024 validadores, ocho justificaciones | 8,3 ms | 8,2 ms |

Antes de sacar las búsquedas repetidas, con 65.536 raíces y el bloque vacío
`mini-stf` tardaba 8.065 ms: 256 veces lo de ethlambda, y crecía con el
cuadrado. Justificar costaba el doble (2,4, 10,2 y 17,3 ms en las tres
últimas filas) porque `sin` y `filtrado` copiaban cada lista de votos al armar
el mapa nuevo; ahora la pasan sin copiarla. Esas tres filas son de una corrida
posterior a las demás.

**Las búsquedas que ahora cortan.**

| Caso | ethlambda | mini-stf |
|---|---|---|
| historial de 262.100 slots, una justificación con la fuente lejos del objetivo | 29,9 ms | 38,1 ms |
| lo mismo, ocho justificaciones | 31,9 ms | 36,6 ms |
| un bit fuera de rango en el lugar 1 de 4096 | 0,012 ms | 0,014 ms |
| 262.100 raíces pendientes, la primera en cero | 0,85 ms | 0,60 ms |

Con ocho justificaciones lejanas `mini-stf` tardaba 81,5 ms, porque recorría
el rango entero ocho veces.

**Contar los datos distintos de un bloque de 4096 attestations.**

| Caso | ethlambda | mini-stf |
|---|---|---|
| ocho datos, alternados (bloque válido) | 7,9 ms | 7,9 ms |
| ocho datos, el octavo recién desde la mitad (bloque válido) | 8,3 ms | 7,9 ms |
| 4096 datos distintos (bloque rechazado) | 7,8 ms | 8,0 ms |

Casi todo ese tiempo es el hash del cuerpo del bloque. En los bloques válidos
`mini-stf` tardaba 16,6 y 22,1 ms. El bloque rechazado tardaba 14,5 ms: para
decir cuántos datos distintos hay, que es un campo del error, comparaba cada
uno contra todos los anteriores, 8.386.560 comparaciones. Ahora, apenas los
distintos pasan de ocho, ordena los datos por mezcla y cuenta dónde cambian.

**Las raíces pendientes en orden decreciente.** Es un estado que la STF no
escribe:

| Caso | ethlambda | mini-stf |
|---|---|---|
| 1.024 raíces al revés, bloque vacío | 0,27 ms | 0,28 ms |
| 4.096 raíces al revés, bloque vacío | 1,2 ms | 1,2 ms |
| 16.384 raíces al revés, bloque vacío | 5,4 ms | 5,1 ms |
| 65.536 raíces al revés, bloque vacío | 27,6 ms | 20,7 ms |
| 262.100 raíces al revés, bloque vacío | 144 ms | 107 ms |

`serialize_justifications` deja las raíces en orden creciente, y eso en
`mini-stf` está demostrado. Pero un nodo puede cargar un estado que no salió
de su propia STF. Hasta el 3 dic ese caso costaba el cuadrado: con 65.536
raíces `mini-stf` tardaba 38.593 ms, mil veces lo de ethlambda, y con 262.100,
648.823 ms, casi once minutos por bloque. Ahora, cuando las raíces no vienen
en orden, `mini-stf` ordena sus índices por mezcla y arma el mapa con las
claves en orden, así que tampoco paga el cuadrado al volver a escribirlo ni
en el ordenamiento por inserción de la serialización.

Las filas de 262.100 raíces, que es el tamaño máximo con el historial lleno,
salen sólo con `COSTO_MAXIMO=1` adelante de `bash`.

## Los mismos casos, por la especificación

Los casos que compara este crate se pueden correr también por la
especificación, que existe dos veces: el original en Python
([`leanEthereum/leanSpec`](https://github.com/leanEthereum/leanSpec)) y el
modelo en Lean que usa `mini-stf` para sus teoremas
([`NyxFoundation/formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec)),
que es una traducción a mano de ese Python. Con eso cada bloque tiene cuatro
respuestas: ethlambda, `mini-stf`, el Python y el modelo en Lean.

Sirve para dos cosas que las demostraciones no alcanzan. Los teoremas hablan
de `mini-stf`, no del código de ethlambda: acá el que se compara con la
especificación es ethlambda. Y el modelo en Lean se cree fiel al Python: acá
se los corre a los dos sobre las mismas entradas.

El resumen de lo que dio, en un solo documento y con el comando para
comprobarlo, está en [`INFORME_MODELO_LEAN.md`](INFORME_MODELO_LEAN.md).

### Cómo correrlo

Son tres pasos, desde `tooling/hax-lean`. El primero es la comparación de
siempre con una variable más, que deja cada caso en `salida/casos.txt`:

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" \
  -v dif-target:/target -e CARGO_TARGET_DIR=/target \
  -e VOLCAR_CASOS=/hax/mini-stf-diferencial/salida/casos.txt \
  -v dif-cargo-registry:/root/.cargo/registry \
  -v dif-cargo-git:/root/.cargo/git \
  -v dif-rustup:/root/.rustup \
  hax-lean bash /hax/mini-stf-diferencial/correr.sh
```

El segundo corre el Python y deja lo que dio en `salida/python.txt`. Usa otra
imagen, con Python 3.12 y `uv`:

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" -v spec-python:/spec \
  ghcr.io/astral-sh/uv:python3.12-bookworm-slim \
  bash /hax/mini-stf-diferencial/python.sh
```

El tercero corre el modelo en Lean y compara. Necesita el build de Lean de
`mini-stf` ya hecho (`regenerar.sh`), que es el que baja y compila el modelo:

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" -v hax-elan:/root/.elan \
  hax-lean bash /hax/mini-stf/oraculo.sh \
  /hax/mini-stf-diferencial/salida/casos.txt \
  /hax/mini-stf-diferencial/salida/python.txt
```

Los dos últimos salen con error si aparece una diferencia que no está entre
las esperadas. El Python tarda unos veinte segundos y el modelo en Lean unos
dos minutos; la primera vez el Python además baja leanSpec y sus
dependencias. `salida/` no se versiona.

### Qué dio

Son 26.144 casos. Son más que las 16.009 transiciones de arriba porque acá
entran todas las llamadas a la comparación, también las que los tests hacen
para llegar a un estado y no suman en sus totales. Dos casos del límite del
historial no se vuelcan, por tamaño.

ethlambda contra el Python:

| Casos | ethlambda | Python |
|---:|---|---|
| 16.176 | acepta | acepta, con la misma raíz del estado final |
| 9.967 | rechaza | rechaza, con el motivo que corresponde |
| 1 | rechaza por el tope del historial | excepción al armar la lista |

El modelo en Lean contra el Python:

| Casos | Python | Modelo en Lean |
|---:|---|---|
| 16.132 | acepta | acepta, con el mismo estado |
| 44 | acepta | acepta, con otro estado |
| 8.482 | rechaza, sin hash de por medio | rechaza, con el error que corresponde |
| 1.485 | rechaza por una raíz que no coincide | no tiene ese chequeo: no se compara |
| 1 | excepción | no se compara |

El modelo en Lean contra ethlambda da lo mismo que contra el Python en los
16.132, y fuera de eso difiere en los mismos 44 casos, todos sobre estados que
no cumplen las hipótesis del teorema que une `mini-stf` con el modelo
(`MOD.transicion_modelo`).

**En los estados alcanzables desde el génesis no hay ninguna diferencia entre
los tres.** Todas las de abajo salen de `estados_mal_formados`, que rompe un
invariante a propósito.

### Las diferencias, una por una

- **Los 44: el modelo en Lean no es fiel al Python.** Pasa cuando el estado
  de entrada trae una raíz pendiente más de una vez. El Python arma un
  diccionario de raíz a votos, así que la raíz queda una sola vez, con los
  votos de su última aparición. El modelo arma una lista
  (`unpackJustifications`) y no saca las repetidas: la raíz sale dos veces en
  el estado final, las dos con los votos de la primera. ethlambda hace lo
  mismo que el Python. Los 44 casos tienen todos una raíz pendiente repetida
  en la entrada; es lo único que encontró esta comparación sobre el modelo.
  No toca lo demostrado: el teorema ya pide que las raíces pendientes no se
  repitan, y en un estado alcanzable no se repiten.
- **El empate de slots, que ya no está.** Antes del parche había 87 casos en que
  ethlambda aceptaba y el Python llegaba al final con otro estado: ante un voto
  al mismo slot que el justificado, ethlambda tomaba el checkpoint nuevo y la
  especificación conservaba el viejo. Con la comparación estricta coinciden los
  87. Tres de ellos traen además una raíz pendiente repetida, y por eso los del
  punto anterior pasaron de 41 a 44.
- **El tope del historial.** ethlambda rechaza el bloque antes de hacer crecer
  el historial; en el Python salta una excepción al armar la lista, y el
  modelo en Lean no tiene topes de tamaño.
- **Los chequeos de hash.** El modelo en Lean no calcula ningún hash, así que
  no tiene los dos rechazos que comparan una raíz, la del padre y la del
  estado final. Ante un bloque así acepta, o rechaza más adelante por otra
  cosa.

### El ejemplo mínimo, con un solo comando

La diferencia de los 44 se puede comprobar sin correr nada de lo anterior.
[`raiz-repetida/reproducir.sh`](raiz-repetida/reproducir.sh) baja las dos
especificaciones en sus commits y el compilador de Lean que fija el modelo, y
corre el mismo ejemplo por las dos. No usa `mini-stf` ni ethlambda. Desde
`tooling/hax-lean`:

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax:ro" -v raiz-repetida:/spec \
  ghcr.io/astral-sh/uv:python3.12-bookworm-slim \
  bash /hax/mini-stf-diferencial/raiz-repetida/reproducir.sh
```

El repositorio se monta de sólo lectura; lo que baja y compila queda en el
volumen `raiz-repetida`. El ejemplo es un validador, la misma raíz pendiente
dos veces, los votos `[true, false]` y ninguna attestation: está en
[`raiz-repetida/ejemplo.py`](raiz-repetida/ejemplo.py) para el Python y en
[`raiz-repetida/Ejemplo.lean`](raiz-repetida/Ejemplo.lean) para el modelo, y
cada uno llama a `process_attestations` de su lado. Da:

```text
  leanSpec en Python  (cce7955):  raices=1 votos=[false]
  modelo en Lean      (ba72845):  raices=2 votos=[true, true]

Reproducido: el Python junta la raiz repetida y el modelo en Lean no.
```

Sale con 0 si da eso y con 1 si da otra cosa. Corrido el 10 dic 2026 con el
volumen vacío: 109 segundos, salida 0; la segunda vez, 2 segundos. Como
control, el mismo ejemplo con la raíz una sola vez en el lado de Lean da
`raices=1 votos=[false]` en los dos, y el script sale con 1.

El Python de este ejemplo es leanSpec sin tocar los tipos: las claves son de
52 bytes, como las declara. Lo único reemplazado es la biblioteca de firmas.

### Lo que no es la especificación tal cual

El Python se corre con dos adaptaciones, declaradas en
[`python/correr_spec.py`](python/correr_spec.py):

- **La biblioteca de firmas se reemplaza por un módulo vacío.** leanSpec la
  importa al cargar sus tipos y compilarla pide Rust. La transición de estado
  no verifica firmas y no la llama.
- **Las claves de los validadores se leen de 32 bytes**, que es lo que usa
  ethlambda; leanSpec las declara de 52. La transición no mira
  las claves: sólo entran en la raíz del estado. Con 32 bytes las raíces del
  Python son las de ethlambda y se pueden comparar.

El Python es leanSpec en el commit `cce7955`, del 30 jul 2026, que es la fecha
del modelo en Lean. El repositorio de leanSpec se archivó el 29 nov 2026;
entre una fecha y la otra la transición de estado no cambió.

### Qué no dice

- **No es una demostración.** Son 26.144 casos. Que el modelo en Lean es fiel
  al Python sigue sin estar demostrado: ahora está probado sobre esos casos,
  con una diferencia encontrada.
- **Del modelo se compara lo que el modelo tiene.** El slot, el último header
  sin sus dos raíces, los dos checkpoints, el historial, la ventana, las
  raíces pendientes y los votos. Contra el Python, ethlambda se compara por
  la raíz del estado entero.
- **El oráculo es un programa nuestro.** `Oraculo.lean` no demuestra nada: lee
  los casos, llama a `State.transition` del modelo y compara. Si lee mal un
  campo, compara mal.
- **No hay un control negativo armado.** Lo que hubo fue un error nuestro al
  escribir los bits del Python, que hizo saltar los 16.089 casos que aceptaban
  entonces.

## Archivos

| Archivo | Qué es |
|---|---|
| `Cargo.toml` | las dos dependencias de ethlambda, leídas de `ethlambda/` |
| `ethlambda-con-parche.sh` | baja ethlambda en `db13562`, le aplica el parche y controla los hashes; lo llaman `correr.sh` y `medir.sh` |
| `parche/` | el parche de ethlambda, sin tocar, y un `LEEME.md` que dice de dónde salió |
| `Cargo.lock` | versionado: parte del de ethlambda en ese commit, así las dependencias son las suyas |
| `rust-toolchain.toml` | el compilador que fija ethlambda |
| `build.rs` | prende `hash_real` |
| `correr.sh` | el comando de la comparación |
| `medir.sh` | el comando de las mediciones de costo |
| `python.sh` | corre los casos por la especificación en Python |
| `python/correr_spec.py` | el programa que hace eso, y la comparación con ethlambda |
| `INFORME_MODELO_LEAN.md` | el informe de la comparación con la especificación, en un solo documento |
| `raiz-repetida/reproducir.sh` | corre el ejemplo mínimo de la raíz pendiente repetida por el Python y por el modelo en Lean |
| `raiz-repetida/ejemplo.py` | el ejemplo, para el Python |
| `raiz-repetida/Ejemplo.lean` | el ejemplo, para el modelo en Lean |
| `src/lib.rs` | incluye los fuentes de `../mini-stf/src` |
| `src/puente.rs` | conversión entre los dos juegos de tipos, y el hash real |
| `src/comparar.rs` | la comparación de una transición |
| `src/generador.rs` | bloques, attestations y estados mal formados |
| `src/azar.rs` | números al azar con semilla |
| `src/volcar.rs` | escribe cada caso comparado en un archivo, si se lo piden |
| `src/pruebas.rs` | los nueve tests |
| `src/costo.rs` | las mediciones de costo |
