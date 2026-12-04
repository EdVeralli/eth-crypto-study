# Comparación ejecutada entre `mini-stf` y el crate de ethlambda

Este crate corre los fuentes de [`../mini-stf`](../mini-stf/) al lado del
crate real de ethlambda, sobre las mismas entradas, y exige que hagan lo
mismo. No se traduce a Lean y no forma parte de `regenerar.sh`.

Es una comparación ejecutada, no una demostración. Dice que en los casos que
se generaron las dos versiones coinciden; no dice que coincidan siempre.

## Qué compara

`ethlambda-state-transition` en el commit `35c074b`, bajado por Cargo como
dependencia de git, contra los archivos de `../mini-stf/src`. Esos archivos no
se copian: `src/lib.rs` los incluye con `#[path]`, así que lo que se compara es
lo mismo que se traduce a Lean.

Hay una sola diferencia entre lo que se compila acá y lo que se traduce: el
hash. `mini-stf` trae un `hash_tree_root` sustituto, porque el de ethlambda
vive en una dependencia que la cadena de herramientas no traduce. Con hashes
distintos las dos versiones calculan raíces distintas y no hay nada que
comparar. Acá `build.rs` prende `hash_real`, que saca las cinco
implementaciones del sustituto, y [`src/puente.rs`](src/puente.rs) pone otras
cinco que convierten el valor al tipo de ethlambda y le piden la raíz a su
código.

Con el mismo hash en los dos lados se compara `state_transition` entera, que
es pública en los dos crates y pasa por las cuatro funciones reescritas. La
comparación pide igualdad, no parecido:

- el mismo resultado: las dos aceptan, o las dos rechazan con el mismo error
  y los mismos campos, o las dos entran en pánico;
- el mismo estado final, campo por campo, **también cuando rechazan**. Un
  bloque rechazado deja el estado a medio modificar, y tiene que quedar a medio
  modificar igual.

## Cómo correrlo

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

Tiene que terminar en `test result: ok. 29 passed`.

La primera vez necesita red y paciencia. Baja el compilador que fija
ethlambda (Rust 1.97.1), el repo de ethlambda y sus dependencias, y las
compila: el crate real arrastra RocksDB, BLS, KZG y un prover. Son unos diez
minutos y alrededor de 15 GB entre los cuatro volúmenes. Las corridas
siguientes tardan un minuto y medio.

`ARNES_CASOS=10` adelante de `bash` corre diez veces más casos al azar.

Las mediciones de costo son otro comando, `medir.sh`, con los mismos
volúmenes. Están más abajo, en "Cuánto tarda cada una".

## Qué corre

Veintinueve tests. Veinte son los de `mini-stf`, que acá corren con el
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
| `ventana_de_slots_justificados` | las cuatro operaciones de `justified_slots_ops`, en secuencias al azar sobre la misma ventana | 80.000 operaciones |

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
mal formados: las guardas rechazan antes. Donde sí aparecen es en la ventana
de slots, 14.414 veces, y coinciden. De un pánico se compara que ocurra, no su
mensaje.

## Los casos son siempre los mismos

Los números al azar salen de un generador con semilla fija
([`src/azar.rs`](src/azar.rs)), sin dependencias. Cada corrida genera
exactamente los mismos casos, y las cifras de arriba son las que imprime.

## Controles

Una comparación que nunca falla no dice nada si tampoco fallaría con el código
roto. Sembramos catorce diferencias en los fuentes de `mini-stf`, una por vez,
y corrimos esto. Las catorce se detectan:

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

El empate de slots sólo se ve sobre estados mal formados, y tiene que ser así:
en `mini-stf` está demostrado que desde el génesis esa diferencia no se puede
observar (`G7.st7_alcanzable`). En las 11.784 transiciones sobre estados
alcanzables el justificado nunca cambió de raíz sin cambiar de slot; sobre los
mal formados lo hizo 87 veces, igual en las dos versiones.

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
- **Es contra un commit.** `35c074b`, el mismo contra el que está hecho
  `mini-stf`. Si el código de ethlambda cambia, hay que mover el `rev` de
  `Cargo.toml` y volver a correr.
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
entre los veintinueve. Cada medición exige además el mismo resultado y el mismo
estado final en las dos versiones, así que son también la comparación sobre
estados grandes que el generador no produce.

Se mide `process_block` y no `state_transition` para dejar afuera el hash del
estado, que es el mismo código en los dos lados. Lo que sí queda adentro es el
hash del cuerpo del bloque, que `mini-stf` pide a ethlambda después de
convertir el cuerpo a sus tipos: en los bloques de 4096 attestations esa
conversión es parte de lo que se le cuenta a `mini-stf`.

Los tiempos dependen de la máquina. Lo que importa es la razón entre las dos
columnas y cómo crece con el tamaño.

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

## Archivos

| Archivo | Qué es |
|---|---|
| `Cargo.toml` | las dos dependencias de ethlambda, fijadas en `35c074b` |
| `Cargo.lock` | versionado: parte del de ethlambda en ese commit, así las dependencias son las suyas |
| `rust-toolchain.toml` | el compilador que fija ethlambda |
| `build.rs` | prende `hash_real` |
| `correr.sh` | el comando de la comparación |
| `medir.sh` | el comando de las mediciones de costo |
| `src/lib.rs` | incluye los fuentes de `../mini-stf/src` |
| `src/puente.rs` | conversión entre los dos juegos de tipos, y el hash real |
| `src/comparar.rs` | la comparación de una transición |
| `src/generador.rs` | bloques, attestations y estados mal formados |
| `src/azar.rs` | números al azar con semilla |
| `src/pruebas.rs` | los nueve tests |
| `src/costo.rs` | las mediciones de costo |
