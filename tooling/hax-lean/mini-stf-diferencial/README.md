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

Tiene que terminar en `test result: ok. 26 passed`.

La primera vez necesita red y paciencia. Baja el compilador que fija
ethlambda (Rust 1.97.1), el repo de ethlambda y sus dependencias, y las
compila: el crate real arrastra RocksDB, BLS, KZG y un prover. Son unos diez
minutos y alrededor de 15 GB entre los cuatro volúmenes. Las corridas
siguientes tardan un minuto y medio.

`ARNES_CASOS=10` adelante de `bash` corre diez veces más casos al azar.

## Qué corre

Veintiséis tests. Dieciocho son los de `mini-stf`, que acá corren con el hash
real. Los otros ocho son la comparación:

| Test | Qué compara | Casos |
|---|---|---|
| `el_genesis_es_el_mismo` | `State::from_genesis` de los dos lados | 5 |
| `guion_desde_el_genesis` | una cadena de bloques armada a mano hasta el slot 60, con slots salteados; sobre cada estado, ocho bloques que tienen que rechazarse | 486 transiciones |
| `bloques_al_azar_desde_el_genesis` | 300 cadenas de bloques al azar desde el génesis, de 1 a 9 validadores: todos los estados son alcanzables | 11.784 transiciones |
| `estados_mal_formados` | 600 estados alcanzables a los que se les rompe un invariante, y bloques al azar encima | 3.734 transiciones |
| `el_limite_del_historial` | un bloque que llena el historial justo, y dos que lo pasarían | 3 transiciones |
| `la_poda_en_el_borde` | un estado armado a mano donde la finalidad avanza con una raíz pendiente en el slot finalizado y otra en el siguiente: se poda una y queda la otra | 1 transición |
| `funciones_publicas_sin_cambios` | `slot_is_justifiable_after`, `is_proposer` y `attestation_data_matches_chain`, llamadas directo | 450.000 llamadas |
| `ventana_de_slots_justificados` | las cuatro operaciones de `justified_slots_ops`, en secuencias al azar sobre la misma ventana | 80.000 operaciones |

Son 16.008 transiciones comparadas: 9.578 aceptadas y 6.430 rechazadas. En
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

Cuatro de las catorce no las detecta ninguno de los dieciocho tests de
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

## Qué no dice

- **No es una demostración.** Son 16.008 transiciones, no todas. Lo que queda
  demostrado está en Lean, sobre `mini-stf`; esto es evidencia de que
  `mini-stf` hace lo mismo que el original, no una prueba.
- **Es contra un commit.** `35c074b`, el mismo contra el que está hecho
  `mini-stf`. Si el código de ethlambda cambia, hay que mover el `rev` de
  `Cargo.toml` y volver a correr.
- **El hash sustituto no se ejercita.** Acá las dos versiones usan el hash de
  ethlambda. El sustituto sólo corre en los tests de `mini-stf` y en la
  traducción.
- **El generador llega hasta donde llega.** Estados de hasta 9 validadores y
  unas decenas de slots, salvo el test del límite del historial. No genera
  estados con miles de raíces pendientes, que es donde está el costo
  cuadrático de las reescrituras.
- **Las conversiones se creen.** `src/puente.rs` copia campo por campo entre
  los dos juegos de tipos. Cada comparación verifica que convertir de ida y
  vuelta no cambie nada, pero el puente es código nuestro.

## Archivos

| Archivo | Qué es |
|---|---|
| `Cargo.toml` | las dos dependencias de ethlambda, fijadas en `35c074b` |
| `Cargo.lock` | versionado: parte del de ethlambda en ese commit, así las dependencias son las suyas |
| `rust-toolchain.toml` | el compilador que fija ethlambda |
| `build.rs` | prende `hash_real` |
| `correr.sh` | el comando |
| `src/lib.rs` | incluye los fuentes de `../mini-stf/src` |
| `src/puente.rs` | conversión entre los dos juegos de tipos, y el hash real |
| `src/comparar.rs` | la comparación de una transición |
| `src/generador.rs` | bloques, attestations y estados mal formados |
| `src/azar.rs` | números al azar con semilla |
| `src/pruebas.rs` | los ocho tests |
