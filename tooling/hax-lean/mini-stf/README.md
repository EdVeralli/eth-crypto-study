# mini-stf — la STF de ethlambda en un crate solo

> **Para LambdaClass hay otro documento: [`PROPOSAL.md`](PROPOSAL.md), en
> inglés, y su par en castellano, [`PROPUESTA.md`](PROPUESTA.md).** Ese es el
> entregable — qué es suyo y qué es nuestro, qué cambió en
> cada función, qué cuesta y cómo correrlo. Este README es nuestra bitácora:
> tiene el camino, los errores y las reglas que fuimos encontrando.

Esta bitácora está en orden cronológico y conserva los números de cada etapa.
El estado final está en [`PROPUESTA.md`](PROPUESTA.md) /
[`PROPOSAL.md`](PROPOSAL.md); donde un número de acá difiere, vale el de la
propuesta.


Crate armado para pasar la transición de estado de ethlambda por la cadena de
herramientas Rust → Lean (`hax` + Charon + Aeneas).

## Por qué existe

Charon compila el crate **y todas sus dependencias**, pero Aeneas sólo **emite
definiciones del crate local**. Los tipos que vienen de una dependencia salen
nombrados y sin definir, y el Lean generado no tipa. Lo medimos: un crate de
prueba que importaba `ethlambda-types` generó `Funs.lean` con firmas que
mencionan `ethlambda_types.state.State`, y un `Types.lean` con el namespace
vacío.

Para que `State` y `Block` existan del otro lado tienen que estar **adentro del
crate que se extrae**. De ahí este crate.

## Qué hay adentro

| módulo | de dónde sale | líneas |
|---|---|---|
| `stf` | **copia** de `state_transition/src/lib.rs`: ocho de las doce funciones sin cambios, cuatro reescritas, 19 funciones auxiliares nuestras, y al final el módulo de tests del original (437 renglones) con tres tests agregados | 1585 |
| `justified_slots_ops` | **copia**, sólo cambian los `use` | 90 |
| `tipos` | definiciones de `ethlambda-types`, sin los derives | 431 |
| `ssz` | **nuestro**: sustitutos de `SszList` y `SszBitlist` | 154 |
| `mapa` | **nuestro**: lista de asociación que reemplaza un `HashMap` | 245 |
| `stubs` | **nuestro**: `tracing` y `metrics` sin efecto | 49 |

(Tabla al 15 nov 2026. Cómo está hoy: `PROPUESTA.md`, "Qué contiene el crate".)

Lo copiado viene de [lambdaclass/ethlambda](https://github.com/lambdaclass/ethlambda)
(MIT): `crates/blockchain/state_transition/src/{lib,justified_slots_ops}.rs` y
`crates/common/types/src/{primitives,checkpoint,state,block,attestation}.rs`.

## Qué se cambió, exactamente

> Nota del 15 nov 2026: esta sección describe el estado del 29 oct. Después se
> reescribieron cuatro de las doce funciones y los tests volvieron a `stf.rs`,
> con dos más nuestros; está contado más abajo en esta misma bitácora ("La red
> de seguridad", "El bug del 4 nov").

El cuerpo de `stf.rs` es **idéntico al original**. Lo único que cambia:

1. Las líneas `use`: los tipos vienen de `crate::tipos` en vez de
   `ethlambda_types`, y `tracing`/`metrics` de `crate::stubs`.
2. Se quitó `pub mod beacon;` — otra cadena de bloques, 47.160 líneas, no es
   la STF de lean.
3. Se quitaron los tests (líneas 655 en adelante del original).

Los stubs de logging existen justamente para no tocar el cuerpo: si en vez de
eso borráramos los `info!`, el código dejaría de ser el de ellos.

## Lo que se pierde, y hay que tenerlo presente

**Los contenedores SSZ son nuestros.** `SszList` y `SszBitlist` son envoltorios
de `Vec` con el mismo API. El flujo de control y la aritmética de la STF siguen
siendo de ethlambda; la representación de las listas, no. Cualquier teorema
hablará de la lógica de ellos sobre nuestros contenedores.

**`hash_tree_root()` ya NO es un stub.** Lo fue hasta el 30 oct, cuando devolvía
siempre `H256::ZERO`, y eso era peor que un detalle: la STF compara raíces en
cuatro lugares (`state_transition:85`, `process_slots:117`,
`process_block_header:164` y `:228`), así que con el cero esas comparaciones no
pasaban trivialmente — **se volvían falsas para cualquier entrada real**. Un
teorema sobre `state_transition` habría hablado de una función que rechaza casi
todos los bloques.

Ahora es un **hash polinómico** propio: multiplicar por un primo y sumar,
recorriendo los campos con loops de índice. No da los mismos valores que SSZ —no
sirve para interoperar, y como junta todo en 64 bits tampoco resiste
colisiones— pero cumple lo único que los tests de la STF le piden: que estados
distintos den, casi siempre, raíces distintas.

Del lado de Lean se trata al revés: ahí conviene declararlo **opaco** y agregar
la inyectividad como **hipótesis explícita** en los teoremas que la necesiten
("suponiendo que el hash no colisiona, vale tal propiedad"). Es la forma
estándar de modelar criptografía, y es lo que hace `fradamt/verified-consensus`
con sus tres axiomas delegados a ArkLib. Al 20 nov ningún teorema del paquete
lo necesitó: lo único que se le pide al hash es que devuelva.

Los seis tests pasan con el hash real igual que con el stub, lo que confirma que
no estaban apoyados en el cero.

**Las advertencias de compilación son esperadas.** Seis variables sin usar: la
STF las calcula sólo para los mensajes de log, y los stubs descartan sus
argumentos.

## Correrlo

```bash
cd tooling/hax-lean
docker run --platform linux/amd64 -it \
  -v "$PWD/mini-stf:/work" \
  -v hax-cargo:/root/.cargo/registry \
  -v hax-cache:/root/.cache/hax \
  -v hax-elan:/root/.elan \
  hax-lean bash
```

Adentro, un solo comando:

```bash
cd /work && bash regenerar.sh
```

El script hace las tres cosas en orden: extrae, **vuelve a copiar lo escrito a
mano** (una extracción fallida borra los archivos de `Assumptions/`) y compila.
La extracción que corre adentro es:

```bash
cargo hax into lean \
  --charon-args="--opaque '{impl core::fmt::Debug for _}' \
                 --opaque '{impl core::fmt::Display for _}' \
                 --opaque '{impl mini_stf::tipos::HashTreeRoot for _}'"
```

⚠️ **Tres `--opaque`, y ninguno es una función de la STF.** Hasta el 2 de
noviembre hacían falta cuatro: los dos de `fmt` y también
`process_attestations` y `serialize_justifications`. Las dos se reescribieron y
hoy traducen con cuerpo completo. El tercero de ahora es otra cosa: desde el 29
de noviembre el hash sustituto se deja sin traducir a propósito, para que
ningún teorema pueda depender de lo que calcula. La sección de abajo cuenta los
cuatro del principio porque es la historia de cómo se descubrieron, pero el
comando de arriba es el que vale.

## Los `--opaque`: los cuatro del principio, y por qué cada uno

Sin ellos Aeneas sale con código 2 y **no escribe un solo archivo**. Cada uno se
descubrió corriendo y leyendo el error; ninguno era predecible desde el código.

| Patrón | Qué pasaba sin él |
|---|---|
| `process_attestations` | *"Early returns inside of loops are not supported yet"*. Son exactamente **dos** `return` adentro de un `for`, en las líneas 348 y 359. |
| `serialize_justifications` | Su `.iter().flat_map(...)` obliga a traducir el `Iterator` de los slices de `std`, y ahí Aeneas falla con un problema de lifetimes en `find` — **adentro de `core`, no de nuestro código**. Eso dispara un error interno con stack trace de OCaml y mata la corrida entera. |
| `{impl core::fmt::Debug for _}` | `[Error] Unreachable` en cada `#[derive(Debug)]`. No alcanza con sacar el derive: `.expect()` lo exige. |
| `{impl core::fmt::Display for _}` | Lo mismo con los `write!` de `Display`. |

El patrón que vale la pena recordar: **dos de los cuatro bloqueos estaban en
código nuestro o de la biblioteca estándar, no en la STF.** Cuando Aeneas no
puede con la firma de algo transversal —como el iterador de slices— no deja un
`sorry` en una función: no emite nada.

## Resultado: el MVP cerrado

**La STF de ethlambda existe en Lean y Lean la acepta.** `lake build` cierra en
verde, 1736 jobs, cero errores.

> Nota del 15 nov 2026: éstos son los números del primer cierre. El estado
> final es **doce de doce** funciones traducidas, cero `sorry`, y `lake build`
> con 1742 jobs el 6 nov (1743 en el rearmado en limpio del 12 nov).

**Diez de las doce funciones traducidas, cero `sorry`:**

```
def stf.state_transition        def stf.is_valid_vote
def stf.process_slots           def stf.attestation_data_matches_chain
def stf.process_block           def stf.slot_is_justifiable_after
def stf.process_block_header    def stf.is_proposer
def stf.current_proposer        def stf.try_finalize*
```

(\* `try_finalize` tradujo, pero despues la volvimos opaca: usa un `HashMap` y
modelar `get` y `retain` quedo para otro dia. Cuenta como nueve, no diez.)

Mas `justified_slots_ops` entero. Y los tipos salieron como estructuras de
verdad: `structure tipos.State`, `tipos.Block`, `tipos.Checkpoint`,
`tipos.AttestationData`, `ssz.SszList`, `ssz.SszBitlist`, `inductive stf.Error`.

## Lo que hubo que hacer, en orden

Seis vueltas, y **cada obstaculo solo se descubrio corriendo**. Ninguno era
predecible leyendo el codigo.

| # | Sintoma | Causa | Arreglo |
|---|---|---|---|
| 1 | 413 errores, cero archivos | un `dyn Error` en `ethlambda-storage` | el mini crate |
| 2 | *"Early returns inside of loops"* | 2 `return` adentro de un `for` | `--opaque process_attestations` |
| 3 | error interno de Aeneas, cero archivos | `Iter::find` **dentro de `core`** | `--opaque serialize_justifications` |
| 4 | `[Error] Unreachable` en cada derive | `Debug` / `Display` | `--opaque '{impl core::fmt::… for _}'` |
| 5 | `Unknown identifier HashMap`, `isqrt`, `mem::take`… | **`CoreModels` no cubre todo `core`/`std`** | modelos a mano en `Assumptions/` |
| 6 | `repeat_n`, `Vec::extend`, `Option::copied` | lo mismo | reescribir dos lineas |

## Dos reglas mas, aprendidas el 2 nov

**Un loop adentro de otro: no. Un loop que llama a una funcion con otro loop
adentro: si.** Son lo mismo computacionalmente, pero Aeneas convierte cada loop
en definiciones aparte y no logra unificar los contextos cuando estan anidados
en el mismo cuerpo:

```
[Error] Could not match the contexts
Source: 'src/tipos.rs', lines 244:31-246:33
```

El arreglo es sacar el loop interno a una funcion propia. Lo verifico
`State::hash_tree_root`, que tiene cinco loops y llama a `mezclar_raiz` —que
adentro tiene otro— y traduce sin problema.

**`Verification/ProofObligations.lean` importa `MiniStf.Extraction`, no
`MiniStf`.** El modulo raiz importa `Verification`, asi que importarlo desde ahi
es un ciclo (`bad import 'MiniStf'`). El encabezado que escribe hax ya lo dice.

## Los supuestos, que es donde hay que mirar

> Nota del 15 nov 2026: lo que sigue es la foto del 30 oct. Al final quedaron
> **28 axiomas declarados** en `supuestos/FunsExternal.lean`: los 17 de `fmt`
> (14 `Debug` + 3 `Display`) y 11 firmas de `core`/`std`. (Desde la tarde del
> 15 nov son 27: `mem::take` paso a ser una definicion, por lo mismo que
> `isqrt`. Ver la nota de ST-7 en "Lo que sigue". Y desde el 17 nov son 26:
> tambien `bool::then`. Y desde el 19 nov son 20: la comparacion de arrays y
> el `HashMap` con sus tres operaciones y `Borrow`.) Ya no hay ninguna
> funcion de la STF opaca (los dos `--opaque` que quedan son solo
> `Debug`/`Display`), e `isqrt` es una definicion sobre `Nat.sqrt` desde el
> 30 oct, no un axioma. Y una cuenta que abajo no cierra: el desglose suma 25
> y el total dice 24. El 24 es el correcto para ese dia: en el commit `f028e61`
> el archivo tenia 17 + 2 + 5, porque de las tres funciones opacas solo
> `process_attestations` y `serialize_justifications` tenian su axioma ahi.

24 axiomas. **La mayoria es ruido**, pero no todos:

- **17 son `fmt`** — como se imprime un `H256`. Ningun teorema los va a tocar.
- **3 son las funciones opacas**: `process_attestations`, `serialize_justifications`,
  `try_finalize`. Agujeros reales, elegidos a conciencia.
- **5 son funciones de `core` sin modelo**: `isqrt`, `mem::take`, `bool::then`,
  y el `Ord` y el `Hash` de `[T; N]`.

⚠️ **`isqrt` es el que mas duele.** Es un axioma, y es justo lo que usa
`slot_is_justifiable_after` para detectar cuadrados perfectos — el teorema mas
lindo que habiamos identificado (la identidad de los numeros pronic). Esta
bloqueado hasta reemplazarlo por una definicion real sobre `Nat.sqrt`. Es el
primer supuesto que conviene cerrar.

(Nota del 15 nov 2026: se cerro ese mismo 30 oct. `isqrt` paso a ser una
definicion sobre `Nat.sqrt` y el teorema de los pronic esta mas abajo.)

### La auditoria, corrida el 30 oct

Salida completa en [`axiomas.txt`](axiomas.txt). (Nota del 20 nov 2026: desde
el 18 nov ese archivo es otra cosa, la base de axiomas de cada teorema. La
salida de esta auditoria ya no esta ahi; se reproduce con lo de abajo.)
Reproducir:

```bash
cp supuestos/RevisarAxiomas.lean proofs/lean/
cd proofs/lean && lake env lean RevisarAxiomas.lean
```

**Tres funciones salen limpias** — los tres estandar de Lean y nada mas:
`stf.process_slots`, `stf.attestation_data_matches_chain`,
`justified_slots_ops.is_slot_justified`.

**`isqrt` bloquea dos**: `slot_is_justifiable_after` y `is_valid_vote`. Un axioma
sin definicion es una funcion de la que no se sabe nada, asi que el teorema de
los pronic no es dificil: es imposible hasta reemplazarlo. (Nota del 15 nov
2026: reemplazado el 30 oct, ver arriba.)

**Y cuatro `_native.decide.ax_*`**, que nadie pidio. Son native axioms —el
resultado lo calcula el compilador de Lean, el kernel no revisa— y los metio
Aeneas solo, probablemente al despachar condiciones de borde sobre las
constantes grandes del estado. Los arrastran `extend_to_slot`, `set_justified`,
`process_block_header` y, por transitividad, `state_transition` y
`process_block`.

(Nota del 15 nov 2026: el conteo final es otro. Contando las doce funciones
de la STF son **9** nativos distintos, y los nueve llegan a los teoremas sobre
`state_transition` entera. A los teoremas sobre `process_attestations` llegan
7; los dos de mas son `process_block_header._native.decide.ax_3` y
`extend_to_slot_loop.body._native.decide.ax_3`.)

Eso ultimo es un hallazgo que va mas alla de este crate: en los cuatro repos del
cuadro comparativo el native axiom siempre es rastreable hasta una linea que
escribio una persona. Aca no hay tal linea. Esta anotado en
`docs/repos-comparados.md`, seccion "El quinto caso".

## Que cambio del codigo de ethlambda

> Nota del 20 nov 2026: esto era asi el 30 oct. Despues se reescribieron
> cuatro funciones; esta contado mas abajo. Y el cambio de aca esta en
> `process_block_header`, no en `process_slots` como decia esta seccion.

El cuerpo de `stf.rs` es el original **salvo una linea**, en
`process_block_header`:

```rust
// original
historical_block_hashes.extend(std::iter::repeat_n(H256::ZERO, num_empty_slots));
// aca
for _ in 0..num_empty_slots { historical_block_hashes.push(H256::ZERO); }
```

`repeat_n` y `Vec::extend` no estan en `CoreModels`. El loop hace lo mismo, pero
queda anotado: es un cambio, no una copia.

## La carpeta `supuestos/`

`proofs/` se regenera y pesa GB, asi que esta en el `.gitignore`. Pero
`Assumptions/TypesExternal.lean` y `Assumptions/FunsExternal.lean` **los
escribimos a mano** y hax no los pisa. Las copias viven en `supuestos/`; despues
de un `proofs/` nuevo hay que volver a ponerlas:

```bash
cp supuestos/TypesExternal.lean supuestos/FunsExternal.lean proofs/lean/MiniStf/Assumptions/
```

## El primer teorema, demostrado el 30 oct

En [`teoremas/ProofObligations.lean`](teoremas/ProofObligations.lean). Correrlo:

```bash
cp teoremas/ProofObligations.lean proofs/lean/MiniStf/Verification/
cd proofs/lean && lake env lean MiniStf/Verification/ProofObligations.lean
```

### Que dice

El comentario del codigo de ethlambda, en `slot_is_justifiable_after`, afirma esto:

```rust
// Pronic numbers have the form n(n+1): 2, 6, 12, 20, 30, 42, 56, ...
// Mathematical insight: For pronic delta = n(n+1), we have:
//   4*delta + 1 = 4n(n+1) + 1 = (2n+1)^2
// Check: 4*delta+1 is an odd perfect square
```

O sea que detecta pronics preguntando si `4·delta + 1` es un cuadrado perfecto,
en vez de factorizar. **Eso ahora esta demostrado:**

```lean
theorem pronic_iff_cuadrado (n : ℕ) :
    (∃ m, m * m = 4 * n + 1) ↔ (∃ k, n = k * (k + 1))
```

Y los dos teoremas dependen **solo de los tres axiomas estandar de Lean**
(`propext`, `Classical.choice`, `Quot.sound`). Ni native axioms ni agujeros
nuestros.

### Lo que encontro: un chequeo que sobra

El codigo pregunta **dos** cosas sobre `m = 4·delta + 1`: que sea cuadrado
perfecto **y** que sea impar (`m % 2 == 1`). La segunda **nunca puede fallar**
si la primera pasa: `4·delta + 1` es impar siempre, asi que su raiz tambien.

```lean
theorem chequeo_de_paridad_redundante (n m : ℕ) (h : m * m = 4 * n + 1) :
    m % 2 = 1
```

No es un bug — el resultado es correcto — pero es una condicion que siempre se
cumple. Aparecio al escribir el enunciado, que es para lo que sirve esto.

### Lo que todavia NO esta demostrado, y hay que ser claro

Los dos teoremas son sobre `ℕ`: demuestran **el contenido matematico del
comentario**, no una propiedad de la funcion generada. Falta el puente:

```lean
theorem slot_is_justifiable_after_correcta (slot fin : Std.U64) :
    stf.slot_is_justifiable_after slot fin = ok true ↔ ...
```

Ese es mas trabajo, y ahi va a aparecer lo interesante: `checked_mul delta 4`
falla cuando `delta ≥ 2^62`, asi que **la funcion devuelve `false` para deltas
pronic muy grandes**. Inalcanzable en la practica — son mas slots que los que
cabrian en la vida del universo — pero el enunciado tiene que decirlo. Ese es el
tipo de resultado que justifica el ejercicio.

## La red de seguridad: los tests del original

`src/stf.rs` termina con los **437 renglones de tests del `lib.rs` original**,
copiados tal cual; lo unico cambiado son los `use`. Correrlos:

```bash
cd /work && cargo test
```

Los seis pasan. Y **pasan por el motivo correcto**, que es lo que habia que
verificar antes de confiar en ellos:

- Llaman **directo** a `process_attestations` (cinco de seis) y a
  `attestation_data_matches_chain` (el otro). Ninguno pasa por
  `state_transition` ni `process_block_header`, que son los dos lugares donde el
  hash que no es SSZ importaria.
- `hash_tree_root` aparece en los tests solo como
  `body_root: BlockBody::default().hash_tree_root()` — un campo que asignan y
  nunca verifican. Las aserciones son sobre `latest_justified`,
  `latest_finalized`, `justified_slots` y variantes de error.

**Y la cobertura cae justo donde hace falta.** Las tres funciones que hay que
reescribir para que traduzcan son `process_attestations`, `try_finalize` y
`serialize_justifications`, y las dos ultimas **solo se llaman desde la
primera**. Asi que los cinco tests que ejercitan `process_attestations` cubren
las tres.

Lo que NO cubren: `state_transition`, `process_block`, `process_block_header`,
`process_slots`, que no se van a tocar.

> Nota del 20 nov 2026: al final fueron cuatro. `process_block_header` tambien
> cambio (el `repeat_n` de mas arriba), y ningun test la ejercita. Esta dicho
> en la propuesta, junto con una diferencia con el original que aparecio en la
> revision del 20 nov: con una raiz repetida en `justifications_roots`,
> `construir_mapa_de_votos` se queda con la primera aparicion y el
> `.collect()` del original con la ultima.

## El objetivo: una propuesta para LambdaClass

Esto empezo como prueba de factibilidad y tiene un destino mas concreto:
mostrarle a LambdaClass como se ve su STF escrita en el subconjunto que Aeneas
entiende, con sus tests en verde, y con `ST-3` demostrado.

`ST-3` es una de las 35 proposiciones de
[`NyxFoundation/formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec),
el modelo en Lean del consenso nuevo: *"`latest_justified.slot` y
`latest_finalized.slot` nunca retroceden"*. Lo que la vuelve la vara ideal es que
**no la inventamos nosotros** y que la suite de ethlambda ya la afirma por
ejemplo: uno de sus tests se llama literalmente
`latest_justified_does_not_regress_within_block`. El teorema lo volveria
universal.

Para llegar hay que separar dos cosas, y mezclarlas arruinaria la propuesta:

| | Que es | Les sirve? |
|---|---|---|
| La reescritura de sus doce funciones | **la propuesta** | si, tal cual, en su repo |
| Nuestros sustitutos SSZ, el hash sustituto, los `--opaque`, los modelos en `Assumptions/` | el banco de pruebas | no — ellos tienen los tipos reales |

Y hay un costo que tenemos que poner nosotros sobre la mesa: el codigo reescrito
es **menos idiomatico**. Un `for` con indices donde habia un
`.iter().filter().count()` es mas feo y mas facil de equivocar al leerlo. Eso es
mantenimiento, y una propuesta que no lo menciona no es creible.

## El bug del 4 nov: el error que no salía

Lo encontramos de rebote. Estábamos leyendo
[el manual de hax para Lean](https://hax.cryspen.com/manual/lean/quick_start/),
que trae soporte para invariantes de loop. Para escribir el invariante de
`process_attestations` había que leer con lupa cómo quedó ese loop traducido, y
leyéndolo apareció esto.

**Qué estaba mal.** El original corta con `return Err(...)` en tres lugares de
adentro del loop: el `?` de `is_valid_vote`, `EmptyAggregationBits` y
`AggregationBitsOutOfBounds`. Acá los `return` tuvieron que irse —Aeneas no los
soporta adentro de un loop— y se reemplazaron por una bandera, `fallo`. La
bandera se llenaba, hacía que las vueltas siguientes no trabajaran… **y después
nadie la miraba**. La función devolvía `Ok(())` con un bloque inválido, y encima
llamaba a `serialize_justifications`, que el original nunca alcanza al cortar.
Dos divergencias, no una.

**El arreglo**, al final de `process_attestations` y antes de serializar:

```rust
match fallo {
    Some(e) => return Err(e),
    None => {}
}
```

El `return` queda **afuera** del loop, así que no choca con la regla de Aeneas.

**Por qué los seis tests no lo vieron.** Los dos que chequean errores
(`rejects_justification_votes_length_mismatch` y
`rejects_empty_validator_registry`) prueban los errores de **antes** del loop,
que siempre estuvieron bien. Ninguno de los seis toca los tres de adentro. El
agujero estaba justo donde no mirábamos, y eso matiza algo que veníamos
diciendo: los tests verdes prueban que la reescritura preserva el comportamiento
**en los casos que cubren**, no en general.

**Los dos tests nuevos**, que no están en la suite de ethlambda:

| Test | Qué fuerza |
|---|---|
| `process_attestations_rejects_empty_aggregation_bits` | el mismo voto válido del test de regresión, sin un solo bit prendido → `EmptyAggregationBits` |
| `process_attestations_rejects_an_out_of_range_bit` | bits de largo 6 con el índice 5 prendido sobre 4 validadores → `AggregationBitsOutOfBounds { index: 5, validator_count: 4 }` |

Y se verificaron con un control, que es la parte que importa: **sacando el
arreglo, los seis de ethlambda pasan y los dos nuevos fallan.** Un test que no
falla cuando el bug está no prueba nada.

**Un efecto lateral que destrabó un teorema.** Antes, el loop generado
descartaba `fallo` al terminar: el acumulador era una tupla de cuatro y el
resultado de tres. Esa diferencia impedía aplicar `Hax.loop_range_spec_unsigned`,
que exige el mismo tipo en los dos lados. Con el arreglo, `fallo` tiene que
salir del loop y los dos tipos se igualan:

```
ControlFlow (Range × State × U64 × MapaVotos × Option Error)
            (        State × U64 × MapaVotos × Option Error)
```

O sea que arreglar el bug habilitó la mitad de `ST-3` que nos faltaba.

## Tres cosas que aprendimos del manual de hax

**1. `--charon-args="--start-from <función>"` no trae los tipos de una
dependencia.** El manual dice que extrae la función *"along with all its
dependencies"*, y es cierto del grafo de llamadas, no de los tipos. Probado
sobre `prueba-types`, un crate de una sola función que usa `State` de
`ethlambda-types`: la función salió traducida, el tipo no, y
`TypesExternal_Template.lean` quedó vacío —ni siquiera lo pide como externo—, así
que el `Unknown identifier` aparece recién en `lake build`.

**Conclusión: `src/tipos.rs` no sobra.** Charon compila el crate y todas sus
dependencias, pero Aeneas emite definiciones **sólo del crate local**, y
`--start-from` cambia el primer filtro, no el segundo. Antes copiábamos los tipos
por decisión nuestra; ahora es con la alternativa descartada por medición.

**2. El soporte de invariantes de loop es una táctica de Lean, no una anotación
de Rust.** `for_loop_with_invariant` reemplaza el `loop` que genera Aeneas por
`Hax.forLoopWithInvariant` y el invariante se escribe del lado de la
demostración. Pide un `for` sobre un rango de enteros **sin early returns
adentro** — que es exactamente la forma a la que nos obligó Aeneas. No hay que
tocar el Rust.

**3. El idioma de hax son ternas de Hoare, y pregunta más que una ecuación.**
`try_finalize_no_retrocede` está enunciado como `h : try_finalize ... = ok (...)`,
o sea **asumiendo que no falló**. La terna `⦃ pre ⦄ prog ⦃ post ⦄` no deja
asumirlo, y al enunciarlo así salta una obligación que la forma ecuacional
esconde:

```
a : UScalar.max UScalarTy.U64 < ↑source.slot + ↑1#u64
⊢ (ExceptConds.false.1 { down := Error.panic }).down
```

**`source.slot + 1` puede desbordar.** Con `source.slot = u64::MAX`,
`try_finalize` entra en pánico. El teorema que tenemos sigue siendo correcto —no
afirma nada sobre el caso de falla—, pero la propiedad más fuerte no se cumple
sin una precondición.

## Las dos mitades de ST-3, 5 nov

⚠️ **Ojo con como se dice.** `ST-3` en el catalogo esta enunciada sobre
`State.transition` -- la transicion de un bloque entera -- y acota los dos
slots de checkpoint a la vez. Lo que hay aca es cada mitad sobre el componente
donde ese campo se mueve: la justificacion en `process_attestations`, la
finalidad en `try_finalize`. **Eso no es la proposicion del catalogo**, y el
5 nov lo dijimos mal en la primera version de esta seccion.

(Nota del 20 nov 2026: lo que sigue se hizo el 15 nov; ver "Lo que sigue".)

Falta subir las dos a `state_transition`: que `process_slots` no toque los
checkpoints, que `process_block_header` no los baje, y que la mitad de
finalidad suba por el mismo loop. Y una trampa que el catalogo ya avisa: el
anclaje de genesis del primer bloque fuerza los checkpoints a slot 0, lo que
hace FALSO el enunciado desnudo para estados adversarios -- de ahi la hipotesis
`AnchorWF` que ellos cargan. Un lift que la ignore no cierra.

Y el conteo: son **35** proposiciones, no 36 (eso lo veniamos diciendo mal),
de las cuales **7 son de transicion de estado** y las otras 28 de partes que la
mini-STF no contiene: fork choice vive en el `Store`, SSZ es serializacion,
red, storage y sync no estan.

Dicho eso, lo demostrado:

| Teorema | Sobre | Dice |
|---|---|---|
| `try_finalize_no_retrocede` | `try_finalize` | el slot **finalizado** no retrocede |
| `try_finalize_no_toca_justified` | `try_finalize` | no toca el slot justificado |
| `ST3.process_attestations_loop_no_retrocede` | el loop | el slot **justificado** no retrocede en una vuelta |
| `ST3.process_attestations_no_retrocede` | **la funcion entera** | el slot justificado no retrocede |

El cuarto es el que mas pesa: habla de `process_attestations`, la funcion que
ethlambda llama, y no de una parte de ella. No cierra ST-3 -- para eso falta el
lift de arriba -- pero cubre el modo de falla que si les ocurrio. Base de axiomas: veinte -- tres estandar de
Lean, siete nativos de la biblioteca de tacticas de Aeneas, y diez declaraciones
y modelos de `std` que solo existen para que las firmas chequeen.

### El lema del loop tenia que ser el de Aeneas, no el de hax

`Hax.loop_range_spec_unsigned` enuncia la obligacion del paso con `⇓`, que
exige que el cuerpo **no falle nunca**. Eso convierte "el slot justificado no
retrocede" en un teorema mucho mas grande: ausencia de panico en las doce
funciones que el cuerpo llama, seis con loops propios.

`Aeneas.Std.loop_spec` toma una postcondicion completa, con ramas de falla y
divergencia. Eligiendo `PostCond.mayThrow`:

- las obligaciones de falla y divergencia se descargan solas;
- el desborde de `attestations_processed + 1` deja de importar, asi que se cae
  la necesidad del invariante reforzado que habiamos anotado el 4 nov;
- tolerando la divergencia, el `∨ PostCond.div P` se satisface por la derecha
  y **no hace falta medida de terminacion**.

Y el enunciado que queda es condicional al exito, que es la forma correcta y no
una version debilitada: la propiedad habla de la transicion de estado, y si la
transicion falla el bloque se rechaza y no hay estado nuevo del que afirmar
nada.

### Los dos puentes

Es la pieza mas reutilizable del dia:

```lean
triple_mayThrow_of : (∀ v, x = ok v → P v) → ⦃True⦄ x ⦃mayThrow (⌜P ·⌝)⦄
of_triple_mayThrow : ⦃True⦄ x ⦃mayThrow (⌜P ·⌝)⦄ → x = ok v → P v
```

`triple_mayThrow_of` es el dual de `bind_da_ok`: convierte cualquier teorema que
ya tengamos **como ecuacion** en el lema `@[spec]` que `mvcgen` sabe usar. El
otro vuelve. Con los dos se demuestra del lado que conviene y se enuncia del
lado que se lee.

De ahi que `try_finalize_spec` y `serialize_spec` salgan en una linea de los
teoremas ecuacionales, sin rehacer nada.

### Lo que NO se pudo: la funcion entera como ecuacion

El primer intento del teorema 5 fue peleando los binds, como en los teoremas 2
y 3. No sale: el `let` que desarma la tupla que devuelve el loop es un `match`
sobre el par, `split` no lo atraviesa, y ni `simp only []` ni `dsimp only` lo
reducen. Con `mvcgen` si, porque maneja sola los cuatro `if` del preambulo y el
`match` de la bandera.

### ⚠️ Un axioma muerto pisando una definicion real

`Assumptions/FunsExternal.lean` todavia declaraba `axiom
stf.process_attestations` y `axiom stf.serialize_justifications`, de cuando las
dos eran `--opaque`, con las firmas viejas (`HashMap` donde hoy va
`mapa.MapaVotos`).

Y no chocaban con las definiciones generadas, que es lo peligroso: ese archivo
**no abre `namespace mini_stf`**, asi que declara `stf.foo` mientras el generado
declara `mini_stf.stf.foo`. Dos nombres distintos. Con `open mini_stf`, el
ambiguo `stf.foo` resuelve al axioma.

O sea que **se puede escribir un teorema contra el axioma en vez de contra el
codigo, y compila.** No prueba nada y parece que si. Lo unico que lo delata es
`#print axioms`.

Los nuestros estaban limpios y los dos axiomas ya se sacaron. Pero el riesgo es
estructural y no un descuido: hax siembra ese archivo **una sola vez** y despues
no lo vuelve a mirar, asi que cuando una funcion deja de ser opaca su axioma se
queda ahi. **Al sacar un `--opaque`, sacar tambien su axioma.**

## Lo que sigue

> Nota del 15 nov 2026: el paquete se cerro el 6 nov. Los puntos de abajo son
> trabajo futuro posible, no pendientes. Lo unico pendiente es enviar el
> paquete a LambdaClass.
>
> El punto 1 entero se hizo ese mismo 15 nov, en tres tandas: ST-3 sobre
> `state_transition`, despues ST-7, despues ST-1, ST-2, ST-4 y ST-6. Cada
> tanda tiene su nota mas abajo.

Los tres hallazgos de herramienta -- que los axiomas nativos vienen de la
biblioteca de tacticas de Aeneas, que `--start-from` no trae los tipos de una
dependencia, y que un axioma de `Assumptions/` puede pisar una definicion
generada sin que nada avise -- quedan anotados aca y en el PROPOSAL.

1. **Subir las dos mitades a `state_transition`**, que convierte lo que hay en
   ST-3 de verdad. Es el paso corto, y el que va a destapar la trampa del
   anclaje de genesis.

   > Nota del 15 nov 2026: **hecho.** `ST3.state_transition_no_retrocede`
   > esta demostrado, sin `sorry`. Hicieron falta tres lemas (`process_slots`
   > no toca los checkpoints, `process_block_header` conserva los slots, y la
   > finalidad a traves del loop) y la composicion por `process_block`. La
   > trampa del anclaje no mordio: ethlambda escribe solo la RAIZ de los
   > checkpoints, no el slot, asi que no hace falta la hipotesis `AnchorWF`
   > que si carga el catalogo. Como control se enuncio la version falsa
   > (igualdad del checkpoint entero) y el mismo script se detiene justo en
   > la rama del anclaje. Esta contado en PROPUESTA.md, "La transicion
   > entera".

   Despues, de las 7 de transicion de estado hay dos al alcance: **ST-6** (la
   finalizacion es irreversible), que el catalogo dice que es *"the
   `latestFinalized` half of ST-3"* -- o sea nuestro teorema 2 subido -- y
   **ST-7** (el reemplazo de checkpoint es estrictamente hacia adelante, sin
   cambio de raiz en el mismo slot). Esa ultima vale por si sola: ethlambda usa
   `max_by_key`, que ante empate devuelve el SEGUNDO argumento, o sea que cambia
   la raiz dejando el slot igual -- justo lo que ST-7 prohibe. Puede que no sea
   alcanzable porque `is_valid_vote` chequea por slot y rechazaria el voto
   antes, pero entonces estaria a salvo por otro motivo que el de la
   especificacion, y eso es lo que un teorema aclara.

   > Nota del 15 nov 2026: **ST-7 hecha, y el teorema aclaro las dos cosas.**
   >
   > Tal como la enuncia el catalogo (solo con la hipotesis de que el ultimo
   > header no sea el del genesis), ST-7 es FALSA sobre el codigo de
   > ethlambda. El test nuevo
   > `same_slot_root_swap_needs_a_justified_root_off_the_chain` lo muestra:
   > con `latest_justified = (4, X)`, `historical_block_hashes[4] != X` y el
   > slot 4 sin marcar en `justified_slots`, un voto con supermayoria al
   > target del slot 4 le cambia la raiz al justificado sin moverlo de slot.
   > La especificacion compara con `>` estricto y no lo cambiaria.
   >
   > Lo que si vale es `ST7.state_transition_adelante`: si el justificado
   > esta en el historial (`EnElHistorial`: `hist[c.slot] = c.root`), ningun
   > checkpoint cambia de raiz sin subir de slot, y esa hipotesis se conserva.
   > La prediccion de arriba era casi: el voto no se rechaza "por slot", pasa;
   > lo que salva es `attestation_data_matches_chain`, que obliga a que el
   > target tenga la raiz del historial, o sea la misma del justificado.
   >
   > Lo que costo, en orden:
   >
   > 1. `H256 == H256` se traduce a un loop de `CoreModels` sobre 32 bytes.
   >    Hubo que demostrar que si da `true` los valores son iguales
   >    (`ST7.h256_eq_true`): `loop_spec` con el invariante "el prefijo
   >    coincide".
   > 2. `attestation_data_matches_chain` e `is_valid_vote` con postcondicion
   >    de verdad. `hax_mvcgen` las atraviesa solo con lemas para `Slice::len`,
   >    el `deref` de `SszList` y un `from_residual` que diga "nunca es `Ok`".
   > 3. El loop: mismo script que el teorema 4, invariante de cuatro partes.
   >    Quedan exactamente dos objetivos, las dos ramas del `if` de la
   >    justificacion, y se cierran con dos lemas a mano.
   > 4. **`core.mem.take` era un axioma** y por eso era imposible demostrar
   >    que `process_block_header` conserva el historial: lo saca del estado
   >    con `mem::take` y de un axioma no se sabe ni que devuelve lo que
   >    recibio. Paso a definicion. Los axiomas declarados bajan de 28 a 27,
   >    `process_block_header` de 9 a 8 y `state_transition` de 24 a 23.
   > 5. Las hipotesis van DENTRO de la postcondicion (`hip -> conclusion`),
   >    no como argumento del lema; asi `hax_mvcgen` los compone.
   >
   > Control negativo: el mismo script del loop sin la hipotesis deja un solo
   > objetivo abierto, la rama `target.slot >= latest_justified.slot`.
   >
   > Lo que NO esta: que el primer bloque despues del genesis establezca
   > `EnElHistorial`, y que `latest_block_header.slot != 0` se conserve. Con
   > esos dos lemas se podria decir "vale en todo estado alcanzable".
   >
   > Un tropiezo para no repetir: al limpiar tacticas "que no se usan" segun
   > el linter saque una que si hacia falta. Dentro de un `first`, el aviso
   > "this tactic is never executed" sobre una alternativa quiere decir que
   > esa alternativa fallo antes de llegar ahi, no que el bloque sobre. El
   > build completo lo agarro.

   > Segunda nota del 15 nov 2026: **las otras de transicion de estado.**
   > Quedaron ST-1, ST-2, ST-4 y ST-6 (teorema 8 del archivo). Con ST-3 y
   > ST-7 son las siete del catalogo, contando que ST-5 (pureza) es `rfl` y
   > no se enuncia.
   >
   > - ST-1: dos enunciados, porque ethlambda y la especificacion en Python
   >   RECHAZAN cuando `slot >= target` y el modelo del catalogo no. Si
   >   acepta queda en el slot pedido; si no esta en el futuro, rechaza sin
   >   tocar el estado. Aca no hay divergencia con la especificacion.
   > - ST-2: si el header acepta, queda en el slot del bloque. Del mismo
   >   lema sale que `latest_block_header.slot != 0` se conserva, y eso se
   >   subio a `state_transition`: era uno de los dos lemas que le faltaban
   >   a ST-7. Hubo que demostrar que `process_attestations` no toca el
   >   header (otro loop con el script de siempre; cerro solo).
   > - ST-4: el paso inductivo, para cualquier estado. La razon es corta:
   >   `try_finalize` corre justo despues de justificar un target, finaliza
   >   el source, y un voto valido tiene `source.slot < target.slot`. No
   >   hizo falta tocar la lista de bits. Falta el caso base (el genesis).
   > - ST-6: corolario de ST-3 con nombre.
   >
   > Todo compilo al primer intento, con la maquinaria de ST-7: lema con
   > contenido para `is_valid_vote`, lema de `try_finalize`, dos lemas de
   > cierre para las dos ramas del `if`, e hipotesis dentro de la
   > postcondicion. Control negativo de ST-4: con el lema trivial de
   > `is_valid_vote` quedan abiertos justo los dos casos en que la finalidad
   > pasa al source.
   >
   > Lo que sigue faltando para "vale en todo estado alcanzable": que el
   > primer bloque despues del genesis establezca `EnElHistorial` (ST-7) y
   > el caso base de ST-4. Las dos piden construir el estado del genesis,
   > que el crate no tiene.

   > Nota del 17 nov 2026: **los cuatro teoremas originales, sobre la ventana
   > de slots justificados** (teorema 9 del archivo, namespace `JS`). Son los
   > del analisis del 22 oct, sobre `justified_slots_ops`, y nunca se habian
   > hecho: todo lo anterior esquivo la lista de bits.
   >
   > Quedaron los cuatro, mas fuertes que como estaban enunciados:
   > `extend_to_slot` solo agrega ceros al final; `shift_window` es
   > `drop delta`; despues de `set_justified(s)`, `is_slot_justified(s)`
   > DEVUELVE `Ok(true)`; y el compuesto, para cualquier respuesta `b` y no
   > solo para `true`.
   >
   > Lo que costo, en orden:
   >
   > 1. La capa base: `get`, `set`, `len`, `with_length` como ECUACIONES
   >    (`get s i = ok (s.bits[i]?)`). Hay que desarmar los modelos de `core`
   >    nivel por nivel con `#print` y `simp [...]`: `Vec::index` ->
   >    `Slice::index` -> `SliceIndex::get` -> `slice_index` ->
   >    `Slice.index_usize`. Cuatro corridas para cuatro lemas.
   > 2. `vec![false; n]` es `seq_create`, que hace `List.mapM clone`. Hizo
   >    falta `mapM_ok` (mapear `ok` devuelve la lista) por induccion.
   > 3. `relative_index`: `checked_sub` es `uoverflowing_sub`, que resta
   >    vectores de bits. Lema `sub_val` con `BitVec.toNat_sub_of_le`, y
   >    despues tres casos (`t < f`, `t = f`, `t > f`).
   > 4. Los invariantes `Copiado` y `Desplazado` sobre `List Bool`, con sus
   >    lemas de paso en Lean puro. Compilaron todos al primer intento, y eso
   >    hizo que los loops salieran casi solos: `hax_mvcgen` deja tres
   >    objetivos por loop y cada uno es un lema de paso.
   > 5. Para las funciones enteras, otra vez la hipotesis dentro de la
   >    postcondicion.
   >
   > Dos cosas que aparecieron:
   >
   > - El `as usize` de `relative_index`. El modelo de Aeneas no fija el
   >   ancho de `usize` (`System.Platform.numBits`), asi que el compuesto
   >   necesita la hipotesis de que la distancia entra. En 32 bits truncaria.
   > - Las funciones traducidas son `noncomputable`, asi que no se pueden
   >   correr con `#eval`. Se quiso usar para mostrar un caso concreto y no
   >   se puede. El motivo exacto no esta confirmado; dependen del axioma de
   >   `fmt` que usa `.expect()`, que alcanza para explicarlo.
   >
   > Lo que sigue: los `.expect()` y el `.unwrap()` de este modulo. Con las
   > ecuaciones de la capa base ya se puede atacar la ausencia de panico de
   > `set_justified`, `extend_to_slot` y `shift_window`, que pide invariantes
   > del estado (que la ventana cubre el slot, que no pasa de la capacidad).

   > Segunda nota del 17 nov 2026: **la ventana no entra en panico** (teorema
   > 10, namespace `NP`). Primer resultado de ausencia de panico del paquete.
   >
   > - `is_slot_justified` devuelve siempre.
   > - `set_justified` entra en panico EXACTAMENTE cuando `is_slot_justified`
   >   responde `Err` (dos lemas, uno por lado; el segundo demuestra
   >   `= fail Error.panic`).
   > - `extend_to_slot` devuelve si `t - f <= 262144`; `shift_window` si la
   >   lista no pasa de 262144.
   > - En el punto de uso: tras un voto que `is_valid_vote` acepta,
   >   `set_justified` sobre su target devuelve. O sea que el
   >   `expect("index out of bounds")` no se dispara en `process_attestations`.
   > - El teorema 4 queda sin condicional de panico.
   >
   > Como se hace, que es lo reutilizable:
   >
   > 1. Postcondicion `⇓` en vez de `PostCond.mayThrow`. Con eso `hax_mvcgen`
   >    deja un objetivo por cada punto donde el codigo podria abortar: la
   >    precondicion del `expect`, la rama `h_fail` de cada suma.
   > 2. Los lemas `@[spec]` tambien tienen que ser totales. Salen de las
   >    ecuaciones de la capa base con el puente `triple_total_of`.
   > 3. `expect` y `unwrap` llevan PRECONDICION: `⌜∃ t, r = Ok t⌝`. La terna
   >    se demuestra por casos sobre `r` y `simp [Triple, WP.wp, ...]`.
   > 4. `loop_spec` con medida de verdad:
   >    `termination := fun x => x.1.end.val - x.1.start.val`, y en cada rama
   >    `cont` se cierra con `Or.inl (by omega)`.
   > 5. Los lemas con hipotesis SI sirven como `@[spec]`: `hax_mvcgen` deja
   >    cada hipotesis como un objetivo aparte. Para ternas totales no vale
   >    el truco de meter la hipotesis en la postcondicion.
   > 6. `of_triple_total` convierte la terna en `∃ v, x = ok v ∧ P v`.
   >
   > Todo compilo en seis corridas. Control negativo: `shift_window` sin la
   > hipotesis de capacidad se detiene en el `expect` de `with_length`.
   >
   > Lo que sigue: las hipotesis de capacidad como invariantes del estado
   > (que `justified_slots` nunca pase de 262144), y la ausencia de panico
   > del resto de la STF, funcion por funcion, con esta misma receta.

   > Tercera nota del 17 nov 2026: **el comentario de `is_valid_vote`**
   > (teorema 11, namespace `VC`). El codigo de ethlambda dice que despues de
   > `process_block_header` la ventana cubre hasta `block.slot - 1`, y que
   > por eso se rechaza "exactamente" el voto con slot igual o posterior al
   > del bloque. Son dos teoremas:
   >
   > - `tras_header_cubre`: sobre todo slot anterior al del bloque,
   >   `is_slot_justified` responde `Ok`. Vale para cualquier estado.
   > - `tras_header_rechaza`: del slot del bloque en adelante responde `Err`.
   >   NO vale para cualquier estado: pide que la ventana de entrada no
   >   llegara ya mas alla del slot anterior al bloque (`hlen`). El "exactly"
   >   del comentario depende de un invariante que el comentario no dice.
   >
   > Lo que hizo falta: el largo exacto de `extend_to_slot` (otro loop, con
   > el invariante "el largo no cambia") y un lema "eco" para el header, que
   > devuelve como postcondicion la propia llamada a `extend_to_slot`.
   >
   > Tropiezo: `omega` no cierra objetivos con un `max` en el contexto si el
   > `max` tiene adentro una suma de naturales coercionados. Hay que sacar
   > el hecho limpio antes (`Nat.le_max_right`, `Nat.max_eq_right`) y no
   > dejar el `max` a la vista.
   >
   > Control negativo: sin `hlen` la demostracion falla en los dos lugares
   > donde se usa.
   >
   > Lo que sigue: que `hlen` se conserve a lo largo de la transicion. Es el
   > invariante "la ventana llega justo hasta el ultimo slot materializado",
   > y de el salen tambien las hipotesis de capacidad del teorema 10.

   > Cuarta nota del 17 nov 2026: **ese invariante, hecho** (teorema 12,
   > namespace `VI`). `VentanaNoPasa` (largo + finalizado <= slot del header)
   > se conserva por `state_transition`, y tras un bloque aceptado queda
   > `VentanaJusta` (largo + finalizado + 1 = slot del header).
   >
   > La idea: `try_finalize` mueve la finalidad `source.slot - finalizado` y
   > `shift_window` acorta la ventana lo mismo, asi que la suma no cambia. Lo
   > que hay que saber es que el source esta dentro de la ventana, y sale de
   > `is_valid_vote` (lema `is_valid_vote_fuente_spec`).
   >
   > Dos cosas de tecnica:
   >
   > - Un lema `@[spec]` no puede tener una variable libre que no aparezca en
   >   el programa (aca, la cota `L`). `mvcgen` no la puede instanciar. Hay
   >   que reformular sin ella: en vez de "si la suma + 1 es L, sigue siendo
   >   L", "la suma no cambia".
   > - TRAMPA SERIA. Dentro de un `first | exact ⟨..., fun h => by cases h⟩
   >   | ...`, si el `by` de adentro deja objetivos sin resolver NO falla la
   >   alternativa: Lean registra el error, admite el objetivo con `sorry` y
   >   da por buena esa rama. Lo mismo con `obtain ... := (by assumption : ..)`
   >   cuando el `assumption` falla. Se vio porque `#print axioms` mostro
   >   `sorryAx`. Regla: nada de `by` que pueda fallar adentro de un termino
   >   en una alternativa de `first`; cada caso en su vineta, o el paso que
   >   puede fallar a nivel de tactica (`refine ...; cases h`).
   >   Los builds anteriores no tienen este problema: no hay ningun "sorry"
   >   en la salida, y Lean avisa por cada declaracion que lo use.
   >
   > Hipotesis nueva en todo el teorema: `h64`, que `usize` es de 64 bits.
   > Aparece tres veces el `as usize`.
   >
   > Control negativo: el loop con el lema trivial de `is_valid_vote` cierra
   > los casos en que no se finaliza y deja abiertos los dos en que si.
   >
   > Lo que sigue (el 16 de la lista): acotar el slot del header por el tope
   > de `historical_block_hashes`, para que la ventana no pase de 262144.

   > Quinta nota del 17 nov 2026: **el 16, hecho** (teorema 13, namespace
   > `HC`). Invariante `HistorialAcotado`: un hash por slot, y el slot del
   > header <= 262144. Se conserva por `state_transition`.
   >
   > Consecuencia que conviene tener escrita: `process_block_header` no
   > acepta ningun bloque con slot mayor que 262144
   > (`header_acepta_slot_acotado`). No es divergencia: el tope es `2**18`
   > en leanSpec y en ethlambda (verificado contra el `main` de los dos). El
   > `new_total` que el codigo compara contra `HISTORICAL_ROOTS_LIMIT` es
   > exactamente `block.slot`.
   >
   > Con este invariante y el del teorema 12, la ventana no pasa de 262144
   > bits y `shift_window` sobre ella devuelve
   > (`shift_window_no_falla`): queda descargada la hipotesis de capacidad
   > del teorema 10.
   >
   > Tecnica: para nombrar hipotesis sin nombre con
   > `(by assumption : patron)`, el patron necesita los TIPOS cuando hay
   > notacion de campo (`l.items` no resuelve si no se sabe el tipo de `l`).
   > Escribir `ssz.SszList.items (Prod.fst (_ : A × B))` en vez de
   > `(Prod.fst _).items`. Y no mezclar con `subst_vars`: reordena las
   > igualdades y rompe los patrones.
   >
   > Control negativo: sin "un hash por slot" la cota del slot falla en la
   > cuenta final.
   >
   > Lo que sigue: la ausencia de panico de las doce funciones de `stf.rs`.
   > Para `try_finalize` y `process_block_header` ya estan las piezas de la
   > ventana; falta el resto de cada una.

   > Sexta nota del 17 nov 2026: **las cinco chicas no entran en panico**
   > (teorema 14, namespace `NP2`): `current_proposer`, `is_proposer`,
   > `slot_is_justifiable_after`, `attestation_data_matches_chain` e
   > `is_valid_vote`. Sin hipotesis, para toda entrada.
   >
   > - `core.bool.Bool.then` paso de axioma a definicion: `current_proposer`
   >   es `(n > 0).then(|| slot % n)`. Declaraciones sin contenido: 27 -> 26.
   >   `process_block_header` baja de 8 a 7 axiomas y `state_transition` de
   >   23 a 22. Los 42 resultados anteriores siguieron compilando sin tocar.
   > - `slot_is_justifiable_after`: el unico panico posible era el
   >   `isqrt().pow(2)`. `core.num.U64.pow` es `UScalar.tryMk (x ^ n)`, que
   >   falla si no entra. Lema `pow_total` con precondicion, y la
   >   precondicion sale de `Nat.sqrt_le'` (OJO: esta en forma `sqrt n ^ 2`,
   >   no `sqrt n * sqrt n`).
   > - Los closures de `and_then` e `is_some_and`: se despliegan con
   >   `simp only [...]` ANTES de `hax_mvcgen`, con el nombre de la instancia
   >   y el de su `call_once`.
   > - La igualdad de `H256`, ahora total: `loop_spec` con medida
   >   `32 - i`. Salen las ramas `h_fail` de los dos `array_index` y de
   >   `i + 1`, y se cierran con `exfalso; scalar_tac`.
   > - `attestation_data_matches_chain` cerro SOLA: `hax_mvcgen` descargo los
   >   tres indices con las guardas que estan en el codigo.
   > - `is_valid_vote`: `branch` y `from_residual` con contenido. Si `branch`
   >   corta, lleva un `Err`; con eso `from_residual` devuelve.
   > - `x % n` de Aeneas: `WP.spec_imp_exists (UScalar.rem_spec x h)` da
   >   `∃ r, x % n = ok r ∧ r.val = x.val % n.val`.
   >
   > Los cinco dependen SOLO de los tres axiomas de Lean. Ojo al contarlo:
   > siguen apoyandose en `bool::then` e `isqrt`, que son definiciones
   > nuestras y no aparecen en `#print axioms`.
   >
   > Control negativo: con un lema de `isqrt` que no dice cuanto vale,
   > quedan abiertos los dos cuadrados.
   >
   > Lo que sigue: las otras siete de `stf.rs`. `process_slots` deberia ser
   > la mas corta (una resta guardada y el hash).

   > Septima nota del 17 nov 2026: **`process_slots` y
   > `process_block_header` no entran en panico** (teorema 15, namespace
   > `NP3`). Son las dos que hashean.
   >
   > - Decision: NO probar que el hash sustituto termina (son mas
   >   de diez loops y no diria nada del hash real). "El hash devuelve" va
   >   como hipotesis escrita, una por llamada. Se usa con `devuelve_spec`:
   >   de `∃ r, x = ok r` saca la terna total, y como lema `@[spec]` con
   >   hipotesis `hax_mvcgen` deja la hipotesis como meta lateral.
   > - `process_slots`: sin mas hipotesis. Quedaron dos `h_fail`, los dos
   >   de `target_slot - state.slot`, y cierran con `exfalso; scalar_tac`.
   > - `process_block_header`: pide `usize` de 64 bits y que el historial
   >   tenga tantas entradas como el slot del ultimo header (la primera
   >   mitad de `HC.HistorialAcotado`).
   > - Lemas totales NUMERICOS, no estructurales: `take` da el largo, `push`
   >   da `largo + 1`, el loop da el largo final, `try_from` con la
   >   hipotesis "entra" da `∃ t, r = Ok t`. Con eso las 19 metas que deja
   >   `hax_mvcgen` son aritmetica pura y cierran todas con
   >   `first | scalar_tac | (exfalso; scalar_tac) | simp_all`, despues de
   >   `subst_vars` y `simp only [cast_usize_64 h64] at *`. Sin `by`
   >   anidados, por la trampa del `sorry`.
   > - El `expect("pre-validated: ...")` de ustedes queda verificado: el
   >   `try_from` da `Ok` porque el vector mide `new_total`.
   > - `Vec::push` total pide `largo < Usize.max`.
   >
   > **La precondicion.** `new_total = current_len + 1 + num_empty_slots` se
   > calcula ANTES del chequeo contra `HISTORICAL_ROOTS_LIMIT`. Con el
   > historial alineado vale `block.slot`. Sin esa hipotesis la suma puede
   > desbordar. No es un estado alcanzable segun el teorema 13, y no se
   > presenta como bug: es la condicion bajo la que vale el resultado.
   >
   > Control negativo: sin la hipotesis del largo quedan abiertas cinco
   > metas. Las dos sumas en cada una de las dos ramas (genesis y no
   > genesis) y la capacidad de `extend_to_slot` en la rama no genesis. En
   > la rama del genesis el slot del header es cero y la capacidad sale
   > sola del chequeo del limite.
   >
   > Axiomas: `process_slots_devuelve` 3 (los de Lean);
   > `process_block_header_devuelve` 7 (3 de Lean, 3 nativos y el `fmt` de
   > `FueraDeCapacidad`).
   >
   > Lo que sigue: las otras cinco de `stf.rs`. `try_finalize` y
   > `process_attestations` usan `HashMap.get/insert/new`, que siguen
   > siendo axiomas sin contenido: hay que decidir si se modelan o si se
   > toma "devuelven" como hipotesis, igual que con el hash.

   > Octava nota del 17 nov 2026: **`serialize_justifications` no entra en
   > panico** (teorema 16, namespace `NP4`), y de paso `claves_ordenadas`.
   >
   > - SORPRESA: se habia dado por hecho que esta no pedia ninguna decision
   >   previa, y no era asi. El ordenamiento compara `H256` con `<`, que baja a
   >   `core.Array.Insts.CoreCmpOrd.cmp`, una de las 26 declaraciones sin
   >   contenido. No se puede probar que devuelve. Se tomo como hipotesis
   >   escrita (`hcmp : ∀ x y, ∃ o, cmp x y = ok o`), igual que el hash. La
   >   alternativa, modelar la comparacion lexicografica, queda abierta:
   >   seria la cuarta afirmacion de modelado y permitiria probar que
   >   ademas ORDENA.
   > - Hipotesis del resultado: `hcmp`; a lo sumo 262144 raices; a lo sumo
   >   4096 validadores; ninguna lista de votos mas larga que
   >   `validator_count`. Cada `expect` de la funcion queda atado a una.
   > - Lemas base nuevos, con ecuacion y con terna total: `Vec::deref`,
   >   `Slice::get`, `deref_mut`, `Slice::get_mut` (solo el largo),
   >   `Vec::len`, `Vec::new`, `Option::is_none`.
   > - `burbujear` (el loop interno de la insercion): medida de terminacion
   >   `2 * j + seguir`. Si intercambia baja `j`; si no, apaga `seguir`.
   > - `posicion` (busqueda lineal): medida `largo - i`.
   > - Un lema `@[spec]` NO puede tener una variable libre que no este en
   >   el programa, tampoco en una hipotesis. `largo_votos` con cota `c` no
   >   servia; quedo como "devuelve cero, o el largo de alguna lista de
   >   votos". Y `volcar_votos` pide "cada lista, puesta a partir de
   >   `base`, entra en el destino", sin nombrar la cota.
   > - Las cuentas con producto (`base = i * vc`, destino de `n * vc` bits):
   >   un lema `tramo : a < b → a * c + c ≤ b * c` y despues `omega`, que
   >   trata `i * vc` como atomo.
   > - Cerrar con `first | (exfalso; scalar_tac) | (refine ...; scalar_tac)`
   >   sin `by` anidados.
   >
   > Controles negativos: sin la hipotesis de los votos aparece la meta
   > `largo ≤ validator_count` sin cerrar; sin la cota de validadores
   > fallan la capacidad del bitlist y el producto.
   >
   > Axiomas: `claves_ordenadas_devuelve` 4 (3 de Lean y la comparacion de
   > arrays); `serialize_justifications_devuelve` 8 (esos 4, 3 nativos y el
   > `fmt` de `FueraDeCapacidad`).
   >
   > Lo que sigue: `try_finalize`, `process_attestations`, `process_block`
   > y `state_transition`. Para juntar con `process_attestations` falta
   > probar que el mapa que arma cumple las hipotesis de arriba.

   > Novena nota del 17 nov 2026: **el mapa de votos cumple la hipotesis de
   > las listas** (teorema 17, namespace `MV`). Tres resultados:
   > `construir_mapa_acotado`, `loop_conserva_acotado` y
   > `serialize_tras_attestations_devuelve`.
   >
   > - De las tres hipotesis de `serialize_justifications` que hablan de
   >   datos, se descarga UNA: ninguna lista de votos mas larga que
   >   `validator_count`. Las otras dos quedan pedidas. La de 4096
   >   validadores, porque nuestro `SszList` no lleva el limite como
   >   invariante. La de 262144 raices es la dificil: el loop agrega hasta
   >   una raiz por attestation, y la cota real pide probar que las raices
   >   del mapa son distintas y estan en el historial.
   > - `VotosAcotados c m := ∀ v ∈ m.valores, largo v ≤ c`. Con `≤` y no
   >   con `=`: `votos(i)` devuelve una lista VACIA si no hay entrada `i`,
   >   y con `=` eso rompe el invariante en `sin` y en `filtrado`.
   > - Forma de los lemas: "para toda cota `c`, si valia antes vale
   >   despues". Asi no queda una variable libre en el `@[spec]`.
   > - Son parciales (`PostCond.mayThrow`), con `termination := fun _ => 0`
   >   y `Or.inr` para la divergencia, como los loops del teorema 6.
   > - `Vec::clone` esta modelado como un LOOP sobre un iterador de slice
   >   (`clone_loop`). Hizo falta su lema: el iterador pierde un elemento
   >   por vuelta y el destino gana uno, asi que la copia no es mas larga.
   > - `Slice::get_mut` con contenido: lo que se lee, que el largo no
   >   cambia, y que todo elemento de lo que se escribe de vuelta ya
   >   estaba o es el que se escribio. Con eso sale `votar`.
   > - Un loop con el iterador sin desarmar NO avanza en `hax_mvcgen`: hay
   >   que hacer `obtain ⟨desde, hasta⟩ := iter` antes.
   > - Los lemas totales (`⇓`) del teorema 16 se pueden usar adentro de
   >   pruebas parciales sin tocarlos.
   > - Las 28 metas del loop de attestations son implicaciones encadenadas
   >   y cierran todas con `grind`.
   >
   > Control negativo: con `votos_vacios` sin decir cuanto mide lo que
   > devuelve, `grind` falla en el loop.
   >
   > Axiomas: `construir_mapa_acotado` 3; `loop_conserva_acotado` 14 (3 de
   > Lean, 4 nativos, 7 declaraciones); `serialize_tras_attestations_devuelve`
   > 18 (3, 7 y 8).
   >
   > Lo que sigue: la cota de raices (el invariante hondo), o
   > `try_finalize` con el `HashMap`.

   > Decima nota del 17 nov 2026: **`try_finalize` no entra en panico**
   > (teorema 18, namespace `NP5`). Tres resultados: `filtrado_devuelve`,
   > `try_finalize_devuelve` y `try_finalize_devuelve_inv`.
   >
   > - Hipotesis: source anterior al target (cierra el `source.slot + 1`
   >   que estaba en los limites desde el 5 nov); ventana ≤ 262144 bits
   >   (o los dos invariantes, en la version `_inv`); y que
   >   `slot_de_raiz` devuelva, porque `HashMap::get` es un axioma sin
   >   contenido. Decision: hipotesis escrita, igual que el hash.
   > - El avance de un rango de `u64` NO viene en la biblioteca de hax
   >   (trae `IteratorRange_next_spec` para `i32` y `_usize`). Se copio la
   >   forma del de `usize`. Diferencia: `forward_checked` de `u64`
   >   convierte el paso `1#usize` con `try_from`, que compara contra
   >   `U64.MAX` y `U64.MIN` casteados a `usize`. Tres lemas chicos:
   >   `u64_max_en_usize` (no es cero; se parte en
   >   `System.Platform.numBits_eq`), `u64_min_en_usize` y `uno_en_u64`.
   >   OJO: no dejarlos como `have` antes del `simp_all`, que los reescribe
   >   y los deja inservibles; meterlos DESPUES del `mvcgen`.
   > - `Vec::clone` total: medida de terminacion, el largo del iterador.
   >   Invariante `copiado + pendiente ≤ Usize.max`. `hax_mvcgen`
   >   despliega solo el `seq_push` y deja la rama del panico como meta.
   > - `filtrado` total: invariante "claves y valores copiados ≤ lo
   >   recorrido", para que los dos `push` tengan lugar.
   > - La funcion entera cierra con `all_goals scalar_tac`: tres cuentas.
   >
   > Controles negativos: sin `horden` queda `U64.max < source.slot + 1`;
   > sin `hcap` queda la precondicion de `shift_window`.
   >
   > Axiomas: `try_finalize_devuelve` y `_inv` 13 (3 de Lean, 3 nativos, 7
   > declaraciones); `filtrado_devuelve` 3.
   >
   > Lo que sigue: `process_attestations`, que es el loop grande, y
   > despues `process_block` y `state_transition`.

   > Nota del 18 nov 2026: **las piezas de `process_attestations` no entran
   > en panico** (teorema 19, namespace `NP6`). Es la etapa A de dos: las
   > funciones auxiliares sueltas. La etapa B es el loop y la funcion
   > entera. Diez resultados con nombre, sobre unas dieciocho funciones.
   >
   > - Sin hipotesis: `contar_datos_distintos`, `hay_raiz_cero`,
   >   `primer_bit_fuera_de_rango`, `votos_vacios`, `marcar_votos`,
   >   `cuenta_votos`, `sin`.
   > - Con hipotesis: `poner_si_falta` (lugar para una entrada mas),
   >   `construir_mapa_de_votos` (`raices * validator_count` no desborda),
   >   `construir_root_to_slot` (`finalizado + 1` no desborda y el
   >   `HashMap` devuelve).
   > - `HashMapDevuelve` es una estructura con las tres hipotesis del
   >   `HashMap` (`new`, `get` para TODO mapa, `insert` para todo mapa).
   >   El `get` de `try_finalize` era para un mapa fijo; aca cambia en
   >   cada vuelta.
   > - `Vec[i]` (`CoreOpsIndexIndex.index`) no tenia lema: hay que
   >   desplegarlo en DOS `simp`, como en `JS.get_eq`. Con uno solo no
   >   llega al `get` de adentro.
   > - Cerrar loops que cuentan: `refine ⟨⟨trivial, ?_, ?_⟩, Or.inl ?_⟩ <;>
   >   scalar_tac`, NO `omega`. `omega` no sabe que `↑1#usize` es 1 y la
   >   alternativa cae al `exfalso`, que falla con un mensaje engañoso.
   > - `votos_del_segmento` necesita ADEMAS `i < Usize.max`: con
   >   `validator_count = 0` el producto no acota a `i + 1`.
   > - Un comentario de documentacion (`/-- ... -/`) justo antes de
   >   `section` es un error de sintaxis.
   > - El `Default` de `AttestationData` (arrays de 32 bytes incluidos)
   >   cerro solo con `hax_mvcgen`.
   > - Las cuentas con producto: `simp_all <;> omega`, despues de dejar
   >   escrito `(i + 1) * vc = i * vc + vc`.
   >
   > Controles negativos: sin el producto acotado quedan
   > `Usize.max < i * vc` y `Usize.max < (i + 1) * vc`; sin `hfin` queda
   > `U64.max < finalizado + 1`; sin lugar en las claves no cierra el
   > `push`.
   >
   > Axiomas: nueve resultados con 3 (los de Lean);
   > `construir_rts_devuelve` 11 (3 y ocho declaraciones, las del
   > `HashMap`).
   >
   > Lo que sigue: la etapa B. Hace falta un invariante del loop que junte
   > la ventana, el historial, la cota de las listas de votos y el tamano
   > del mapa.

   > Segunda nota del 18 nov 2026: **`process_attestations` no entra en
   > panico** (teorema 20, namespace `NP7`). Es la etapa B. Dos resultados:
   > `process_attestations_devuelve` y `process_attestations_devuelve_inv`.
   >
   > - Invariante del loop, mas simple de lo temido: ventana ≤ 262144;
   >   `VotosAcotados vc`; claves y valores del mapa ≤ `C + recorridas`;
   >   contador ≤ recorridas. No hizo falta llevar el historial.
   > - `total_con`: junta un lema total con uno parcial sobre la misma
   >   llamada. Asi se reusaron los lemas `VotosAcotados` del teorema 17
   >   (parciales) con los "devuelve" del 19 (totales) sin reprobar nada.
   > - Hubo que rehacer `filtrado` y `try_finalize` con postcondicion de
   >   TAMANO (el del teorema 18 decia solo "devuelve"): la ventana no
   >   crece y el mapa no crece. Forma sin variable libre: "para toda cota
   >   `c`, si claves y valores ≤ `c`, lo que devuelve tambien".
   > - `is_valid_vote_loop_spec`: de `Ok true` saca source < target y que
   >   `set_justified` devuelve sin cambiar el largo. `set_justified_dado`
   >   lleva eso como hipotesis del lema, y `hax_mvcgen` la deja como meta.
   > - El lema del loop tenia una cota `C` suelta y no servia como
   >   `@[spec]`. Version para usar: `C := max claves valores` del mapa
   >   inicial.
   > - 170 metas, ocho clases. Receta:
   >   `first | omega | exact hm.consulta rts _ | grind [VotosAcotados] |
   >   (scalar_tac_preprocess; grind [VotosAcotados]) | (exfalso; ...) |
   >   scalar_tac | (exfalso; scalar_tac)`.
   >   `scalar_tac_preprocess` existe como tactica suelta y sirve para que
   >   `grind` vea los escalares.
   > - Quedaba UNA meta: `Usize.max < 3 * votos`. Cerro al dejar escrito
   >   antes del `hax_mvcgen` que `1073741824 ≤ Usize.max` y que
   >   `(3#usize).val = 3`.
   > - `set_option maxHeartbeats 0 in` sobre el teorema del loop. Tarda
   >   unos dos minutos y medio.
   > - Para iterar: se desarrollo la funcion entera en otro archivo, con
   >   el loop como `sorry`, mientras el loop corria en segundo plano.
   >
   > Controles negativos: sin `vc ≤ 4096` quedan `Usize.max < 2 * vc` y
   > `Usize.max < 3 * votos`; sin la cota de raices quedan el producto
   > `raices * vc`, el lugar en el mapa y el limite de raices; con
   > `is_valid_vote` sin contenido quedan cuatro metas, las de
   > `set_justified` y las del orden source/target.
   >
   > Axiomas: los dos resultados 20 (3 de Lean, 7 nativos, 10
   > declaraciones).
   >
   > OJO, para no sobrevender: la hipotesis "raices + attestations ≤
   > 262144" es suficiente, no un invariante. La cota fina sigue pendiente.
   >
   > Lo que sigue: `process_block` y `state_transition`. Hay que mostrar
   > que el estado que deja `process_block_header` cumple las hipotesis de
   > `process_attestations` (validadores y raices no cambian; la ventana y
   > el historial ya estan).

   > Tercera nota del 18 nov 2026: **`process_block` y `state_transition` no
   > entran en panico** (teorema 21, namespace `NP8`). Con esto la ausencia
   > de panico cubre las doce funciones de `stf.rs`. Dos resultados:
   > `process_block_devuelve` y `state_transition_devuelve`.
   >
   > - Salio en una pasada. Las dos funciones cerraron con
   >   `first | assumption | grind | (simp_all; done)`.
   > - El pegamento: `process_slots_no_toca_registro` (ecuacional, con
   >   `bind_da_ok`, copiando `ST7.process_slots_no_toca`) y
   >   `header_registro_spec` (parcial, con la misma lista de lemas que
   >   `HC.header_historial_spec`). Dicen que validadores y raices
   >   pendientes no cambian.
   > - Lemas de cada paso para la transicion (`*_transicion_spec`):
   >   devuelve, conserva `VentanaNoPasa` y `HistorialAcotado`, y no toca
   >   el registro. Se arman a mano con `triple_total_of`, juntando el
   >   "devuelve" con los lemas de conservacion que ya estaban.
   > - `HashDevuelve`: los tres `hash_tree_root` devuelven, para todo
   >   argumento. Tiene que ser "para todo" porque el hash se aplica a
   >   estados intermedios.
   >
   > Hipotesis del resultado final: `usize` de 64 bits, `VentanaNoPasa`,
   > `HistorialAcotado`, validadores ≤ 4096, raices + attestations ≤
   > 262144, `HashDevuelve`, `HashMapDevuelve` y la comparacion de `H256`.
   >
   > Controles negativos: sin `HistorialAcotado` queda abierta esa misma
   > meta para el header; si el lema del header no dice que deja el
   > registro, quedan `validadores ≤ 4096` y `raices + attestations ≤
   > 262144` sobre el estado posterior.
   >
   > Axiomas: los dos resultados 22 (3 de Lean, 9 nativos, 10
   > declaraciones), los mismos que el `def` de `state_transition`.
   >
   > OJO, para no sobrevender: "la transicion no entra en panico" es BAJO
   > HIPOTESIS. No esta que valgan en todo estado alcanzable: falta el
   > genesis, la cota de raices es sobre las entradas, y tres hipotesis
   > (hash, `HashMap`, comparacion) no se pueden probar aca.
   >
   > Lo que sigue: modelar la comparacion de `H256` (saca una hipotesis),
   > la cota fina de raices, o el caso inicial del genesis.

   > Cuarta nota del 18 nov 2026: **`axiomas.txt` rehecho, y ahora lo arma
   > un script.** Al leerlo aparecieron dos faltas. Una: no decia en que
   > teoremas participa cada axioma. Dos: tampoco decia con todas las
   > letras "el teorema X utiliza los axiomas A, B, C": ponia
   > `TOTAL 13 = 3 estandar + 3 nativos + 7 modelos`, dos listas sueltas, y
   > los tres de Lean ni los nombraba.
   >
   > Ahora tiene dos partes:
   >
   > - PARTE 1, un bloque `TEOREMA <nombre>` por teorema, con "utiliza N
   >   axiomas" y los tres grupos nombrados uno por uno.
   > - PARTE 2, un bloque `AXIOMA <nombre>` por axioma, con una linea que
   >   dice que es y la lista de teoremas donde aparece. Al final, los 25
   >   teoremas que solo usan axiomas de Lean.
   >
   > Lo arma `axiomas.py` a partir del log del build
   > (`python3 axiomas.py /tmp/build.log`, FUERA del contenedor, que no
   > tiene python). Antes se agregaban los bloques a mano en cada paso. El
   > script corta si encuentra `sorryAx`. Se verifico que los 71 totales
   > coinciden con los del archivo anterior.
   >
   > De paso: `bind_da_ok` usa UN solo axioma de Lean, `propext`; los otros
   > 70 usan los tres.
   >
   > OJO al leer la parte 2: "aparece en" quiere decir que la demostracion
   > pasa por codigo que nombra al axioma, no que se apoye en lo que hace.

   > Nota del 19 nov 2026: **la comparacion de arrays dejo de ser un
   > axioma.** `core.Array.Insts.CoreCmpOrd.cmp` es ahora una definicion en
   > `supuestos/FunsExternal.lean`: el orden lexicografico de los
   > elementos, con una auxiliar recursiva `cmp_listas`. Es la CUARTA
   > afirmacion de modelado (antes `isqrt`, `mem::take`, `bool::then`).
   > Declaraciones sin contenido: 26 -> 25.
   >
   > - Resultado nuevo: `NP4.h256_cmp_devuelve`, comparar dos `H256`
   >   devuelve siempre. Por induccion sobre la primera lista,
   >   generalizando la segunda; el caso de dos cabezas se parte en
   >   `compare x.val y.val`.
   > - La hipotesis `hcmp` se SACO de los enunciados, no se dejo y se
   >   descargo aparte: 13 teoremas la llevaban, entre ellos
   >   `serialize_justifications`, `process_attestations`, `process_block` y
   >   `state_transition`. `claves_ordenadas_devuelve` quedo sin ninguna
   >   hipotesis.
   > - Se hizo con un script: borrar la linea del parametro (pasando el
   >   `:` a la linea anterior cuando era el ultimo), borrar ` hcmp` de los
   >   argumentos, y borrar el `· exact hcmp _ _` que cerraba una meta que
   >   ya no aparece.
   > - Los 71 resultados anteriores recompilaron al primer intento.
   > - `as` es palabra reservada en Lean: `a :: as` no parsea.
   > - Al cambiar `FunsExternal.lean` se recompila todo lo nuestro; el
   >   build completo tarda parecido porque las dependencias estan cacheadas.
   >
   > Efecto en los axiomas: `state_transition` 22 -> 21;
   > `process_attestations` 20 -> 19; `serialize_justifications` 8 -> 7;
   > `claves_ordenadas` 4 -> 3. `core.Array.Insts.CoreCmpOrd.cmp` ya no
   > aparece en ningun teorema (estaba en 19).
   >
   > CUIDADO con el orden al tocar `teoremas/ProofObligations.lean`
   > mientras corre `regenerar.sh`: el paso 2 copia el archivo, y si se
   > edita despues el build valida la version vieja. Paso una vez; se
   > detecto con `diff -q` y se corrio de nuevo.
   >
   > Lo que esto habilita y NO esta hecho: probar que `claves_ordenadas`
   > ordena. Y lo que sigue en la misma linea: modelar el `HashMap`.

   > Segunda nota del 19 nov 2026: **el `HashMap` dejo de ser un axioma.**
   > `new`, `get` e `insert` son ahora definiciones sobre la lista de pares
   > de `TypesExternal.lean`, y `Borrow` es una estructura con su funcion
   > `borrow` (hacia falta para comparar una clave guardada con la que se
   > pide). Es la QUINTA afirmacion de modelado y la mas grande.
   > Declaraciones sin contenido: 25 -> 20.
   >
   > - Lo que se cree: que un `HashMap` se comporta como una lista de pares
   >   sin claves repetidas. El modelo NO mira el hash, compara con `Eq`.
   >   Coincide con un `HashMap` real bajo el contrato de que claves
   >   iguales tienen el mismo hash. Y no dice nada sobre costo.
   > - Siguen como axiomas, porque el modelo los recibe y no los usa:
   >   `BuildHasher`, el hasher por defecto y el `hash` de un array. Por
   >   eso siguen saliendo en `#print axioms` de todo lo que pasa por el
   >   mapa.
   > - Resultado nuevo: `NP6.hashmap_devuelve`, las tres operaciones
   >   devuelven para todo mapa. Lemas: `hm_buscar_devuelve` y
   >   `hm_poner_devuelve`, por induccion sobre la lista, usando que la
   >   igualdad de `H256` devuelve.
   > - La hipotesis se SACO de los enunciados (`hget` y `hm`), igual que
   >   con la comparacion. La llevaban `try_finalize`,
   >   `construir_root_to_slot`, `process_attestations`, `process_block` y
   >   `state_transition`, y los lemas internos.
   > - Los 72 resultados anteriores recompilaron al primer intento.
   > - Tropiezo del script que edita: los chequeos de "no quedo ningun
   >   `hm`" saltaban por variables con el mismo nombre en secciones que no
   >   tienen nada que ver (la aritmetica del principio, la ventana). Hay
   >   que acotar el chequeo a las secciones que se tocan.
   > - Para probar `∃ r, f = ok r` despues de un `simp` conviene dar el
   >   testigo a mano con `refine ⟨..., ?_⟩`: con `⟨_, by simp ...⟩` el
   >   `simp` se encuentra con una metavariable del otro lado.
   > - Esta vez NO se toco ningun archivo Lean mientras corria el build.
   >
   > Efecto en los axiomas: `state_transition` 21 -> 16 (eran 24 al
   > principio); `process_attestations` 19 -> 14; `try_finalize` 13 -> 10;
   > `construir_root_to_slot` 11 -> 6. Se verifico que las `def` de
   > `try_finalize` y `state_transition`, sin teorema, dependen de los
   > mismos 10 y 16.
   >
   > Con esto, de las hipotesis "que no se pueden demostrar aca" de
   > `state_transition` queda UNA: que el hash devuelva. Las otras que
   > quedan son los dos invariantes, los 4096 validadores, la cota de
   > raices y `usize` de 64 bits.

   > Tercera nota del 19 nov 2026: **la transicion no toca los validadores**
   > (teorema 22, namespace `RV`). Dos resultados:
   > `state_transition_no_toca_validadores` y
   > `state_transition_conserva_hipotesis`.
   >
   > - Para que: `state_transition_devuelve` pide tres cosas del estado
   >   (los dos invariantes y validadores ≤ 4096). Los invariantes ya se
   >   conservaban; ahora la tercera tambien. Alcanza con suponer las tres
   >   una vez y se pueden encadenar bloques.
   > - Salio en una pasada, copiando la forma de los lemas del historial
   >   (teorema 13): un lema parcial por funcion, el loop con el invariante
   >   "los validadores son los del principio", y arriba `process_block` y
   >   `state_transition`.
   > - `serialize_justifications`: ecuacional, ocho `bind_da_ok` y `rfl`,
   >   igual que `serialize_no_toca_ventana`.
   > - `try_finalize`: con la misma lista de lemas triviales del teorema
   >   17; cierra con `rfl`.
   > - OJO con el nombre: `justifications_validators` es la lista plana de
   >   VOTOS, no el registro. `serialize_justifications` la reescribe y no
   >   toca `validators`.
   >
   > Control negativo: con `try_finalize_spec` (el trivial) en la lista
   > del loop quedan abiertas dos metas `r.1.validators = s0.validators`.
   >
   > Axiomas: los dos resultados 16, los de `state_transition`.
   >
   > Lo que este encadenamiento NO cubre: la cota de raices (depende de
   > cada bloque) y el genesis.

   > Cuarta nota del 19 nov 2026: **el genesis** (teorema 23, namespace
   > `GEN`). Seis resultados: `genesis_devuelve`,
   > `genesis_exige_validadores`, `genesis_cumple_hipotesis`,
   > `alcanzable_cumple`, `st4_alcanzable` y
   > `state_transition_devuelve_alcanzable`.
   >
   > - CAMBIO EN EL RUST, el primero desde la reescritura: se agrego
   >   `State::from_genesis` a `src/tipos.rs`, copiada sin cambios de
   >   `crates/common/types/src/state.rs` de ethlambda en `35c074b` (se bajo
   >   el archivo con `curl` de raw.githubusercontent.com; no hay clon
   >   local). Mas dos tests nuestros. `cargo test` pasa 11, no 9.
   > - Se tradujo SIN TOCAR NADA: `Result::unwrap`, los `Default` y los
   >   `new` estan todos en CoreModels o ya eran nuestros. Los 75 teoremas
   >   anteriores siguieron compilando.
   > - `from_genesis` hace `try_from(validators).unwrap()`: aborta con mas
   >   de 4096 validadores. `genesis_devuelve` y
   >   `genesis_exige_validadores` lo dicen de los dos lados. No se
   >   presenta como defecto; queda escrito.
   > - `EsGenesis`: slot cero, header en el slot cero, sin historial, sin
   >   ventana, los dos checkpoints iguales y en el slot cero, sin raices
   >   pendientes. De ahi salen los dos invariantes (con
   >   `ventanaNoPasa_inicial` e `historialAcotado_inicial`, que ya
   >   existian esperando esto) y el caso base de `ST-4`.
   > - `Alcanzable`: inductivo, genesis o un paso de `state_transition`.
   >   Cuenta tambien el estado que queda cuando un bloque se RECHAZA: la
   >   transicion modifica en el lugar. Es lo conservador.
   > - `alcanzable_cumple` es induccion directa sobre `Alcanzable`, con el
   >   teorema 22 y el paso de `ST-4` como paso inductivo.
   > - `rw` cierra solo las metas que quedan en `a ≤ a` o `a = a`; un
   >   `rfl` o `exact` despues da "No goals" y ese error deja un `sorryAx`
   >   en todo lo que depende. Se vio en `#print axioms` y se corrigio.
   >
   > Lo que cambia: `state_transition_devuelve_alcanzable` ya no pide nada
   > sobre el ESTADO. Quedan `usize` de 64 bits, que el hash devuelva, y la
   > cota de raices por bloque.
   >
   > Lo que NO esta: `ST-7` desde el genesis. Su hipotesis `EnElHistorial`
   > es FALSA en el genesis (no hay historial). La establece el primer
   > header aceptado, por el anclaje: `latest_justified.root := parent_root`
   > y el historial pasa a empezar con `parent_root`. Hace falta un lema del
   > header para la rama del genesis, y un invariante con dos casos
   > (todavia en el genesis, o ya con `EnElHistorial`).
   >
   > Control negativo: sin `hv` queda `vs.length ≤ 4096` y nada mas.
   >
   > Axiomas: los tres del genesis 4 (3 de Lean y el `fmt` del `unwrap`);
   > los tres de alcanzables 16.

   > Quinta nota del 19 nov 2026: **`ST-7` desde el genesis** (teorema 24,
   > namespace `G7`). Cinco resultados: `aceptar_saca_del_genesis`,
   > `state_transition_conserva_inv7`, `alcanzable_inv7`,
   > `justificado_en_el_historial` y `st7_alcanzable`. No se toco el Rust
   > ni los supuestos.
   >
   > - El invariante `Inv7` tiene dos casos. `Inicial`: header en el slot
   >   0, historial vacio, justificado en el slot 0. `Anclado`: header
   >   fuera del slot 0 y `EnElHistorial` (las dos hipotesis del teorema
   >   7). Se pasa de uno al otro en el primer `process_block_header` que
   >   acepta.
   > - Un solo lema nuevo sobre el codigo con contenido,
   >   `header_ancla_spec`: en la rama del genesis, si acepta, el
   >   historial nuevo empieza con `viejo ++ [latest_justified.root]`.
   >   Mismo script que `ST7.process_block_header_st7_spec` con dos
   >   cambios: `MV.push_largo_spec` (que dice QUE se agrega) en vez de
   >   `push_modelo_spec`, y `ST7.from_residual_err_spec` en vez de
   >   `ST3H.from_residual_spec`. Sin el segundo quedaba abierta la rama
   >   del `?`: hay que saber que esa rama no devuelve `Ok`.
   > - `header_sale_del_genesis_spec`: si acepta, el header nuevo no esta
   >   en el slot 0. Sale de la segunda validacion
   >   (`block.slot > parent_header.slot`).
   > - `header_inv7` junta cinco cosas ya probadas sobre la MISMA
   >   ecuacion `process_block_header state block = ok (res, state')`, con
   >   `of_triple_mayThrow` de cada spec: los slots no se mueven (teorema
   >   6), el historial y el slot del header (teorema 13, de ahi el
   >   `usize` de 64 bits), los checkpoints fuera del genesis (teorema 7)
   >   y el header fuera del genesis (teorema 8). Es mas corto que un spec
   >   gigante.
   > - `process_block` y `state_transition` se componen con el mismo
   >   molde que el invariante de la ventana (teorema 12).
   > - OJO, se miro a mano: `process_block_header` ancla ANTES del chequeo
   >   de `SlotGapTooLarge`. Si rechaza por eso en el genesis, el estado
   >   queda con las raices de los checkpoints cambiadas y el header
   >   todavia en el slot 0. Por eso `Inicial` habla del slot del
   >   justificado y no de la raiz. Es el unico rechazo del header que
   >   modifica el estado.
   > - TROPIEZO al limpiar advertencias: cambiar
   >   `(simp_all [...]; done)` por `simp_all` dentro de un `first` rompe
   >   la prueba. `simp_all` avanza sin cerrar, `first` lo da por bueno y
   >   la meta queda abierta. Se resolvio poniendo `scalar_tac` ANTES de
   >   `simp_all`.
   >
   > Lo que cambia: de las dos hipotesis de `ST-7` queda una, `hnz`, la
   > del catalogo. Y tiene que quedar: en el bloque que ancla la raiz
   > cambia en el slot 0 a proposito. El estado del test
   > `same_slot_root_swap_needs_a_justified_root_off_the_chain` queda
   > demostrado inalcanzable desde `from_genesis`.
   >
   > De paso se corrigio en las dos propuestas un parrafo viejo: decia que
   > a `ST-4` le faltaba el caso base, y esta desde el teorema 23.
   >
   > Controles negativos, tres: (1) comparar con la raiz del justificado
   > de ANTES, (2) sacar la hipotesis del genesis: en los dos queda
   > abierta `viejo ++ [state.latest_justified.root] <+: nuevo`, con solo
   > `viejo ++ [parent_root] <+: nuevo` a mano. (3) sin "si acepta",
   > `header_sale_del_genesis_spec` queda abierta en las ramas que
   > rechazan, pidiendo `latest_block_header.slot ≠ 0` sobre el estado sin
   > tocar.
   >
   > Axiomas: `aceptar_saca_del_genesis` 7 (3 de Lean, 3 nativos, el
   > `fmt`); los otros cuatro 16.

   > Sexta nota del 19 nov 2026: **el ordenamiento de raices ordena**
   > (teorema 25, namespace `ORD`). Cinco resultados:
   > `comparacion_es_lexicografica`, `claves_ordenadas_ordena`,
   > `claves_ordenadas_canonica`, `serialize_escribe_ordenado` y
   > `serialize_raices_canonicas`. No se toco el Rust ni los supuestos.
   >
   > - El orden es el `<` de Lean sobre `List Nat` (lexicografico),
   >   aplicado a los bytes. `MenorIgual a b := ¬ Menor b a`.
   >   `cmp_listas_u8_menor` ata el modelo `cmp_listas` a ese orden: da
   >   `Less` exactamente cuando la primera lista es menor. Induccion
   >   sobre las dos listas, con `List.cons_lt_cons_iff`.
   > - OJO con las instancias: Mathlib esta en el arbol (lo trae Aeneas)
   >   y define OTRO `≤` sobre listas (`List.LE'`). `List.le_trans` del
   >   nucleo no unifica con ese. Por eso `MenorIgual` se define con `¬ <`
   >   y no con `≤`, y donde hace falta el `≤` del nucleo se escribe
   >   `@LE.le (List Nat) List.instLE`.
   > - Invariante del lazo interno, `InvB`, sobre listas y con indices
   >   (`l[p]? = some a`), no con `take`/`drop`: (1) sacando la posicion
   >   `j`, las primeras `i + 1` estan en orden; (2) el de la posicion `j`
   >   es menor ESTRICTO que los que ya paso; (3) si freno, es mayor o
   >   igual que los de su izquierda. Cuatro lemas puros: `invB_inicial`,
   >   `invB_intercambio`, `invB_frena`, `invB_salida`. La transitividad
   >   se usa una sola vez, al frenar.
   > - `intercambio_perm`: intercambiar dos vecinos con dos `set` da una
   >   permutacion. Induccion sobre la lista; el caso base es
   >   `List.Perm.swap`.
   > - Lemas con contenido sobre el codigo, nuevos: `raiz_de_contenido` y
   >   `clave_contenido` (leen la posicion), `slice_get_mut_contenido`
   >   (si la posicion existe da `Some`, y escribir por la referencia es
   >   `List.set`), `push_contenido`, `lt_default_orden`.
   > - El cuerpo del lazo da 8 metas: tres ramas imposibles (un `get_mut`
   >   que daria `None`), el intercambio, el freno, la resta protegida y
   >   las dos salidas. Se cerraron una por una con `rename_i`.
   > - `leido`: de "lo leido coincide con cualquier cosa que haya en la
   >   posicion" a "en la posicion esta lo leido", cuando la posicion
   >   existe. Hace de puente entre los specs y los lemas puros.
   > - La unicidad (`canonica`) sale de `List.Perm.eq_of_pairwise` y de
   >   que `MenorIgual` es antisimetrica (`List.le_antisymm` mas que
   >   `bytes` es inyectiva, por `UScalar.eq_of_val_eq`).
   > - `serialize_escribe_ordenado` abre la funcion como ecuacion con
   >   ocho `bind_da_ok`, igual que `serialize_no_toca_historial`.
   >
   > De que depende: los tres primeros, de los 3 axiomas de Lean. Pero
   > se apoyan en la definicion `cmp_listas` (el `Ord` de arrays es
   > lexicografico), que es una afirmacion de modelado y `#print axioms`
   > no lista. Es el primer teorema que usa QUE devuelve la comparacion.
   > Los dos de `serialize_justifications`, 7 (3 de Lean, 3 nativos, el
   > `fmt`).
   >
   > Lo que NO esta: que `justifications_validators` coincida entre
   > nodos (hace falta el contenido de `volcar_votos`).
   >
   > Controles negativos, dos: (1) `invB_inicial` sin la hipotesis del
   > prefijo ordenado: queda `MenorIgual a b` con `p < q ≤ i` y nada mas.
   > (2) `lt_default_orden` con `Menor b a`: no cierra ninguno de los tres
   > casos del `Ordering`.

   > Nota del 20 nov 2026: **la cota de raices sale de un invariante**
   > (teorema 26, namespace `RZ`). Ocho resultados: `h256_eq_iff`,
   > `poner_si_falta_no_repite`, `state_transition_conserva_raices`,
   > `alcanzable_raices`, `raices_pendientes_acotadas`,
   > `process_attestations_devuelve_con_invariante`,
   > `state_transition_devuelve_con_invariante` y
   > `state_transition_devuelve_desde_genesis`. No se toco el Rust ni los
   > supuestos.
   >
   > - Antes de arrancar se leyo el Rust para confirmar que el invariante
   >   es cierto: al mapa entran solo raices del estado y `target.root` de
   >   votos validos (que `is_valid_vote` chequea contra el historial), y
   >   todo entra por `poner_si_falta`.
   > - `Buenas h m`: las claves de `m` no se repiten y estan todas en `h`.
   >   `RaicesBuenas st`: lo mismo para `st.justifications_roots` contra
   >   `st.historical_block_hashes`. La cota es palomar:
   >   `List.Nodup.subperm` mas `Subperm.length_le` (Mathlib).
   > - Mismo molde que el teorema 17 (`MV`): un spec parcial por funcion
   >   del mapa, en la forma "para todo `h`, `Buenas h m → Buenas h r`",
   >   porque un `@[spec]` no puede tener una variable que no este en el
   >   programa. Con esa forma `grind` cierra solo las 27 metas del lazo
   >   de attestations.
   > - Hizo falta el OTRO sentido de la igualdad de `H256`
   >   (`h256_eq_refl_spec`: iguales dan `true`). Sin eso no se sabe que
   >   la busqueda que devuelve `None` es porque la clave no esta, y
   >   `poner_si_falta` podria repetir. El lazo es el mismo de
   >   `array_eq_loop_spec` con invariante `True`.
   > - Los lazos de `sin` y `filtrado` dicen que lo que agregan es una
   >   SUBLISTA (`List.Sublist`) de las claves originales: invariante
   >   `l.Sublist (cl.take start)`. La sublista conserva `Nodup` y la
   >   pertenencia a la vez. Llevan una hipotesis (`it.end ≤ cl.length`)
   >   que `mvcgen` deja como meta lateral.
   > - Al invariante del lazo de attestations hubo que agregarle que no
   >   toca `justifications_roots` (solo `serialize_justifications` las
   >   escribe). Hace falta en la rama en que un voto invalido corta el
   >   bloque antes de serializar.
   > - `header_prefijo_spec`: `process_block_header` solo agrega al final
   >   del historial, SIN la hipotesis de estar fuera del genesis que
   >   tenia el lema del teorema 7.
   > - Se uso el teorema 25: `serialize_justifications` escribe una
   >   permutacion de las claves del mapa. Por eso el orden.
   > - La version total no rehizo el lazo de 170 metas: `total_con` junta
   >   el spec total del teorema 20 con el parcial nuevo. En
   >   `process_attestations_total_fino` queda UNA meta que las tacticas
   >   de antes no cierran, y es justo `claves.length ≤ 262144`: ahi
   >   entra `buenas_cota`.
   >
   > OJO, lo que queda pedido del bloque: `attestations.length ≤ 4096`.
   > No desaparecio toda condicion sobre el bloque. Es la capacidad del
   > tipo: en `src/ssz.rs` el campo `items` de `SszList` es privado y solo
   > se construye con `new` o `try_from`, que chequea. En Lean `SszList` es
   > una estructura con el campo libre y la garantia se pierde. Se usa
   > para `C + n < Usize.max` en el lazo.
   >
   > Controles negativos, dos: (1) `is_valid_vote_miembro_spec` sin la
   > pertenencia: `grind` falla en las vueltas del lazo que agregan una
   > raiz. (2) `poner_si_falta` con `posicion_loop_total` en vez de
   > `posicion_falta_spec`: queda `k ∉ ↑m.claves`.
   >
   > Axiomas: `h256_eq_iff` y `poner_si_falta_no_repite` 3;
   > `process_attestations_devuelve_con_invariante` 14; los otros cinco 16.

   > Segunda nota del 20 nov 2026: **`serialize_justifications` no depende
   > del orden del mapa** (teorema 27, namespace `CAN`). Tres resultados:
   > `volcar_votos_mismas`, `serialize_no_depende_del_orden` y
   > `serialize_canonica`. No se toco el Rust ni los supuestos.
   >
   > - Era lo que el teorema 25 dejo afuera: el otro campo que escribe
   >   `serialize_justifications`, `justifications_validators`.
   > - NO se describio el contenido del bitlist. La idea que lo evita: dos
   >   llamadas son LA MISMA cuenta si sus lazos tienen el mismo cuerpo, y
   >   eso se prueba con `congr 1; funext x` sobre `loop cuerpo x`, sin
   >   invariante. Sirve cuando la diferencia entre los dos programas esta
   >   en un argumento que el cuerpo solo usa a traves de una funcion que
   >   da lo mismo en los dos.
   > - `voto_eq` y `largo_eq`: `voto m p i` y `largo_votos m p` son una
   >   funcion de `m.valores.val[p]?` y nada mas. Se prueban desarmando
   >   dos binds con `bind_ok_eq` (si `x = ok a`, `x >>= k = k a`; es
   >   `rfl` despues del `subst`).
   > - `posicion_esta_spec`, nuevo: si la busqueda devuelve `Some p`, en
   >   `p` esta la clave. Con `RZ.posicion_falta_spec` (si devuelve
   >   `None`, no esta) se tiene lo que hace falta de la busqueda.
   > - `mismos_votos`, de listas: con claves sin repetir y los mismos
   >   pares, la misma clave tiene los mismos votos. Usa
   >   `List.getElem?_zip_eq_some` y `List.Nodup.getElem_inj_iff`.
   > - `MismasEntradas`: permutacion de los pares, claves sin repetir en
   >   los dos, y tantas claves como listas de votos en los dos. Lo ultimo
   >   hace falta para que el `zip` no pierda pares.
   > - El enunciado principal es una IGUALDAD ENTRE PROGRAMAS
   >   (`serialize_justifications s m1 vc = serialize_justifications s m2
   >   vc`), mas fuerte que "si devuelven, devuelven lo mismo".
   > - Compilo casi a la primera: un solo ajuste, en `posicion_esta_spec`.
   >
   > Depende del teorema 25, y por lo tanto de la definicion `cmp_listas`.
   >
   > Lo que NO esta: que los mapas de `process_attestations` tengan tantas
   > claves como listas de votos; y la relacion entre `MapaVotos` y el
   > `HashMap` del original.
   >
   > Controles negativos, dos: (1) `volcar_loop_eq` sin la hipotesis en el
   > `simp only`: quedan los dos cuerpos, uno con `votoDe
   > (m1.valores)[p1]?` y otro con `m2`/`p2`. (2) `posicion_esta_spec`
   > afirmando `claves[p + 1]?`: queda `s[i + 1]? = some k`.
   >
   > Axiomas: `volcar_votos_mismas` 5 (3 de Lean, 1 nativo, el `fmt`); los
   > otros dos 7.

   > Tercera nota del 20 nov 2026: **revision general antes del envio**. No
   > cambia ningun teorema. Tres cosas que quedan escritas:
   >
   > - Se reconstruyo todo desde un clon limpio del repo, siguiendo los pasos
   >   de la propuesta. Es la prueba de que lo versionado alcanza.
   > - NINGUN TEST ejercita `process_block_header` ni `state_transition`: los
   >   once llaman a `process_attestations`, `attestation_data_matches_chain`
   >   o `from_genesis`. La propuesta decia que los tests respaldaban las
   >   cuatro funciones reescritas; respaldan tres. Corregido.
   > - UNA DIFERENCIA CON EL ORIGINAL que no estaba dicha, encontrada leyendo
   >   el `lib.rs` de ethlambda contra `stf.rs`: con una raiz repetida en
   >   `justifications_roots`, el original (`HashMap` armado con `.collect()`)
   >   se queda con los votos de la ULTIMA aparicion y `construir_mapa_de_votos`
   >   con los de la PRIMERA. Inalcanzable desde el genesis
   >   (`RZ.alcanzable_raices`). No se arreglo: arreglarlo cambia el Rust y
   >   obliga a rehacer los teoremas que pasan por esa funcion. Queda escrito
   >   en la propuesta, en "Un bug que la reescritura introdujo" y en los
   >   limites.
   > - Ademas se corrigieron comentarios viejos en el Rust, el Lean, los
   >   supuestos, el Dockerfile y `axiomas.py`.

   > Cuarta nota del 20 nov 2026: **el test que faltaba**. Se agrego
   > `process_block_header_fills_empty_slots_with_zero_hashes` a `stf.rs`.
   > `cargo test` pasa 12, no 11: seis de ellos y seis nuestros.
   >
   > - Arma un estado con el ultimo header en el slot 2 y un hash por slot en
   >   el historial, y llama a `process_block_header` directo con un bloque
   >   valido (slot igual al del estado, proponente `slot % 4`, `parent_root`
   >   igual al hash del header). Dos casos: bloque en el slot 5 (dos slots
   >   vacios) y en el slot 3 (ninguno, el loop no da vueltas).
   > - Espera `[r0, r1, raiz_del_padre, ZERO, ZERO]` y `[r0, r1,
   >   raiz_del_padre]`. De paso mira el header nuevo, el largo de la ventana
   >   y que los checkpoints no se tocan fuera del genesis.
   > - Chequeado contra el defecto, como los otros dos: con `1..n` en vez de
   >   `0..n` (un cero de menos) y con `push(parent_root)` en vez de
   >   `push(H256::ZERO)`. En los dos casos falla este test y pasan los otros
   >   once. Despues se restauro el archivo y volvieron a pasar los doce.
   > - Limite: el valor esperado sale de LEER el `extend(repeat_n(...))` del
   >   original, no de correrlo.
   > - En Lean sobre ese loop hay prefijo y largo exacto
   >   (`header_loop_prefijo_spec`, `header_loop_largo_spec`). Que lo agregado
   >   son ceros NO esta demostrado; lo mira el test.
   > - Sigue sin haber un test que llame a `state_transition`, `process_block`
   >   o `process_slots`, que estan sin cambios.

   > Quinta nota del 20 nov 2026: **la diferencia con el original, arreglada**.
   > `construir_mapa_de_votos` ya no usa `poner_si_falta` sino `poner`, nueva
   > en `mapa.rs`, que hace lo que `HashMap::insert`: si la raiz ya estaba le
   > reemplaza los votos. Ante una raiz repetida gana la ultima aparicion,
   > como en el `.collect()` del original.
   >
   > - Antes de tocar el repo se probo en una copia aparte que la funcion
   >   nueva traduce: sale como un `def` de 20 lineas con las mismas piezas
   >   que `votar` (`deref_mut`, `get_mut`), sin pedir nada nuevo en los
   >   supuestos.
   > - Test nuevo, `process_attestations_keeps_the_last_votes_of_a_repeated_
   >   justification_root`: la misma raiz dos veces, cada una con su tramo de
   >   votos, sin attestations en el bloque. Tienen que quedar los votos del
   >   segundo tramo. Con `poner_si_falta` falla ese test y pasan los otros
   >   doce. `cargo test` pasa 13: seis de ellos y siete nuestros.
   > - En Lean, tres lemas nuevos para `poner`, uno por cada propiedad que ya
   >   se llevaba: `MV.poner_acotados_spec` (no alarga las listas),
   >   `NP6.poner_total` (devuelve, y agrega a lo sumo una entrada) y
   >   `RZ.poner_buenas_spec` (no repite claves). Cada uno tiene tres casos:
   >   no estaba, estaba sin lista en esa posicion, y estaba.
   > - Las tres pruebas que abren el cuerpo de `construir_mapa_de_votos`
   >   (teoremas 17, 19 y 26) cambiaron de lema y NADA MAS: compilaron sin
   >   tocar una linea de su script. La forma "para todo `h`, si valia antes
   >   vale despues" de los lemas es lo que lo hizo posible.
   > - El lazo grande de attestations no se toco: sigue usando
   >   `poner_si_falta`, que para un voto nuevo es lo correcto (el original
   >   usa `entry().or_insert_with()`).
   > - Los 102 resultados y sus enunciados no cambian.

   > Nota del 27 nov 2026: **respuesta a la revision de ethlambda**. El
   > paquete se entrego el 25 nov en `ecf1c53` y el 26 nov devolvieron una
   > revision escrita. No encontro un teorema falso ni vacio. Su punto
   > central: demostramos sobre una copia adaptada, no sobre el codigo de
   > produccion. Se contrasto cada hecho que cita contra el codigo y son
   > correctos. Lo que se hizo, sin tocar ninguna demostracion:
   >
   > - **Chequeo de axiomas que frena el build.** Tenian razon: `axiomas.py`
   >   clasificaba cualquier axioma desconocido como "modelo", solo fallaba
   >   con `sorryAx`, y `regenerar.sh` no lo corria. Ahora `regenerar.sh`
   >   guarda la salida de `lake build` y corre `chequear-axiomas.sh`, que la
   >   compara contra `axiomas-esperados.txt`: los 16 axiomas, las 20
   >   declaraciones `axiom` escritas a mano y cada uno de los 102 resultados
   >   con sus axiomas. Es shell y awk porque en la imagen no hay python.
   >   Falla tambien si el archivo de teoremas declara algo con el nombre de
   >   un modulo traducido (`def stf.algo`, `namespace stf`). `axiomas.py`
   >   ahora corta si ve un axioma que no esta en `QUE_ES`.
   > - Controles negativos del chequeo. Con logs adulterados: un axioma de mas
   >   en un teorema, un teorema que pierde un axioma, uno que falta, uno que
   >   cambia de nombre, `sorryAx`. Los cinco fallan. Y uno real: un `axiom
   >   trampa` y un teorema que lo usa agregados al archivo de teoremas. Lean
   >   compila (1742 jobs) y `regenerar.sh` sale con error, mostrando el
   >   axioma, la declaracion y el resultado de mas.
   > - **Cinco tests nuevos** (son 18: seis de ellos y doce nuestros). Los dos
   >   que pedia la revision: el `?` de `is_valid_vote`
   >   (`JustifiedSlotOutOfRange`) y el conteo de datos distintos
   >   (`TooManyAttestationData`, con repetidos). Y tres por caminos que marco
   >   una comparacion nuestra contra el original, hecha el 25 nov: un error
   >   despues de que una attestation anterior ya finalizo, la finalizacion
   >   con corrimiento de ventana y poda, y la serializacion con tres raices.
   >   Pasaron a la primera con valores esperados calculados a mano leyendo el
   >   original.
   > - Controles negativos de los tests: seis cambios a proposito en
   >   `stf.rs` (contar todas las attestations, tragarse el error de
   >   `is_valid_vote`, no podar la raiz que falta, podar de menos, no avanzar
   >   la base al volcar, serializar aunque haya error). Cada uno hace fallar
   >   uno o dos de los cinco nuevos y NINGUNO de los trece anteriores: esos
   >   caminos no estaban cubiertos.
   > - **Textos de las dos propuestas.** "Copia adaptada" en lugar de "no es
   >   un fork ni una reimplementacion". La seccion de costo completa: la
   >   revision tenia razon en que estaba subestimado (`contar_datos_distintos`
   >   y `construir_mapa_de_votos` son cuadraticos, 8.386.560 y
   >   34.359.607.296 comparaciones en el tope; las busquedas no cortan al
   >   encontrar). Una matriz por proposicion con la columna "sobre el codigo
   >   de produccion". Tres limites nuevos: los teoremas valen sobre la copia,
   >   los tests no comparan las dos versiones, y "no entra en panico" es
   >   sobre el programa traducido.
   > - **Toda la superficie copiada, con hash.** La propuesta fijaba el hash
   >   de `lib.rs` solo. Ahora lista los siete archivos. Al chequearlos
   >   aparecio que `primitives.rs` cambio en `main` de ethlambda (`5ac5a48`):
   >   el `HashTreeRoot` de `H256` paso de derivado a escrito a mano. La
   >   definicion de `H256`, que es lo copiado, no cambio. Los otros seis
   >   estan identicos a `35c074b`.
   > - leanSpec con commit: la comparacion estricta del empate se volvio a
   >   leer en `0b7d33e` y sigue igual.
   > - Un punto de la revision es discutible y esta dicho en la propuesta: el
   >   desborde aritmetico SI esta cubierto por el resultado final, porque en
   >   la traduccion una suma que desborda es una falla.
   > - Lo que queda de la revision esta en el pendiente 10 del `README.md` de
   >   la raiz. Las cinco mejoras que proponen para el codigo de ethlambda son
   >   de ellos.
   > - Los 102 resultados, sus enunciados y `axiomas.txt` no cambian.

   > Segunda nota del 27 nov 2026: **la comparacion ejecutada contra el crate
   > real**. Era la primera prioridad de la revision y lo que habiamos dado
   > por dificil. Vive en `../mini-stf-diferencial/`, un crate aparte que no se
   > traduce a Lean.
   >
   > - Primero se probo fuera del repo si era viable. El crate real compila en
   >   nuestro contenedor en `35c074b` con el Rust 1.97.1 que ellos fijan:
   >   unos nueve minutos, porque arrastra RocksDB, BLS, KZG y el prover, y
   >   sus 324 tests pasan.
   > - Las dos trabas que habiamos anotado se resuelven juntas. El hash: las
   >   cinco implementaciones del sustituto en `src/tipos.rs` llevan ahora
   >   `#[cfg(not(hash_real))]`, y el arnes pone en su lugar otras cinco que
   >   convierten el valor al tipo de ethlambda y le piden la raiz a su
   >   codigo. La funcion privada: con el mismo hash ya no hace falta llegar a
   >   `process_attestations`; se compara `state_transition`, que es publica y
   >   pasa por las cuatro reescritas.
   > - El arnes NO copia nuestros fuentes: los incluye con `#[path]`. Lo que
   >   se compara es lo que se traduce.
   > - OJO con donde va el atributo. La primera version lo ponia en el mismo
   >   renglon que el `impl`, y el Lean generado cambiaba en cinco comentarios
   >   `Source:` (la columna pasaba de 0 a 23). Ahora ocupa el renglon en
   >   blanco de arriba, y `Funs.lean` y `Types.lean` salen byte a byte iguales
   >   que antes del cambio. Verificado con `cmp`.
   > - Se compara resultado (acepta, rechaza con el mismo mensaje, o panico) y
   >   estado final completo, tambien cuando rechaza.
   > - Ocho tests de comparacion: el genesis, un guion a mano hasta el slot
   >   60, 300 cadenas de bloques al azar desde el genesis, 600 estados
   >   alcanzables con
   >   un invariante roto (doce clases de rotura), el limite del historial, la
   >   poda en el borde, las tres funciones publicas sin cambios y la ventana
   >   de slots. Mas los 18 de este crate, que ahi corren con el hash real.
   > - Resultado: 16.008 transiciones (9.578 aceptadas, 6.430 rechazadas),
   >   450.000 llamadas directas y 80.000 operaciones de ventana. NINGUNA
   >   diferencia. Aparecen trece de los catorce errores; `SlotMismatch` no se
   >   alcanza desde `state_transition`. De los rechazos, 5.116 dejan el
   >   estado modificado, y ese estado tambien coincide. En las transiciones
   >   no hubo ningun panico, tampoco sobre estados mal formados.
   > - Confirma el teorema 24 por otro camino: sobre estados alcanzables el
   >   justificado nunca cambio de raiz sin cambiar de slot (0 de 11.784);
   >   sobre mal formados, 87 veces, igual en las dos versiones.
   > - Controles: catorce diferencias sembradas en nuestros fuentes, una por
   >   vez. La primera corrida detecto doce. Las dos que pasaban mostraron
   >   huecos del generador: nunca ponia dos bits fuera de rango en un mismo
   >   voto, y casi nunca finalizaba con una raiz pendiente en el slot
   >   siguiente. Se arreglo el generador y se agrego un caso a mano
   >   (`la_poda_en_el_borde`). Ahora detecta las catorce. Cuatro de ellas no
   >   las detecta ninguno de nuestros 18 tests.
   > - Los casos al azar salen de un splitmix64 con semilla fija, sin
   >   dependencias: cada corrida compara exactamente lo mismo.
   > - Lo que NO dice: no es una demostracion; es contra un commit; llega a
   >   estados de 9 validadores y decenas de slots, asi que no ejercita el
   >   costo cuadratico; el hash sustituto no corre ahi; y el puente de tipos
   >   es codigo nuestro.
   > - Costo de correrlo: red, unos diez minutos la primera vez y alrededor
   >   de 15 GB en cuatro volumenes de Docker (`dif-*`). Por eso es un comando
   >   aparte y no un paso de `regenerar.sh`.
   > - Build completo despues del cambio en `tipos.rs`: 18 tests, 1742 jobs,
   >   102 resultados, chequeo de axiomas ok, `axiomas.txt` identico.

   > Tercera nota del 27 nov 2026: **teoremas 28, 29 y 30, las primeras
   > especificaciones funcionales**. La revision de ethlambda marcaba que casi
   > todo lo demostrado es de dos clases, invariantes y ausencia de panico, y
   > que las dos las cumple un codigo que rechaza todos los bloques. Estos
   > tres dicen QUE DEVUELVE cada funcion, en los dos sentidos. Namespace `EX`,
   > once resultados; el paquete pasa de 102 a 113.
   >
   > - Teorema 28, `slot_is_justifiable_after`. Responde `true` exactamente
   >   cuando el slot no esta antes del finalizado y la distancia cumple
   >   `Regla`: hasta 5, o cuadrado perfecto, o pronic CON LA DISTANCIA POR
   >   DEBAJO DE `2^62`. Ese tope no lo puse yo: sale del codigo. La tercera
   >   regla se chequea con `checked_mul(4)` y `checked_add(1)`, y cuando
   >   `4*delta` no entra en 64 bits da `None` y responde `false`.
   > - Es un tercer punto donde el codigo se aparta de la especificacion:
   >   leanSpec hace la cuenta con enteros de Python y ahi responde `True`
   >   (leido en `0b7d33e`, no corrido). No se alcanza: `2^62` slots de cuatro
   >   segundos son mas de cinco mil millones de siglos. Hay un teorema con el
   >   caso concreto (`slot_is_justifiable_pronic_grande`, la distancia
   >   `2^31 * (2^31 + 1)`), y el arnes de comparacion mira ese mismo caso
   >   sobre el Rust de los dos lados: coincide con el teorema.
   > - Hicieron falta especificaciones EXACTAS de `checked_sub`, `checked_mul`
   >   y `checked_add` (que devuelven y cuando dan `None`); las que habia solo
   >   decian que devuelven. Con ellas `hax_mvcgen` deja diez metas, una por
   >   camino de la funcion.
   > - Teorema 29, `attestation_data_matches_chain`. `true` exactamente cuando
   >   ninguna de las tres raices es cero y los tres checkpoints coinciden con
   >   el historial. La igualdad de `H256` ya estaba total (teorema 14) y
   >   exacta (teorema 26); juntas dan la especificacion que hacia falta, y la
   >   prueba es `hax_mvcgen` mas `simp_all`.
   > - Teorema 30, `is_valid_vote`. Primero `is_valid_vote_guardas`: lo que
   >   devuelve es `veredicto` aplicado a lo que responden sus cinco guardas,
   >   sin hipotesis. OJO: el `match` del enunciado tuvo que ir en una funcion
   >   aparte; escrito directo sobre `rs` en el enunciado, Lean lo vuelve
   >   dependiente de la hipotesis `hrs` y despues no se puede reescribir.
   > - Despues, con `usize` de 64 bits, las tres salidas dichas sobre el
   >   estado: `Ok(true)` sii `VotoCuenta`, `Err(e)` sii un slot cae fuera de
   >   la ventana (y cual es el error), `Ok(false)` en lo demas.
   > - Queda escrito el orden de las guardas, que no es obvio: con el source
   >   sin justificar el voto se descarta aunque el target caiga fuera de la
   >   ventana. El error del target solo aparece si el source paso.
   > - El nombre de `branch` que hay que desplegar es
   >   `core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch`,
   >   no el de la instancia.
   > - Controles negativos, tres enunciados alterados en una copia: la regla
   >   con 4 en vez de 5, la coincidencia del target pedida dos veces en vez
   >   de la del head, y un veredicto que acepta un target ya justificado. Las
   >   tres demostraciones dejan de cerrar.
   > - Los once dependen solo de los tres axiomas de Lean.
   > - Primer build despues de integrar: fallo. Al bloque le faltaban
   >   `open mini_stf` y `open Std.Tactic`, que el archivo de prueba tenia
   >   arriba y aca van adentro de cada namespace.
   > - `axiomas-esperados.txt` se reescribio a proposito con `--fijar`: once
   >   resultados nuevos, ningun axioma nuevo.
   > - De la lista de la revision quedan las que tocan el estado: el conteo
   >   de votos y la justificacion, la finalizacion, la serializacion completa
   >   y `process_slots`.

   > Cuarta nota del 27 nov 2026: **teorema 31, la finalizacion exacta**. Es
   > la primera especificacion exacta de una funcion que TOCA el estado.
   > Namespace `FIN`, seis resultados; el paquete pasa de 113 a 119.
   >
   > - Cuando finaliza (`Finaliza`): el source supera al finalizado y no hay
   >   un slot justificable entre el source y el target. La segunda mitad es
   >   `hay_slot_justificable_exacta`, sobre la `Regla` del teorema 28.
   > - Si no finaliza devuelve el estado y el mapa tal como estaban
   >   (`try_finalize_no_finaliza`).
   > - Si finaliza (`try_finalize_finaliza`): el finalizado es el source, la
   >   ventana es la vieja sin los bits de los slots que quedaron atras, TODOS
   >   los demas campos del estado quedan igual, y del mapa quedan las
   >   posiciones `quedan`, en orden, cada raiz con su lista de votos.
   > - `try_finalize_raices` lo dice sin posiciones: las raices que quedan
   >   son `claves.filter quedaB`.
   > - Son tres lazos y cada uno pidio su invariante exacto. Los tres
   >   salieron con el mismo molde: `loop_spec` con el invariante dicho sobre
   >   "lo recorrido hasta `start`", y `List.range_succ` o `List.take_add_one`
   >   para el paso.
   > - Para el lazo de slots el invariante lleva `min start hasta`: si el
   >   rango arranca vacio (`desde > hasta`), `start` queda por encima de
   >   `hasta` y sin el `min` el invariante no vale al principio.
   > - Hizo falta `clone_exacta`: copiar una lista de votos da la misma
   >   lista. Lo que habia (teorema 17) solo decia que no la alarga. Pidio
   >   fortalecer la especificacion del iterador de slices: cuando `next` da
   >   `None`, la lista estaba vacia. Sin eso no cierra el caso de salida.
   > - `Queda` esta dicho sobre lo que responde `slot_de_raiz`, con una
   >   especificacion "que refleja" (`slot_de_raiz_refleja`: lo que devuelve
   >   es lo que devuelve). No se abre el modelo del `HashMap`.
   > - `quedaB` usa `decide` clasico, asi que la definicion es
   >   `noncomputable` y `quedaB_iff` necesita `open Classical in`.
   > - Controles negativos, tres enunciados alterados: `Finaliza` con `≤`,
   >   `Queda` con `≤`, y la ventana corrida uno de mas. Las tres
   >   demostraciones dejan de cerrar.
   > - Axiomas: `hay_slot_justificable_exacta` usa solo los tres de Lean; los
   >   cuatro sobre `try_finalize`, los mismos diez que su `def`.
   > - Un susto que no era del teorema: el primer build despues de integrar
   >   llevaba 95 minutos en el archivo de teoremas, que tarda entre 6 y 10.
   >   Docker se habia reiniciado en el medio y la maquina estaba ocupada por
   >   procesos del sistema. Relanzado, el archivo compilo en 567 segundos.
   >   Leccion: antes de sospechar de una demostracion, medir una compilacion
   >   de referencia (`Funs.lean` tarda unos 50 segundos).
   > - Build completo: 18 tests, 1742 jobs, 119 resultados, 0 sorry.
   >   `axiomas-esperados.txt` se reescribio a proposito: seis resultados
   >   nuevos, ningun axioma nuevo.
   > - Quedan, de las que tocan el estado: el conteo de votos y la
   >   justificacion al alcanzar la supermayoria, la serializacion completa y
   >   `process_slots`.

   > Quinta nota del 27 nov 2026: **teorema 32, `process_slots` exacta y
   > contra el lazo de la especificacion**. Namespace `PS`, tres resultados;
   > el paquete pasa de 119 a 122.
   >
   > - `process_slots_exacta`: lo que deja es el estado de antes con el slot
   >   pedido y la raiz del estado guardada en el header (el hash si no la
   >   tenia, la que tenia si la tenia), y nada mas.
   > - El comentario de ethlambda sobre esta funcion dice que saltar directo
   >   al slot pedido equivale al `while` de la especificacion y da tres
   >   razones. Se escribio ese `while` en Lean (`lazo`, leido de leanSpec en
   >   `0b7d33e`) y se demostro la equivalencia: `process_slots_es_el_lazo`.
   > - Pide una condicion que el comentario no dice: que el hash del estado
   >   no sea cero. Y HACE FALTA: `process_slots_no_es_el_lazo` muestra que
   >   con el hash en cero y mas de un slot que avanzar los dos dejan estados
   >   distintos. El motivo: tanto el codigo como la especificacion saben si
   >   la raiz esta guardada preguntando si es cero, asi que un hash que da
   >   cero se confunde con "todavia no se guardo", y la especificacion lo
   >   vuelve a calcular en la vuelta siguiente, con el slot ya incrementado.
   > - Es un cuarto punto donde el codigo se aparta de la especificacion,
   >   inalcanzable con SHA-256.
   > - El hash entra como una funcion `H` cualquiera con una sola hipotesis
   >   (el hash traducido del estado de partida devuelve `H state`), asi que
   >   el resultado no depende de que nuestro hash sea un sustituto.
   > - `lazo` lleva la cantidad de vueltas como argumento, para que Lean vea
   >   que termina; y `paso` arma el slot nuevo con `U64.ofNatCore` y la
   >   prueba de que `slot + 1` no pasa del slot pedido.
   > - `paso` usa un `if` sobre una igualdad de `H256`, que no tiene
   >   `DecidableEq` generado: va con `open Classical in` y `noncomputable`.
   > - Salio a la primera. Controles negativos, dos: los campos del error
   >   cambiados de lugar, y un lazo que guarda el hash en todas las vueltas.
   > - Los tres dependen solo de los tres axiomas de Lean.
   > - Quedan, de las que tocan el estado: el conteo de votos con la
   >   justificacion al alcanzar la supermayoria, y la serializacion completa.

   > Sexta nota del 27 nov 2026: **teoremas 33, 34 y 35: la serializacion,
   > el conteo de votos y la justificacion**. Eran las dos especificaciones
   > que quedaban de las ocho de la revision. Ocho resultados; el paquete
   > pasa de 122 a 130.
   >
   > - Teorema 33, namespace `SER`. `serialize_exacta`: del estado solo
   >   cambian los dos campos de justificaciones; las raices quedan ordenadas
   >   y son las del mapa; y el bit `k` del tramo `i` es el voto `k` de la
   >   raiz que quedo en el lugar `i` (`TramoBien`).
   > - Pide que las raices no se repitan y que ninguna lista de votos pase de
   >   `vc`. Sin lo segundo los votos de una raiz pisan el tramo de la
   >   siguiente.
   > - Como: `escribir bits base votos n` dice que queda despues de volcar
   >   una raiz, y `escribir_get` lo lee bit por bit. El lazo de afuera lleva
   >   un invariante de tres partes: los tramos recorridos estan bien, lo que
   >   sigue esta todo en cero, y `base = i * vc`.
   > - `omega` no multiplica dos variables, pero trata `i * vc` como un
   >   atomo: alcanzo con darle tres hechos (`(i+1)*vc = i*vc + vc`, la cota
   >   contra `n*vc`, y la de los tramos anteriores) y resolvio todo.
   > - Teorema 34, namespace `VOT`. `cuenta_votos` devuelve la cantidad de
   >   votos en uno; `marcar_votos` deja `agregar` de la lista que habia con
   >   los bits de participacion; `agregar_bit` dice que eso es el "o" bit
   >   por bit; `agregar_y_contar` junta las dos.
   > - `votar` prende un bit a traves de dos `get_mut` anidados. Hizo falta
   >   `slice_get_mut_exacta`: que devuelve, y que la funcion de vuelta hace
   >   `set` en esa posicion (o nada, si la posicion no existe). Lo que habia
   >   solo hablaba de largos y de pertenencia.
   > - OJO: `rw` con una igualdad que aparece adentro de un `decide` falla
   >   con "motive is not type correct", porque la instancia `Decidable`
   >   depende del termino. Se arregla con `subst` en vez de `rw`.
   > - `marcar_votos` reusa `escribir` del teorema 33 con base cero: es la
   >   misma operacion sobre otra lista.
   > - Teorema 35, tambien en `VOT`. `VotoQueCuenta` nombra los pasos previos
   >   de una vuelta del lazo. `vuelta_que_cuenta` reduce el cuerpo, que es
   >   largo, a un `if` sobre `3 * c >= 2 * vc`. Salio desplegando el cuerpo y
   >   con UN `simp` con las ecuaciones de cada paso: el mismo molde que
   >   `is_valid_vote_guardas`.
   > - `vuelta_sin_supermayoria`: por debajo del umbral el estado no cambia.
   >   `vuelta_con_supermayoria`: al alcanzarlo, el justificado pasa a ser
   >   `elegido`, se prende el bit del target, su raiz sale del mapa y corre
   >   `try_finalize`; y el justificado que queda al final es `elegido`
   >   (usa el teorema 3).
   > - `mul_valor`: de `x * y = ok z` sale `z = x * y`, pasando por una terna
   >   con `hax_mvcgen` sobre la multiplicacion sola.
   > - Controles negativos, cuatro enunciados alterados: el tramo corrido un
   >   bit, contar los apagados, `elegido` con `>`, y "sin supermayoria"
   >   incluyendo el umbral exacto. Las cuatro demostraciones dejan de cerrar.
   > - Axiomas: `serialize_exacta`, los siete de su `def`; los de la vuelta,
   >   los once del cuerpo del lazo; los demas, solo los tres de Lean.
   > - Lo que NO esta: las exactas de `poner_si_falta`, `sin` y
   >   `process_block_header`; la composicion de todas las vueltas sobre
   >   `process_attestations` entera; y la meta de fondo de la revision.

   > Nota del 29 nov 2026: **el costo de las reescrituras, medido y
   > arreglado donde pesaba; teorema 36**. Era la objecion 2 de la revision,
   > la unica que seguia igual en el codigo. Cuatro resultados; el paquete
   > pasa de 130 a 134.
   >
   > - Primero se midio. `../mini-stf-diferencial/src/costo.rs` corre
   >   `process_block` de ethlambda y el nuestro sobre estados armados a
   >   mano, y exige el mismo resultado y el mismo estado final. Se corre
   >   con `medir.sh`, compilado con optimizacion.
   > - Lo que mostro: las cuatro busquedas sin corte y el conteo de datos
   >   eran milisegundos. Lo grave era otra cosa: cualquier bloque, aun
   >   vacio, sobre un estado con muchas raices pendientes. Con 65.536
   >   raices, 8.065 ms contra 32 ms de ethlambda, y crecia con el cuadrado.
   >   Eran dos busquedas por raiz: una al armar el mapa
   >   (`construir_mapa_de_votos` con `poner`) y otra al volver a escribirlo
   >   (`volcar_votos` con `posicion`).
   > - Cambios en Rust. Las cuatro busquedas cortan al encontrar, con la
   >   bandera en la condicion del `while`. `contar_datos_distintos` compara
   >   contra la lista de datos ya vistos. `construir_mapa_de_votos` mira si
   >   las raices vienen en orden estrictamente creciente
   >   (`raices_en_orden`): si vienen asi agrega sin buscar
   >   (`construir_mapa_directo`), y si no corre el codigo de antes, que
   >   quedo como `construir_mapa_buscando`. `serialize_justifications`
   >   averigua de una vez donde esta cada raiz (`posiciones_de`), con una
   >   pista que avanza con cada acierto.
   > - Despues: 65.536 raices en orden, 14,7 ms (ethlambda 32); 262.100,
   >   64 ms (ethlambda 169). Las tablas estan en el README de
   >   `mini-stf-diferencial` y en la propuesta.
   > - Lo que NO se arreglo: con las raices del estado desordenadas sigue
   >   siendo cuadratico (38 segundos con 65.536, mil veces ethlambda; casi
   >   once minutos con 262.100). La
   >   STF no escribe un estado asi, pero uno cargado de afuera puede serlo.
   >   Y el bloque rechazado por 4096 datos distintos sigue comparando todos
   >   contra todos, porque el error informa la cuenta.
   > - OJO, regla nueva de Aeneas: con el corte en la condicion del `while`
   >   (`while a && b`), ligar el `Some(c)` de un `.get()` adentro del loop
   >   da "Internal error", aunque el loop no mute nada. Fallaron `posicion`
   >   y `dato_visto`. Se arregla igual que la otra: la lectura va a una
   >   funcion aparte que devuelve una copia o un `bool` (`clave_es`,
   >   `dato_es`).
   > - Aeneas simplifica los `while !bandera && ...`: la salida por la
   >   bandera queda como `done true` o `done false`, no como la variable.
   > - Cambio la traduccion, asi que `Funs.lean` ya no es byte a byte el de
   >   la entrega. Los 130 enunciados siguieron compilando contra la
   >   traduccion nueva; se rompieron unas cuarenta demostraciones, las que
   >   despliegan el cuerpo de un lazo cambiado, y se rehicieron.
   > - Como se rehicieron sin esperar diez minutos por intento: primero los
   >   enunciados nuevos con `sorry` para tener un `.olean`, despues cada
   >   prueba en un archivo suelto contra ese `.olean`, y al final todo
   >   junto. El chequeo de axiomas no deja pasar un `sorry`.
   > - Para no rehacer todo lo que usa `posicion`: `clave_es_eq` dice que
   >   `clave_es` es una funcion de lo que hay en esa posicion, y de ahi
   >   salen las tres formas que usan las pruebas viejas (total, "si dice
   >   que si, esta", "si esta, dice que si").
   > - `volcar_votos` recibe ahora la posicion, no la raiz. El teorema 27
   >   (no depende del orden del mapa) sigue siendo una igualdad entre
   >   programas: las posiciones se calculan antes del lazo, asi que el
   >   estado del lazo es el mismo en los dos mapas y los cuerpos se
   >   comparan con `funext`, como antes. Con la pista adentro del lazo no
   >   habria salido.
   > - Teorema 36, namespace `ATA`. `construir_mapa_es_buscando`:
   >   `construir_mapa_de_votos` es siempre el mismo programa que
   >   `construir_mapa_buscando`, sin hipotesis. `posiciones_de_es_posicion`:
   >   con el mapa sin claves repetidas, `posiciones_de` devuelve lo que
   >   devuelve `posicion`.
   > - `loop_igual_bajo_invariante`: dos lazos son el mismo programa si sus
   >   cuerpos coinciden bajo un invariante que se conserva y algo baja en
   >   cada vuelta. Sale por induccion fuerte con `loop.eq_1`, que despliega
   >   una vuelta. Sirve cada vez que una optimizacion cambia una llamada
   >   adentro de un lazo.
   > - `rango_next`: lo que devuelve el `next` de un rango de `usize`, como
   >   ecuacion, sacado de `Hax.IteratorRange_next_spec_usize` con una
   >   postcondicion elegida.
   > - Axiomas: los cuatro resultados nuevos, solo los tres de Lean. La base
   >   de confianza no cambio: los mismos 16, y ningun resultado anterior
   >   cambio de que depende.
   > - Controles, sobre el Rust: seis diferencias sembradas en el codigo
   >   nuevo, una por vez, contra la comparacion con ethlambda. Las seis se
   >   detectan: raices iguales seguidas dadas por ordenadas, el camino sin
   >   busqueda tomado siempre, no buscar cuando la pista falla, mirar solo
   >   el primer slot, comparar cada dato solo contra el ultimo visto, y no
   >   cortar en el primer bit fuera de rango.
   > - Controles negativos de las demostraciones rehechas, vueltos a correr
   >   el 29 nov, despues de publicar. Trece, cada uno con la prueba tal
   >   cual esta (compila) y la misma prueba alterada (deja de cerrar):
   >   `serialize_loop_total` sin la cota de las listas de votos;
   >   `serialize_justifications_total_spec` sin la cota de validadores
   >   (queda la capacidad del bitlist y el producto);
   >   `construir_mapa_directo_loop_spec` sin saber cuanto mide la lista
   >   nueva; `construir_mapa_directo_loop_total` sin el producto acotado;
   >   `posicion_esta_spec` diciendo la posicion siguiente;
   >   `volcar_votos_mismas` sin usar que las dos posiciones tienen los
   >   mismos votos; `hay_slot_loop_exacta` con el rango un slot mas largo;
   >   `serialize_loop_exacta` con el tramo corrido un bit;
   >   `try_finalize_total_spec` sin "source anterior al target" (queda el
   >   desborde de `source.slot + 1`); `posicion_falta_spec` con un lema de
   >   `clave_es` que no dice nada; y tres sin la hipotesis de que las
   >   raices no se repiten (`construir_mapa_buenas_spec`,
   >   `construir_mapa_directo_es_buscando`, `posiciones_de_es_posicion`),
   >   donde queda abierta exactamente esa.
   > - De paso aparecio un `have hprod` repetido dos veces seguidas en
   >   `serialize_justifications_total_spec`, de cuando se integraron las
   >   pruebas. No cambiaba nada; se saco.
   > - Lo que NO esta: nada demostrado sobre el costo; un ordenamiento que
   >   no sea por insercion; `sin` y `filtrado` siguen copiando el mapa.

   > Segunda nota del 29 nov 2026: **el hash, sin definicion del lado de
   > Lean; y los controles negativos que faltaban**. No cambia la cuenta:
   > siguen siendo 134 resultados y 16 axiomas.
   >
   > - La revision marcaba que `HashDevuelve` habla del hash sustituto de
   >   este crate, y que el paso a "vale para cualquier hash" no estaba
   >   enunciado ni demostrado. Ninguna demostracion desplegaba el hash, pero
   >   eso era un hecho sobre las pruebas, no sobre el modelo.
   > - Ahora es un hecho sobre el modelo. Las cinco implementaciones de
   >   `HashTreeRoot` se extraen con un tercer `--opaque`
   >   (`{impl mini_stf::tipos::HashTreeRoot for _}`) y en
   >   `supuestos/FunsExternal.lean` quedan declaradas con `opaque`. Lean
   >   conoce su tipo y nada mas.
   > - `opaque` y no `axiom`: no agrega nada a la base de confianza. Lean
   >   exige que el tipo tenga un habitante y despues no deja ver cual
   >   eligio. `#print axioms` de la funcion da los tres de Lean, por la
   >   instancia de `Inhabited`.
   > - Los 134 resultados compilaron sin tocar una sola demostracion. Lo
   >   generado bajo de 4628 a 4290 lineas. La base de confianza no cambio:
   >   los nativos no venian del cuerpo del hash.
   > - Control: desplegar el hash (`unfold`), reducirlo (`rfl`) y
   >   simplificarlo (`simp`). Lean rechaza los tres.
   > - `chequear-axiomas.sh` lista ahora tambien las declaraciones `opaque`
   >   escritas a mano, en una seccion aparte de `axiomas-esperados.txt`. Un
   >   `opaque` no aparece en `#print axioms`, asi que sin eso agregar uno no
   >   se veria.
   > - OJO con los nombres: las declaraciones de `FunsExternal.lean` van sin
   >   `namespace mini_stf`, igual que las de `fmt`. El generado las nombra
   >   desde adentro del namespace y resuelve a la de afuera. Si falta la
   >   declaracion, el error no es "falta tal cosa" sino `Unknown constant
   >   mini_stf.tipos...hash_tree_root` y "fail to show termination" en la
   >   instancia, que parece otra cosa.
   > - Lo que NO es: un enunciado "para todo hash" adentro de Lean. Las
   >   funciones de la STF no reciben el hash como argumento, asi que no hay
   >   sobre que cuantificar. Y no dice nada del hash real de ethlambda.
   > - El sustituto sigue en Rust y sigue corriendo en los 18 tests. La
   >   comparacion contra ethlambda usa el hash de ellos, como antes.
   > - Los trece controles negativos de las demostraciones rehechas estan en
   >   la nota anterior.

   > Tercera nota del 29 nov 2026: **teoremas 37, 38 y 39: lo que quedaba
   > de las especificaciones exactas**. `poner_si_falta` y `sin`,
   > `process_block_header`, y `process_attestations` entera. Dieciseis
   > resultados; el paquete pasa de 134 a 150. La base de confianza no cambia.
   >
   > - Teorema 37, namespace `MVX`. `poner_si_falta_exacta`: si la raiz
   >   estaba, el mapa no cambia y devuelve donde; si no, va al final con su
   >   lista de votos y devuelve la ultima posicion. `sin_exacta`: quedan las
   >   raices distintas de la que se saca, en orden y con sus votos.
   > - `sin` es el lazo de `filtrado` con otra condicion. La prueba es la del
   >   teorema 31 cambiando `marcados` por `distintos`. `distintos` usa
   >   `decide` sobre una igualdad de `H256`, que no es decidible: va con
   >   `open Classical in`, y el lema `distintos_succ` tambien, porque su
   >   `if` necesita la misma instancia.
   > - `ne_h256_exacta`: `ne.default` es `do let e <- eq a b; ok (decide (e =
   >   false))`. Sale con `bind_da_ok` y el `h256_eq_iff` del teorema 26.
   > - Teorema 38, namespace `HDR`. `HeaderHizo` describe las siete ramas del
   >   header en el orden en que chequea. `process_block_header_acepta_iff`:
   >   acepta exactamente cuando el bloque cumple las seis condiciones de
   >   `HeaderAcepta`. `process_block_header_deja`: el estado que queda.
   > - `SlotGapTooLarge` es el unico rechazo del header que deja el estado
   >   modificado. Si el padre era el header del genesis, los dos checkpoints
   >   ya quedaron anclados cuando se chequea el hueco. Lo dice
   >   `process_block_header_rechaza`. NO es un hallazgo nuestro: la revision
   >   de ethlambda ya decia que un bloque rechazado puede cambiar las
   >   raices. Lo nuevo es que es el unico, y exactamente que cambia.
   > - Como: `mvcgen` sobre la funcion entera, con un lema EXACTO por paso.
   >   Los que habia para el header decian `True`: alcanzaban para ausencia
   >   de panico, no para decir que error sale. Hicieron falta
   >   `current_proposer_exacta_spec`, `ok_or_exacta_spec`,
   >   `branch_exacta_spec` y `from_residual_exacta_spec`.
   > - El `?` sobre `current_proposer(...).ok_or(...)` deja tres hechos
   >   encadenados (el `Option`, el `Result`, el `ControlFlow`). Para no
   >   repetirlos en cada hoja: `sigue_es_proponente` (si sigue, hay
   >   validadores y el valor es el proponente) y `corta_es_sin_validadores`.
   > - OJO: `(a != b) = true` entre escalares, pasado por `simp`, queda como
   >   desigualdad de los VALORES (`a.val`), no de los escalares. Para una
   >   igualdad hay que cerrar con `UScalar.eq_of_val_eq (by simpa using h)`.
   > - `cast_u64_de_usize`: pasar un `usize` a `u64` no cambia el valor, con
   >   `usize` de 64 bits. `scalar_tac` no lo saca solo; va con `x.bv.isLt`.
   > - Teorema 39, namespace `CMP`. Las seis vueltas del lazo que faltaban
   >   (`vuelta_fin`, `vuelta_ya_fallo`, `vuelta_voto_descartado`,
   >   `vuelta_voto_invalida`, `vuelta_bits_vacios`, `vuelta_bit_fuera`). Con
   >   las dos del teorema 35, toda vuelta es una de ocho. Salieron todas al
   >   primer intento con el molde de `vuelta_que_cuenta`: desplegar el
   >   cuerpo y un `simp` con las ecuaciones de cada paso.
   > - `lazo_tras_error`: con un error anotado, el resto del lazo no toca
   >   nada. Induccion fuerte sobre lo que queda del rango, con `loop.eq_1`,
   >   `rango_next_devuelve` y las dos vueltas que aplican.
   > - `hay_raiz_cero_exacta`: `true` exactamente cuando la raiz cero esta.
   >   El lazo corta al encontrar, asi que el invariante tiene dos mitades:
   >   si la bandera esta prendida, la raiz esta; si esta apagada, no esta
   >   entre las recorridas.
   > - `process_attestations_exacta`: `AttHizo` describe la funcion entera.
   >   Cuatro rechazos con su condicion exacta y el estado sin tocar, y
   >   despues el lazo: o anoto un error (se devuelve, sin serializar) o
   >   termino (se serializa).
   > - Para las piezas que no se abren (contar, construir el mapa, el lazo,
   >   serializar) se uso un lema que repite lo que el paso devolvio
   >   (`f x = ok r`). Asi `mvcgen` las atraviesa y el enunciado las nombra.
   > - Controles negativos, siete, con la prueba tal cual esta y la misma
   >   alterada: la posicion nueva corrida uno; la raiz sacada que queda;
   >   `HeaderAcepta` sin la condicion del proponente (queda abierta la rama
   >   de `InvalidProposer`); "un rechazo nunca toca el estado" (falla
   >   justo en `SlotGapTooLarge`); un voto descartado que anota un error;
   >   `lazo_tras_error` sin error anotado; y `hay_raiz_cero` al reves.
   > - Axiomas: los de `MVX` y `hay_raiz_cero_exacta`, los tres de Lean; los
   >   de `HDR`, los siete de `process_block_header`; las vueltas y el corte,
   >   los once del cuerpo del lazo; la funcion entera, los catorce.
   > - Lo que NO esta: la cantidad de datos distintos como cantidad de
   >   elementos distintos de la lista (entra como lo que devuelve
   >   `contar_datos_distintos`); el contenido del mapa que arma
   >   `construir_mapa_de_votos`; y una funcion de especificacion que diga el
   >   estado final a partir de la lista de attestations. Esa es la meta de
   >   fondo de la revision y sigue abierta.
   > Nota del 30 nov 2026: **teoremas 40 y 41: cuantos datos distintos trae
   > el bloque, y que hay en el mapa de votos armado desde el estado**. Eran
   > las dos piezas que el teorema 39 dejaba dichas como "lo que devuelve".
   > Nueve resultados; el paquete pasa de 150 a 159. La base de confianza no
   > cambia.
   >
   > - Teorema 40, namespace `DAT`. `contar_datos_exacta`: hay una lista sin
   >   repetidos con exactamente los datos de las attestations del bloque, y
   >   lo que devuelve `contar_datos_distintos` es su largo.
   >   `contar_datos_cualquiera`: es el largo de CUALQUIER lista asi.
   > - El segundo sale del primero con `List.perm_ext_iff_of_nodup`: dos
   >   listas sin repetidos con los mismos elementos son permutacion, y las
   >   permutaciones miden lo mismo.
   > - `attdata_eq_iff`: la igualdad traducida de `AttestationData` es la
   >   igualdad. La traduccion compara el slot con un `if` y despues los tres
   >   checkpoints con `bind`; cada checkpoint, su slot y su raiz. Se abre
   >   por casos y se cierra con `cases a; cases b; simp_all`.
   > - `dato_visto` corta al encontrar, igual que `hay_raiz_cero`: mismo
   >   invariante de dos mitades (bandera prendida: el dato esta; apagada: no
   >   esta entre los recorridos).
   > - El invariante del lazo de contar: los vistos no se repiten, y son los
   >   datos de las primeras `i` attestations (`List.take`). Avanza con
   >   `List.take_add_one`.
   > - Teorema 41, namespace `SEG`. `segmento bits i vc`: los `vc` bits de la
   >   lista plana a partir de `i * vc`; un lugar que no existe cuenta como
   >   `false`. `construir_mapa_exacta`: con las raices pendientes sin
   >   repetir, las claves del mapa son esas raices en el orden del estado, y
   >   los votos, en el mismo orden, el segmento de cada una.
   > - Se prueba sobre `construir_mapa_directo` (el camino que agrega sin
   >   buscar) y pasa a `construir_mapa_de_votos` con las dos igualdades de
   >   programas del teorema 36 (`ATA.construir_mapa_es_buscando` y
   >   `ATA.construir_mapa_directo_es_buscando`). Asi el lazo que hay que
   >   razonar es el simple, y el resultado vale por los dos caminos.
   > - `construir_mapa_alcanzable`: en todo estado alcanzable desde el
   >   genesis la hipotesis sobra (`RZ.alcanzable_raices`). Por eso este
   >   depende de los dieciseis axiomas y los otros ocho solo de los tres de
   >   Lean.
   > - En `votos_del_segmento` el rango va de `i * vc` a `(i + 1) * vc`. El
   >   largo sale con `Nat.add_mul` y `omega`; `scalar_tac` da `i2 = i + 1`.
   > - Controles negativos, seis, con la prueba tal cual esta y la misma
   >   alterada: `dato_visto` al reves; `contar_datos_cualquiera` sin pedir
   >   que la lista no tenga repetidos; los vistos tantos como las
   >   attestations (contar con repetidos); el segmento corrido un lugar;
   >   `construir_mapa_exacta` sin la hipotesis de raices sin repetir; y las
   >   claves en el orden inverso.
   > - Lo que NO esta: el mapa con raices pendientes repetidas (gana la
   >   ultima; no lo tiene ningun estado alcanzable); que armar el mapa y
   >   serializarlo devuelva las dos listas de partida (hecho despues, en
   >   la nota que sigue); y la meta de fondo, una funcion de especificacion
   >   del estado final a partir del bloque.
   > Segunda nota del 30 nov 2026: **teorema 42: armar el mapa de votos y
   > volver a serializarlo deja el estado igual**. Cinco resultados; el
   > paquete pasa de 159 a 164. La base de confianza no cambia.
   >
   > - Namespace `IDA`. `ida_y_vuelta`: con las raices pendientes en orden y
   >   sin repetir, y la lista plana de votos midiendo `raices * vc`,
   >   `serialize_justifications` sobre el mapa que arma
   >   `construir_mapa_de_votos` devuelve EL MISMO estado (`st' = st`).
   > - Hizo falta un invariante nuevo: `RaicesOrdenadas`, las raices
   >   pendientes en orden (`Pairwise ORD.MenorIgual`). `alcanzable_orden`:
   >   vale en todo estado alcanzable. Copia el molde de `RaicesBuenas`
   >   (`RZ.alcanzable_raices`) funcion por funcion, y es mas facil: lo que
   >   escribe la serializacion esta en orden sea cual sea el mapa
   >   (`ORD.serialize_escribe_ordenado`), sin hipotesis.
   > - Las raices: las que quedan son permutacion de las del mapa, que son
   >   las del estado (teorema 41), y las dos listas estan en orden. Con
   >   `List.Perm.eq_of_pairwise` y `ORD.menorIgual_antisimetrica` son la
   >   misma lista.
   > - Los bits: `List.ext_getElem?`. Un lugar `j` dentro del largo se parte
   >   en `j / vc` y `j % vc`. `TramoBien` da el bit a partir de `votosDe`, y
   >   `votosDe_segmentos` dice que `votosDe m i` es el segmento `i`. Si
   >   `vc = 0` no hay lugares.
   > - Para pasar de "las dos listas son iguales" a "el estado es igual":
   >   `sszlist_ext` y `bitlist_ext` (las dos estructuras tienen un solo
   >   campo), y el primer renglon de `serialize_exacta`, que dice que del
   >   estado solo cambian esos dos campos.
   > - `sin_attestations_no_cambia`: en todo estado alcanzable, un bloque sin
   >   attestations sale de `process_attestations` con el estado igual. Sale
   >   de `AttHizo` (teorema 39): en las cuatro ramas de rechazo el estado ya
   >   es el mismo; en la quinta, `lazo_vacio` dice que el lazo no da ninguna
   >   vuelta y queda la ida y vuelta. El largo de la lista plana lo da la
   >   tercera guarda, asi que no es hipotesis.
   > - Es el primer enunciado que da el estado final de
   >   `process_attestations` a partir de la lista, y solo para la vacia.
   > - OJO con el orden de argumentos: `CMP.process_attestations_exacta`
   >   recibe `state state' atts res`, no `state atts res state'`.
   > - Los lemas auxiliares de `process_attestations` (`timer_spec`,
   >   `contar_datos_spec`, `ssz_len_spec`...) viven en `ST3`, no en `RZ`.
   > - Controles negativos, cuatro, con la prueba tal cual esta y la misma
   >   alterada: la ida y vuelta sin pedir el orden; sin pedir el largo de la
   >   lista plana; el bloque sin pedir que venga vacio; y la serializacion
   >   escribiendo en orden decreciente.
   > - Axiomas: `ida_y_vuelta`, los siete de `serialize_justifications`; los
   >   otros cuatro, los dieciseis.
   > - Lo que NO esta: que la lista plana mida `raices * validadores` en todo
   >   estado alcanzable (no esta como invariante); y la funcion de
   >   especificacion del estado final para un bloque CON attestations.
   > Tercera nota del 30 nov 2026: **teorema 43: el lazo de attestations,
   > attestation por attestation**. Primer paso de la meta de fondo de la
   > objecion 4 de la revision. Siete resultados; el paquete pasa de 164 a
   > 171. La base de confianza no cambia.
   >
   > - Namespace `ESP`. `Paso` es una relacion inductiva: lo que hace UNA
   >   attestation sobre `(estado, mapa, error anotado)`. Ocho constructores
   >   (`ya_fallo`, `descartado`, `invalida`, `sin_participantes`,
   >   `bit_fuera`, `suma`, `justifica`, `finaliza`). Las premisas son
   >   puras: no nombran ninguna llamada ni `RustM`.
   > - Las premisas reusan lo que ya habia: `VotoCuenta` y
   >   `VotoInvalidaElBloque` (teorema 30), `Finaliza` (31), `agregar` y
   >   `votosDe` (34), `elegido` (35). Y cuatro definiciones nuevas que son
   >   la conclusion de un enunciado exacto que ya existia: `Entrada`
   >   (`poner_si_falta_exacta`), `Sumados` (`marcar_votos_exacta`), `Sacada`
   >   (`sin_exacta`), `Finalizado` (`try_finalize_finaliza`).
   > - `Corre` encadena un `Paso` por attestation. `lazo_corre`: lo que
   >   devuelve el lazo es lo que deja `Corre`.
   > - `process_attestations_acepta_es_correr`: bloque aceptado = armar el
   >   mapa (teorema 41), `Corre` sin error, serializar (teorema 33). Sale de
   >   `AttHizo` (39): las cuatro primeras ramas devuelven `Err`.
   > - Faltaban tres piezas exactas: `votos_vacios` (`replicate n false`),
   >   `bits_en_uno_en` (`count true`) y `primer_bit_fuera_de_rango`
   >   (`PrimerDesde`). Para la segunda hizo falta `vec_index_exacta`: el
   >   mismo `simp` de `vec_index_total` cierra tambien el contenido.
   > - `bit_del_target`: `set_justified_eq` + `relative_index_eq`. El indice
   >   sale modulo `2 ^ numBits`; con `h64` y `scalar_tac` el modulo se va.
   > - Como se probo `vuelta_es_paso`. NO con `mvcgen` sobre el cuerpo: hay
   >   demasiadas ramas. Por casos con las igualdades de las vueltas que ya
   >   estaban. Las cuatro primeras llamadas (`dato_en`, `bits_en_uno_en`,
   >   `is_valid_vote`, `primer_bit_fuera_de_rango`) son totales, asi que su
   >   resultado se obtiene sin mirar la vuelta.
   > - En el caso del voto que cuenta las llamadas siguientes pueden fallar
   >   (`ap + 1`, las multiplicaciones). Que devolvieron sale de que la
   >   vuelta devolvio: `unfold` del cuerpo en la hipotesis, `simp` con los
   >   resultados conocidos, y queda un `do` limpio que se abre con
   >   `bind_da_ok` siete veces. Con eso se arma `VotoQueCuenta` y se reusa
   >   `vuelta_que_cuenta` sobre una COPIA de la hipotesis sin desplegar.
   > - OJO: despues de `obtain <<p, j1>, h1, h> := bind_da_ok h` el `match`
   >   sobre el par ya quedo reducido. Un `simp only at h` ahi falla con "no
   >   progress".
   > - OJO: `rw [loop.eq_1] at h` deja un `match` sobre el resultado del
   >   cuerpo, no un `bind`: `bind_da_ok` no aplica. Se separa con
   >   `cases hbody : cuerpo ... with` y los casos `fail` y `div` se cierran
   >   con `simp [hbody] at h`.
   > - OJO, de proceso: si Docker no responde, `lake env lean` no corre y la
   >   salida trae el error de Docker, que no dice ": error". Un filtro por
   >   esa palabra da vacio y parece un exito. Paso: dos pruebas "compilaron"
   >   sin haber corrido, y lo detecto la compilacion completa (tres
   >   `sorryAx`). Desde ahora se mira el TAMANIO de la salida: tiene que ser
   >   cero.
   > - Controles negativos, siete. Cuatro como siempre (un enunciado
   >   alterado). Tres nuevos "de bloque": se copia un tramo entero del
   >   archivo (la definicion y lo que depende de ella) con un cambio:
   >   `conJustificado` con el target siempre; `suma` dejando los votos de
   >   antes; `Corre` con los bits de la attestation siguiente.
   > - Axiomas: las tres piezas, los tres de Lean; `bit_del_target`, cinco;
   >   `vuelta_es_paso` y `lazo_corre`, los once del cuerpo del lazo; el del
   >   bloque aceptado, los catorce.
   > - Lo que NO esta, en orden: (1) que `Paso` determine un unico resultado;
   >   (2) el mapa como diccionario y `Queda` sin el `HashMap`; (3) que `Paso`
   >   sea lo que pide leanSpec, que es por lectura; (4) la otra mitad del
   >   refinamiento: bloque valido segun la especificacion implica aceptado.
   > Cuarta nota del 30 nov 2026: **teorema 44: lo que deja una attestation
   > esta determinado**, y una correccion al teorema 43. Cinco resultados; el
   > paquete pasa de 171 a 176. La base de confianza no cambia.
   >
   > - Namespace `UNI`. `paso_unico`: dos `Paso` desde lo mismo llegan a lo
   >   mismo. `corre_unico`: idem el lazo. `Deja` junta armar el mapa +
   >   `Corre` + serializar; `deja_unico` y `acepta_deja`.
   > - CORRECCION al teorema 43. `Entrada` decia "`p` es un lugar donde esta
   >   la raiz", que es lo que daba `MVX.poner_si_falta_exacta`. Con una raiz
   >   repetida hay dos lugares y `Paso` no era funcional. Ahora `Entrada`
   >   pide el PRIMER lugar.
   > - `ESP.poner_si_falta_primera` lo prueba. El lazo de `posicion` corta al
   >   encontrar; invariante de dos mitades: sin encontrar, la raiz no esta
   >   antes de `i`; encontrada en `p`, no esta antes de `p`.
   > - Por que no alcanzaba con pedir que el mapa no repita raices: se podia
   >   (es un invariante), pero la relacion quedaba funcional solo bajo una
   >   hipotesis. Reforzar el enunciado es mas simple y no pide nada.
   > - Las piezas: `mapa_ext` (dos mapas con las mismas claves y las mismas
   >   listas de votos son el mismo: `Subtype.ext` y
   >   `List.map_injective_iff`), `entrada_unica`, `sumados_unico` (via
   >   `votos_de_valores`), `sacada_unica`, `finalizado_unico`,
   >   `error_unico`.
   > - Los casos cruzados se excluyen con tres hechos: `error_invalida`,
   >   `error_no_cuenta` y `fuera_no_justificado` (un slot fuera de la
   >   ventana no esta justificado: el indice pasa del largo).
   > - Como se escribio `paso_unico` sin 49 casos a mano: `cases h1 with`
   >   nombrando las hipotesis, y adentro `cases h2 with` con los casos que
   >   hay que razonar y un `| _ => first | ...` para el resto. En el
   >   comodin las hipotesis de `h2` no tienen nombre: se toman por tipo con
   >   las comillas angulares de `assumption` (`VotoCuenta _ _` entre
   >   comillas angulares). Sirve porque en cada caso hay una sola hipotesis
   >   de ese tipo sin nombre.
   > - OJO: abrir a la vez dos namespaces que definen el mismo nombre da
   >   "Ambiguous term". El namespace ACTUAL si gana sobre uno abierto; por
   >   eso los controles de bloque funcionan.
   > - Controles negativos, cinco: `Entrada` floja (la de antes); mapas sin
   >   pedir el mismo largo; `Deja` desde dos estados distintos; la busqueda
   >   con `q <= p`; y de bloque, `suma` con `<=` (se pisa con `justifica`
   >   en el borde y `omega` no cierra).
   > - Axiomas: `poner_si_falta_primera`, tres; `paso_unico` y
   >   `corre_unico`, seis (los tres de Lean y los tres del `HashMap`, por
   >   `Queda`); `deja_unico`, diez; `acepta_deja`, catorce.
   > - Lo que NO esta: `Deja` nombra tres llamadas, y de
   >   `construir_root_to_slot` no hay descripcion exacta. Sigue faltando: el
   >   mapa como diccionario, leanSpec, y que bloque valido implica aceptado.
   > Quinta nota del 30 nov 2026: **teorema 45: el mapa de votos, como
   > diccionario**. Nueve resultados; el paquete pasa de 176 a 185. La base
   > de confianza no cambia.
   >
   > - Namespace `DIC`. `dic m k`: los votos de la raiz `k`, o nada. Definido
   >   con `Nat.find` (la primera posicion), asi no pide hipotesis; con las
   >   raices sin repetir es LA posicion (`dic_de_posicion`).
   > - `Bien m`: no repite raices, y tiene tantas listas de votos como raices.
   >   Lo segundo hizo falta: una entrada nueva cae en la posicion
   >   `claves.length`, y sus votos en `valores.length`. Si no coinciden, la
   >   raiz nueva y sus votos quedan en posiciones distintas.
   > - Sacar una raiz y finalizar son el mismo caso, `Filtrado m idxs m'`:
   >   quedarse con las posiciones `idxs`. Un solo lema, `dic_filtrado`, y
   >   dos instancias (`distintos` y `quedan`).
   > - `filterMap_es_map`: si todos los indices estan en rango,
   >   `filterMap (cl[.]?)` es un `map`. Con eso el largo y el `getElem?`
   >   salen gratis.
   > - `PasoD`: los ocho casos de `Paso` sobre `(estado, diccionario, error)`.
   >   Al justificar, el diccionario que queda es el de antes sin la raiz
   >   del target: los votos sumados solo cuentan para el umbral. Con las
   >   listas eso no se veia.
   > - `paso_a_dic` y `corre_a_dic` llevan `Bien` a lo largo. `Acotado vc`
   >   (ninguna lista pasa de `vc` votos) va aparte, con `paso_acotado` y
   >   `corre_acotado`: lo pide `serialize_exacta`.
   > - `EscribeD`: lo que se escribe, dicho con el diccionario. Las raices
   >   escritas son las que tienen entrada (`dic_esta_iff`).
   > - `acepta_deja_dic`: bloque aceptado = `dic_inicial` + `CorreD` +
   >   `EscribeD`. Pide las raices pendientes sin repetir; la version
   >   `_alcanzable` no.
   > - OJO: un `if r = k` sobre `H256` en un enunciado o en un `inductive`
   >   necesita `open Classical in` adelante. Y el extractor de controles
   >   copia desde `theorem`: se comia esa linea y el original no compilaba.
   >   Ahora el arnes abre `Classical` en cada control.
   > - Controles negativos, cinco: `dic_de_posicion` sin `Nodup`; la raiz
   >   sacada que queda; una entrada nueva con votos en `true`; la
   >   serializacion sin la cota; y de bloque, `PasoD.justifica` dejando la
   >   raiz del target.
   > - Axiomas: `dic_voto`, `dic_sacada`, `dic_inicial`, tres;
   >   `dic_finalizado`, `paso_a_dic`, `corre_a_dic`, seis; `serializa_dic`,
   >   siete; `acepta_deja_dic`, catorce; `_alcanzable`, dieciseis.
   > - Lo que NO esta: `Queda` sin el `HashMap` (falta una descripcion exacta
   >   de `construir_root_to_slot`); que `PasoD` sea funcional por separado;
   >   leanSpec; y que bloque valido implica aceptado.
   > Sexta nota del 30 nov 2026: **teorema 46: que raices sobreviven a una
   > finalizacion, sin el `HashMap`**. Seis resultados; el paquete pasa de
   > 185 a 191. La base de confianza no cambia.
   >
   > - Namespace `RTS`. El `HashMap` de `root_to_slot` esta modelado como una
   >   lista de pares, con `new`, `get` e `insert` DEFINIDOS (no axiomas)
   >   desde el 19 nov. Por eso su comportamiento exacto se puede demostrar.
   > - `busca l q`: el valor del primer par con clave `q` (`List.find?`).
   >   `hm_buscar_exacta`: `get` devuelve eso. `hm_poner_exacta`: tras
   >   `insert`, la clave tiene el valor nuevo y las demas lo que tenian.
   >   Las dos por induccion sobre la lista, con `RZ.h256_eq_iff` para pasar
   >   de la igualdad traducida a la igualdad.
   > - `Visto hist a i r o`: lo que el mapa tiene para la raiz `r` tras los
   >   slots de `a` a `i`. `none`: no aparecio. `some v`: `v` es el ULTIMO
   >   slot donde aparecio. Dos lemas puros: `visto_sin` y `visto_con`.
   > - El lazo, con `mvcgen` y lemas exactos para `hash_historico_en`,
   >   `slot_de_raiz` e `insert`. Cinco metas. La rama `x > slot` (quedarse
   >   con el slot viejo) es IMPOSIBLE: el invariante dice que el viejo es
   >   menor que el actual. Se cierra con `exfalso`. Es codigo muerto del
   >   original (`and_modify` con maximo), heredado.
   > - `construir_rts_exacta`: `a = finalizado + 1`, `b = largo del
   >   historial` (el cast de `usize` a `u64` pide `h64`).
   > - `QuedaPura st fs root`: la raiz aparece en el historial en un slot
   >   posterior al finalizado de `st` y a `fs`. `queda_pura`: equivale a
   >   `Queda rts fs root`.
   > - `acepta_deja_puro`: el `acepta_deja_dic` del teorema 45 cambiando
   >   "`construir_root_to_slot state = ok rts`" por "para todo `fs` y
   >   `root`, `quedaB rts fs root` equivale a `QuedaPura state fs root`".
   >   El enunciado ya no nombra ninguna llamada.
   > - Controles negativos, cuatro: `insert` dejando igual tambien la clave
   >   insertada; la consulta con la lista al reves; `QuedaPura` sin la cota
   >   del finalizado (falla la vuelta); y de bloque, `Visto` con el primer
   >   slot en vez del ultimo.
   > - Axiomas: los dos del `HashMap`, tres; `construir_rts_exacta` y
   >   `queda_pura`, seis; `acepta_deja_puro`, catorce; `_alcanzable`,
   >   dieciseis.
   > - Lo que NO esta: `rts` sigue como testigo en el enunciado. Y el modelo
   >   del `HashMap` como lista de pares es un supuesto escrito a mano.
   >   Con esto termina lo que se podia cerrar adentro del paquete. Falta
   >   leanSpec y que bloque valido implica aceptado.
   > Nota del 1 dic 2026: **teorema 47: el primer tramo del puente contra el
   > modelo en Lean de la especificacion**, y el modelo sumado al build.
   > Siete resultados; el paquete pasa de 191 a 198. La base de confianza no
   > cambia.
   >
   > - El modelo es `NyxFoundation/formal-leanSpec`, commit `ba72845` (el que
   >   cita la revision de ethlambda). Se eligio comparar contra el y no
   >   contra el Python ejecutado: da un teorema, no un test.
   > - Es viable porque ese proyecto NO tiene dependencias. Declara Lean
   >   4.29.1 y compila sin tocarlo con el 4.31.0 de aca (15 modulos hasta
   >   `StateTransition`). Se verifico primero en una carpeta aparte.
   > - NO tiene licencia. Por eso no hay codigo suyo en el repo: entra como
   >   `[[require]]` de lake con `git` y `rev`, y lo baja `regenerar.sh`.
   > - OJO con lake: si el proyecto ya tiene `lake-manifest.json`,
   >   `lake build` NO le agrega una dependencia nueva del lakefile ("missing
   >   manifest; use lake update"). Hay que correr `lake update LeanSpec`,
   >   que agrega solo esa. Con `MATHLIB_NO_CACHE_ON_UPDATE=1`, o el gancho de
   >   Mathlib baja su cache de nuevo. Comprobado: el manifest solo gana esa
   >   entrada y `lean-toolchain` no cambia.
   > - Sobre un checkout limpio no hay manifest y `lake build` lo arma
   >   entero, como siempre. Ese camino no se volvio a correr.
   > - hax no reescribe `lakefile.toml` en cada extraccion, pero el script
   >   igual vuelve a agregar el `require` si falta.
   > - El puente va en `teoremas/ContraLeanSpec.lean`, que importa
   >   `ProofObligations` y el modelo. El modulo raiz que genera hax no lo
   >   importa: se compila pidiendolo por nombre
   >   (`lake build MiniStf MiniStf.Verification.ContraLeanSpec`).
   > - `chequear-axiomas.sh` ahora cuenta los `#print axioms` de los dos
   >   archivos, y prohibe declarar algo que empiece con `LeanSpec`, igual
   >   que con los modulos del crate.
   > - Build: 1758 jobs = 1742 + 15 del modelo + 1 del puente.
   > - Namespace `MOD`. `aSlot` (`UInt64.ofNat`) y `aRaiz` (los 32 bytes como
   >   `ByteArray`). `UInt64.toNat_ofNat'` y `UInt8.toNat_ofNat'` son los
   >   lemas del modulo; `scalar_tac` cierra las cotas.
   > - `consulta_modelo`: `isSlotJustified` del modelo sobre
   >   `bits.toArray`. De ahi `justificado_modelo`, `sin_justificar_modelo`
   >   y `fuera_modelo`: las tres respuestas son las tres condiciones del
   >   teorema 30.
   > - Controles negativos, tres: el indice corrido uno; `false` donde va
   >   `true`; y una `aRaiz` que pierde bits (no sale la inyectividad).
   > - Los scripts auxiliares de la sesion (el que compila un archivo suelto
   >   y los generadores de controles) vivian en la carpeta temporal y se
   >   perdieron con un reinicio. Se rehicieron; no estan en el repo.
   > - Lo que NO esta: casi todo el puente. Y la diferencia conocida: ante un
   >   empate de slots el modelo conserva el justificado viejo (`<`) y el
   >   codigo toma el target (`>=`). El refinamiento sin condiciones es
   >   falso.
   > Segunda nota del 1 dic 2026: **teorema 48: las cinco guardas del voto,
   > contra el modelo**. Seis resultados; el paquete pasa de 198 a 204. La
   > base de confianza no cambia.
   >
   > - `aCheckpoint`, `aDatos`, `aHist`: checkpoints, datos e historial del
   >   crate como los del modelo. `aRaiz_zero`: la raiz cero es la misma
   >   (`Subtype.ext`, un `simp` con las definiciones y `rfl`).
   > - `coincide_modelo`: `liesOnChain` = `CoincideConElHistorial`. El crate
   >   lee el historial con `(UScalar.cast .Usize slot).val`; por eso pide
   >   `h64` (`VI.cast_usize_64`). Se prueba por checkpoint (`coincide_uno`)
   >   y despues los tres `if` del modelo con `split`.
   > - `regla_modelo`: usa `LeanSpec.Slot.justifiable_iff`, un teorema DEL
   >   MODELO (delta <= 5, cuadrado o pronico). `Regla` del crate pide
   >   ademas `delta < 2 ^ 62` para el caso pronico. Coinciden solo con esa
   >   cota como hipotesis. Es la diferencia del teorema 28, ahora dicha
   >   contra un objeto formal.
   > - `Enlazado st d acc hist att`: la misma ventana, el mismo finalizado,
   >   el mismo historial y los mismos datos de los dos lados.
   > - `cola`: el final de `processAttestation` del modelo, copiado como
   >   definicion nuestra. `voto_cuenta_modelo` prueba que con `VotoCuenta`
   >   el modelo llega exactamente ahi. Sale con `unfold`, reescribir las
   >   cuatro igualdades de `Enlazado` y un `simp` con las cinco guardas.
   > - `voto_descartado_modelo`: por casos sobre las dos consultas a la
   >   ventana (`cases hq : isSlotJustified ...`); los casos de error
   >   contradicen `no invalida`, y los demas terminan en `.ok acc`.
   > - `voto_invalida_modelo`: el modelo tambien rechaza. El error del
   >   modelo y el del crate no se comparan: son tipos distintos.
   > - Controles negativos, tres: `regla_modelo` sin la cota; el historial
   >   leido un lugar mas adelante; y el voto descartado sin pedir que no
   >   invalide el bloque.
   > - Axiomas: solo de Lean (dos `regla_modelo`, tres los demas).
   > - Lo que NO esta: lo que hace `cola` (el diccionario de votos, la suma,
   >   la justificacion con el empate de slots, la finalizacion) y las dos
   >   puntas.
   > Tercera nota del 1 dic 2026: **teorema 49: del voto que cuenta a la
   > decision de los dos tercios, contra el modelo**. Siete resultados; el
   > paquete pasa de 204 a 211. La base de confianza no cambia.
   >
   > - `indices_mem`: `toValidatorIndices` del modelo da los lugares con el
   >   bit prendido. De ahi `indices_vacio` e `indices_fuera`, que son las
   >   dos condiciones de rechazo.
   > - `foldl_prender`: prender una lista de indices sobre un `Array Bool`
   >   deja prendido lo que estaba y lo que esta en la lista. Induccion
   >   sobre la lista, pasando `setIfInBounds` a `List.set` con `Array.ext'`.
   > - `sumar_modelo`: con eso y `agregar_bit` (teorema 34), la suma del
   >   modelo es `agregar`. `contar_modelo`: `countTrue` es `count true`.
   > - `Rep D js`: la lista de pares del modelo representa al diccionario
   >   `D` del teorema 45. Tres partes: claves sin repetir, cada par es una
   >   entrada, cada entrada esta. La primera hace falta para que la
   >   consulta (el PRIMER par con esa clave) sea la entrada.
   > - `rep_buscar` y `rep_insertar`. La segunda usa que `insertVotes` filtra
   >   la clave vieja antes de poner la nueva, y que `aRaiz` es inyectiva.
   > - `cola_sin_participantes`, `cola_bit_fuera`, `cola_suma`: los tres
   >   casos sobre `cola`. Y `paso_*_modelo`: los mismos sobre
   >   `processAttestation`, pasando por `voto_cuenta_modelo` (teorema 48).
   > - OJO: un archivo de Lean sin el `end` del namespace compila igual. Un
   >   reemplazo mio se comio el `end MOD` y no hubo error; lo detecto un
   >   `assert` del script siguiente.
   > - Controles negativos, cuatro: la suma que no cambia nada; insertar que
   >   no cambia el diccionario; el umbral al reves; y el error cruzado
   >   entre los dos rechazos.
   > - Axiomas: solo de Lean (dos `contar_modelo`, tres los demas).
   > - Lo que NO esta: `justifica` y `finaliza` (ahi aparece el empate de
   >   slots) y las dos puntas. Los errores no se comparan: el del modelo
   >   para un bit fuera de rango no lleva el indice.
   > Cuarta nota del 1 dic 2026: **teorema 50: justificar sin finalizar,
   > contra el modelo, y el empate de slots**. Cinco resultados; el paquete
   > pasa de 211 a 216. La base de confianza no cambia.
   >
   > - `sin_justificable_modelo`: `noJustifiableBetween` del modelo es "no
   >   `HayJustificable`" del teorema 31, con `tgt - f < 2 ^ 62`. El modelo
   >   recorre `range (tgt - src - 1)` con `src + 1 + k`; el slot del crate
   >   es ese mismo numero.
   > - `rep_borrar`: `eraseVotes` es sacar la raiz del diccionario.
   > - `Acum st D acc`: la relacion entre el acumulador del modelo y el
   >   estado + diccionario del crate. Reemplaza a `Enlazado` como relacion
   >   de simulacion (`acum_enlazado` da el segundo a partir del primero).
   > - `justificar_modelo`: `applyJustification` sin finalizar. Cuatro
   >   campos: la ventana (`setIfInBounds` es `List.set`), el finalizado
   >   (`rfl`), el justificado y el diccionario.
   > - EL EMPATE. Modelo: `if lj.slot < tgt.slot then tgt else lj`. Crate
   >   (`elegido`): `if tgt.slot >= lj.slot then tgt else lj`. Con slots
   >   iguales, distintos. La prueba separa `lj < tgt` y `tgt < lj`; el caso
   >   igual lo excluye la hipotesis `hempate`. El control negativo sin
   >   `hempate` falla justo en ese `omega`.
   > - `sin_empate`: `Justificado st lj.slot` + `VotoCuenta` da que no hay
   >   empate (el target esta `SinJustificar`: su bit es `false`). O sea: el
   >   empate se descarga con el invariante "el slot del justificado vigente
   >   esta marcado en la ventana".
   > - Ese invariante NO esta demostrado. Bosquejo de por que valdria: el
   >   genesis tiene los dos slots en cero; `process_slots` no toca nada de
   >   eso; el header extiende la ventana con `false` sin tocar lo que
   >   habia; justificar prende el bit del target; finalizar corre la
   >   ventana y el indice se corre igual. Se podria probar sobre `PasoD`,
   >   que ya es puro.
   > - Controles negativos, cuatro: sin `hempate`; sin la cota en la
   >   condicion de finalizacion; `rep_borrar` sin sacar nada; y
   >   `sin_empate` sin el invariante.
   > - Axiomas: solo de Lean (dos `sin_justificable_modelo`, tres los demas).
   > - Lo que NO esta: el invariante del empate, el caso `finaliza` y las
   >   dos puntas.
   > Quinta nota del 1 dic 2026: **teorema 51: el slot del justificado
   > vigente esta marcado como justificado**, que descarga el empate de
   > slots en los estados alcanzables. Cinco resultados; el paquete pasa de
   > 216 a 221. La base de confianza no cambia.
   >
   > - Va en `ProofObligations.lean`, namespace `JB`: es un hecho del crate,
   >   no del puente. Lo motivo el puente (teorema 50).
   > - `JustBien st := Justificado st st.latest_justified.slot.val`. Reusa
   >   `Justificado` del teorema 30.
   > - Sobre `Paso` (teorema 43), que es puro: seis casos no tocan nada;
   >   `justifica_conserva` y `finaliza_conserva` son los dos que trabajan.
   >   Al justificar: si queda el target, su bit se acaba de prender
   >   (`List.set`); si queda el viejo, `List.getElem?_set_ne`. Al
   >   finalizar: `List.getElem?_drop` y una cuenta con `omega`.
   > - `atts_conserva`: sale de `AttHizo` (teorema 39) + `ESP.lazo_corre` +
   >   las tres `serialize_no_toca_*` que ya estaban.
   > - `header_conserva`: de `HDR.process_block_header_rechaza` y `_deja`
   >   (teorema 38). `anclado` cambia raices, no slots.
   >   `JS.extend_to_slot_no_pierde_bits` (teorema 10) da el resto.
   > - `slots_conserva`: `process_slots_no_toca_checkpoints` y
   >   `process_slots_no_toca_ventana`.
   > - Para pasar por `process_block` y `state_transition` con `mvcgen`: los
   >   lemas de cada paso necesitan `h64`, y un lema con un argumento asi no
   >   sirve de `local spec`. Se metio la hipotesis ADENTRO de la
   >   postcondicion (`numBits = 64 -> JustBien antes -> JustBien despues`).
   >   Con eso el molde de `RaicesOrdenadas` (teorema 42) funciono igual.
   > - Todo compilo al primer intento: las piezas estaban.
   > - `alcanzable_just` y `sin_empate_alcanzable`. El genesis tiene los dos
   >   checkpoints iguales (`EsGenesis`), asi que vale por la primera rama.
   > - La propuesta ya decia (seccion del reemplazo de checkpoint) que el
   >   estado del contraejemplo no se alcanza, via `ST-7` desde el genesis.
   >   Esto es otra ruta y dice mas: el empate no ocurre.
   > - Controles negativos, cuatro: `justBien_de_campos` sin la ventana;
   >   justificar sin saber que bit se prendio; finalizar sin el invariante
   >   de antes; y `sin_empate_alcanzable` sin `VotoCuenta`.
   > - Axiomas: `paso_conserva` y `corre_conserva`, seis; los otros tres,
   >   dieciseis.
   > - Lo que NO esta: las otras dos hipotesis del puente (`2 ^ 62` y
   >   `usize` de 64 bits) siguen. El caso `finaliza` y las dos puntas.
   > Sexta nota del 1 dic 2026: **teorema 52: finalizar, y los ocho casos
   > del paso juntos, contra el modelo**. Seis resultados; el paquete pasa
   > de 221 a 227. La base de confianza no cambia.
   >
   > - `rootToSlot` del modelo es un `foldl` sobre `range (size - start)`
   >   que se queda con el ultimo `start + k` cuya raiz coincide.
   >   `rootToSlot_visto`: invariante `VistoN`, induccion sobre `n` con
   >   `List.range_succ` y `List.foldl_append`. Es el mismo invariante que
   >   `RTS.Visto` del teorema 46, con `Nat` en vez de `U64`.
   > - `rootToSlot_exacta` y `queda_modelo`: el `match ... decide (fs < sl)`
   >   del modelo equivale a "existe un slot posterior a `f0` y a `fs` con
   >   esa raiz". Es `QuedaPura`. Los dos lados llegan a lo mismo por
   >   caminos distintos: el crate con un `HashMap` armado en un lazo, el
   >   modelo con un `foldl`.
   > - `Raices rootSlot rts`: la relacion entre los dos. Queda como
   >   hipotesis del paso; se descarga en las puntas.
   > - `rep_filtrar`: generaliza `rep_borrar` a un criterio cualquiera.
   > - `finalizar_modelo`: como `justificar_modelo` con la rama `if_pos`.
   >   La ventana: `Array.extract delta` es `List.drop delta`; un `simp` con
   >   las tres igualdades lo cierra.
   > - OJO: `h4 : st4 = { ... justified_slots := st4.justified_slots }`
   >   nombra a `st4` de los dos lados. Con ella en el contexto,
   >   `scalar_tac` falla con "maximum recursion depth". Se sacan de `h4`
   >   las dos igualdades que hacen falta y despues `clear h4`.
   > - `paso_modelo`: `cases` sobre `PasoD` y un teorema ya probado por
   >   caso. El empate sale de `JB.JustBien` con `sin_empate`.
   > - OJO (otra vez): `fun h => by cases h, otra_cosa` adentro de un
   >   constructor anonimo se parsea mal. Va `(by cases h)` entre parentesis.
   > - Controles negativos, cuatro: finalizar sin `hempate`; `queda_modelo`
   >   sin la cota del finalizado inicial; `rep_filtrar` sin filtrar; y
   >   `paso_modelo` sin `JustBien`.
   > - Axiomas: tres los tres primeros; seis los otros (los del `HashMap`,
   >   por `quedaB`).
   > - Lo que NO esta: las dos puntas y el lazo. Para el lazo hace falta que
   >   las hipotesis del paso valgan en cada estado intermedio: el
   >   historial no cambia en el lazo, `JustBien` sale de
   >   `JB.corre_conserva`, y la cota de `2 ^ 62` hay que pedirla para cada
   >   attestation.
   > Septima nota del 1 dic 2026: **teorema 53: el lazo de attestations
   > entero, contra el modelo**. Tres resultados; el paquete pasa de 227 a
   > 230. La base de confianza no cambia.
   >
   > - `aAtt` y `aAtts`: una attestation y la lista, como las del modelo.
   >   `att_en` junta lo que hace falta de la posicion `i`: el elemento, sus
   >   datos (`DAT.datosDe`) y sus bits (`VOT.bitsDe`).
   > - `paso_historial`: `Paso` no toca `historical_block_hashes`. El modelo
   >   recibe UN historial para todo el `foldlM`, el del estado inicial;
   >   `paso_modelo` habla del historial del estado actual. Con esto son el
   >   mismo.
   > - `corre_modelo`: induccion sobre `Corre` (teorema 43), no sobre
   >   `CorreD`. Asi `JustBien` sale de `JB.paso_conserva` y `Bien` de
   >   `DIC.paso_a_dic`, que ya estaban sobre `Paso`. El paso al diccionario
   >   se hace en cada vuelta.
   > - `List.take_add_one` + dos lemas chicos sobre `foldlM` en `Except`:
   >   `foldlM_mas_ok` (si lo anterior dio `ok acc`, agregar un elemento es
   >   aplicar la funcion a `acc`) y `foldlM_mas_error` (si dio error, sigue
   >   siendo ese error). El segundo es `rfl`; el primero necesita un `show`
   >   para que el `bind` sobre `Except.ok` se reduzca.
   > - Con un error ya anotado, `cases hp` deja solo `ya_fallo`.
   > - La cota: en vez de pedir `target - finalizado < 2 ^ 62` en cada
   >   estado intermedio (el finalizado cambia), se pide `target < 2 ^ 62`
   >   para los targets del bloque. Es mas fuerte, mas simple, y no hace
   >   falta probar que el finalizado no retrocede.
   > - Controles negativos, cuatro: sin la cota; sin `JustBien`; los bits de
   >   la attestation siguiente; y el plegado que no corta tras un error.
   > - Axiomas: `att_en`, tres; los otros dos, seis.
   > - Lo que NO esta: las dos puntas. Para la primera: `unpackJustifications`
   >   contra `DIC.dic_inicial`, y `Raices` desde `queda_modelo` y
   >   `RTS.quedaB_pura`. Para la segunda: `mergeSort` con `Root.lexLe`
   >   contra `claves_ordenadas`, y el empaquetado contra `EscribeD`.
   > Octava nota del 1 dic 2026: **teorema 54: la primera punta del puente,
   > las guardas previas y el arranque**. Cinco resultados; el paquete pasa
   > de 230 a 235. La base de confianza no cambia.
   >
   > - El modelo deriva `BEq` para `Checkpoint` y `AttestationData`, y nada
   >   mas: no hay `LawfulBEq` ni `DecidableEq`. Los lemas de la biblioteca
   >   sobre `eraseDups` (`mem_eraseDups`) piden `LawfulBEq`.
   > - Como se desarma un `BEq` derivado: `cases a; cases b; rfl` contra la
   >   conjuncion de los campos. OJO: la conjuncion va anidada A LA DERECHA
   >   (`a1 == b1 && (a2 == b2 && (a3 == b3 && a4 == b4))`). Con dos campos
   >   no se nota; con cuatro, el `rfl` falla si se la escribe a izquierda.
   > - `aDatos_beq`: sobre datos traducidos, `==` del modelo es `=` del
   >   crate. Baja por `aCheckpoint_beq`, `aSlot_beq` y `aRaiz_beq`.
   > - `eraseDups_traducida`: generico. Para `f` con `(f a == f b) = true`
   >   sii `a = b`, `(L.map f).eraseDups = l.map f` con `l` sin repetidos y
   >   con los mismos elementos que `L`. Induccion sobre una cota del largo,
   >   con `List.eraseDups_cons` (que no pide `LawfulBEq`) y
   >   `List.filter_map`.
   > - `distintos_modelo`: eso + `DAT.contar_datos_cualquiera` (teorema 40),
   >   que para esto se habia enunciado sobre CUALQUIER lista sin repetidos.
   > - `tramo_modelo`: `Array.extract (i * vc) ((i + 1) * vc)` es `segmento`
   >   cuando la lista plana alcanza. `rep_inicial`: `unpackJustifications`
   >   representa al diccionario de `DIC.dic_inicial`.
   > - `Corresponde st s`: relacion sobre los siete campos que mira la
   >   funcion. NO es una traduccion del estado entero: el header, la
   >   config y los validadores del modelo quedan libres. Alcanza porque
   >   `process_attestations` no los mira (de los validadores, solo cuantos
   >   son).
   > - `cierre`: copia del final de `processAttestations`. `arranque_modelo`
   >   prueba que, pasadas las guardas, la funcion del modelo ES
   >   `match foldlM ... with | error | ok acc => ok (cierre s acc)`. El
   >   ultimo paso es `rfl` despues de un `simp only` con las cuatro guardas.
   > - OJO: reescribir `s.historicalBlockHashes` adentro de un
   >   `{ s with ... }` ya desplegado rompe el `rfl` contra `cierre s acc`.
   >   Se reescribe el OTRO lado (`rw [<- c2]`) antes de desplegar.
   > - `Raices` sale de `queda_modelo` (teorema 52) y `RTS.quedaB_pura`
   >   (teorema 46), con `Iff.trans`.
   > - Controles negativos, cinco: contar con repetidos; el tramo de la raiz
   >   siguiente; `rep_inicial` sin `Nodup`; el arranque sin `ZERO` fuera; y
   >   con nueve datos distintos.
   > - Axiomas: `arranque_modelo`, seis; los otros cuatro, tres.
   > - Lo que NO esta: la segunda punta. `cierre` usa `mergeSort` con
   >   `Root.lexLe` (comparacion de bytes); del lado del crate esta
   >   `ORD.claves_ordenadas_ordena` (ordenado y permutacion) con
   >   `ORD.MenorIgual`. Hay que probar que `lexLe` es `MenorIgual` y que
   >   una lista ordenada es unica.
   > Novena nota del 1 dic 2026: **teorema 55: la segunda punta del puente,
   > el estado que se escribe al final**. Siete resultados; el paquete pasa
   > de 235 a 242. La base de confianza no cambia.
   >
   > - `byteListLe` del modelo: se probo transitivo, total y antisimetrico
   >   por recursion estructural sobre las dos (o tres) listas, con
   >   `UInt8.lt_trans`, `UInt8.lt_iff_toNat_lt` y `UInt8.toNat_inj`. Hace
   >   falta sobre TODA lista de bytes: `List.pairwise_mergeSort` pide
   >   `trans` y `total` para todo el tipo, no para los elementos.
   > - `lexLe_antisimetrica`: de listas iguales a raices iguales con
   >   `Subtype.ext`, `ByteArray.ext` y `Array.ext'`.
   > - `byteListLe_traducida`: sobre bytes traducidos, `byteListLe` es
   >   `not (b < a)` de las listas de naturales, que es como esta definido
   >   `ORD.MenorIgual`. Vale para cualquier largo. `List.cons_lt_cons_iff`.
   > - `lexLe_modelo`: despues de desplegar, `exact` directo. La proyeccion
   >   `.val.data.toList` de `aRaiz a` reduce sola a la lista.
   > - `ordenadas_modelo`: NO se compara `mergeSort` con la insercion del
   >   crate. `List.mergeSort_perm` + `List.perm_ext_iff_of_nodup` dan la
   >   permutacion; `List.pairwise_mergeSort` y `List.pairwise_map` dan los
   >   dos ordenados; `List.Perm.eq_of_pairwise` cierra. OJO con el nombre:
   >   `Perm.eq_of_sorted` esta deprecado desde oct 2025.
   > - `Exacto vc m`: largo de claves = largo de valores, y cada lista de
   >   votos presente mide `vc`. Lleva la igualdad de largos ADENTRO para
   >   no depender de `Bien` en los pasos intermedios (`j1`, `j2`, `j3`).
   >   Los lemas son copia de los de `Acotado` (teorema 45) con `=`.
   > - `exacto_inicial` NO pide que la lista plana alcance: `SEG.segmento`
   >   siempre devuelve `vc` bits, con `false` donde no hay.
   > - Por que hizo falta: `EscribeD` dice `decide (v[k]? = some true)`, o
   >   sea que rellena con `false` una lista corta. El modelo no rellena.
   >   Con `Acotado` solo, el empaquetado es falso.
   > - `aplanar_tramos`: una lista plana cuyos tramos de `vc` son las listas
   >   de `vs` es `vs.flatten`. Recursion con `take`/`drop`.
   > - `foldl_votos`: el `foldl` del modelo es `a ++ flatten`. Usa
   >   `rep_buscar` (teorema 49). Cierra con `cases hD : D r <;> simp [hD]`;
   >   sin el `[hD]` no cierra.
   > - `cierre_modelo`: de `EscribeD` se sacan primero las cinco igualdades
   >   de campos (`by rw [e1]`) y despues `clear e1`, que es
   >   autorreferente (ver la nota del teorema 52).
   > - Controles negativos, seis: el orden al reves; sin `Nodup`; un voto de
   >   mas; `paso_validadores` dicho sobre la ventana; y la cota en lugar
   >   del largo exacto, en el empaquetado y en el cierre.
   > - Axiomas: `corre_exacto` y `corre_validadores`, seis (pasan por
   >   `Paso`, que nombra el `HashMap`); los otros cinco, tres.
   > - Lo que NO esta: juntar arranque, lazo y cierre. Hay que sacar de
   >   `process_attestations` aceptando las cuatro guardas que
   >   `arranque_modelo` tiene como hipotesis.
   > Decima nota del 1 dic 2026: **teorema 56: `process_attestations` entera
   > contra el modelo**. Cinco resultados; el paquete pasa de 242 a 247. La
   > base de confianza no cambia.
   >
   > - `process_attestations_modelo` sale de `CMP.process_attestations_exacta`
   >   (teorema 39), NO de `ESP.process_attestations_acepta_es_correr`: ese
   >   tira las cuatro guardas, y `arranque_modelo` las necesita. `AttHizo`
   >   tiene cinco ramas y las cinco se usan.
   > - Las cuatro ramas de rechazo previo: se arma el hecho de cada guarda
   >   del modelo (`g1`..`g4`, las anteriores negadas y la que corta
   >   afirmada), `unfold processAttestations`, `simp only [g1, ...,
   >   reduceIte]` y `exact <_, rfl>`. La tercera guarda es un `if a != b`:
   >   hace falta sumar `ne_eq, not_false_eq_true` al `simp only`.
   > - La raiz cero: `Array.any_eq_true'.mpr` con `aRaiz ZERO` y
   >   `(es_cero_modelo _).mpr rfl`.
   > - La quinta rama: `lazo_corre` -> `arranque_modelo` -> `corre_modelo`
   >   con `n` = largo entero (`List.take_of_length_le`). Si el lazo anoto
   >   error, el `foldlM` da error y el `match` de `hproc` lo pasa. Si no,
   >   `serializa_dic` + `cierre_modelo`.
   > - `Acotado` para `serializa_dic` sale de `Exacto` (`exacto_acotado`),
   >   no de `corre_acotado`.
   > - OJO: `corre_modelo` devuelve hechos sobre `(r.1, r.2.2.1, r.2.2.2).1`
   >   y parecidos. Se los fija con `have h' : <forma limpia> := h` antes de
   >   reescribir; son iguales por definicion pero el `rw` no los ve.
   > - OJO, otra vez: `<fun h => by tac1; tac2, otra_cosa>` se parsea mal.
   >   El `by` va entre parentesis.
   > - `modelo_acepta` no tiene demostracion propia: `cases res`, y en la
   >   rama `Err` las dos mitades se contradicen.
   > - Controles negativos, seis: sin `hnd`, sin `hj`, sin `hcota`;
   >   `Corresponde st s'` en vez de `st'`; el rechazo dicho como
   >   aceptacion; y `modelo_acepta` con el modelo aceptando `[]`.
   > - Axiomas: catorce (tres de Lean, siete nativos, cuatro declaraciones)
   >   los cuatro primeros; dieciseis el del estado alcanzable. Son los
   >   mismos que ya tenia `DIC.acepta_deja_dic`: los nativos vienen del
   >   lado del crate.
   > - De paso: en la tabla de grupos de axiomas de la propuesta habia una
   >   fila "lo mismo en todo estado alcanzable" corrida al final desde el
   >   teorema 47. Es la de `DIC.acepta_deja_dic_alcanzable`; volvio a su
   >   lugar.
   > - Lo que NO esta: `process_block_header` y `process_slots` contra el
   >   modelo. OJO para cuando se haga: dentro de `state_transition` el
   >   estado que recibe `process_attestations` es el que deja el header,
   >   que no es `Alcanzable`. Hay que llevar `Nodup` de las raices y
   >   `JB.JustBien` a traves del header (`JB.justBien_de_campos` sirve: el
   >   header no toca ni los slots ni la ventana... verificarlo).
   > Undecima nota del 1 dic 2026: **teorema 57: lo que el modelo acepta,
   > el crate lo acepta**. Cuatro resultados; el paquete pasa de 247 a 251.
   > La base de confianza no cambia.
   >
   > - `modelo_acepta_crate_acepta`: tres renglones.
   >   `RZ.process_attestations_devuelve_con_invariante` (teorema 26) da
   >   que el crate devuelve algun `(res, st')`; `modelo_acepta` (teorema
   >   56) dice que `res` es `Ok` y que `st'` corresponde.
   > - Por que el teorema 26 y no el 20: el 20 pide una cota sobre raices
   >   pendientes + attestations como hipotesis del bloque; el 26 la saca de
   >   `RaicesBuenas`, que ademas trae el `Nodup` que pide el puente.
   > - Hipotesis de la version general: `Corresponde`, validadores <= 4096,
   >   attestations <= 4096, `VI.VentanaNoPasa`, `HC.HistorialAcotado`,
   >   `RZ.RaicesBuenas`, `JB.JustBien`, la cota de `2^62` y `h64`.
   > - La version alcanzable saca todas las del estado:
   >   `GEN.alcanzable_cumple`, `RZ.alcanzable_raices`,
   >   `JB.alcanzable_just`.
   > - `acepta_sii_modelo`: ida con `acepta_modelo`, vuelta con este.
   > - OJO: `atts.items.val.length <= 4096` NO sale del tipo `SszList ...
   >   4096`. La capacidad es un parametro, no un invariante del valor.
   > - Controles negativos, seis: sin `hatts`, sin `hv`, sin `hm`, sin
   >   `hcota`; `Corresponde st' s` en vez de `s'`; y la equivalencia con
   >   el modelo mirando `[]`.
   > - Axiomas: catorce los dos generales, dieciseis los dos alcanzables.
   > - Lo que NO esta: lo mismo para `state_transition` entera. Y que el
   >   modelo de `formal-leanSpec` sea fiel al leanSpec en Python: eso es de
   >   ellos.
   > Duodecima nota del 1 dic 2026: **teorema 58: `process_block_header`
   > contra el modelo**. Tres resultados; el paquete pasa de 251 a 254. La
   > base de confianza no cambia.
   >
   > - EL MODELO NO CALCULA HASHES. Esta en su encabezado: `processSlots`
   >   solo incrementa el slot (no cachea la raiz del estado),
   >   `processBlockHeader` no chequea `parent_root`, instala el header con
   >   `stateRoot` y `bodyRoot` en cero, y `transition` no chequea la raiz
   >   del estado final. Donde la especificacion usa la raiz del header
   >   padre, el modelo usa `b.parentRoot`.
   > - Consecuencia: para el header hay UNA direccion (crate acepta =>
   >   modelo acepta). La otra es falsa: el crate rechaza por
   >   `InvalidParent` y por `SlotGapTooLarge`, y el modelo no tiene
   >   ninguno de los dos. Para la transicion entera, lo mismo: "valido
   >   segun la especificacion => aceptado" NO se puede enunciar contra
   >   este modelo. Lo que se puede es el refinamiento.
   > - Tercera diferencia real entre el codigo y el modelo (las otras: el
   >   empate y `2^62`): el anclaje. `HDR.anclado` hace
   >   `{ state.latest_justified with root := pr }`, o sea deja el slot. El
   >   modelo hace `{ root := b.parentRoot, slot := 0 }`. Hipotesis
   >   `AnclaBien`, que es la `AnchorWF` del modelo.
   > - `extender_modelo`: de `JS.relative_index_eq`,
   >   `VC.extend_to_slot_largo_spec` (el largo exacto) y
   >   `JS.extend_to_slot_eq` (solo agrega ceros). OJO: esta ultima es
   >   autorreferente (`slots'.bits.val = ... slots'.bits.val.length ...`)
   >   y con ella en contexto `scalar_tac` da "maximum recursion depth".
   >   Las cotas se sacan ANTES de introducirla.
   > - `header_modelo`: sale de `HDR.process_block_header_deja` (teorema
   >   38). Las cuatro guardas del modelo se abren con `rw [if_neg g1, ...]`
   >   y NO con `simp only [g1, ...]`: enunciadas como igualdades, `simp`
   >   las usaria para reescribir `(aBloque blk).slot` en todo el objetivo.
   > - Despues de los `if_neg`, `refine <_, rfl, ...>` resuelve los `let`
   >   del modelo solo. Los campos se preparan antes como `have` con la
   >   forma exacta del modelo (`hJ`, `hF`, `hW`, `hH`) y se cierran con
   >   `exact`.
   > - `aSlot blk.slot - 1 = aSlot u`: `UInt64.toNat_inj` +
   >   `UInt64.toNat_sub_of_le`.
   > - Controles negativos, cinco: sin `hancla` (dos), `CorrespondeH st s'`,
   >   los slots al reves en `extendToSlot`, y la ventana sin cambiar.
   > - Axiomas: `header_modelo` siete, `extender_modelo` seis,
   >   `anclado_checkpoints` tres.
   > - Lo que NO esta: `AnclaBien` en todo estado alcanzable (deberia salir:
   >   si el header tiene slot 0 no se acepto ningun bloque, y un header
   >   rechazado no mueve los slots de los checkpoints... verificarlo);
   >   `process_slots` (en el modelo es trivial: solo cambia `slot`); y
   >   `process_block` y `state_transition`, en una direccion.
   > Decimotercera nota del 1 dic 2026: **teorema 59: la transicion entera
   > contra el modelo**. Siete resultados; el paquete pasa de 254 a 261. La
   > base de confianza no cambia.
   >
   > - No habia especificacion exacta de `process_block` ni de
   >   `state_transition` (solo propiedades). Se hizo la que hacia falta:
   >   que, aceptando, las partes aceptaron una atras de la otra.
   > - Como: especificaciones "reflejo" de las partes (`header_refleja`,
   >   `atts_refleja`, `slots_refleja`, `block_refleja`: lo que devuelve es
   >   lo que devuelve) + `HDR.branch_exacta_spec` y
   >   `HDR.from_residual_exacta_spec` para el `?`. La postcondicion es
   >   `r.1 = Ok () -> existe ...`.
   > - OJO: `hax_mvcgen` ya deja la premisa `r.1 = Ok ()` INTRODUCIDA, como
   >   ultima hipotesis (o resuelta, en la rama donde todo sigue). Un
   >   `intro` ahi falla con "no additional binders". Hay que contarla en el
   >   `rename_i`.
   > - Las ramas que cortan se cierran igual: `cases` sobre el resultado de
   >   la parte; con `Ok` el reflejo de `branch` da `Break = Continue`; con
   >   `Err e` da el residual, `from_residual` da `r = Err e`, y eso choca
   >   con `r = Ok ()`.
   > - `atts_no_toca`: por `Corre` (`paso_slot_header`, `corre_slot_header`,
   >   todo `rfl`) y el primer conjunto de `EscribeD`.
   > - Del lado del modelo: `processAttestations_header` YA esta en
   >   `formal-leanSpec` y se usa tal cual. Para el slot se copio su
   >   demostracion (`atts_modelo_slot`): `unfold`, `dsimp only`, cinco
   >   `split`, `injection`, `subst`, `rfl`.
   > - `processSlots_solo_slot`: con `processSlots.induct`, como hace el
   >   modelo en `processSlots_checkpoints`. `rw [processSlots, dif_pos]`
   >   reescribe las dos apariciones a la vez.
   > - `slots_modelo`: de `PS.process_slots_exacta` (teorema 32). El crate
   >   guarda la raiz del estado en el header; `CorrespondeH` no la mira.
   > - `bloque_modelo`: `header_modelo` -> `acepta_modelo`. Las dos
   >   hipotesis de las attestations pasan por el header con
   >   `header_no_toca_raices` y `JB.header_conserva` (teorema 51).
   >   `(aAtts x).toArray.toList` reduce a `aAtts x` por definicion.
   > - `transicion_modelo`: despues de `process_slots` el estado es
   >   `PS.conRaiz st raiz t`; `Nodup` y `AnclaBien` pasan con `rw` + `exact`.
   > - Controles negativos, siete: sin `hancla`, sin `hj`, sin `hcota`;
   >   `CorrespondeH st s'`; `process_slots` dejando el modelo igual; la
   >   descomposicion con `res` cualquiera; y las attestations sin tocar el
   >   justificado.
   > - Axiomas: `slots_modelo` tres; `atts_no_toca` catorce; el resto
   >   dieciseis.
   > - Lo que NO esta: `AnclaBien` en todo estado alcanzable. Va en
   >   `ProofObligations.lean`, con el patron del teorema 51: un `_spec` por
   >   parte y la composicion por `hax_mvcgen`. OJO: las attestations NO
   >   conservan `AnclaBien` solas (pueden justificar con el header en slot
   >   0); sirve porque dentro de `process_block` corren despues de un
   >   header aceptado, que deja el slot del header mayor que 0.
   > Decimocuarta nota del 1 dic 2026: **teorema 60: `AnclaBien` vale en
   > todo estado alcanzable**. Seis resultados; el paquete pasa de 261 a
   > 267. La base de confianza no cambia.
   >
   > - Para un invariante hace falta la transicion acepte o rechace
   >   (`Alcanzable.paso` lleva un `res` cualquiera). El teorema 59 solo
   >   tenia la descomposicion cuando acepta. Se sumaron
   >   `process_block_hizo` y `state_transition_hizo`: que estado queda, en
   >   cualquier caso. Mismo metodo (reflejos + `branch`/`from_residual`
   >   exactos), y aca NO hay premisa que contar en el `rename_i`.
   > - En `process_block_hizo` hace falta saber que el header acepto antes
   >   de las attestations: `cases hres : p1.1`, y en `Err e` el reflejo de
   >   `branch` da `Continue = Break`.
   > - `header_ancla`: rechazo con `HDR.process_block_header_rechaza`
   >   (queda el estado, o `anclado`, que no mueve slots:
   >   `JB.anclado_slots`); aceptacion con `process_block_header_deja`: el
   >   slot del header nuevo es el del bloque, mayor que el anterior, o sea
   >   distinto de 0.
   > - `block_ancla`: las attestations no tocan el header
   >   (`ST2.process_attestations_header_spec`, que vale acepten o no).
   > - `slots_ancla`: `exact ha` alcanza; `AnclaBien (PS.conRaiz ...)`
   >   reduce por definicion.
   > - `alcanzable_ancla`: genesis con `GEN.from_genesis_spec`
   >   (`EsGenesis`: `latest_justified.slot = 0` y `latest_finalized =
   >   latest_justified`).
   > - OJO: para hacer `intro` sobre `AnclaBien st` hay que `unfold
   >   AnclaBien` antes.
   > - Controles negativos, seis: el header dejando siempre slot > 0; la
   >   transicion sin `AnclaBien` de entrada; los checkpoints en 0 sin la
   >   condicion; `process_block` dejando el estado de antes; la transicion
   >   dejando siempre el de `process_block`; y el final sin `Alcanzable`.
   > - Axiomas: `header_ancla` siete; el resto dieciseis.
   > - Lo que NO esta: que `from_genesis` del crate y `generateGenesis` del
   >   modelo se corresponden (`CorrespondeH`). Con eso, y una induccion
   >   sobre la lista de bloques, el enunciado arranca del genesis.
   > Decimoquinta nota del 1 dic 2026: **teorema 61: desde el genesis, una
   > secuencia de bloques contra el modelo**. Tres resultados; el paquete
   > pasa de 267 a 270. La base de confianza no cambia. EL PUENTE SE CIERRA
   > ACA.
   >
   > - `genesis_modelo`: de `GEN.from_genesis_spec` (teorema 23), campo por
   >   campo. `GEN.EsGenesis` dice `latest_justified.slot = 0` y
   >   `latest_finalized = latest_justified`, pero NO la raiz.
   > - `hraiz` (la raiz del checkpoint del genesis es `H256.ZERO`) va como
   >   hipotesis. Se intento demostrar y no salio:
   >   `tipos.H256.Insts.CoreDefaultDefault.default = ok tipos.H256.ZERO`
   >   no cierra con `rfl`, ni con `decide`, y `simp` desplegando
   >   `array_from_fn` y `array_from_fn_go` se queda sin heartbeats. El
   >   camino que queda es `rust_primitives.slice.array_from_fn_spec` de la
   >   biblioteca de hax (da cada elemento como resultado de `call_mut`),
   >   con ternas anidadas. No se hizo.
   > - `Acepta`: inductivo, del lado del crate. Del lado del modelo es
   >   `(blks.map aBloque).foldlM State.transition`.
   > - `secuencia_modelo`: induccion sobre `Acepta` generalizando el estado
   >   del modelo; devuelve tambien `Alcanzable` del estado final, que es lo
   >   que hace andar la induccion (`GEN.Alcanzable.paso`). Paso:
   >   `rw [List.map_cons, List.foldlM_cons, hs1]; exact hs'`.
   > - Controles negativos, cinco: sin `hraiz`; sin `hvs`; sin `Alcanzable`;
   >   los bloques al reves; y el estado final contra el genesis.
   > - Axiomas: `genesis_modelo` cuatro; los otros dos dieciseis.
   > - Por que se cierra aca: el puente responde al hallazgo 4 de la
   >   revision, y contra este modelo no hay mas que sacar (no calcula
   >   hashes). Lo que sigue va por los hallazgos de la revision que estan
   >   abiertos: el 1 (refinamiento hacia el Rust real: hash, mapas, SSZ),
   >   lo que queda del 2 (raices desordenadas; `sin` y `filtrado` copian) y
   >   mantenimiento (digest de Docker, partir `ProofObligations.lean`, CI).
   > Decimosexta nota del 1 dic 2026: **teorema 62: un bloque aceptado,
   > especificado sin ninguna estructura de datos**. Siete resultados; el
   > paquete pasa de 270 a 277. La base de confianza no cambia. Es la
   > respuesta al HALLAZGO 1 de la revision, en la parte que se puede
   > responder desde aca.
   >
   > - Que pedia el hallazgo 1: interfaz abstracta para hash, colecciones y
   >   mapas, y refinamiento entre Rust de produccion, Rust adaptado y Lean.
   > - Que se puede y que no. El eslabon produccion <-> adaptado NO se
   >   puede demostrar: ese codigo no esta en Lean. El eslabon adaptado <->
   >   Lean es la traduccion (confianza en hax/Charon/Aeneas). Lo que se
   >   puede: una especificacion que no nombre ninguna estructura de datos,
   >   y que determine el resultado. Cualquier implementacion que la cumpla
   >   deja el mismo estado.
   > - Vive en `ProofObligations.lean`, namespace `ABS`, no en
   >   `ContraLeanSpec.lean`: es un hecho del crate solo.
   > - `PasoA` es `DIC.PasoD` con el `HashMap` de raices a slots cambiado
   >   por `RTS.QuedaPura st0`, donde `st0` es el estado con que arranca el
   >   bloque. Lleva `open Classical in` por los `if` sobre raices y sobre
   >   `QuedaPura`.
   > - `pasoA_unico`: copia de `UNI.paso_unico` (teorema 44). Mas corta: en
   >   los casos que suman no hay que pasar por `cuenta_comun`, porque
   >   `votosNuevos D vc d bits` ya es una funcion del diccionario. La
   >   igualdad de diccionarios sale con `funext` y las dos ecuaciones
   >   punto a punto.
   > - `escribeD_unico`: las raices, con `List.Perm.eq_of_pairwise` +
   >   `List.perm_ext_iff_of_nodup` + `ORD.menorIgual_antisimetrica`. Los
   >   bits, posicion por posicion: `p = p / vc * vc + p % vc`, y la raiz
   >   de la posicion `p / vc` tiene entrada. `IDA.sszlist_ext` y
   >   `IDA.bitlist_ext` para pasar de listas iguales a campos iguales.
   > - `dejaA_unico`: `vc` por su valor, `D0` por `funext`, despues
   >   `correA_unico` y `escribeD_unico`.
   > - Axiomas: los cuatro de unicidad, SOLO los tres de Lean. Es el dato
   >   que importa: la especificacion no pasa por el modelo del `HashMap`.
   >   `acepta_dejaA` catorce, la version alcanzable dieciseis.
   > - Controles negativos, seis: otro diccionario; otros bits; una
   >   attestation mas; otra lista de attestations; sin `hnd`; sin `hq`.
   > - Tropiezo: un chequeo propio del script de integracion rechazo un
   >   caracter valido y el archivo de trabajo se borro antes de escribir.
   >   Se recupero del registro de la sesion. El borrado ahora va
   >   encadenado con `&&` detras de la escritura.
   > - Lo que NO esta, y va dicho asi en el update: produccion cumple
   >   `DejaA` (depende de ellos); "para todo hash" (pide cambiar el Rust);
   >   SSZ real; los modelos a mano de la std; y el rechazo.
   > Primera nota del 2 dic 2026: **el chequeo en CI que pedia el hallazgo 3
   > de la revision**. No hay teoremas nuevos: siguen siendo 277.
   >
   > - El hallazgo 3 pedia dos cosas: una lista permitida de axiomas que
   >   frene el build (hecha el 27 nov, `chequear-axiomas.sh`) y que "ese
   >   chequeo deberia formar parte de `regenerar.sh` y de CI", con tests de
   >   Rust, extraccion, build de Lean y axiomas "como una unica operacion
   >   reproducible". Faltaba lo segundo.
   > - `verificar.sh`: `cargo test` y despues `regenerar.sh`, con
   >   `set -euo pipefail`. Nada mas. La logica sigue en los dos de siempre.
   > - `.github/workflows/mini-stf.yml` (raiz del repo): checkout, liberar
   >   espacio, `docker build`, `docker run ... bash verificar.sh`, y sube
   >   `build.log` como artefacto. Las acciones van fijadas por hash, los
   >   mismos que ya usaba `publish.yml`.
   > - Por que libera espacio: la imagen pesa 5,4 GB, `.lake` 7,8 GB (casi
   >   todo Mathlib) y el toolchain de Lean otro tanto. Suma unos 15 GB.
   > - En CI no hay volumenes con nombre: cada corrida baja el toolchain de
   >   Lean y la cache de Mathlib. Charon y Aeneas ya vienen en la imagen
   >   por el precalentado del `Dockerfile`.
   > - Probado aca sobre un CLON LIMPIO (sin `proofs/`): 18 tests, 1759
   >   jobs (uno mas que con el arbol ya armado, como dice la propuesta),
   >   277 resultados, salida 0. De paso queda re-verificado el camino de
   >   checkout limpio de `regenerar.sh`, que no se corria desde que entro
   >   la dependencia de `formal-leanSpec`.
   > - Control: con un `assert_eq!` de un test cambiado, `verificar.sh` sale
   >   con 101 y no llega a `regenerar.sh`.
   > - Lo que NO se pudo probar: el workflow en los servidores de GitHub.
   >   El YAML se valido solo de sintaxis. Si falla alla, lo primero a
   >   mirar es el espacio en disco y el tiempo (`timeout-minutes: 180`).
   > - Tropiezo: la sesion se corto a mitad de la primera prueba y se
   >   perdieron `$TMPDIR` y el clon. Se rehizo entera.
   > Segunda nota del 2 dic 2026: **se saco el workflow de CI**. La nota
   > anterior queda como registro de lo que se hizo; esto la corrige.
   >
   > - Decision: este paquete es un producto minimo, y una CI no agrega
   >   nada a lo demostrado. Hace lo mismo que `bash verificar.sh` a mano.
   > - Se borro `.github/workflows/mini-stf.yml`. Estuvo en `master` un
   >   solo commit (`4abaabb`); su unica corrida en GitHub no llego a
   >   terminar antes de sacarlo.
   > - Queda `verificar.sh`, sin cambios de fondo: tests de Rust y
   >   `regenerar.sh`, un solo codigo de salida. Y queda lo probado: sobre
   >   un clon limpio da 18 tests, 1759 jobs, 277 resultados y salida 0.
   > - En la respuesta a la revision el punto 3 queda asi: el chequeo que
   >   frena el build esta, el comando unico esta, la CI no.
   > Tercera nota del 2 dic 2026: **teorema 63: en todo estado alcanzable
   > se toma el camino rapido**. Cuatro resultados; el paquete pasa de 277
   > a 281. La base de confianza no cambia. Es lo que quedaba del HALLAZGO
   > 2 de la revision, en la parte demostrable.
   >
   > - De que se trata. El caso cuadratico que queda sale de tres funciones
   >   y solo con raices pendientes desordenadas. Reescribir el
   >   ordenamiento era lo grande (ver mas abajo); se eligio lo chico:
   >   demostrar que en estados alcanzables el camino cuadratico de
   >   `construir_mapa_de_votos` no corre.
   > - Vive en `ProofObligations.lean`, namespace `RAP`.
   > - `raices_en_orden_loop_si`: el reciproco de
   >   `RZ.raices_en_orden_loop_spec` (teorema 26). Invariante: `1 <= i` y
   >   la bandera en `true`. Mismas `local spec` que el original. La rama
   >   donde la bandera se apaga se cierra por contradiccion con la
   >   hipotesis de que cada raiz es menor que la siguiente.
   > - OJO: `raices_en_orden` pide orden ESTRICTO (`anterior < actual`).
   >   El invariante `IDA.RaicesOrdenadas` es con menor o igual. Hace falta
   >   ademas `Nodup` (`RZ.alcanzable_raices`) para pasar de uno a otro:
   >   `menor_de_menorIgual`, por `ORD.menorIgual_antisimetrica`, y
   >   `consecutivas_en_orden` con `List.pairwise_iff_getElem` y
   >   `List.Nodup.getElem_inj_iff`.
   > - `raices_en_orden_exacta`: sii. La vuelta junta la terna parcial
   >   nueva con `NP6.raices_en_orden_total` (la funcion devuelve).
   > - `camino_rapido`: `unfold`, `rw [bind_de_ok hb]`, `simp only
   >   [reduceIte]`.
   > - Axiomas: los dos primeros, tres; los dos sobre alcanzables,
   >   dieciseis.
   > - Controles negativos, seis: sin `hnd`; sin `ho`; el orden al reves; el
   >   camino que busca en un alcanzable; `ok true` en vez de `ok false`; y
   >   menor o igual en vez de menor.
   > - Lo que NO se hizo, y por que. Cambiar el ordenamiento por insercion
   >   por uno `n log n` y reestructurar `construir_mapa_buscando`,
   >   `claves_ordenadas` y `posiciones_de`. `claves_ordenadas` aparece en
   >   26 lugares del archivo de teoremas, 18 abriendo su definicion;
   >   arrastra los teoremas 25, 27, 33, 36 y los de ausencia de panico de
   >   esas funciones, obliga a volver a correr la comparacion diferencial
   >   y las mediciones, y cambia nombres de axiomas nativos. Queda dicho
   >   en la respuesta a la revision como trabajo previo a cualquier uso en
   >   produccion.
   > - `sin` y `filtrado` no son cuadraticas: copian el mapa, lineal, unas
   >   pocas veces por bloque. En las mediciones es el doble al justificar.
   > Nota del 3 dic 2026: **teorema 64: en el genesis, los checkpoints
   > tienen la raiz cero**. Tres resultados; el paquete pasa de 281 a 284.
   > La base de confianza no cambia. Cierra la hipotesis `hraiz` del
   > teorema 61: lo ultimo del hallazgo 4 que quedaba de nuestro lado.
   >
   > - Vive en `ProofObligations.lean`, namespace `GZ`. Y en
   >   `ContraLeanSpec.lean`, `genesis_modelo` y `desde_genesis_modelo`
   >   pierden el parametro `hraiz`.
   > - Que NO anduvo, en orden. (1) `rfl` y `decide` sobre
   >   `H256.Insts.CoreDefaultDefault.default = ok H256.ZERO`. (2) `simp`
   >   desplegando `array_from_fn`: sin heartbeats. (3) La especificacion de
   >   la biblioteca, `rust_primitives.slice.array_from_fn_spec`: aplicarla
   >   con `N := 32#usize` y la clausura concreta se queda en `whnf` hasta
   >   agotar los heartbeats, aun con las piezas ya probadas aparte.
   > - OJO con (3): con `maxHeartbeats 8000000` una tactica asi no falla,
   >   se cuelga diez minutos. Para ubicarla hubo que bajar el tope a
   >   400000 y partir la prueba en declaraciones chicas.
   > - Que SI anduvo: no usar la especificacion. `array_from_fn_go` es
   >   recursion estructural sobre un natural; `go_cero` prueba por
   >   induccion que con la clausura del arreglo por defecto de `u8` da
   >   `(List.replicate n 0, c)`, para todo `n` y todo `N`. Cada paso:
   >   `rw [array_from_fn_go, bind_de_ok (go_cero c n)]`, `show`, `rw
   >   [bind_de_ok (clausura_u8 c _)]`, `show`, `rw
   >   [List.replicate_succ']`.
   > - `clausura_u8`: la clausura devuelve `(0, c)`. Es `rfl`.
   > - `arreglo_default_cero`: `simp only [array_from_fn]`, `rw [bind_de_ok
   >   hgo]` con `hgo` instanciado en `(32#usize).val` SIN reducirlo, `rw
   >   [dif_pos hl]`. El ultimo paso no es `rfl`: hace falta `Subtype.ext`
   >   y `simp [tipos.H256.ZERO]` (usa `Array.repeat_val`).
   > - `from_genesis_raiz_spec`: `hax_mvcgen` con las mismas `local spec`
   >   que `GEN.from_genesis_spec` y `checkpoint_default_exacta` en lugar
   >   de `checkpoint_default_total`. Cierra con `all_goals simp_all`.
   > - Controles negativos, cinco: el arreglo de unos; `n + 1` ceros; el
   >   slot 1; la raiz distinta de cero; y `genesis_modelo` sin el lema.
   > - Axiomas: `h256_default_cero` y `checkpoint_default_cero`, tres;
   >   `genesis_raiz`, cuatro.
   > Segunda nota del 3 dic 2026: **teorema 65: `process_attestations`
   > entera, especificada sin estructuras de datos, tambien el rechazo**.
   > Cuatro resultados; el paquete pasa de 284 a 288. La base de confianza
   > no cambia. Completa la respuesta al HALLAZGO 1 (teorema 62).
   >
   > - `HaceA state atts res st'`: cinco ramas, copia de `CMP.AttHizo`
   >   (teorema 39) con dos cambios. La cuenta de datos distintos no es "lo
   >   que devuelve `contar_datos_distintos`" sino el largo de cualquier
   >   lista sin repetidos con los datos del bloque (teorema 40). Y la
   >   quinta rama no nombra el lazo traducido sino `CorreA` (teorema 62),
   >   con el error anotado `f` como testigo: `some e` devuelve `Err e` y
   >   el estado del lazo; `none` devuelve `Ok` y `EscribeD`.
   > - `cumple_haceA`: de `CMP.process_attestations_exacta` +
   >   `DAT.contar_datos_exacta`. La rama del lazo con error:
   >   `lazo_corre` -> `dic_inicial` -> `corre_a_dic` ->
   >   `correD_a_abstracto`. La que acepta reusa `acepta_dejaA` entero.
   > - `haceA_unico`: 25 casos (5 x 5). Los 20 cruzados se cierran con un
   >   `all_goals try first | omega | exact absurd ...` porque las ramas
   >   son excluyentes por sus condiciones; para el `omega` hace falta
   >   tener en contexto que las dos listas miden lo mismo
   >   (`List.perm_ext_iff_of_nodup` + `Perm.length_eq`). Los 5 de la
   >   diagonal van a mano; el del lazo es `dejaA_unico` con un caso mas
   >   por el error.
   > - OJO: el `rcases ... <;> rcases ...` con los mismos nombres en los
   >   25 casos es lo que deja escribir un solo bloque de tacticas para los
   >   cruzados.
   > - Axiomas: `haceA_unico`, solo los tres de Lean. `cumple_haceA` y el
   >   conjunto, catorce; la version alcanzable, dieciseis.
   > - Controles negativos, cinco: el estado final siempre el de antes;
   >   otra lista de attestations; sin `hnd`; el crate siempre acepta; y la
   >   unicidad con el estado de antes.
   > Tercera nota del 3 dic 2026: **teorema 66: el mapa de votos sin el
   > caso cuadratico**. Ocho resultados nuevos y uno que se va; el paquete
   > pasa de 288 a 295. La base de confianza no cambia. Cierra lo que
   > quedaba del HALLAZGO 2: la nota de mas arriba que decia que esto no se
   > hacia quedo vieja.
   >
   > - Rust: `construir_mapa_de_votos` tiene tres caminos. Raices en orden
   >   estricto: `construir_mapa_directo`, sin tocar. Si no:
   >   `ordenar_indices` (mezcla de abajo hacia arriba sobre INDICES, no
   >   sobre raices), `orden_valido` y `construir_mapa_desde_orden`, que usa
   >   `poner_al_final` del mapa. Si `orden_valido` dice que no:
   >   `construir_mapa_buscando`, el de antes. 19 tests.
   > - La idea que achico el trabajo: NO demostrar el ordenamiento. Se
   >   demuestra el chequeo (`NP6.orden_valido_total`: si dice que si, vale
   >   `OrdenBien`) y que el ordenamiento no entra en panico y devuelve el
   >   largo. Si el ordenamiento estuviera mal, corre el camino viejo.
   > - La otra: `poner_al_final` compara solo con la ultima clave, asi las
   >   claves quedan en orden estricto por construccion y lo de despues
   >   (`posiciones_de`, `claves_ordenadas`) es lineal sin tocarlo.
   > - `SEG.Entradas`: que hay en el mapa sin decir el orden de las claves.
   >   `SEG.construir_mapa_entradas` vale por los tres caminos con solo
   >   `Nodup`. `DIC.dic_inicial` y `MOD.exacto_inicial` pasaron a apoyarse
   >   ahi, con el mismo enunciado.
   > - Lo que cambio de enunciado: `ATA.construir_mapa_es_buscando` se fue
   >   (ya no es cierto); `SEG.construir_mapa_exacta` y `_votos` piden
   >   ademas `Pairwise ORD.MenorIgual`. `construir_mapa_alcanzable` paso a
   >   un `namespace SEG` reabierto despues de `IDA`, y cuatro lemas de
   >   `RAP` a un bloque `RAP` anterior al teorema 41.
   > - Se hizo en dos etapas, y conviene: primero el Rust nuevo presente
   >   pero sin llamar (build verde con 288), los lemas en archivos de
   >   borrador, y recien despues activar el camino y rehacer lo que rompe.
   >   La segunda etapa compilo a la primera.
   > - OJO: que `cargo hax` diga que escribio el archivo no quiere decir
   >   que el Lean compile. Un `bool` armado con `if` anidados y ligado con
   >   `let` adentro de un lazo sale mal tipado (`failed to synthesize
   >   Decidable`). Se arregla sacandolo a una funcion (`toma_izquierda`).
   > - OJO: `c < k` sobre referencias sale como
   >   `core.Shared1A.Insts.CoreCmpPartialOrdShared0B.lt`; es `lt.default`
   >   despues de desplegar `partial_cmp`.
   > - OJO: las metas de salida de lazo de `mvcgen` vienen como
   >   `(PostCond.okAssertion ...).down`: `simp [PostCond.okAssertion]`.
   > - Comparacion diferencial: 27 tests (19 + 8), sin diferencia.
   >   Mediciones con las raices al reves: 65.536, de 38.593 ms a 20,7 ms;
   >   262.100, de 648.823 ms a 107 ms (ethlambda: 27,6 y 144 ms).
   > - Controles sobre el Rust, dos, sembrados de a uno: `poner_al_final`
   >   sin reemplazar los votos de una raiz repetida, y
   >   `construir_mapa_desde_orden` leyendo el tramo `k` en vez del `i`.
   >   `estados_mal_formados` de la comparacion detecta los dos. OJO: el
   >   primero lo sembre mal una vez, en `poner` (mismo renglon de codigo,
   >   otra funcion), y la comparacion no lo veia: ese camino ya no corre.
   > - Controles negativos, ocho: `orden_valido` sin el `r = true`; un
   >   indice de mas; `poner_al_final` agregando con `ok false`; el rango de
   >   los indices corrido en uno; tres sin `Nodup`; y
   >   `construir_mapa_exacta` sin el orden.
   > - Axiomas: los ocho, solo los tres de Lean.
   > - Lo que NO esta: que la mezcla ordena; el costo; y el caso con raices
   >   repetidas (gana la ultima aparicion; tests y comparacion).
   > Cuarta nota del 3 dic 2026: **`sin` y `filtrado` dejan de copiar**. Sin
   > teorema nuevo y sin resultados nuevos: siguen los 295, con los mismos
   > enunciados y los mismos axiomas. Cierra lo ultimo de codigo del HALLAZGO 2
   > (al justificar, el paquete costaba el doble que ethlambda).
   >
   > - Rust: `tomar_votos(&mut self, i)` saca del mapa la lista de votos de la
   >   entrada `i` y deja una vacia. `sin` y `filtrado` pasan a `&mut self`:
   >   arman el mapa nuevo igual que antes, pero moviendo cada lista con
   >   `tomar_votos` en vez de clonarla con `votos`, y al final pisan `self`.
   >   En `stf.rs` cambian las dos llamadas. `votos` queda, lo usan los tests.
   > - Por que no `Vec::remove` / `retain`: cambiaba los enunciados exactos
   >   (`sin_exacta` dice "las distintas de `k`", no "sin la primera `k`") y
   >   `remove` repetido en `filtrado` es cuadratico.
   > - OJO: `mem::take` no esta en la biblioteca de hax (su modelo es nuestro,
   >   en `supuestos/FunsExternal.lean`); `mem::replace(v, Vec::new())` si.
   >   Se uso `replace` para no sumar nada a mano a la base de confianza.
   > - Lean: `NP4.tomar_votos_total` (claves iguales; sale la lista de la
   >   entrada; en el mapa queda `set i []`). `get_mut_pone` y su spec pasaron
   >   de `NP6` a `NP4`. Ayudas: `MV.tomado_acotado`, `FIN.tomado_votosDe`.
   > - Los lazos de `sin` y `filtrado` ahora llevan dos mapas en el estado
   >   (el viejo, que se va vaciando, y el nuevo). Los nueve lemas de lazo
   >   cambiaron de firma (`s : MapaVotos` en vez de `cl vl`) y de invariante:
   >   los exactos suman "las claves del viejo no cambian" y "de `start` en
   >   adelante los votos del viejo son los de `s`". Los lemas a nivel de
   >   funcion (`sin_exacta`, `filtrado_exacta_spec`, `_total`, `_tam`,
   >   `_buenas_spec`, `_acotados_spec`) no se tocaron.
   > - Como se hizo: el Rust nuevo extraido aparte (proyecto de prueba, sin
   >   tocar `proofs/`), sus definiciones pegadas en borradores con otro
   >   nombre (`sinN`, `filtradoN`) contra el build viejo, los lemas ahi, y
   >   recien despues integrar y reconstruir. Compilo a la primera.
   > - OJO: tras `hax_mvcgen`, `hasta = hasta` del invariante ya viene como
   >   `True`: en el `refine` va `trivial`, no `rfl`.
   > - Mediciones (ethlambda / antes / ahora), ocho justificaciones: 4.096
   >   raices, 1,2 / 2,4 / 1,1 ms; 16.384 raices, 4,9 / 10,2 / 4,4 ms; 4.096
   >   raices y 1.024 validadores, 8,3 / 17,3 / 8,2 ms.
   > - Comparacion diferencial: 27 tests, sin diferencia. Controles sobre el
   >   Rust, dos: `tomar_votos` leyendo la entrada 0, y devolviendo vacio. A
   >   cada uno lo detectan un test del crate y cuatro de la comparacion.
   > - Controles negativos, seis: `tomar_votos` sin vaciar la entrada; que
   >   devuelva siempre vacio; `tomado_acotado` sin la cota; `tomado_votosDe`
   >   sin `j != i`; `sin_loop_exacta` con los votos de `m0`; y
   >   `filtrado_loop_exacta` sin `hn`.
   > - Lo que NO esta: el costo sigue medido, no demostrado. Y quedan sin uso
   >   en el codigo de produccion `votos` y sus lemas (`votos_exacta_spec`,
   >   `clone_exacta`), que siguen siendo ciertos.
   > - OJO, al actualizar los documentos: dos tablas de la propuesta llevan
   >   cifras que NO salen del build y hay que recontar a mano cuando cambia
   >   el Rust o crece un archivo. "Que contiene el crate" (lineas por
   >   archivo, cuantas auxiliares, cuantos tests agregados) y "Que cambio de
   >   su codigo" (lineas por funcion y diff contra `35c074b`). Estaban
   >   viejas desde el teorema 66 (decian 23 auxiliares y 213 lineas; son 32
   >   y 340), y una frase desde antes (decia diecinueve auxiliares).
   > - Como se cuentan: de cada funcion de `stf.rs` fuera del modulo de
   >   tests, las lineas desde `fn` hasta la llave que cierra, sin
   >   comentarios ni lineas en blanco y SIN sacar la sangria; quitadas y
   >   agregadas, con `diff -u` de eso contra lo mismo del original. Con la
   >   sangria sacada dan menos (56 y 42 en vez de 79 y 65 en
   >   `process_attestations`). Hoy: `try_finalize` 43/47/15/19 y el total
   >   352/337/111/96. Asi contado reproduce la tabla que habia.
   > Nota del 4 dic 2026: **teorema 67: el ordenamiento por mezcla ordena**.
   > Siete resultados nuevos (302). Cierra lo que el teorema 66 dejaba sin
   > demostrar del HALLAZGO 2: el chequeo `orden_valido` dice que si siempre,
   > asi que el camino que busca (cuadratico) no corre en ningun estado.
   >
   > - Rust: no cambia. Solo el comentario de `construir_mapa_de_votos`, con
   >   las mismas lineas. El chequeo y el camino que busca siguen escritos.
   > - Enunciados (namespace `MZ`, al final de `ProofObligations.lean`):
   >   `ordenar_indices_ordena` (lo que devuelve es `Pairwise Antes` y una
   >   permutacion de `range n`), `orden_valido_si` (a un orden asi el
   >   chequeo le dice que si; `NP6.orden_valido_total` es la otra
   >   direccion, y concluye menos: no dice nada del indice a igual raiz),
   >   `orden_valido_de_ordenar` y `construir_mapa_sin_buscar` (igualdad de
   >   programas, sin hipotesis, con la version de dos caminos).
   > - `Antes roots x y`: raiz menor, o raiz igual e indice menor. Es lo que
   >   `orden_valido` mira de cada par de vecinos.
   > - Como esta hecho: el arreglo es una lista de bloques (`bs.flatten`).
   >   `pares` mezcla los bloques de a dos; `Forma w bs` dice que todos miden
   >   `w` salvo el ultimo; `Buenos` dice que cada bloque esta ordenado y que
   >   los indices de un bloque son menores que los de los que siguen. Eso
   >   ultimo es lo que deja comparar solo raices: a igual raiz la mezcla
   >   toma el de la izquierda, que tiene el indice menor.
   > - La mezcla es `List.merge` de la biblioteca de Lean, con el comparador
   >   `tomaIzq`. `mezclar_exacta`: el lazo agrega `merge` de los dos tramos
   >   (invariante: salida ++ merge de lo que falta = lo mismo al empezar).
   >   `paso_pasada` traduce las cuentas `n - lo > ancho` a "los dos
   >   primeros bloques". Lo usan los cuatro caminos del lazo de `pasada`.
   > - Especificaciones nuevas, tolerantes (`mayThrow`): que no entra en
   >   panico ya estaba (`NP6.*_total`) y de ahi sale que devuelve.
   > - `orden_valido`: la vuelta necesito el contenido de `visto` (arranca
   >   todo en `false`; invariante: lo marcado son indices ya recorridos).
   > - OJO: `ORD.Menor` no tiene `Decidable` por instancia (es un `def`): va
   >   una instancia con `inferInstanceAs` sobre `bytes a < bytes b`.
   > - OJO: una spec con una variable que no sale del programa (los bloques
   >   `bs`) no sirve para `hax_mvcgen`. Se la cuantifica en la
   >   postcondicion (`pasada_exacta`: para todo `bs` ...).
   > - Como se hizo: todo en un borrador contra el build del dia anterior
   >   (el Rust no cambiaba), primero los lemas de listas y despues los
   >   lazos. Integrado, compilo a la primera.
   > - Controles negativos, once: la mezcla sin el orden entre tramos;
   >   `mezclar` sin que el tramo entre en el arreglo; la pasada sin `Forma`;
   >   `pares_buenos` sin el orden entre bloques; el resultado con el orden
   >   al reves; `orden_valido_si` sin la permutacion y sin el orden; el
   >   lazo que marca sin "no se repiten"; el que compara vecinos desde el
   >   segundo par; el chequeo diciendo que no; y la igualdad con el camino
   >   que busca. Los once fallan, cada uno en su bloque.
   > - Comparacion diferencial: 27 tests, sin diferencia (el Rust es el
   >   mismo). Sin mediciones nuevas por lo mismo.
   > - Axiomas: los siete, solo los tres de Lean. Se apoyan en el modelo de
   >   la comparacion de arreglos (usan que devuelve, no solo que devuelve),
   >   como todo lo que habla del orden de las raices.
   > - Lo que NO esta: el costo sigue medido, no demostrado. Y que contiene
   >   el mapa con raices repetidas sigue sin enunciado (el orden si sale
   >   bien con repetidas).
   > - Se podria sacar del Rust el chequeo y `construir_mapa_buscando`. No
   >   se hizo: no cambia lo que corre, y la version que busca es la
   >   referencia de `ATA.construir_mapa_directo_es_buscando` y de un test.
   > - Al pasar se corrigio una frase de la propuesta (base de confianza):
   >   decia que el ordenamiento por insercion y la independencia del orden
   >   del mapa eran "los unicos" que usan que devuelve la comparacion. No
   >   lo eran: tambien lo usa todo lo que habla del orden de las raices.
   > - Al repasar todos los documentos aparecieron cuentas atrasadas desde
   >   el 3 dic, cuando se sumo el test 19: la comparacion son 27 tests (19
   >   + 8) y no 26, y los tests nuestros son trece y no doce. Corregidas en
   >   la propuesta, en el README de la comparacion y en el de la raiz.
   > Segunda nota del 4 dic 2026: **la respuesta, contrastada con la
   > revision**. Sin resultados nuevos y sin tocar codigo. Se leyo
   > `RESPUESTA_REVISION.md` contra la revision, punto por punto, y contra
   > el codigo de hoy. Cuatro cosas no estaban bien dichas.
   >
   > - HALLAZGO 2: la respuesta daba por arreglado `contar_datos_distintos`.
   >   En un bloque valido si (a lo sumo ocho datos). En el rechazado no:
   >   son las mismas 8.386.560 comparaciones que nombraba la revision,
   >   14,5 ms contra 7,8. La propuesta lo decia ("Lo que sigue costando
   >   mas"); la respuesta no. Ahora lo dice, junto con la raiz nueva que
   >   recorre el mapa, y con que de lo recomendado esta el ordenamiento
   >   eficiente y falta el indice auxiliar. La nota del 3 dic decia
   >   "cierra lo ultimo de codigo del HALLAZGO 2": quedaba esto.
   > - HALLAZGO 2, ademas: no decia que paso con el ordenamiento por
   >   insercion de `claves_ordenadas`. Es el mismo, y no paga el cuadrado
   >   porque el mapa se arma con las claves en orden: fuera de lugar quedan
   >   las raices que agrega el bloque, a lo sumo ocho. No es un teorema.
   > - HALLAZGO 5: la tabla marcaba "si" en "finalizacion y poda", y la
   >   revision pedia "con raices repetidas en el historial". Eso no se
   >   ejercitaba: ninguna de las doce roturas repite una raiz en el
   >   historial, y `la_poda_en_el_borde` usa nueve raices distintas. Lo
   >   que hace el crate ahi estaba demostrado (`RTS.construir_rts_exacta`);
   >   faltaba correrlo contra el codigo de ellos.
   > - Se sumo el caso: `la_poda_con_raices_repetidas_en_el_historial`, en
   >   `mini-stf-diferencial/src/pruebas.rs`. Es el estado de la poda en el
   >   borde con un historial que repite dos raices: A en los slots 2 y 5
   >   (las dos veces en el finalizado nuevo o antes) y B en el 3 y el 7
   >   (una antes, una despues). Pendientes: la del slot 6, la del 8, A y
   >   B. Al finalizar el 6 se podan la del 6 y A, y quedan la del 8 y B,
   >   con sus votos. Las dos versiones coinciden.
   > - Comparacion diferencial: 28 tests (19 + 9), 16.009 transiciones
   >   (9.579 aceptadas, 6.430 rechazadas), sin diferencia.
   > - Control: en `construir_root_to_slot`, quedarse con el primer slot de
   >   una raiz repetida. Falla 1 de 28, el caso nuevo: ethlambda acepta y
   >   `mini-stf` rechaza con "state root mismatch". Los otros 27 pasan:
   >   hasta hoy nada detectaba esa diferencia. Fuente restaurado.
   > - El caso no toca el Rust de `mini-stf` ni Lean: no hay build ni
   >   resultados nuevos. Siguen 302.
   > - HALLAZGO 1: el resumen decia que lo que falta no se puede cerrar de
   >   nuestro lado, y la tabla de pendientes tiene una fila nuestra, la
   >   especificacion abstracta de la transicion entera. Corregido.
   > - HALLAZGO 3: los numeros de la prueba sobre un clon limpio (18 tests,
   >   277 resultados) estaban sin fecha y chocaban con los de hoy. Son del
   >   2 dic; despues no se volvio a correr sobre un clon limpio.
   > - En la propuesta, "esto cierra lo que quedaba del segundo hallazgo"
   >   paso a decir que saca el ultimo caso que costaba el cuadrado de la
   >   cantidad de raices pendientes. El README de la raiz lleva los dos
   >   pendientes nuevos, y su lista de lo que queda va en el orden de la
   >   revision.
   >
   > Tercera nota del 4 dic 2026: **teorema 68: la transicion entera,
   > especificada sin estructuras de datos**
   >
   > - Responde a lo que quedaba de nuestro lado del HALLAZGO 1. La
   >   especificacion sin estructuras de datos estaba para
   >   `process_attestations` (teoremas 62 y 65); faltaba para la
   >   transicion entera.
   > - `TRA.TransicionA`: todo lo que `state_transition` puede devolver y el
   >   estado que deja, acepte o rechace. El slot, la raiz que se guarda en
   >   el header, el header (`HeaderHaceA`), las attestations (`ABS.HaceA`)
   >   y el chequeo de la raiz del estado, en el orden del codigo.
   > - No nombra el mapa de votos, ni el `HashMap`, ni funciones del crate.
   >   Para eso la ventana que deja el header se dice como lista
   >   (`ventanaTras`) y no nombrando `extend_to_slot`; `extiende_pura`
   >   prueba que es lo mismo, juntando los teoremas 9 y 11.
   > - Hizo falta lo que no estaba: que devuelven `process_block` y
   >   `state_transition` en TODAS sus ramas. Lo que habia
   >   (`MOD.state_transition_acepta`) era solo la que acepta. Y la
   >   comparacion por distinto de dos raices, exacta.
   > - `state_transition_transicionA`: el crate la cumple y determina un
   >   unico resultado y un unico estado. Hipotesis: `usize` de 64 bits y
   >   raices pendientes sin repetir; la version `_alcanzable` no pide lo
   >   segundo. Las dos unicidades no piden nada y dependen solo de los
   >   tres axiomas de Lean.
   > - Nueve resultados, namespace `TRA`. El Rust no cambio: no se volvio a
   >   correr la comparacion diferencial.
   > - Build: `Build completed successfully (1758 jobs).` 311 resultados,
   >   16 axiomas, ninguno nuevo. `ProofObligations.lean` 24542 lineas.
   > - Controles negativos, diez, todos fallan; el positivo pasa.
   > - Lo que NO esta: que el Rust de produccion la cumpla (no esta en
   >   Lean). Y la especificacion sigue el codigo rama por rama: no esta
   >   comparada con el modelo de leanSpec.
   > - La primera corrida del borrador cerro casi entera; lo unico que hubo
   >   que rehacer fue la unicidad del header, donde un `exact` con `by`
   >   adentro de un `first` dejaba pasar el error en vez de probar la
   >   alternativa siguiente.
   >
   > Cuarta nota del 4 dic 2026: **`verificar.sh` sobre un clon limpio**
   >
   > - La respuesta decia que desde el 2 dic no se corria sobre un clon
   >   limpio. Se corrio: clon nuevo de lo publicado, commit `240d368`, y
   >   `bash verificar.sh` adentro del contenedor.
   > - 19 tests de Rust. `Build completed successfully (1759 jobs).` (uno
   >   mas que en la carpeta de trabajo, como toda primera vez). 311
   >   resultados, 16 axiomas, ninguno fuera de lo esperado. Salida 0.
   > - El clon queda sin cambios en lo versionado.
   >
   > Quinta nota del 4 dic 2026: **teorema 69: el bloque rechazado deja de
   > contar cada dato contra los anteriores**
   >
   > - Era lo que quedaba de costo del hallazgo 2 de la revision: las
   >   8.386.560 comparaciones de un bloque con 4096 datos distintos, que
   >   se rechaza.
   > - `contar_datos_distintos` ahora tiene dos caminos. `pasa_el_tope`
   >   corta apenas los distintos pasan de ocho. Si no pasan, cuenta
   >   `contar_buscando`, el lazo de antes. Si pasan: `ordenar_datos`
   >   (mezcla, por el contenido del dato), `orden_de_datos_valido` y
   >   `contar_corridas`. Si el chequeo dice que no, `contar_buscando`.
   > - Medido, tres corridas: 14,5 ms -> 8,0 ms; ethlambda 7,8. Los bloques
   >   validos, igual que antes.
   > - `DAT.contar_datos_exacta` y `DAT.contar_datos_cualquiera`: los mismos
   >   enunciados, vueltos a demostrar sobre la funcion nueva. Nada de lo
   >   que se apoya en ellos cambio de enunciado.
   > - No se demuestra que el ordenamiento ordena: se usa lo que el chequeo
   >   comprueba. `DatoAntes` (transitivo, y nada va antes que si mismo) es
   >   un paso de la prueba y no aparece en ningun enunciado final.
   > - Nueve resultados, namespaces `NP6` y `DAT`. Un test nuevo: 20 tests.
   >   Comparacion diferencial: 29 passed.
   > - Build: `Build completed successfully (1758 jobs).` 320 resultados,
   >   16 axiomas, ninguno nuevo. `ProofObligations.lean` 25753 lineas.
   > - Controles negativos, nueve, todos fallan; el positivo pasa.
   > - No se corrio `verificar.sh` sobre un clon limpio con esto.
   > - Como se trabajo: el borrador se compilo contra el build viejo, con
   >   las definiciones nuevas pegadas adentro del borrador. Asi cada
   >   intento costo dos minutos y no un build entero. Cerro en cinco.
   > - Un tropiezo: `fun h => by cases h, ?_` adentro de un constructor
   >   anonimo. `cases` se come la coma. Va entre parentesis.
   >
   > Nota del 10 dic 2026: **`verificar.sh` sobre un clon limpio, con el
   > teorema 69**
   >
   > - Faltaba desde la quinta nota del 4 dic. Clon nuevo de lo publicado,
   >   commit `b17bde9`, y `bash verificar.sh` adentro del contenedor.
   > - 20 tests de Rust. `Build completed successfully (1759 jobs).` 320
   >   resultados, 16 axiomas, ninguno fuera de lo esperado. Salida 0.
   > - El clon queda sin cambios en lo versionado.
   > - Un primer intento se corto a mitad del build y no dejo registro; se
   >   corrio de nuevo entero.
   >
   > Segunda nota del 10 dic 2026: **los casos de la comparacion, por la
   > especificacion en Python y por el modelo en Lean**
   >
   > - No responde a la revision: salio de una pregunta de ethlambda sobre
   >   que mas hacer con Lean. La idea: Lean se ejecuta, asi que el modelo
   >   de `formal-leanSpec` puede correr los casos de la comparacion. Y
   >   antes de apoyarse mas en ese modelo, correr tambien el Python del
   >   que es traduccion.
   > - `mini-stf-diferencial/src/volcar.rs`: con `VOLCAR_CASOS` cada caso
   >   que pasa por `comparar` va a un archivo de texto. 26.144 casos (mas
   >   que las 16.009 transiciones: entran tambien las llamadas que los
   >   tests hacen para llegar a un estado). Dos no se vuelcan, por tamano.
   > - `teoremas/Oraculo.lean`: un programa, sin teoremas. Lee los casos y
   >   corre `State.transition` del modelo con `lake env lean --run`, sin
   >   compilar un ejecutable: dos minutos. `oraculo.sh` lo llama. No entra
   >   en `regenerar.sh` ni en `verificar.sh`.
   > - El modelo corre sin hashes: no los calcula. Lo que parecia la traba
   >   no lo fue.
   > - `mini-stf-diferencial/python.sh` y `python/correr_spec.py`: leanSpec
   >   en `cce7955` (30 jul 2026, la fecha del modelo). Otra imagen, con
   >   Python 3.12 y `uv`.
   > - Dos tropiezos con el Python. La biblioteca de firmas se baja de git
   >   y pide Rust: se la reemplaza por un modulo vacio, la transicion no
   >   la llama. Y las claves de validador son de 52 bytes en leanSpec y de
   >   32 en ethlambda `35c074b`: con un `Validator` de 32 las raices del
   >   estado dan iguales.
   > - ethlambda contra el Python: 16.089 aceptados con la misma raiz del
   >   estado, 9.967 rechazos con el mismo motivo, 87 distintos (el empate
   >   de slots, en estados rotos a proposito) y 1 por el tope del
   >   historial.
   > - El modelo contra el Python: 16.048 aceptados con el mismo estado y
   >   41 con otro.
   > - HALLAZGO: esos 41 traen una raiz pendiente repetida en el estado de
   >   entrada. El Python arma un dict y la deja una vez;
   >   `unpackJustifications` del modelo arma una lista y la deja dos. El
   >   modelo no es fiel al Python ahi. No pasa en un estado alcanzable, y
   >   `MOD.transicion_modelo` ya pide raices sin repetir.
   > - El modelo contra ethlambda: los mismos 16.048, y 128 distintos,
   >   todos fuera de las hipotesis del teorema.
   > - En estados alcanzables, ninguna diferencia entre los tres.
   > - Un error mio sirvio de control: el Python escribia mal los bits
   >   (iteraba el contenedor y no su `.data`) y saltaron los 16.089.
   > - De paso: leanSpec se archivo el 29 nov 2026 y apunta a
   >   `ethereum/EthLib`, en Lean 4. Al 10 dic no trae la transicion de
   >   Lean Ethereum.
   >
   > Tercera nota del 10 dic 2026: **el ejemplo minimo de la raiz pendiente
   > repetida, con un solo comando.** Para que la diferencia entre el modelo
   > en Lean y el Python la pueda comprobar otro sin correr la comparacion.
   >
   > - `../mini-stf-diferencial/raiz-repetida/reproducir.sh` baja leanSpec
   >   (`cce7955`), formal-leanSpec (`ba72845`) y el compilador que fija el
   >   modelo (Lean 4.29.1), y corre el mismo ejemplo por los dos. No usa
   >   `mini-stf` ni ethlambda. El repositorio se monta de solo lectura.
   > - El ejemplo: un validador, la misma raiz pendiente dos veces, votos
   >   `[true, false]`, ninguna attestation. El Python deja 1 raiz con
   >   `[false]`; el modelo deja 2 con `[true, true]`.
   > - Con el volumen vacio: 109 segundos, salida 0. La segunda vez, 2.
   > - Control: con la raiz una sola vez del lado de Lean, los dos dan
   >   `raices=1 votos=[false]` y el script sale con 1.
   > - `python.sh` tiene ahora `SOLO_PREPARAR=1`, que deja listo el Python y
   >   no corre los casos. Se volvio a correr entero: diferencias no
   >   esperadas 0.
   > - Se busco si estaba reportado: en los 76 issues y PRs de Nyx, en sus
   >   ramas y documentos, y en los issues del Python. No esta. El modelo no
   >   cambia desde el 30 jul 2026.
   > - Otras traducciones del Python a Lean: no se encontro ninguna de
   >   terceros. `lean4-client-proto`, tambien de Nyx y anterior, arma el
   >   mapa de votos de la misma manera; no se ejecuto.
   > - `../mini-stf-diferencial/INFORME_MODELO_LEAN.md`: el informe de esta
   >   comparacion para ethlambda, en un solo documento. Resume el README
   >   de esa carpeta; no agrega resultados.
   >
   > Cuarta nota del 10 dic 2026: **lo de mantenimiento que pedia la revision
   > y faltaba: el digest de Docker, los hashes de las herramientas y el
   > chequeo automatico de los siete archivos copiados.** Antes, `verificar.sh`
   > sobre el arbol de trabajo, que no se habia vuelto a correr desde que
   > `teoremas/` tiene `Oraculo.lean`: salida 0, 20 tests, 1758 jobs, 320
   > resultados, 16 axiomas.
   >
   > - `Dockerfile`: `FROM ubuntu:24.04@sha256:73b99939...`. Es
   >   `noble-20261110`. Se identifico comparando la primera capa de la
   >   imagen `hax-lean` (construida el 12 nov) contra las versiones
   >   fechadas de Ubuntu: la etiqueta `24.04` ya se movio dos veces desde
   >   entonces.
   > - `herramientas-esperadas.txt`: SHA-256 de `charon`, `charon-driver` y
   >   `aeneas`, y de la copia de Charon que trae Aeneas. `regenerar.sh`,
   >   paso 1b, corta si no son esos; con `--strict`, tambien si un renglon
   >   esta mal escrito. Probado aparte: bien 0; un hash alterado, un
   >   archivo que falta y un renglon mal formado, 1 los tres.
   > - Reconstruccion desde cero con la base fijada, bajo otro nombre de
   >   imagen: construye. Trae Rust 1.100.1 y elan 4.5.0 (la original, 1.100.0
   >   y 4.2.4): eso no esta fijado. `verificar.sh` con esa imagen y sin el
   >   volumen de hax, o sea con el Charon y el Aeneas bajados hoy: salida 0,
   >   el paso 1b pasa, 1758 jobs, 320 resultados, 16 axiomas. El build de
   >   Lean no recompilo nada: la extraccion salio igual. No es un build de
   >   Lean desde cero con la imagen nueva; ese se hizo el mismo dia sobre
   >   el clon limpio, con la imagen original.
   > - `chequear-copia.sh` + `copia-esperada.txt`: baja los siete archivos de
   >   ethlambda en `35c074b` y en `main`, y sale con 0 solo si cada uno esta
   >   igual o tiene un cambio anotado como revisado. Contra `main` en
   >   `1ef0c62`: seis iguales. `primitives.rs` cambio otra vez desde el 27
   >   nov (los tres escritores en hexadecimal de `H256`, y un test); la
   >   definicion de `H256` es la misma. Tres controles: sin las lineas
   >   `revisado` sale con 1, con un hash fijado alterado sale con 1, con
   >   una rama que no existe sale con 2.
   > - No entra en `verificar.sh`: necesita red y depende de lo que haga
   >   ethlambda en su rama.
   > - De la lista de mantenimiento queda partir `ProofObligations.lean`.
   >
   > Nota del 11 dic 2026: **un solo comando para comprobar todo lo que se
   > entrega.** ethlambda pidio algo automatizado que pudieran ejecutar. Hasta
   > aca cada comprobacion era un comando de Docker distinto, con sus
   > volumenes, y la imagen habia que armarla antes.
   >
   > - `../ejecutar-todo.sh`, afuera del contenedor. Siete pasos en orden:
   >   `imagen`, `verificar`, `diferencial`, `python`, `modelo`, `ejemplo`,
   >   `copia`. Pide Docker y red. No agrega chequeos: cada paso es un comando
   >   que ya estaba y el script mira su codigo de salida. La salida de cada
   >   paso va a `salida/<paso>.log` y el resumen a `salida/resumen.txt`.
   > - Si un paso falla, los que dependen de el quedan `SALTEADO` y los demas
   >   se corren. Sale con 0 solo si todos dieron bien; con 2 si se pide un
   >   paso que no existe.
   > - En el arbol de trabajo, con todo ya bajado: siete en `ok`, salida 0,
   >   unos siete minutos.
   > - Con Docker fallando a proposito (`DOCKER=false`): `imagen` y `ejemplo`
   >   en `FALLO`, los otros cinco `SALTEADO`, salida 1.
   > - Desde cero, sobre un clon limpio de `9d978ef` y con volumenes nuevos
   >   (`VOLUMENES=cero-`): siete en `ok`, salida 0. `verificar` 29 min 4 s
   >   (20 tests, 1759 jobs, 320 resultados, 16 axiomas); `diferencial` 11
   >   min 12 s (29 passed, 6 ignored); `python` 33 s; `modelo` 2 min 42 s;
   >   `ejemplo` 1 min 56 s; `copia` 6 s. En total 45 minutos y medio. El
   >   clon queda sin cambios en lo versionado.
   > - Esa corrida uso la imagen que ya estaba. La imagen se habia
   >   reconstruido desde cero el dia anterior, en unos ocho minutos.
   > - Disco de la corrida desde cero: 16,7 GB en volumenes de Docker, 5,4 GB
   >   de imagen, 8,2 GB en el clon (7,8 son `proofs/`, casi todo Mathlib).
   > - Para hacerle lugar hubo que vaciar la cache de construccion de Docker.
   > - No probado: otra maquina. En Linux lo que el contenedor escribe en el
   >   clon queda a nombre de root.
   > - Sigue sin haber CI. Esto es lo que una CI correria.
   >
   > Segunda nota del 11 dic 2026: **la imagen con todo adentro.** ethlambda
   > pidio un paquete que se ejecute solo. Se eligio una imagen de Docker.
   >
   > - `../Dockerfile.paquete`: parte de `hax-lean`, suma uv 0.9.30 y Python
   >   3.12.12 (los instala uv; Ubuntu 24.04 no trae `python`), copia
   >   `tooling/hax-lean` a `/hax` y deja `ejecutar-todo.sh` como entrada.
   >   `../armar-paquete.sh` la construye; arma `hax-lean` antes si falta.
   > - `../.dockerignore`: `proofs`, `target`, `salida` y `.lake` no entran.
   >   Adentro, `/hax` pesa 3 MB.
   > - `ejecutar-todo.sh` con `DENTRO=1` corre cada paso ahi mismo. Si un
   >   paso falla muestra las ultimas 40 lineas de su log, porque el log se
   >   va con el contenedor.
   > - La imagen pesa 5,57 GB; `hax-lean`, 5,42.
   > - `docker run --rm --platform linux/amd64 mini-stf-todo`, recien
   >   armada, sin volumenes: siete en `ok`, salida 0. `verificar` 15 min 6 s
   >   (20 tests, 1759 jobs, 320 resultados, 16 axiomas); `diferencial` 8 min
   >   32 s; `python` 27 s; `modelo` 2 min 29 s; `ejemplo` 1 min 54 s;
   >   `copia` 6 s. En total 28 minutos y medio.
   > - Tardo menos que la corrida desde cero de la manana (45 min). No se
   >   midio por que; lo que cambia es que no hay volumenes ni carpeta
   >   montada, y la red.
   > - Despues del cambio, afuera: `bash ejecutar-todo.sh imagen copia` da
   >   `ok` y salida 0. La corrida completa de afuera no se repitio.
   > - No se metio adentro lo que se baja de terceros: daria unos 30 GB.
   > - No esta publicada en ningun registro. No probada en otra maquina.
   >
   > Tercera nota del 11 dic 2026: **el comando cuenta lo que hace.** El
   > autor corrio la imagen desde un clon nuevo (siete en `ok`, 27 minutos
   > y medio) y objeto que no se veia nada: no servia para mostrarlo andar.
   >
   > - `ejecutar-todo.sh` dice al empezar cuantos pasos son; antes de cada
   >   paso, que hace, para que y cuanto tarda (`explicar`); mientras corre
   >   muestra lo principal de su salida (`mostrar`): titulos de etapa,
   >   tests uno por uno, avance del build, tablas de resultados, y de lo
   >   repetitivo un renglon cada tanto. Cada dos minutos avisa que sigue
   >   (`latido`). `VERBOSO=1` muestra todo sin filtrar.
   > - No cambia que se chequea: el codigo de salida de cada paso se toma
   >   igual, ahora de `PIPESTATUS`, y el log entero sigue en `salida/`.
   > - Afuera, `imagen copia python`: `ok`, salida 0.
   > - La imagen rearmada y corrida entera, sin volumenes: siete en `ok`,
   >   salida 0, 376 renglones en pantalla. `verificar` 13 min 14 s;
   >   `diferencial` 8 min 1 s; `python` 23 s; `modelo` 2 min 32 s;
   >   `ejemplo` 1 min 16 s; `copia` 5 s.
   > - El tramo mas largo sin novedades: compilar `ProofObligations`, 368 s.
   > - Con Docker fallando a proposito: `FALLO`, `SALTEADO`, salida 1. Ahi
   >   aparecio que `latido` dejaba vivo su `sleep` y demoraba a quien leia
   >   de un pipe; ahora se lo lleva al cortarlo. `VERBOSO=1` con `copia`:
   >   muestra todo. Despues de ese arreglo la imagen se rearmo y se corrio
   >   solo con `copia`; la corrida entera es la de antes del arreglo.
   >
   > Cuarta nota del 11 dic 2026: **el mapa de lo que se ejecuta.** No habia
   > un documento que dijera, para quien corre la imagen, que codigo hay
   > detras de cada paso. `../QUE-SE-EJECUTA.md`: por cada uno de los siete
   > pasos, el script que lo lanza, los archivos que ejecuta con sus lineas,
   > y lo que se baja de otros repositorios. Enlazado desde `../README.md`.
   > Las lineas de cada archivo son las de `wc -l` de hoy; los enlaces se
   > comprobaron contra el arbol.
   >
   > Nota del 13 dic 2026: **ethlambda lo corrio en otra maquina, y lo que
   > cambia de su lado.** Devolvieron un reporte fechado ese dia.
   >
   > - Corrieron la imagen `mini-stf-todo` con el commit `73174d9`, en otra
   >   arquitectura y con el contenedor emulado: siete pasos en `ok`, salida
   >   0, 20 tests, 1759 jobs, 320 resultados, 16 axiomas, 29 passed, y cero
   >   diferencias no esperadas contra el Python y contra el modelo en Lean.
   >   Es la primera corrida fuera de la maquina donde se armo.
   > - La primera vez `diferencial` se les cayo compilando RocksDB:
   >   `c++: fatal error: Killed signal terminated program cc1plus`. Memoria,
   >   no un test. Paso con `CARGO_BUILD_JOBS=1`.
   > - Por eso: `ejecutar-todo.sh` le pasa `CARGO_BUILD_JOBS` a los
   >   contenedores de `verificar` y `diferencial` si viene puesta (adentro
   >   de la imagen ya se heredaba), y si el log de un paso que fallo trae
   >   `Killed signal` o `signal: 9` muestra una pista con esa salida.
   >   Probado: `CARGO_BUILD_JOBS=1 bash ejecutar-todo.sh diferencial`, `ok`,
   >   29 passed. La pista no se vio disparar en una corrida real: se
   >   comprobo el patron contra el renglon de su reporte.
   > - Reprodujeron el ejemplo de la raiz pendiente repetida. No abrieron el
   >   issue en Nyx: lo dejan a acordar.
   > - Informan que implementaron en ethlambda, en una copia local y sin
   >   commit, las seis mejoras que `RESPUESTA_REVISION.md` deja de su lado:
   >   el empate de slots con `>` estricto (los 87 casos), el anclaje del
   >   primer bloque con `slot = 0`, las validaciones antes de tocar los
   >   checkpoints, aritmetica chequeada, conversiones a `usize` explicitas,
   >   y 19 tests portados a su crate. No lo vimos: es lo que dice el reporte.
   > - Lo que piden de este lado, y que depende de que publiquen ese commit:
   >   portar las correcciones a `mini-stf`, actualizar `copia-esperada.txt`
   >   y lo documentado de los 87 empates, y repetir todo contra el commit
   >   nuevo. Vuelven a sugerir CI.
   > - Hasta entonces todo lo de este paquete sigue contra `35c074b`.
   >
   > Nota del 14 dic 2026: **`ProofObligations.lean`, partido en modulos.**
   > Era lo ultimo de mantenimiento de la revision: separarlo "en modulos
   > por dominio". Tenia 25.753 lineas.
   >
   > - Como estaba: 52 secciones, una por teorema o grupo, cada una con sus
   >   namespaces; fuera de los namespaces, solo cuatro `open` al principio
   >   y los `#print axioms` al final. Ningun `private`, y todos los
   >   atributos (`spec`, `simp`) son `local` a su namespace, salvo una
   >   instancia en `ORD`. No habia nada que un corte de archivo rompiera.
   > - Que secciones usa cada seccion se calculo buscando referencias
   >   calificadas (`NP6.`), `open` de otro namespace y los once nombres
   >   sin namespace.
   > - Primer corte: 51 modulos, uno por seccion. Compilo a la primera,
   >   1809 jobs, 320 resultados. Pero tardo 22 minutos contra unos 7 del
   >   archivo entero: en el arbol de trabajo cada modulo gasta unos 21 s
   >   en cargar las bibliotecas antes de empezar.
   > - Segundo corte, el que quedo: 13 modulos por tema, en
   >   `teoremas/ProofObligations/`. `Base` 102, `Checkpoints` 2536,
   >   `Ventana` 2657, `TerminacionPiezas` 1227, `MapaDeVotos` 1200,
   >   `Terminacion` 3383, `Genesis` 925, `Ordenamiento` 679, `Raices`
   >   1457, `Exactas` 5560, `Lazo` 3539, `Especificacion` 1308,
   >   `OrdenamientoPorMezcla` 1141. Son 25.714 lineas. El archivo
   >   `ProofObligations.lean` queda como indice, 280 lineas: importa los
   >   trece y trae los 246 `#print axioms` en el orden de antes.
   > - No son siete temas limpios porque las secciones dependen unas de
   >   otras por etapas: `Terminacion` necesita `MapaDeVotos`, que necesita
   >   `TerminacionPiezas`. Juntarlas arma un ciclo.
   > - Dentro de cada modulo las secciones van en el orden de antes. Se
   >   movieron dos de lugar entre modulos, sin tocarlas: `GZ` (teorema 64)
   >   a `Genesis` y `MZ` (teorema 67) a su propio modulo.
   > - Que no se perdio nada: cada renglon del archivo original, fuera de
   >   la cabecera y los `#print`, esta en algun modulo; el unico bloque
   >   que cambio de lugar es el comentario que encabeza los `#print`.
   > - `regenerar.sh` copia la carpeta (la borra antes, para no dejar un
   >   modulo viejo). `chequear-axiomas.sh` mira tambien los modulos para
   >   contar `#print axioms`, para los nombres tapados y para las
   >   declaraciones `axiom` y `opaque`.
   > - En el arbol de trabajo, 13 modulos desde cero: 660 s, 1771 jobs,
   >   320 resultados. `verificar.sh`: chequeo de axiomas en `ok` contra
   >   `axiomas-esperados.txt` sin tocarlo, o sea los mismos 320 resultados
   >   con las mismas dependencias y los mismos 16 axiomas.
   > - Controles del chequeo, sobre una copia: un `axiom` agregado en un
   >   modulo, falla; un `def stf.truco` en un modulo, falla; un `#print
   >   axioms` de mas en un modulo, falla.
   > - El enunciado roto a mano de la propuesta, ahora en
   >   `ProofObligations/Checkpoints.lean`: `Type mismatch`, build en error;
   >   `verificar.sh` lo restaura y vuelve a `ok`.
   > - La imagen rearmada y corrida entera, sin volumenes: siete pasos en
   >   `ok`, salida 0, 27 minutos. `verificar` 14 min 25 s, 1772 jobs (uno
   >   mas, como siempre en un arbol limpio). Antes del corte daba entre 13
   >   y 14 minutos: adentro de la imagen cada modulo carga en unos 3 s y
   >   no en 21. El modulo mas largo, `Terminacion`, 115 s; antes el
   >   archivo entero eran 368 s sin mostrar nada.
   > - De la lista de mantenimiento de la revision no queda nada de nuestro
   >   lado, salvo la CI, que es una decision.
   >
   > Nota del 14 dic 2026: **teorema 70, el mapa de votos con raices
   > pendientes repetidas.** Era lo unico del punto 2 de la revision que
   > quedaba de nuestro lado: "gana la ultima aparicion" lo cubrian un test
   > y la comparacion ejecutada, sin enunciado.
   >
   > - El enunciado es `REP.construir_mapa_ultima`, en un modulo nuevo,
   >   `teoremas/ProofObligations/RaicesRepetidas.lean` (615 lineas). Para
   >   cualquier estado, sin hipotesis: el mapa no repite claves, sus claves
   >   son las raices pendientes, y los votos de cada raiz son el segmento
   >   de la posicion `i` tal que ninguna posterior tiene esa raiz.
   > - Es `SEG.construir_mapa_entradas` (teorema 66) sin la hipotesis de que
   >   las raices no se repiten. `REP.entradas_de_ultima` dice que sin
   >   repetidas los dos enunciados son el mismo.
   > - Por que camino pasa: con una raiz repetida `raices_en_orden` dice que
   >   no, y por el teorema 67 corre `construir_mapa_desde_orden` sobre lo
   >   que devuelve `ordenar_indices`. El camino que busca no hace falta
   >   mirarlo: el 67 ya dice que no corre.
   > - Lo que se usa del ordenamiento es `MZ.Antes`: por raiz y, a igual
   >   raiz, por indice. `NP6.OrdenBien`, lo que comprueba `orden_valido`,
   >   no alcanza: no dice nada del indice a igual raiz.
   > - `MV.poner_al_final_formas_spec` tampoco alcanzaba: del reemplazo solo
   >   decia que cada lista de votos era una de antes o la nueva. Hay una
   >   exacta, `REP.poner_al_final_exacta_spec`: si la ultima clave es la
   >   que llega, los valores son los de antes con la ultima posicion
   >   cambiada (`List.set`).
   > - El invariante del lazo (`REP.Inv`) no da una forma cerrada del mapa.
   >   Dice: claves en orden estrictamente creciente; la ultima clave es la
   >   raiz de la vuelta anterior; estan todas las raices que pasaron; y los
   >   votos de cada clave son el segmento de la ultima vuelta en la que esa
   >   raiz aparecio. Los dos pasos (agregar, reemplazar) estan demostrados
   >   aparte, sin Rust: `inv_agrega`, `inv_reemplaza`.
   > - De "ultima vuelta" a "ultima posicion en el estado": si la posicion
   >   `i` del estado sale en una vuelta anterior a la que quedo, `Antes`
   >   dice que la que quedo tiene indice mayor, y eso contradice que `i`
   >   era la ultima.
   > - Cinco resultados con `#print axioms`, los cinco solo con los tres
   >   axiomas de Lean. `axiomas-esperados.txt` se rehizo con `--fijar`: el
   >   diff son esos cinco renglones y la cuenta, de 320 a 325. Los 16
   >   axiomas son los mismos.
   > - Controles negativos, tres, cambiando el enunciado en la copia de
   >   `proofs/` y compilando el modulo solo. Que gana la primera aparicion:
   >   `Application type mismatch`. Que `poner_al_final` no cambia los votos
   >   cuando la raiz es la ultima clave: falla la exacta. Con el orden solo
   >   por raiz, sin el indice: `Type mismatch`. Restaurado, compila.
   > - `verificar.sh`: 20 tests, 1772 jobs, 325 resultados, 16 axiomas.
   > - La imagen rearmada y corrida entera, sin volumenes: siete pasos en
   >   `ok`, salida 0, 28 minutos; `verificar` con 1773 jobs.
   > - No se toco el Rust: no hay que recorrer la comparacion ni recontar
   >   las tablas de `src/`.
   > - No dice nada del `.collect()` del original: eso es lectura de su
   >   codigo y la comparacion ejecutada. Y ningun estado alcanzable tiene
   >   raices repetidas (teorema 63), asi que habla de estados que la STF no
   >   escribe.
   >
   > Segunda nota del 14 dic 2026: **el parche de ethlambda, portado.**
   > Mandaron el parche como archivo (base `db13562` de su `main`) y no lo
   > van a publicar como commit. Se porto a `src/`, se rehicieron las
   > demostraciones y el parche quedo copiado, sin tocar, en
   > `../mini-stf-diferencial/parche/`.
   >
   > - Que cambia en el Rust, del lado de ellos y ahora del nuestro:
   >   - el empate de slots: `target.slot > latest_justified.slot`,
   >     estricto, como la especificacion. Un voto al slot del justificado
   >     ya no le cambia la raiz;
   >   - el primer bloque ancla los dos checkpoints con `slot = 0`, no solo
   >     la raiz;
   >   - `process_block_header` chequea el hueco (`SlotGapTooLarge`) y que
   >     la ventana entre ANTES de tocar el estado: un header rechazado deja
   >     el estado como estaba, siempre;
   >   - `extend_to_slot` y `set_justified` devuelven `Result`: donde
   >     entraban en panico ahora sale `JustifiedSlotOutOfRange`;
   >   - sumas chequeadas (`checked_add`) y conversiones a `usize`
   >     explicitas (`a_usize`), sin `as`.
   > - Los 14 modulos, el indice y `ContraLeanSpec.lean` compilan. Hubo que
   >   rehacer demostraciones en 11 de los 14.
   > - Enunciados que cambiaron, lo que importa para quien los lea:
   >   - `ST-3` y `ST-6` sobre la transicion entera llevan una hipotesis
   >     nueva, `EnGenesisEnCero`: con el header en el slot 0 los dos
   >     checkpoints estan en el slot 0. Sin ella son falsas ahora: el
   >     anclaje pone `slot = 0`, y si un checkpoint estaba mas adelante,
   >     retrocede. Es la misma condicion que `MOD.AnclaBien`, que vale en
   >     todo estado alcanzable (`MOD.alcanzable_ancla`);
   >   - `NP.set_justified_panico` paso a `NP.set_justified_rechaza`: donde
   >     `is_slot_justified` da error, `set_justified` da error y no toca la
   >     lista. Nuevos `NP.set_justified_devuelve` (devuelve siempre) y
   >     `VC.extend_to_slot_error` (si da error, la lista queda igual);
   >   - `HDR.process_block_header_rechaza`: un header rechazado deja el
   >     estado igual, sin excepcion. Antes habia una: `SlotGapTooLarge` en
   >     el genesis dejaba los checkpoints anclados;
   >   - `HDR.process_block_header_acepta_iff`: una septima condicion, que
   >     la ventana entre. Y una rama de rechazo nueva en la descripcion
   >     exacta. `TRA.extiende_no_cabe` y `TRA.extiende_cabe` dicen cuando:
   >     si y solo si harian falta mas bits de los que tiene y mas de
   >     262144;
   >   - `FIN.try_finalize_exacta` y las tres que salen de ella piden
   >     `source.slot < target.slot`;
   >   - `EX.Coincide` ya no necesita `usize` de 64 bits;
   >   - contra el modelo: el anclaje ahora es el mismo de los dos lados
   >     (`slot = 0`), y la regla del empate tambien. Las hipotesis
   >     `hancla` y `hempate` de esos teoremas siguen puestas: no se
   >     revisaron para sacarlas.
   > - `ST-7` no se toco: sigue pidiendo `EnElHistorial`. Con la comparacion
   >   estricta esa hipotesis ya no haria falta para el justificado. No esta
   >   hecho.
   > - Axiomas: 329 resultados (4 nuevos), 15 axiomas (eran 16). No hay
   >   ninguno de otra clase: cambian los `_native.decide` de Aeneas, que
   >   llevan el nombre de la funcion donde aparece la constante. Se fueron
   >   los de `extend_to_slot` y `set_justified`, entro uno de
   >   `shift_window`, y el de `process_block_header` cambio de numero.
   >   `axiomas-esperados.txt` rehecho con `--fijar` y `axiomas.txt` con
   >   `axiomas.py`.
   > - Los tests: se sumaron diez de los que trae el parche (nueve en
   >   `stf.rs`, uno en `justified_slots_ops.rs`). Los otros nueve son
   >   versiones de los que ya estaban aca. Quedan 30.
   > - La comparacion ejecutada: `ethlambda-con-parche.sh` baja `db13562`,
   >   controla el SHA-256 del parche, lo aplica y controla el de los dos
   >   archivos que cambia. `Cargo.toml` lee de ahi. 39 passed, las mismas
   >   16.009 transiciones, sin diferencias. Dos tests se reescribieron
   >   porque pedian el comportamiento viejo: `estados_mal_formados` exigia
   >   al menos 10 cambios de raiz en empate y ahora exige cero;
   >   `ventana_de_slots_justificados` exigia panicos y ahora exige el mismo
   >   error y ningun panico (14.414 pedidos que no caben sobre 80.000
   >   operaciones).
   > - Contra el Python: 16.176 aceptados con la misma raiz (eran 16.089) y
   >   9.967 rechazos con el mismo motivo. Los 87 del empate desaparecieron.
   >   El modelo en Lean contra el Python: 16.132 iguales y 44 distintos, por
   >   la raiz pendiente repetida (eran 41: tres de los 87 la traen tambien).
   > - `copia-esperada.txt` y `chequear-copia.sh` pasan a `db13562`, con el
   >   hash de los dos archivos ya con el parche.
   > - `ejecutar-todo.sh`, los siete pasos en `ok`: 30 tests, 1772 jobs, 329
   >   resultados, 15 axiomas; 39 passed. Corrida sobre volumenes ya armados,
   >   no de cero.
   > - `medir.sh` no armaba ethlambda con el parche: en un clon limpio
   >   fallaba. Corregido, y medido de nuevo: 6 passed, la misma relacion de
   >   tiempos salvo ocho justificaciones lejanas (35,4 contra 47,5 ms).
   > - `PROPUESTA.md`, `PROPOSAL.md` y `RESPUESTA_REVISION.md` al dia con todo
   >   esto.
   > - Lo que queda: sacar las hipotesis que el parche volvio innecesarias
   >   (`EnElHistorial` en `ST-7`; `hempate` y `hancla` en el puente).
   >
   > Nota del 15 dic 2026: **la corrida desde cero, con el parche**.
   >
   > - Clon limpio de `7dbc2b8` bajado de GitHub, volumenes nuevos y la
   >   imagen armada sin reutilizar nada. `ejecutar-todo.sh`: siete pasos en
   >   `ok`, salida 0, 51 minutos.
   > - `imagen` 7 min 14 s; `verificar` 34 min 21 s; `diferencial` 4 min
   >   50 s; `python` 27 s; `modelo` 2 min 56 s; `ejemplo` 1 min 14 s;
   >   `copia` 6 s.
   > - 30 tests, 1773 jobs (uno mas, como siempre en un arbol limpio), 329
   >   resultados, 15 axiomas; 39 passed. `axiomas.txt` sale identico al
   >   publicado.
   >
   > Segunda nota del 15 dic 2026: **las hipotesis que el parche volvio
   > innecesarias, sacadas**. Solo Lean; el Rust no se toco.
   >
   > - `ST-7` (teorema 7): ya no pide `EnElHistorial`. Queda `hnz`, que es
   >   la del catalogo. Que `EnElHistorial` se conserva sigue en la
   >   conclusion, como implicacion.
   > - El puente: se fueron `hempate` (teoremas 50 y 52) y `hancla`
   >   (teoremas 58 y 59). Con `hempate` se fue tambien `JB.JustBien`, que
   >   solo servia para descartar el empate. Quedan `usize` de 64 bits, la
   >   cota de `2^62` y las raices pendientes sin repetir.
   >   `transicion_modelo_desde_genesis` dice ahora lo mismo que
   >   `transicion_modelo_alcanzable`.
   > - `process_block_header` no entra en panico (teorema 15): ya no pide un
   >   hash por slot en el historial. No salio solo: la prueba usaba
   >   `extend_to_slot_total_spec`, que pide que el slot no este a mas de
   >   262144 del finalizado, y eso salia del historial alineado. Hizo falta
   >   un lema nuevo, `NP.extend_to_slot_siempre`: `extend_to_slot` devuelve
   >   siempre, porque si la ventana no cabe da un error.
   > - `try_finalize` no entra en panico (teorema 18): ya no pide
   >   `source.slot < target.slot`.
   > - Donde NO se pudo sacar: `FIN.try_finalize_finaliza` y
   >   `FIN.try_finalize_raices` siguen pidiendo `source.slot <
   >   target.slot`. Con `source.slot` en el maximo de un `u64` la suma
   >   chequeada desborda y el codigo no finaliza, aunque `Finaliza` se
   >   cumpla. En `FIN.try_finalize_exacta` esa condicion quedo solo en la
   >   parte que la usa.
   > - `JustBien`, `AnclaBien` y `sin_empate` siguen demostrados, como
   >   propiedades de los estados alcanzables. `AnclaBien` ademas es la
   >   condicion que piden `ST-3` y `ST-6`.
   > - Los 329 resultados dependen de los mismos axiomas que antes, uno por
   >   uno: `axiomas-esperados.txt` no cambio.
   > - `ejecutar-todo.sh`, los siete pasos en `ok`: 30 tests, 1772 jobs, 329
   >   resultados, 15 axiomas; 39 passed. Corrida sobre volumenes ya
   >   armados, no de cero.
   > - No se busco si alguna de las hipotesis que quedan sobra.
   >
   > Nota del 16 dic 2026: **las hipotesis que sobraban, buscadas una por
   > una**. Solo Lean; el Rust no se toco.
   >
   > - Como se buscaron: un programa en Lean que recorre el termino de cada
   >   demostracion y dice que hipotesis usa, siguiendo tambien los lemas que
   >   llama. De los 329 resultados, 18 pedian algo que su prueba no usaba.
   > - `usize` de 64 bits (89 resultados): no lo pide mas ninguno. En 15 la
   >   prueba ya no lo usaba. En los otros venia de pocos lemas de base, y hubo
   >   que rehacerlos: con el parche las conversiones son chequeadas, asi que
   >   el caso "no entra" o da el mismo error que "cae afuera", o no pasa.
   >   `a_usize_valor_spec` y `cast_usize_entra` reemplazan a
   >   `a_usize_64_spec` y `cast_usize_64`.
   > - El caso con mas vuelta es `try_finalize`: si la distancia no entra, el
   >   codigo corre la ventana el maximo de un `usize`. Vacia la ventana, igual
   >   que correrla la distancia.
   > - El unico `as usize` sin chequear que queda es `slot as usize` en
   >   `construir_root_to_slot`. El slot es menor que el largo del historial,
   >   que entra en un `usize`.
   > - Que una distancia entre en un `usize` (`hfit`, 5 resultados): afuera.
   >   Si `is_slot_justified` respondio `Ok`, la distancia entra
   >   (`JS.entra_si_responde`); si no entra, rechaza
   >   (`JS.rechaza_si_no_entra`).
   > - Que `finalizado + 1` no desborde (`hfin`, 2 resultados): afuera. La
   >   suma es chequeada y la prueba no lo usaba.
   > - `G7.st7_alcanzable` pide que el estado sea alcanzable y no lo usa. Se
   >   dejo: es lo que lo distingue de `ST7.state_transition_adelante`.
   > - Repetida la busqueda al final: entre los 329, esa es la unica que su
   >   prueba no usa. Que una prueba use una hipotesis no demuestra que no
   >   haya otra prueba sin ella; eso no se busco.
   > - Los controles negativos que sacaban `usize` de 64 bits o acotaban
   >   `finalizado + 1` son de antes del parche. Hoy esas pruebas salen.
   > - Los 329 resultados dependen de los mismos axiomas que antes, uno por
   >   uno: `axiomas-esperados.txt` no cambio.
   > - `ejecutar-todo.sh`: los siete pasos en `ok`: 30 tests, 1772 jobs, 329
   >   resultados, 15 axiomas; 39 passed. Corrida sobre volumenes ya
   >   armados, no de cero.
   > - En la primera corrida fallo el paso `copia`: ethlambda cambio
   >   `primitives.rs` en su `main` (`c6a4defd`). Es un contador que solo se
   >   compila en sus tests; `H256` es la misma. Anotado como `revisado` en
   >   `copia-esperada.txt`.
2. **Reescribir los teoremas 2 y 3 como ternas** si alguna vez hace falta: hoy
   no, los puentes los hacen usables como estan.
