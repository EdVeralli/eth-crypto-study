# Qué se ejecuta, y dónde está el código

Un mapa de lo que corre `bash ejecutar-todo.sh` (o la imagen
`mini-stf-todo`): para cada paso, qué script lo lanza, qué código ejecuta,
dónde está ese código y de qué trata. Todas las rutas son relativas a esta
carpeta, `tooling/hax-lean`. Adentro de la imagen, esta carpeta es `/hax`.

Cómo se ejecuta está en el [`README.md`](README.md), sección "Todo, con un
solo comando". El detalle de cada parte está en
[`mini-stf/PROPUESTA.md`](mini-stf/PROPUESTA.md) y en
[`mini-stf-diferencial/README.md`](mini-stf-diferencial/README.md).

## De qué trata, en corto

ethlambda es un cliente de Lean Ethereum escrito en Rust. Su función de
transición de estado (STF) es la que recibe un estado y un bloque y devuelve
el estado siguiente, o rechaza el bloque.

Acá hay tres cosas:

1. **`mini-stf/`**: una copia de esa función, adaptada lo mínimo para que una
   cadena de herramientas (hax, Charon y Aeneas) la pueda traducir a Lean.
   Sobre el Lean traducido hay 329 resultados demostrados a mano.
2. **`mini-stf-diferencial/`**: programas que ejecutan la copia y el
   original sobre las mismas entradas, para comprobar que hacen lo mismo. Y
   que pasan esas mismas entradas por la especificación, en Python y en
   Lean.
3. **Los scripts de esta carpeta**, que corren todo eso en orden.

## Los siete pasos

| Paso | Script que lo lanza | Código que ejecuta |
|---|---|---|
| `imagen` | [`ejecutar-todo.sh`](ejecutar-todo.sh) | [`Dockerfile`](Dockerfile) |
| `verificar` | [`mini-stf/verificar.sh`](mini-stf/verificar.sh) | `mini-stf/src/`, `mini-stf/supuestos/`, `mini-stf/teoremas/` |
| `diferencial` | [`mini-stf-diferencial/correr.sh`](mini-stf-diferencial/correr.sh) | `mini-stf-diferencial/src/`, `mini-stf/src/` y el crate de ethlambda |
| `python` | [`mini-stf-diferencial/python.sh`](mini-stf-diferencial/python.sh) | `mini-stf-diferencial/python/correr_spec.py` y leanSpec |
| `modelo` | [`mini-stf/oraculo.sh`](mini-stf/oraculo.sh) | `mini-stf/teoremas/Oraculo.lean` y `formal-leanSpec` |
| `ejemplo` | [`mini-stf-diferencial/raiz-repetida/reproducir.sh`](mini-stf-diferencial/raiz-repetida/reproducir.sh) | `ejemplo.py` y `Ejemplo.lean`, al lado del script |
| `copia` | [`mini-stf/chequear-copia.sh`](mini-stf/chequear-copia.sh) | el propio script, contra GitHub |

### 1. `imagen`: las herramientas

[`Dockerfile`](Dockerfile) arma una imagen de Ubuntu con Rust, `cargo-hax`
0.4.2, Charon, Aeneas y elan (el instalador de Lean), con las versiones
fijadas. [`Dockerfile.paquete`](Dockerfile.paquete) le suma esta carpeta y
Python, y deja `ejecutar-todo.sh` como lo que corre al ejecutarla.

### 2. `verificar`: el núcleo

[`mini-stf/verificar.sh`](mini-stf/verificar.sh) hace dos cosas: corre los
tests de Rust y llama a [`mini-stf/regenerar.sh`](mini-stf/regenerar.sh).

**El Rust que se traduce**, en [`mini-stf/src/`](mini-stf/src/):

| Archivo | Líneas | Qué es |
|---|---:|---|
| [`stf.rs`](mini-stf/src/stf.rs) | 2910 | la transición de estado: copia de `state_transition/src/lib.rs` de ethlambda, con el parche que mandaron y cinco funciones reescritas, más sus tests |
| [`justified_slots_ops.rs`](mini-stf/src/justified_slots_ops.rs) | 170 | la ventana de slots justificados: tres funciones copiadas sin cambios y tres reescritas, también con el parche |
| [`tipos.rs`](mini-stf/src/tipos.rs) | 529 | los tipos de ethlambda (estado, bloque, checkpoint, attestation), sin la serialización |
| [`ssz.rs`](mini-stf/src/ssz.rs) | 154 | sustitutos de las listas SSZ |
| [`mapa.rs`](mini-stf/src/mapa.rs) | 362 | una lista de asociación que reemplaza un `HashMap` |
| [`stubs.rs`](mini-stf/src/stubs.rs) | 49 | registro y métricas que no hacen nada |
| [`lib.rs`](mini-stf/src/lib.rs) | 54 | une los módulos |

**Lo que hace `regenerar.sh`**, en orden:

1. Traduce ese Rust a Lean con `cargo hax into lean`. El Lean que sale **no
   está en el repositorio**: se genera en cada corrida, en
   `mini-stf/proofs/lean/MiniStf/Extraction/`.
2. Comprueba que Charon y Aeneas sean los binarios de
   [`herramientas-esperadas.txt`](mini-stf/herramientas-esperadas.txt).
3. Copia adentro del proyecto generado lo escrito a mano (abajo).
4. Agrega la especificación en Lean de Nyx, `formal-leanSpec`, bajada de su
   repositorio en el commit `ba72845`.
5. Compila todo con `lake build`. Ahí Lean revisa cada demostración.
6. Corre [`chequear-axiomas.sh`](mini-stf/chequear-axiomas.sh), que compara
   de qué axiomas depende cada resultado contra
   [`axiomas-esperados.txt`](mini-stf/axiomas-esperados.txt).

**El Lean escrito a mano**:

| Archivo | Líneas | Qué es |
|---|---:|---|
| [`teoremas/ProofObligations/`](mini-stf/teoremas/ProofObligations/) | 26329 | los teoremas sobre el código traducido, en catorce módulos por tema (abajo) |
| [`teoremas/ProofObligations.lean`](mini-stf/teoremas/ProofObligations.lean) | 291 | el índice: importa los catorce módulos y pide de qué axiomas depende cada resultado |
| [`teoremas/ContraLeanSpec.lean`](mini-stf/teoremas/ContraLeanSpec.lean) | 3934 | los teoremas que relacionan el código traducido con la especificación en Lean de Nyx |
| [`supuestos/FunsExternal.lean`](mini-stf/supuestos/FunsExternal.lean) | 465 | modelos de las funciones de la biblioteca estándar de Rust que la traducción no trae, y el hash declarado sin definición |
| [`supuestos/TypesExternal.lean`](mini-stf/supuestos/TypesExternal.lean) | 49 | modelos de `HashMap` y `RandomState` |
| [`supuestos/RevisarAxiomas.lean`](mini-stf/supuestos/RevisarAxiomas.lean) | 26 | imprime de qué axiomas depende cada función traducida |

**Los catorce módulos de teoremas**, en
[`mini-stf/teoremas/ProofObligations/`](mini-stf/teoremas/ProofObligations/):

| Módulo | Líneas | De qué trata |
|---|---:|---|
| [`Base.lean`](mini-stf/teoremas/ProofObligations/Base.lean) | 242 | la regla de los números pronic y una herramienta |
| [`Checkpoints.lean`](mini-stf/teoremas/ProofObligations/Checkpoints.lean) | 2697 | justificado y finalizado no retroceden: `ST-1` a `ST-7` |
| [`Ventana.lean`](mini-stf/teoremas/ProofObligations/Ventana.lean) | 3146 | la ventana de slots justificados |
| [`TerminacionPiezas.lean`](mini-stf/teoremas/ProofObligations/TerminacionPiezas.lean) | 1285 | que las funciones chicas no entran en pánico |
| [`MapaDeVotos.lean`](mini-stf/teoremas/ProofObligations/MapaDeVotos.lean) | 1208 | la forma del mapa de votos |
| [`Terminacion.lean`](mini-stf/teoremas/ProofObligations/Terminacion.lean) | 3376 | que `process_attestations` y la transición entera no entran en pánico |
| [`Genesis.lean`](mini-stf/teoremas/ProofObligations/Genesis.lean) | 929 | el génesis y los estados alcanzables |
| [`Ordenamiento.lean`](mini-stf/teoremas/ProofObligations/Ordenamiento.lean) | 679 | que el ordenamiento de raíces ordena |
| [`Raices.lean`](mini-stf/teoremas/ProofObligations/Raices.lean) | 1452 | la cota de raíces pendientes, como invariante |
| [`Exactas.lean`](mini-stf/teoremas/ProofObligations/Exactas.lean) | 5938 | qué devuelve exactamente cada función |
| [`Lazo.lean`](mini-stf/teoremas/ProofObligations/Lazo.lean) | 3614 | el lazo de attestations, una por una, y el mapa como diccionario |
| [`Especificacion.lean`](mini-stf/teoremas/ProofObligations/Especificacion.lean) | 1442 | la transición especificada sin estructuras de datos |
| [`OrdenamientoPorMezcla.lean`](mini-stf/teoremas/ProofObligations/OrdenamientoPorMezcla.lean) | 1141 | que el ordenamiento por mezcla ordena |
| [`RaicesRepetidas.lean`](mini-stf/teoremas/ProofObligations/RaicesRepetidas.lean) | 615 | qué contiene el mapa de votos cuando hay raíces pendientes repetidas |

Para leer qué dice cada teorema sin compilar nada:
[`mini-stf/axiomas.txt`](mini-stf/axiomas.txt) lista cada resultado con los
axiomas que usa.

### 3. `diferencial`: la copia contra el original

[`mini-stf-diferencial/`](mini-stf-diferencial/) es un crate de Rust aparte,
que no se traduce a Lean. Depende del crate real de ethlambda:
[`ethlambda-con-parche.sh`](mini-stf-diferencial/ethlambda-con-parche.sh) lo
baja de su repositorio en el commit `db13562` y le aplica el parche que
mandaron, que está en [`parche/`](mini-stf-diferencial/parche/LEEME.md) porque
no está publicado. Incluye además los fuentes de
`mini-stf/src`. Sus tests corren las mismas entradas por los dos y comparan.

| Archivo | Líneas | Qué es |
|---|---:|---|
| [`src/pruebas.rs`](mini-stf-diferencial/src/pruebas.rs) | 537 | los nueve tests: qué casos se generan y se comparan |
| [`src/generador.rs`](mini-stf-diferencial/src/generador.rs) | 407 | arma bloques, attestations y estados mal formados |
| [`src/comparar.rs`](mini-stf-diferencial/src/comparar.rs) | 114 | compara una transición de un lado y del otro |
| [`src/puente.rs`](mini-stf-diferencial/src/puente.rs) | 169 | convierte entre los tipos de ethlambda y los de `mini-stf` |
| [`src/azar.rs`](mini-stf-diferencial/src/azar.rs) | 38 | números al azar con semilla fija |
| [`src/volcar.rs`](mini-stf-diferencial/src/volcar.rs) | 169 | escribe cada caso comparado en un archivo, para los dos pasos siguientes |
| [`src/costo.rs`](mini-stf-diferencial/src/costo.rs) | 292 | mediciones de tiempo; no corren en este paso |

El archivo de casos queda en `mini-stf-diferencial/salida/casos.txt`: 26.144
casos, cada uno un estado y un bloque.

### 4. `python`: los casos por la especificación original

[`python/correr_spec.py`](mini-stf-diferencial/python/correr_spec.py) (374
líneas) lee ese archivo de casos, arma cada estado y cada bloque con los
tipos de leanSpec, llama a su transición de estado y compara con lo que dio
ethlambda. leanSpec se baja de su repositorio en el commit `cce7955`.

### 5. `modelo`: los casos por la especificación en Lean

[`mini-stf/teoremas/Oraculo.lean`](mini-stf/teoremas/Oraculo.lean) (462
líneas) es un programa, no un teorema. Lee el mismo archivo de casos, los
pasa por la transición de `formal-leanSpec` y compara dos veces: contra
ethlambda y contra el Python. Usa el proyecto Lean que dejó compilado el
paso `verificar`.

### 6. `ejemplo`: la diferencia, en chico

En [`mini-stf-diferencial/raiz-repetida/`](mini-stf-diferencial/raiz-repetida/):
[`ejemplo.py`](mini-stf-diferencial/raiz-repetida/ejemplo.py) (55 líneas) y
[`Ejemplo.lean`](mini-stf-diferencial/raiz-repetida/Ejemplo.lean) (28
líneas) arman el mismo estado, con una raíz pendiente repetida, y llaman a
`process_attestations` en el Python y en la especificación en Lean. No usan
nada de `mini-stf` ni de ethlambda. Lo que encontramos con esto está en
[`INFORME_MODELO_LEAN.md`](mini-stf-diferencial/INFORME_MODELO_LEAN.md).

### 7. `copia`: que el original no cambió

[`mini-stf/chequear-copia.sh`](mini-stf/chequear-copia.sh) baja de GitHub
los siete archivos de ethlambda de los que se copió `mini-stf` y compara su
SHA-256 con [`copia-esperada.txt`](mini-stf/copia-esperada.txt).

## Lo que no es nuestro y se baja al ejecutar

| Qué | De dónde | Versión |
|---|---|---|
| el crate de ethlambda | `github.com/lambdaclass/ethlambda` | `db13562`, más el parche de `mini-stf-diferencial/parche/` |
| leanSpec, la especificación en Python | `github.com/leanEthereum/leanSpec` | `cce7955` |
| `formal-leanSpec`, la especificación en Lean | `github.com/NyxFoundation/formal-leanSpec` | `ba72845` |
| Mathlib, Aeneas y hax del lado de Lean | sus repositorios | las que pide el proyecto generado |

## Dónde queda la salida

- `salida/<paso>.log`: la salida entera de cada paso.
- `salida/resumen.txt`: el resumen final.
- `mini-stf/proofs/lean/`: el proyecto Lean generado y compilado.
- `mini-stf-diferencial/salida/`: el archivo de casos y lo que dio el Python.

Nada de eso está en el repositorio. Con la imagen, queda adentro del
contenedor.
