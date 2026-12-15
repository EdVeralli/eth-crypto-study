# Entorno Docker para la cadena de herramientas Rust → Lean

Traducir Rust a Lean con **hax + Charon + Aeneas**, desde una Mac.

Al lado de este README hay cuatro crates: [`ejemplo-jsops/`](ejemplo-jsops/) (el primer
archivo de ethlambda que tradujo), [`mini-stf/`](mini-stf/) (el paquete de la STF
completa, con trescientos veintinueve resultados demostrados encima; se entra
por su
[`PROPUESTA.md`](mini-stf/PROPUESTA.md)),
[`mini-stf-diferencial/`](mini-stf-diferencial/) (la comparación ejecutada entre
`mini-stf` y el crate real de ethlambda, las mediciones de costo y, desde el 10 dic 2026,
los mismos casos corridos por la especificación en Python y por su modelo en Lean; no se
traduce a Lean) y
[`prueba-types/`](prueba-types/) (el crate chico con el que se probó si los tipos de
una dependencia salen emitidos).

## Todo, con un solo comando

Para comprobar lo que se entrega de `mini-stf` sin pasos a mano. Hace falta
Docker y red; nada más.

```bash
git clone https://github.com/EdVeralli/eth-crypto-study.git
```

```bash
cd eth-crypto-study/tooling/hax-lean
```

```bash
bash ejecutar-todo.sh
```

Corre siete pasos en orden y termina con un resumen y un solo código de
salida: 0 si todos dieron bien, 1 si alguno falló o no se pudo correr.

Qué código ejecuta cada paso, dónde está y de qué trata:
[`QUE-SE-EJECUTA.md`](QUE-SE-EJECUTA.md).

| Paso | Qué comprueba | Desde cero |
|---|---|---|
| `imagen` | arma la imagen del `Dockerfile`, si no está | unos 8 min |
| `verificar` | los tests de Rust, la traducción a Lean, el build de Lean y el chequeo de axiomas (`mini-stf/verificar.sh`) | 29 min |
| `diferencial` | `mini-stf` contra el crate de ethlambda, sobre las mismas entradas (`mini-stf-diferencial/correr.sh`) | 11 min |
| `python` | esos mismos casos, por la especificación en Python | 33 s |
| `modelo` | esos mismos casos, por el modelo en Lean de la especificación | 3 min |
| `ejemplo` | el ejemplo mínimo de la raíz pendiente repetida | 2 min |
| `copia` | los siete archivos copiados de ethlambda siguen siendo los mismos (`mini-stf/chequear-copia.sh`) | 6 s |

Lo que tiene que salir al final:

```text
=== resumen ===
imagen       ok        la imagen hax-lean ya esta  [0 min 0 s]
verificar    ok        30 tests; 1773 jobs; 329 resultados, 15 axiomas  [29 min 4 s]
diferencial  ok        39 passed; 0 failed; 6 ignored  [11 min 12 s]
python       ok        diferencias no esperadas: 0  [0 min 33 s]
modelo       ok        contra ethlambda, diferencias no esperadas: 0; contra el Python, diferencias: 0  [2 min 42 s]
ejemplo      ok        Reproducido: el Python junta la raiz repetida y el modelo en Lean no.  [1 min 56 s]
copia        ok        los siete estan iguales o revisados  [0 min 6 s]
TODO BIEN
```

Cosas que conviene saber:

- **No agrega ningún chequeo.** Cada paso es un comando que ya existía y está
  documentado en su README. El script los corre en orden y mira el código de
  salida de cada uno.
- **La salida completa de cada paso** queda en `salida/<paso>.log`, y el
  resumen en `salida/resumen.txt`.
- **Va contando lo que hace.** Antes de cada paso dice qué hace, para qué
  sirve y cuánto tarda. Mientras corre muestra lo principal: los títulos de
  cada etapa, los tests uno por uno, el avance de la compilación y las
  tablas de resultados; de lo repetitivo, un renglón cada tanto. Cada dos
  minutos avisa que sigue corriendo. Los teoremas se compilan módulo por
  módulo y se ve cuando termina cada uno; el más largo tarda unos dos minutos.
- **Para verlo todo, sin filtrar**: `VERBOSO=1 bash ejecutar-todo.sh`. Con la
  imagen: `docker run --rm -e VERBOSO=1 --platform linux/amd64 mini-stf-todo`.
  Son decenas de miles de renglones.
- **Si un paso falla**, los que dependen de él no se corren y figuran como
  `SALTEADO`; los demás se corren igual.
- **Se pueden pedir sólo algunos**: `bash ejecutar-todo.sh verificar copia`.
- **Si Docker pide `sudo`**: `DOCKER="sudo docker" bash ejecutar-todo.sh`.
- **Si `diferencial` falla con `Killed signal terminated program cc1plus`**:
  no es un test que falla, es el compilador de C++ sin memoria mientras
  compila una dependencia de ethlambda. Se evita compilando de a un trabajo,
  y tarda más: `CARGO_BUILD_JOBS=1 bash ejecutar-todo.sh`. Con la imagen:
  `docker run --rm -e CARGO_BUILD_JOBS=1 --platform linux/amd64 mini-stf-todo`.
  El script lo avisa si pasa.
- **Disco**: unos 17 GB en volúmenes de Docker, 5,4 GB de imagen y 8 GB en la
  carpeta del clon, casi todo la Mathlib ya compilada que baja `lake`.
- **Las mediciones de costo** (`mini-stf-diferencial/medir.sh`) no entran: dan
  tiempos, no un sí o un no.

Corrido el 11 dic 2026 sobre un clon limpio del repositorio y con volúmenes
de Docker nuevos: los siete pasos en `ok`, salida 0, 45 minutos y medio con la
imagen ya armada. La imagen se había reconstruido desde cero el día anterior.
Con Docker fallando a propósito sale con 1 y marca como `SALTEADO` lo que
depende de lo que falló.

Corrido de nuevo el 15 dic 2026, ya con el parche de ethlambda, sobre un clon
limpio de `7dbc2b8`, con volúmenes nuevos y la imagen armada sin reutilizar
nada: los siete pasos en `ok`, salida 0, 51 minutos con la imagen incluida.
`verificar` tardó 34 minutos y `diferencial`, 5.

En otra máquina lo corrió ethlambda, el 13 dic 2026, con el commit `73174d9`
y la imagen de más abajo: los siete pasos en `ok`, salida 0, con los mismos
números. Fue en otra arquitectura, con el contenedor `linux/amd64` emulado.
La primera vez `diferencial` se les cayó por memoria; pasó con
`CARGO_BUILD_JOBS=1`.

Lo que no está probado: Linux. Ahí los archivos que el contenedor deja en el
clon (`proofs/`, `target/`, `salida/`) quedan a nombre de `root`.

### Sin clonar nada: la imagen con todo adentro

Lo mismo, empaquetado. `Dockerfile.paquete` arma una imagen,
`mini-stf-todo`, con las herramientas, el código de esta carpeta y Python.
Al ejecutarla corre los mismos pasos adentro del contenedor, sin montar
nada y sin levantar otros contenedores.

Armarla, desde un clon:

```bash
bash armar-paquete.sh
```

Ejecutarla:

```bash
docker run --rm --platform linux/amd64 mini-stf-todo
```

Termina con el mismo resumen y el mismo código de salida. Para correr sólo
algunos pasos se agregan al final: `... mini-stf-todo verificar copia`.

- **Pide red.** La imagen no trae lo pesado que es de otros: Mathlib ya
  compilada, el crate de ethlambda con su compilador, las dos
  especificaciones. Lo baja al ejecutarse. Con eso adentro pesaría unos
  30 GB; así pesa 5,6.
- **No deja nada en el disco de quien la corre.** Todo queda en el contenedor
  y se va con él. Cuánto ocupa mientras corre no se midió; la corrida de
  afuera, desde cero, usó unos 25 GB entre volúmenes y clon.
- **Los logs se van con el contenedor.** Si un paso falla, muestra las últimas
  40 líneas de su log. Para quedarse con todos:
  `-v "$PWD/salida:/hax/salida"`.
- **La imagen es una foto del código** del día en que se armó. Si el
  repositorio cambia, hay que volver a armarla.

Corrida el 11 dic 2026, recién armada: los siete pasos en `ok`, salida 0, 28
minutos y medio. El 13 dic la armó y la corrió ethlambda en otra máquina,
con el mismo resultado. No está publicada en ningún registro: hoy hay que
armarla desde un clon.

## Por qué Docker y no la Mac directamente

hax publica binarios precompilados de Charon y Aeneas sólo para tres
plataformas. Está en su propio código:

```rust
pub const SUPPORTED_PLATFORMS: &[&str] = &["linux-x86_64", "linux-aarch64", "macos-aarch64"];
```

Y su manual lo dice sin vueltas: *"On any other platform there is nothing to
download, and hax reports so, naming the version it wanted; build `aeneas` and
`charon` yourself."*

O sea que en una **Mac Intel** (`uname -m` → `x86_64`) no hay binarios. Compilar
Aeneas a mano es OCaml, varias horas, en una plataforma que ellos no testean.
Un contenedor `linux/amd64` evita todo eso y, en una Mac Intel, **corre nativo,
sin emulación**.

## Construir

Necesitás Docker Desktop instalado. Después:

```bash
cd tooling/hax-lean
docker build --platform linux/amd64 -t hax-lean .
```

Tarda un rato largo la primera vez: compila `cargo-hax` (unos 5 minutos) y el
bloque de precalentado se baja Charon, Aeneas y la nightly de Rust que Charon
pide. Son varios GB entre todo — mirá que tengas disco.

## Usar

Montá la carpeta del crate que quieras traducir:

```bash
docker run --platform linux/amd64 -it \
  -v ~/mi-crate:/work \
  -v hax-cargo:/root/.cargo/registry \
  -v hax-cache:/root/.cache/hax \
  -v hax-elan:/root/.elan \
  hax-lean bash
```

Los volúmenes del final hacen que la segunda vez no vuelva a bajar nada.
Adentro:

```bash
cargo hax into lean          # traduce; deja el proyecto Lean en proofs/lean
cd proofs/lean
lake build                   # tipa lo generado
```

El proyecto que arma Aeneas **depende de Mathlib**, pero no hace falta compilarla ni
pedirla: lake se baja los artefactos ya compilados por su cuenta (*"Using cache (Azure)"*,
8542 archivos). Son unos **7,7 GB** que caen en `proofs/lean/.lake` y que conviene borrar
cuando terminás — el bind mount los escribe en tu disco, no en un volumen de Docker.

Dos avisos de la primera corrida: no uses `| tail`, porque te esconde todo el avance hasta
que termina; y si querés ver que progresa, miralo desde otra terminal con
`docker exec <id> du -sh /work/proofs/lean/.lake`.

## Lo que aprendimos probándolo (23 oct 2026)

Esto se verificó sobre Ubuntu 24.04 x86_64, con `cargo-hax 0.4.2`,
`charon nightly-2026.09.02` y `aeneas build-183e4f0`.

**Lo que anda.** La cadena de herramientas entera: hax se baja Charon y Aeneas solo, instala la
nightly que Charon pide, traduce, y arma un proyecto Lean completo con su
`lakefile.toml` y su `lean-toolchain`.

**Dos reglas que cuestan caro aprender por las malas:**

1. **El objetivo tiene que ser su propio crate.** El filtro `-i` de hax **no
   llega a Charon ni a Aeneas**: ellos procesan el crate entero *y sus
   dependencias*. Apuntar a un módulo dentro de un crate grande no sirve — un
   solo `dyn Error` en una dependencia dispara un error de *mixed declaration
   group* y detrás vienen cientos de errores internos en cascada, sin que se
   escriba un solo archivo.

2. **El obstáculo no es `std`.** `HashMap` se traduce solo; Aeneas trae sus
   propios modelos de las colecciones (la librería `CoreModels`, que aparece
   entre los imports), y la plantilla de cosas a modelar a mano puede salir
   vacía. Lo que no pasa son **los closures que se quedan con una referencia
   hacia adentro de una colección**: un `max_by_key` sobre una colección por
   referencia hace fallar a Aeneas con *"Can't end abstraction N as it is set as
   non-endable"*, que es su maquinaria de *borrows* dándose por vencida. El
   cuerpo de la función sale como `sorry` y la firma sale bien. Ojo con la
   formulación: **no es que los closures no pasen** — un `.map()` sobre un
   `Option` de números se traduce sin problema. Es el borrow lo que molesta, no
   el closure.

   **Nota del 15 nov 2026: lo de `std` estaba mal.** `HashMap` y los iteradores
   **no** se traducen solos: aparecen nombrados en las firmas, pero no tienen
   modelo en `CoreModels` y `lake build` falla con `Unknown identifier`. Se
   corrigió el 28 oct en
   [`docs/ethlambda-por-donde-empezar.md`](../../docs/ethlambda-por-donde-empezar.md),
   sección 8, "La corrección que más vale". Lo del borrow sigue valiendo.

**Lo que sí pasa limpio:** código con `for i in 0..n`, indexación, aritmética
con `checked_*` y el operador `?`. Probado sobre un archivo real de ethlambda
(`justified_slots_ops.rs`, 89 líneas) puesto en un crate propio: **19
definiciones, cero `sorry`, cero errores, nada que modelar a mano, y `lake build`
en verde** (1737 jobs). Ese crate está acá al lado, en
[`ejemplo-jsops/`](ejemplo-jsops/), para que puedas repetirlo.

Tres detalles de forma que conviene saber antes de abrir el Lean generado:

- De esas 19 definiciones, **nueve son el código de ethlambda**; ocho son el tipo
  sustituto que escribimos para que el crate se sostenga solo, y dos son la
  maquinaria del closure.
- Cada `for` sale como **tres** definiciones: `<f>_loop.body`, `<f>_loop` y `<f>`.
  Demostrar algo sobre un loop va a ser demostrar un invariante del cuerpo y
  subir por inducción.
- `Verification/ProofObligations.lean` **viene vacío**: es un placeholder que hax
  crea una vez y no vuelve a tocar. No hay obligaciones automáticas derivadas de
  los `.expect()` — ese archivo es donde escribís vos.

El análisis completo de qué parte de ethlambda es candidata está en
[`docs/ethlambda-por-donde-empezar.md`](../../docs/ethlambda-por-donde-empezar.md).

## Estado de este Dockerfile

**Probado de punta a punta el 26 de octubre de 2026** en una MacBook Pro Intel:
la imagen construye, el contenedor traduce y el `lake build` cierra en verde.

**Reconstruido desde cero el 10 de diciembre de 2026**, con la imagen base
fijada por digest (`ubuntu:24.04` en `noble-20261110`): `mini-stf/verificar.sh`
pasa con esa imagen. Lo que el `Dockerfile` instala encima no va todo fijo:
`cargo-hax` sí (0.4.2, y con él Charon y Aeneas, cuyos binarios chequea
`mini-stf/regenerar.sh`); los paquetes de `apt`, el Rust estable y `elan`
salen en la versión del día.
