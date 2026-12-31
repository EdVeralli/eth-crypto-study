# Reglas de trabajo

## Git: solo se pushea a repos de EdVeralli

- Este repo (`github.com/EdVeralli/eth-crypto-study`) es el único al que se
  commitea y se pushea.
- **Nunca** hacer `push`, subir ramas ni abrir PRs a repos que no sean de
  `EdVeralli` — `ethereum/cryptography-specs` incluido, aunque el `origin` de un
  clon local apunte ahí o haya credenciales con permiso de escritura.
- Antes de cualquier push: `git remote -v` y confirmar que el destino está bajo
  `EdVeralli/`. Si no lo está, parar y preguntar.

## Los dos directorios

| Directorio | Qué es | Qué se puede hacer |
|---|---|---|
| `~/eth-crypto-study` | Repo propio y **autocontenido**: fuentes, build, venv, vectores, notas | Todo: leer, escribir, compilar, correr, commitear, pushear |
| `~/cryptography-specs` | Clon de `ethereum/cryptography-specs`. **Hoy no existe**; si hace falta, se vuelve a clonar | **Solo lectura**; únicamente para traer commits de upstream |

Esta carpeta es la única carpeta de trabajo necesaria. Tiene `lake build` en
verde (3444 jobs), su propio `.venv` con los bindings de Python compilados y los
364 vectores de prueba. No hace falta agregar el clon de lectura a la sesión.

**Ojo con los clones nuevos.** Lo de arriba vale en la carpeta de trabajo de
siempre. `.lake/` y `.venv/` están en el `.gitignore`, así que en un clon nuevo
**no existen**: ahí solo se puede trabajar sobre la documentación, salvo que se
instale `elan` y se rehaga el build. El clon de solo lectura de
`cryptography-specs` tampoco está, y para los docs no hace falta.

El entorno se rehízo el 12 nov 2026: Lean con `elan`
(en `~/.elan/bin`), Python 3.12 con `uv` (en `~/.local/bin`) y el `.venv` nuevo.
Ninguna de esas dos carpetas está en el `PATH` por defecto. Los comandos
están en la sección "Entorno" del `README.md`.

**Los repos del ecosistema** (`leanerSTFSpec`, `verified-zkevm`, `gasper-lean4`,
`verified-consensus`) se clonan **de solo lectura** para analizarlos. Vale la misma
regla: nunca pushear ahí. Lo que escribimos sobre ellos vive en `docs/` de este repo.

```bash
lake build                            # verde
.venv/bin/python docs/bls_smoke.py    # ALL CHECKS PASSED
caffeinate -i -s .venv/bin/python -m pytest -q   # suite completa, ~3 h
```

La suite hay que correrla **con el equipo enchufado**: `caffeinate -s` sólo lo
mantiene despierto con corriente. Con batería se duerme y la corrida no avanza.

## Dónde está el estado

- `README.md` — qué estamos haciendo y las tareas pendientes
- `docs/RETOMAR.md` — dónde quedamos y los comandos para volver a arrancar
- `docs/notas-investigacion.md` — todo lo aprendido sobre el repo original
- `docs/repos-comparados.md` — el cuadro comparativo de los cinco repos del
  ecosistema que analizamos. **La sección 0 es la que más importa**:
  cómo convive Lean con los otros lenguajes (Rust, Python, C) en cada repo.
- `tooling/hax-lean/mini-stf/PROPUESTA.md` (y `PROPOSAL.md`, en inglés) — el
  paquete para LambdaClass: la STF de ethlambda pasada por la cadena de
  herramientas Rust → Lean, con sus teoremas. El `README.md` de esa carpeta es
  la bitácora de cómo se llegó.

Leer esos seis antes de proponer el próximo paso.

Tema aparte: `tooling/lambda-hdl/README.md` (21 dic 2026) — la revisión de
`lambdaclass/lambda-hdl` y dos ejemplos básicos (un contador y la mezcla de
BLAKE2s) —, `tooling/lambda-hdl-alarma/README.md` (23 dic 2026) — una demo
aparte, con su propio Docker: una alarma de gas —,
`tooling/lambda-hdl-serie/README.md` (23 dic 2026) — otra demo aparte, con su
propio Docker: la comunicación serie (UART), con el registro de qué se usó de
lambda-hdl y qué se vio —, `tooling/lambda-hdl-i2c/README.md` (23 dic 2026) —
otra más, con su propio Docker: el bus I2C (un controlador, un periférico y
dos cables), también con ese registro —, `tooling/lambda-hdl-wifi/README.md`
(23 dic 2026) — otra más, con su propio Docker: una trama WiFi (un emisor, el
aire y un receptor), también con ese registro —,
`tooling/lambda-hdl-guardia/README.md` (30 dic 2026) — otra más, con su
propio Docker: una guardia contra la doble firma, con la regla de ethlambda
hecha circuito, también con ese registro — y
`tooling/lambda-hdl-filtro/README.md` (30 dic 2026) — otra más, con su propio
Docker: un filtro de ruido armado dos veces, simple y en etapas, con la
demostración de que sacan lo mismo y la medida de velocidad, también con ese
registro. Se leen solo si el trabajo es sobre eso.

## Vocabulario

- **"cadena" sola está prohibida.** La palabra tiene dos sentidos en este repo y se
  confunden: la **cadena de herramientas** (`rustc → Charon → Aeneas → Lean`) y la
  **cadena de bloques**. Escribir siempre cuál de las dos — "la cadena de herramientas",
  "la cadena de bloques" o el nombre propio ("la Beacon Chain"). "Encadenadas" para
  describir herramientas una atrás de otra está bien.

## Contexto del proyecto

Estudio de las especificaciones de criptografía de Ethereum escritas en Lean 4
(BLS12-381, KZG, XMSS). La etapa de infraestructura está cerrada: `lake build`
en verde, bindings de Python andando y los 364 vectores de prueba reproducidos
byte a byte. Lo que queda es estudio y verificación, listado en el README.

Desde fines de octubre de 2026 hay una segunda línea de trabajo: aplicar la
cadena de herramientas Rust → Lean (hax + Charon + Aeneas) a la función de
transición de estado de `lambdaclass/ethlambda`. El resultado es el crate
`tooling/hax-lean/mini-stf/`, cerrado el 6 nov 2026 y ampliado el 15 nov con
las siete proposiciones de transición de estado del catálogo de
formal-leanSpec (`ST-1` a `ST-7`) y, el 17 nov, con los cuatro teoremas sobre
la ventana de slots justificados, la ausencia de pánico de ese módulo y un
comentario del código de ethlambda verificado. Son 329 resultados (veintiocho,
del 27 nov, son especificaciones exactas: qué devuelve o qué deja
cada función, de `slot_is_justifiable_after` a la vuelta del lazo de
attestations; cuatro, del 29 nov, dicen que los atajos de costo no
cambian lo que se calcula; dieciséis, también del 29 nov,
completan las exactas: `poner_si_falta`, `sin`, `process_block_header` y
`process_attestations` entera; y cuarenta y uno, del 30 nov, dicen cuántos
datos distintos trae el bloque, qué hay en el mapa de votos que se arma
desde el estado, que armarlo y volver a serializarlo deja el estado
igual, qué hace el lazo de attestations entero, attestation por
attestation, que eso determina un único estado final, y lo mismo con el
mapa de votos como diccionario y sin el `HashMap` de raíces a slots; y
setenta y nueve, del 1 dic, son los catorce tramos del puente, y el invariante que descarga el empate de slots, contra el modelo en Lean de
la especificación, `NyxFoundation/formal-leanSpec`, que entra al build como
dependencia fijada a un commit y vive en `teoremas/ContraLeanSpec.lean`; y
siete más, también del 1 dic, especifican un bloque aceptado sin ninguna
estructura de datos y prueban que eso determina el estado; y cuatro, del
2 dic, dicen que en todo estado alcanzable el mapa de votos se arma por el
camino de una pasada; y tres, del 3 dic, que en el génesis los checkpoints
tienen la raíz cero, y cuatro más que extienden al rechazo la
especificación sin estructuras de datos; y ocho, también del 3 dic, sacan
el caso cuadrático del mapa de votos con raíces desordenadas, y se fue
uno, la igualdad sin hipótesis entre `construir_mapa_de_votos` y la versión
que busca; y siete, del 4 dic, demuestran que el ordenamiento por mezcla
ordena y que el camino cuadrático que quedó escrito como respaldo no corre en
ningún estado; y nueve, también del 4 dic, especifican la transición entera
sin estructuras de datos, aceptando y rechazando, y prueban que eso determina
el resultado y el estado; y nueve más, del mismo día, son sobre contar los
datos distintos de un bloque rechazado ordenándolos en vez de comparar cada
uno contra los anteriores: da el mismo número; y cinco, del 14 dic, dicen
qué contiene el mapa de votos con raíces pendientes repetidas: los votos de
la última aparición, en cualquier estado; y cuatro, también del 14 dic, son de
incorporar el parche de ethlambda: cuándo dan error `set_justified` y
`extend_to_slot`, que antes abortaban). Se entregó
a LambdaClass el 25 nov 2026 (commit `ecf1c53`) y el 26 nov devolvieron una
revisión; qué se hizo con ella y qué quedó abierto está en los pendientes 8,
9 y 10 del `README.md` y, punto por punto, en
`tooling/hax-lean/mini-stf/RESPUESTA_REVISION.md`. Desde la entrega, lo que
llega a `master` lo lee gente de afuera.

Desde el 14 dic 2026 `mini-stf` es copia de ethlambda en `db13562` **con un
parche que ellos mandaron como archivo y no van a publicar como commit**. El
parche está copiado sin tocar en `mini-stf-diferencial/parche/`, y
`mini-stf-diferencial/ethlambda-con-parche.sh` baja el commit y lo aplica (deja
el resultado en `mini-stf-diferencial/ethlambda/`, que no se versiona). "El
original", para cualquier diff o comparación, es ese árbol y no `main`.

Al lado está `tooling/hax-lean/mini-stf-diferencial/` (27 nov 2026): corre los
fuentes de `mini-stf` contra el crate real de ethlambda (`db13562` con el parche) y compara
resultado y estado final. No se traduce a Lean ni forma parte de
`regenerar.sh`. Incluye los archivos de `mini-stf/src` con `#[path]`, así que
un cambio en esos fuentes hay que correrlo también ahí. Tiene además las
mediciones de costo contra ethlambda (`medir.sh`, 29 nov 2026): si un cambio
toca un loop de `mini-stf`, hay que volver a medir.

Desde el 10 dic 2026 los casos de esa comparación se pueden correr también
por la especificación: con `VOLCAR_CASOS` la comparación los deja en un
archivo, `mini-stf-diferencial/python.sh` los corre por leanSpec en Python
(commit `cce7955`, en otra imagen de Docker) y `mini-stf/oraculo.sh` por el
modelo en Lean (`teoremas/Oraculo.lean`, que es un programa y no entra en
`regenerar.sh` ni en `verificar.sh`). Los comandos y lo que dio están en el
`README.md` de `mini-stf-diferencial`. Si cambia el formato de `volcar.rs`,
cambian los dos lectores. Encontró que el modelo de `formal-leanSpec` no es
fiel al Python cuando el estado trae una raíz pendiente repetida; no pasa en
un estado alcanzable. `mini-stf-diferencial/raiz-repetida/reproducir.sh` lo
muestra con un ejemplo mínimo y un solo comando, sin usar `mini-stf`.

`verificar.sh` (2 dic 2026) junta `cargo test` y `regenerar.sh` en un solo
comando. No hay CI para este paquete, a propósito: es un producto mínimo y
una CI no agrega nada a lo demostrado.

Desde el 10 dic 2026 la imagen base del `Dockerfile` va por digest, y
`regenerar.sh` corta si los binarios de Charon y Aeneas no son los de
`herramientas-esperadas.txt`: si se sube la versión de hax o la imagen, hay
que rehacer ese archivo y volver a correr `verificar.sh`. Aparte,
`chequear-copia.sh` compara los siete archivos copiados de ethlambda contra
`db13562` y contra `main` (`copia-esperada.txt`); necesita red y no entra en
`verificar.sh`. Si avisa de un cambio, hay que mirarlo antes de anotarlo como
revisado.

`tooling/hax-lean/ejecutar-todo.sh` (11 dic 2026) es lo que se le da a
ethlambda para ejecutar: un solo comando, afuera del contenedor, que arma la
imagen si falta y corre en orden `verificar.sh`, la comparación contra el
crate, los casos por la especificación (Python y modelo en Lean), el ejemplo
mínimo y `chequear-copia.sh`. No agrega chequeos: mira el código de salida de
cada paso. Si se suma una comprobación nueva al paquete, se suma ahí como
paso, con su renglón en el resumen y en la tabla del `README.md` de
`tooling/hax-lean`.

`Dockerfile.paquete` y `armar-paquete.sh`, en la misma carpeta, arman la
imagen `mini-stf-todo`: herramientas, código y Python adentro, y al
ejecutarla corre `ejecutar-todo.sh` con `DENTRO=1` (cada paso ahí mismo, sin
levantar contenedores). Un paso nuevo en `ejecutar-todo.sh` necesita sus dos
ramas, la de afuera y la de adentro. La imagen es una foto del código: si
cambia, hay que rearmarla. No está publicada en ningún registro.
Los teoremas de `mini-stf` están partidos desde el 14 dic 2026 en catorce
módulos por tema, en `mini-stf/teoremas/ProofObligations/`;
`ProofObligations.lean` es el índice: los importa y trae todos los
`#print axioms`. Un teorema nuevo va en el módulo de su tema, y su
`#print axioms` al final del índice. Un módulo nuevo se importa en el
índice, y sólo importa los módulos que usa. Dos temas (`Terminacion` y
`Ordenamiento`) están en dos módulos porque dependen de otros por etapas:
no se pueden juntar sin armar un ciclo.

`QUE-SE-EJECUTA.md`, también ahí, es el mapa para quien lo ejecuta: por cada
paso, qué script lo lanza y qué código corre, con las líneas de cada archivo.
Si cambia un paso o el tamaño de un archivo, se actualiza.

Del lado de Lean el hash no está definido: `regenerar.sh` lo extrae con un
tercer `--opaque` y `supuestos/FunsExternal.lean` lo declara con `opaque` (29
nov 2026). Es a propósito, para que ningún teorema dependa de qué hash es, y
no hay que cambiarlo por una definición. Los cinco
`#[cfg(not(hash_real))]` de `src/tipos.rs` son por donde enchufa el hash de
ethlambda: van en un renglón que estaba en blanco para no correr ninguna línea
del Lean generado, y no hay que moverlos.
