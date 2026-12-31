# eth-crypto-study

Estudio de cómo Ethereum especifica su criptografía (BLS12-381, KZG, XMSS)
en Lean 4: una parte es código que **se ejecuta** y otra son **teoremas** que
demuestran que ese código es correcto.

> **Repo original:** [`ethereum/cryptography-specs`](https://github.com/ethereum/cryptography-specs),
> las especificaciones oficiales de criptografía de Ethereum escritas en Lean 4.
> Este repo es una copia de estudio tomada del commit `09deaff` (23 sept 2026),
> a la que le agregamos mapas, guías y notas de estudio.

## Empezá por acá

Antes de mirar código, abrí estas páginas en este orden:

0. **[La propuesta y su FODA](docs/propuesta-foda.html)**: qué proponen los
   autores del repo original, por qué, cómo lo implementan y cómo esperan que
   se use, con un análisis de fortalezas, oportunidades, debilidades y
   amenazas, y las preguntas abiertas con lo que encontramos al investigarlas.
   Cada afirmación dice de dónde sale.
1. **[Mapa completo](docs/mapa-completo.html)**: el big picture. Muestra cómo
   una llamada desde Python baja por el binding C hasta la spec en Lean, qué
   partes se ejecutan (verde) y cuáles son teoremas (violeta), archivo por
   archivo.
2. **[Mapa de arquitectura](docs/architecture-map.html)**: los módulos por
   dentro. Cubre BLS, KZG y XMSS archivo por archivo (se despliegan con un
   clic), por qué el repo escribe primero la spec y después los teoremas
   (spec-first) y un ejemplo de cómo un teorema se engancha con el código.
3. **[Fp.lean paso a paso](docs/fp-paso-a-paso.html)**: la primera guía de
   estudio. Explica el campo finito, que es la base de todo, línea por línea
   y con sus teoremas.

Y para ubicar este repo en el ecosistema: otros cuatro proyectos del ecosistema
de Ethereum que usan Lean 4 para lo mismo, en otras capas. Cada página analiza
un repo distinto de los que leímos.

4. **[leanerSTFSpec](docs/leaner-stf-spec.html)** — analiza
   [`alexanderlhicks/leanerSTFSpec`](https://github.com/alexanderlhicks/leanerSTFSpec):
   el EVM y la transición de estado especificados en Lean, para validación
   *stateless* dentro de un zkVM. Resuelve de otra forma los dos problemas que
   más nos costaron: prohíbe los *native axioms* por regla verificada por
   máquina, y ata la spec al código que corre con un teorema de refinamiento en
   vez de compilarla. Nuestro repo es su referencia para curvas y pairings.
5. **[Verified zkEVM y el puente Rust ↔ Lean](docs/verified-zkevm.html)** —
   analiza [`github.com/verified-zkevm`](https://github.com/Verified-zkEVM), la
   organización paraguas de la Ethereum Foundation (meta 2027, catorce repos en
   tres frentes) y, adentro, cómo se conecta código Rust de producción con
   teoremas en Lean ([`hax`](https://github.com/cryspen/hax),
   [Aeneas](https://github.com/AeneasVerif/aeneas)), con ejemplos reales de
   traducción y del teorema que hay que escribir después.
6. **[gasper-lean4](docs/gasper-lean4.html)** — analiza
   [`NyxFoundation/gasper-lean4`](https://github.com/NyxFoundation/gasper-lean4):
   el **consenso** (Casper FFG: finalidad, quórums, slashing) demostrado en Lean,
   con el rigor más alto de todos (ni `Classical.choice`). Y los otros dos repos
   de la misma fundación:
   [`formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec), donde el
   Lean **encontró dos bugs críticos** en la spec del consenso nuevo, y
   [`verity`](https://github.com/NyxFoundation/verity), un cliente que corre en
   devnet junto a ethlambda y ream.
7. **[verified-consensus](docs/verified-consensus.html)** — analiza
   [`fradamt/verified-consensus`](https://github.com/fradamt/verified-consensus):
   el **protocolo de consenso candidato** (*decoupled consensus*) formalizado entero
   por Francesco D'Amato. 334.092 líneas de Lean y 8.384 teoremas, pero sólo 6.897
   líneas que un humano tiene que leer. Es el único de los cinco que **ya trae
   escrito el enunciado** de qué significa que un consenso sea correcto — la pieza
   cara, si alguna vez queremos atar un cliente Rust a teoremas. El paper que
   formaliza es el que estudiamos en
   [`decoupled-consensus-apuntes`](https://github.com/EdVeralli/decoupled-consensus-apuntes).

Las ocho páginas responden las mismas tres preguntas en un bloque "Dónde se usa
Lean acá": si el Lean se compila, si se traduce código entre Lean y otro
lenguaje, y si algo de Lean está en el entorno de ejecución. Sirve para comparar
un repo con otro de un vistazo.

Y si querés los cinco comparados en un solo lugar, sin abrir página por página:
**[cuadro sinóptico de los repos](docs/repos-comparados.md)** — tabla maestra,
rigor comparado, dónde se usa Lean en cada uno, el hueco de cada uno, lo que se
repite en todos y una lista de qué no confundir con qué. Arranca por la sección 0,
que es la pregunta de fondo: cómo convive Lean con los otros lenguajes en
cada repo.

Y la pregunta que sigue —**qué hacemos nosotros con todo esto**— tiene su propio
documento: **[por dónde empezar a aplicar Rust → Lean en ethlambda](docs/ethlambda-por-donde-empezar.md)**.
Mide qué partes del cliente son puras (resulta que el núcleo de la transición de
estado ya lo es), propone un archivo concreto de 89 líneas como primer candidato
con cuatro teoremas para demostrar, y dice qué costaría y qué no.

Y lo que salió de ahí está en **[`tooling/hax-lean/mini-stf/`](tooling/hax-lean/mini-stf/)**:
la transición de estado (STF) de ethlambda pasada por la cadena de herramientas
hax + Charon + Aeneas, de Rust a Lean. Se entra por
[`PROPUESTA.md`](tooling/hax-lean/mini-stf/PROPUESTA.md) (en castellano) o
[`PROPOSAL.md`](tooling/hax-lean/mini-stf/PROPOSAL.md) (en inglés).

Al 14 dic 2026 el paquete tiene las doce funciones de la STF traducidas sin
`sorry` y trescientos veintinueve resultados demostrados encima. Veinticuatro
son sobre la
ventana de slots justificados: los cuatro teoremas que se habían propuesto al
principio, el 22 de octubre, la demostración de que ese módulo no entra en
pánico, un comentario del código de ethlambda sobre esa ventana, verificado, el
invariante de dónde termina la ventana a lo largo de la transición, y que nunca
pasa de su capacidad. Catorce dicen que las doce funciones de la
transición no entran en pánico, siete de ellas con hipótesis escritas, tres más
que la comparación de raíces devuelve y que el ordenamiento y el filtrado del
mapa terminan, tres que el mapa de votos cumple una de esas hipótesis, diez que
las funciones auxiliares de `process_attestations` tampoco entran en pánico, y
uno que las operaciones del `HashMap` devuelven. Veintinueve llevan todo eso
a los estados alcanzables desde el génesis y cierran lo que la reescritura
dejaba abierto: el génesis y la conservación de las hipótesis, `ST-7` desde el
génesis, que el ordenamiento escrito a mano ordena, la cota de raíces como
invariante, y que `serialize_justifications` no depende del orden del mapa de
votos. Veintiocho, del 27 nov, son de otra clase: dicen qué devuelven
`slot_is_justifiable_after`, `attestation_data_matches_chain` e
`is_valid_vote`, en los dos sentidos, cuándo finaliza `try_finalize` y qué
deja, qué deja `process_slots`, que además coincide con el lazo de la
especificación, qué bits escribe `serialize_justifications`, y qué hace una
vuelta del lazo de attestations cuando el voto cuenta: cómo se suman y se
cuentan los votos y qué pasa al alcanzar la supermayoría. Cuatro, del 29 nov,
dicen que los atajos que se agregaron para bajar el costo no cambian lo que se
calcula. Dieciséis más, también del 29 nov, completan esas especificaciones
exactas: qué hacen `poner_si_falta` y `sin`, cuándo acepta
`process_block_header` y qué deja, y qué hace `process_attestations` entera,
vuelta por vuelta. Cuarenta y uno, del 30 nov, describen el mapa de votos y el
lazo de attestations entero, attestation por attestation, hasta determinar un
único estado final. Setenta y nueve, del 1 dic, comparan el código con el
modelo en Lean de la especificación (`formal-leanSpec`, de NyxFoundation).
Once, del 1 y del 3 dic, especifican `process_attestations` sin nombrar
ninguna estructura de datos y prueban que eso determina el resultado. Nueve,
del 4 dic, hacen lo mismo para la transición entera. Tres,
del 3 dic, cierran la última hipótesis de esa comparación. Y veintiocho, del 2
al 4 dic, son sobre el costo: qué camino corre al armar el mapa de votos,
que el cuadrático que quedó escrito no corre en ningún estado, y que contar
los datos distintos de un bloque rechazado ordenándolos da el mismo número;
con ellos se
fue uno de los cuatro del 29 nov, que dejó de ser cierto. Cinco, del 14 dic,
dicen qué contiene el mapa de votos cuando hay raíces pendientes repetidas:
los votos de la última aparición. El detalle de todo
esto está en el punto 10 de [Qué falta](#qué-falta). Los veintidós restantes
cubren las siete
proposiciones de transición de estado del catálogo de `formal-leanSpec` (`ST-1`
a `ST-7`). Hasta el 15 dic `ST-7` llevaba una hipótesis que el catálogo no tiene,
que el justificado estuviera en el historial. No era un tecnicismo: al demostrar
`ST-7` apareció que, cuando un voto justifica un target
en el mismo slot que el checkpoint justificado, **ethlambda y la especificación
elegían distinto** (`max_by_key` se quedaba con el target; leanSpec compara con
`>` estricto y se queda con el que estaba). En dic 2026 ethlambda mandó un parche
que lo corrige, junto con otras cinco mejoras; desde el 14 dic todo esto está
hecho sobre el código con ese parche, y `ST-7` ya no pide esa hipótesis.

El mapa es la vista de arriba y cada guía baja a un archivo. Se estudian de
abajo hacia arriba, porque cada piso usa al anterior:

| Piso | Archivo | Guía |
|---|---|---|
| 1 | `Bls/Fp.lean` + `Proofs/Bls/FpZMod.lean` | ✅ [fp-paso-a-paso](docs/fp-paso-a-paso.html) |
| 2 | `Bls/G1.lean` + `G1Group` / `G1Order` / `G1Msm` | próxima |
| 3 | `Bls/Compress.lean` + `Proofs/Bls/Compress` | pendiente |
| 4 | `Kzg/Fft.lean`, `Kzg/Core.lean` | pendiente |
| 5 | `Proofs/Kzg/CeremonyChecks.lean` | pendiente |

### Cómo ver las páginas

Son archivos HTML. Si los abrís desde la web de GitHub vas a ver el código
fuente y no la página, así que hay que bajar el repo y abrirlos con un
navegador:

```bash
git clone https://github.com/EdVeralli/eth-crypto-study.git
cd eth-crypto-study
open docs/mapa-completo.html        # macOS
# xdg-open docs/mapa-completo.html  # Linux
# start docs\mapa-completo.html     # Windows
```

También podés hacer doble clic en el archivo desde el explorador. Hace falta
conexión a internet: los diagramas se dibujan con Mermaid y las tipografías se
cargan desde la web.

---

## Sobre este repo

Copia de estudio de [`ethereum/cryptography-specs`](https://github.com/ethereum/cryptography-specs),
las especificaciones de criptografía de Ethereum escritas en Lean 4.

Este repo es **mío** (`github.com/EdVeralli/eth-crypto-study`) y es el único al
que se commitea y se pushea. Es **autocontenido**: tiene las fuentes Lean, el
build, los bindings de Python y los 364 vectores, así que es la única carpeta de
trabajo necesaria.

El clon del repo original vivía en `~/cryptography-specs` y era **solo lectura**:
su `origin` apuntaba a `ethereum/cryptography-specs`, así que ahí no se pusheaba
nada. Solo se usaba para traer commits nuevos de upstream. Desde el 12 nov 2026
ese clon ya no existe: si se quieren commits de upstream hay que volver a
clonarlo, siempre como solo lectura.

Base: upstream `09deaff` (23 sept 2026). El README original del proyecto quedó
en [`docs/README-upstream.md`](docs/README-upstream.md).

## Qué estamos haciendo

Entender cómo Ethereum especifica su criptografía en Lean 4 —y comprobar que
esa spec realmente corre y reproduce los vectores oficiales— en tres frentes:

- **BLS12-381** (`EthCryptographySpecs/Bls/`) — campos, curva, pairing, firmas
- **KZG** (`EthCryptographySpecs/Kzg/`) — compromisos polinomiales para blobs (EIP-4844)
- **XMSS** (`EthCryptographySpecs/Xmss/`) — firmas hash-based post-cuánticas; en esta copia solo el hash y los tipos, upstream ya lo completó (ver [Qué falta](#qué-falta), punto 5)

El repo separa a propósito la **spec** ejecutable (se compila a C y se linkea en
una extensión de Python) de los **teoremas** (demostraciones que Lean solo
revisa, nunca ejecuta; se apoyan en Mathlib, la biblioteca matemática de Lean). El detalle de cómo se enlazan está en
[`docs/notas-investigacion.md`](docs/notas-investigacion.md).

Tema aparte, del 21 dic 2026: en
**[`tooling/lambda-hdl/`](tooling/lambda-hdl/)** está la revisión de
[`lambdaclass/lambda-hdl`](https://github.com/lambdaclass/lambda-hdl) (un
lenguaje para describir circuitos electrónicos digitales, hecho en Lean 4) y
dos ejemplos básicos que corren con un comando: un contador y una pieza del
hash BLAKE2s. Hay además seis demos aparte, cada una en su carpeta y con su
propio Docker. Cuatro son del 23 dic 2026:
**[`tooling/lambda-hdl-alarma/`](tooling/lambda-hdl-alarma/)**, una alarma de
gas con un sensor, un botón y un LED;
**[`tooling/lambda-hdl-serie/`](tooling/lambda-hdl-serie/)**, la comunicación
serie (UART): un transmisor, un cable y un receptor, con la demostración de
que lo que se manda es lo que llega;
**[`tooling/lambda-hdl-i2c/`](tooling/lambda-hdl-i2c/)**, el bus I2C: un
controlador, un periférico y dos cables, con la demostración de que lo que se
escribe es lo que después se lee; y
**[`tooling/lambda-hdl-wifi/`](tooling/lambda-hdl-wifi/)**, una trama WiFi: un
emisor, el aire y un receptor, con la demostración de que sin ruido llega lo
que se mandó y de que un bit cambiado en el aire se nota siempre. Las otras
dos son del 30 dic 2026:
**[`tooling/lambda-hdl-guardia/`](tooling/lambda-hdl-guardia/)**, una guardia
contra la doble firma. Toma de ethlambda la regla que impide que un validador
firme dos cosas que se contradigan y la hace circuito, con la demostración de
que nunca manda firmar dos cosas que se contradigan; y
**[`tooling/lambda-hdl-filtro/`](tooling/lambda-hdl-filtro/)**, un filtro de
ruido rehecho para ir más rápido. El filtro está armado dos veces, una simple
y otra partida en etapas, con la demostración de que las dos sacan lo mismo y
la medida de cuánto más rápido va la segunda. Las cinco últimas anotan qué
piezas de lambda-hdl se usaron y qué se vio al usarlas. Nada de esto tiene
que ver con las specs de criptografía ni con `mini-stf`.

## Estado: lo que ya está cerrado

| Paso | Estado |
|---|---|
| `lake build` | Completo — 3444 jobs, exit 0, sin errores ni warnings |
| `pip install -e '.[test]'` | Completo — extensión C compilada y enlazada |
| BLS desde Python | Funciona (`from eth_cryptography_specs import bls`) |
| Verificación cruzada contra `py_ecc` | Pasa — agregación coincide byte a byte (`docs/bls_smoke.py`) |
| Suite completa de 364 vectores | **Pasó — 0 diferencias contra git** (2:57:50 el 28 sep; 2:08:52 el 15 nov) |
| Documentación del repo | Notas + mapa interactivo en `docs/` |

El `git status` limpio después de correr la suite es el resultado importante:
`pytest` acá no testea, **regenera** los 364 `tests/**/data.yaml` commiteados,
así que reproducirlos byte a byte es la señal de que la spec sigue dando los
mismos bytes. Es un test de regresión invertido.

La etapa de infraestructura está terminada: no queda nada de "hacerlo andar".

## Qué falta

Todo lo que sigue es estudio y verificación, en orden sugerido:

1. **Estudiar los `.lean` piso por piso**: seguir la tabla de
   [Empezá por acá](#empezá-por-acá), con una guía HTML por piso. El piso 1
   (`Bls/Fp.lean`) ya está hecho y el próximo es `Bls/G1.lean`.
2. **`Proofs/Kzg/CeremonyChecks.lean`** — el teorema más ambicioso del repo y el
   hueco más importante: asume la estructura `ConcreteBlsLaws` (leyes del pairing: bilinealidad,
   no-degeneración, fidelidad del mul escalar) que todavía **no** está probada
   para la implementación ejecutable. Entender qué haría falta para cerrarla.
3. **Los *native axioms* que quedan** — no hay ningún `sorry` en el repo, pero
   10 de los 492 teoremas (todos en `Proofs/Bls/Compress.lean` y
   `Proofs/Xmss/Blake2s.lean`) dependen de pasos verificados por código
   compilado en vez del kernel, el revisor central de Lean (`native_decide` y
   `bv_decide`). Uno es
   central: `uncompress_compress`. Mathlib no acepta teoremas así; upstream
   tiene abierto el issue #28 para sacar los dos `bv_decide` de Blake2s.
   Lista completa: `lake env lean docs/native_axioms.lean` (ver el mapa
   completo, "Dónde la separación no es perfecta").
4. **Ejercitar KZG desde Python** — la superficie ya está a la vista: 12
   funciones (`blob_to_kzg_commitment`, `compute_kzg_proof`,
   `verify_blob_kzg_proof_batch`, `recover_cells_and_kzg_proofs`, …) y 8
   constantes. Falta un smoke test propio al estilo de `docs/bls_smoke.py`,
   idealmente con blob → commitment → proof → verify de punta a punta.
5. **Seguirle el paso a XMSS upstream** — al 7 oct 2026 upstream (`d1331f0`, del 6 oct)
   ya tiene XMSS de punta a punta: encoding target-sum (#33, #35), firma
   Winternitz WOTS+C (#37), árbol de Merkle (#38), verificación (#40) y keygen +
   firma (#42), con el teorema de corrección `verify_keyGen_sign`
   (`Proofs/Xmss/Correctness.lean`). Cada PR trajo la spec y sus teoremas
   juntos. Ojo: sumó 4 `native_decide` nuevos (en `Proofs/Xmss/KeyGen.lean`,
   `Sign.lean` y `Verify.lean`) y sigue sin `@[export]` para XMSS, así que desde
   Python todavía no se puede llamar. El 6 oct sumó dos teoremas más: el tweak
   encoding es inyectivo (#43) y el tamaño del código target-sum (#44,
   `Proofs/Xmss/CodeSize.lean`); el número grande de ese último lo verifica el
   kernel con `decide +kernel`, no con `native_decide`. Pendientes allá: SSZ
   (#22/#23), vectores (#25), exports C/Python (#24) y CI (#11/#30). Nada de
   BLS, KZG, el binding ni el build cambió.
6. **Re-sincronizar esta copia** si queremos estudiar XMSS completo: esta copia
   está en `09deaff` y upstream ya va por `d1331f0` (8 commits, todos de XMSS:
   +6 archivos de spec, +8 de teoremas, unos 425 teoremas escritos a mano en
   vez de 357). Traer los commits nuevos acá (merge desde el clon de lectura), nunca
   al revés. El clon de lectura `~/cryptography-specs` ya no existe: antes hay
   que volver a clonarlo. Al hacerlo hay que recompilar y volver a correr
   `docs/native_axioms.lean`, porque los conteos de esta documentación son de
   `09deaff`.
7. **El paquete `mini-stf` se entregó a LambdaClass** el 25 nov 2026, en el
   commit `ecf1c53` (el paquete es
   [`tooling/hax-lean/mini-stf/`](tooling/hax-lean/mini-stf/); se entra por su
   [`PROPUESTA.md`](tooling/hax-lean/mini-stf/PROPUESTA.md)). El 26 nov
   devolvieron una revisión. Lo que se hizo con ella y lo que queda está en el
   punto 10.
8. **Lo que el paquete ya vale "en todo estado alcanzable"**:
   desde el 19 nov el génesis está en el crate (`State::from_genesis`, copiada
   de ethlambda) y hay una noción de estado alcanzable. Sobre ella valen los
   dos invariantes, la cota de validadores, `ST-4` completa, la ausencia de
   pánico de la transición y, también desde el 19 nov, `ST-7`: la hipótesis
   del historial que pedía entonces es falsa en el génesis, la establece el
   primer bloque aceptado, y eso está demostrado (teorema 24, namespace
   `G7`). Desde el 15 dic ya no la pide. De las
   propiedades del catálogo no queda ninguna sin subir a los estados
   alcanzables. Desde el 20 nov la ausencia de pánico ya no pide la cota de
   raíces por bloque (teorema 26, namespace `RZ`: sale de un invariante). Pide
   que el hash devuelva, y que la lista de attestations
   del bloque respete la capacidad de su tipo (4096), que el Rust garantiza y
   la traducción a Lean no conserva.
9. **Lo que queda abierto del paquete**, después de la revisión del 20 nov.
   Una sola cosa, que no es de la lista original: `MapaVotos` no está
   relacionado formalmente con el `HashMap` del original. Desde el 1 dic hay
   una especificación de `process_attestations` que no nombra ninguna
   estructura de datos y que el crate cumple (punto 10); que el `HashMap` de
   producción la cumpla no se puede demostrar desde acá, porque ese código no
   está en Lean. Las otras dos que
   aparecieron en la revisión se cerraron ese mismo día: el test que faltaba
   para `process_block_header`, y la diferencia con el original ante una raíz
   repetida en `justifications_roots` (`construir_mapa_de_votos` ahora usa
   `poner`, que hace lo que `HashMap::insert`, y hay un test). Lo que sí se hizo:
   descargar hipótesis de la ausencia de pánico, que desde el 18 nov cubre las doce funciones de
   `stf.rs` (`state_transition` incluida). La comparación de `H256` y el
   `HashMap` ya están (19 nov: pasaron de firmas sin contenido a
   definiciones, y dejaron de ser hipótesis). También está que las tres
   hipótesis sobre el estado se conservan de un bloque al siguiente (19 nov).
   `ST-7` desde el génesis también está (19 nov), y que el ordenamiento de
   raíces ordena (19 nov, teorema 25: lo que queda en `justifications_roots`
   está ordenado y no depende del orden de inserción). Y la cota fina de
   raíces del mapa de votos (distintas y en el historial) en lugar de "raíces
   más attestations ≤ 262144" (20 nov, teorema 26). De la lista original no
   queda nada. Lo que apareció en el camino también está: que
   `serialize_justifications` no depende del orden del mapa de votos, para
   los dos campos que escribe (20 nov, teorema 27, namespace `CAN`). Lo que
   ya
   está, para no rehacerlo: las doce funciones (17 y 18 nov), la cota de las
   listas de votos del mapa, y los dos invariantes de la ventana de slots
   justificados (dónde termina y que no pasa de su capacidad).
10. **Lo que pide la revisión de ethlambda** (26 nov 2026). No encontró un
   teorema falso ni vacío; señaló que el paquete demuestra sobre una copia
   adaptada y no sobre el código de producción, y cuatro cosas concretas.
   Qué objetaba cada punto, qué se hizo y qué quedó abierto está, punto por
   punto, en
   [`RESPUESTA_REVISION.md`](tooling/hax-lean/mini-stf/RESPUESTA_REVISION.md).
   Hecho el 27 nov, sin tocar ninguna demostración:
   - el chequeo de axiomas que frena el build (`chequear-axiomas.sh`, que
     `regenerar.sh` corre al final contra `axiomas-esperados.txt`). Desde
     el 2 dic hay además un comando único que junta los tests, el build y
     ese chequeo (`verificar.sh`). No está en CI, a propósito: es un
     producto mínimo. Desde el 10 dic la imagen base de Docker va fijada por
     digest, `regenerar.sh` chequea los binarios de Charon y Aeneas, y
     `chequear-copia.sh` compara los siete archivos copiados contra
     ethlambda. Y desde el 11 dic todo eso, más la comparación contra el
     crate y contra la especificación, se corre con un solo comando desde
     afuera del contenedor: `bash ejecutar-todo.sh` en `tooling/hax-lean`;
   - cinco tests por caminos que ninguno ejercitaba (con esos eran 18;
     desde el 3 dic son 19);
   - los textos de la propuesta: "copia adaptada" en vez de "no es una
     reimplementación", el costo completo de las reescrituras con sus
     números, la matriz por proposición con la columna "sobre el código de
     producción", los hashes de los siete archivos copiados y el commit de
     leanSpec;
   - la comparación ejecutada contra el crate real, que era su primera
     prioridad: [`tooling/hax-lean/mini-stf-diferencial/`](tooling/hax-lean/mini-stf-diferencial/)
     corre los fuentes de `mini-stf` al lado de `ethlambda-state-transition`
     (desde el 14 dic, en `db13562` con el parche que mandaron; antes, en
     `35c074b`), con el hash de ellos enchufado, y compara resultado y
     estado final. Son 16.009 transiciones, sobre estados alcanzables y mal
     formados, sin ninguna diferencia. Costó cinco líneas `cfg` en
     `src/tipos.rs`, y la traducción a Lean sale byte a byte igual. Desde el
     4 dic compara también la poda con raíces repetidas en el historial, que
     estaba en la lista de la revisión y faltaba. Desde el 10 dic los casos
     de esa comparación (26.144, contando los que los tests usan para llegar
     a un estado) se corren además por la especificación en Python y por el
     modelo en Lean. En estados alcanzables los tres coinciden. Fuera de
     ellos apareció una diferencia nueva: con una raíz pendiente repetida en
     el estado, el modelo en Lean no hace lo que hace el Python. No responde
     a la revisión: salió de validar el modelo antes de apoyarse más en él.

   - las tres primeras especificaciones funcionales (teoremas 28, 29 y 30,
     namespace `EX`): qué devuelven `slot_is_justifiable_after`,
     `attestation_data_matches_chain` e `is_valid_vote`, en los dos sentidos.
     De ahí salió un tercer punto donde el código se aparta de la
     especificación: para distancias de `2^62` slots o más la regla de los
     pronics deja de aplicarse, porque `4·delta` no entra en 64 bits. No se
     alcanza en la práctica;
   - la especificación exacta de la finalización (teorema 31, namespace
     `FIN`): `try_finalize` finaliza exactamente cuando el source supera al
     finalizado y no hay un slot justificable entre el source y el target; si
     no finaliza no toca nada, y si finaliza deja el finalizado en el source,
     la ventana corrida, el resto del estado igual y, del mapa de votos, las
     raíces posteriores al source con sus votos;
   - `process_slots` exacta y contra la especificación (teorema 32, namespace
     `PS`): deja el estado de antes con el slot pedido y la raíz guardada en
     el header, y eso es lo mismo que el `while` de leanSpec siempre que el
     hash del estado no sea cero. Con el hash en cero difieren, y también
     está demostrado: es un cuarto punto donde el código se aparta de la
     especificación, inalcanzable con SHA-256;
   - la serialización exacta (teorema 33, namespace `SER`): las raíces
     ordenadas y, por cada una, un tramo de bits con sus votos;
   - el conteo y la agregación de votos (teorema 34) y la justificación al
     alcanzar la supermayoría (teorema 35), los dos en el namespace `VOT`:
     por debajo de `3·c ≥ 2·vc` la vuelta del lazo no toca el estado, y al
     alcanzarlo justifica el target y corre `try_finalize`.

   - el costo de las reescrituras, que era la objeción 2 de la revisión (29
     nov, teorema 36, namespace `ATA`). Primero se midió contra su crate, con
     `medir.sh` en `mini-stf-diferencial`: con 65.536 raíces pendientes un
     bloque vacío tardaba 8 segundos contra 32 ms de ethlambda, y crecía con
     el cuadrado. Ahora las cuatro búsquedas cortan al encontrar, los datos
     distintos se cuentan contra los ya vistos, el mapa de votos se arma sin
     buscar cuando las raíces vienen en orden, y la serialización averigua
     las posiciones de una vez: el mismo caso tarda 15 ms. Los cuatro
     resultados nuevos dicen que los dos atajos dan lo mismo que el camino
     largo; el de `construir_mapa_de_votos` era una igualdad entre programas,
     sin hipótesis, y se fue el 3 dic con el teorema 66, cuando esa función
     pasó a ordenar las raíces que no vienen en orden. Los 130 enunciados anteriores quedaron iguales, con unas
     cuarenta demostraciones rehechas, y la base de confianza no cambió.

   - el hash, sin definición del lado de Lean (29 nov). La revisión marcaba
     que la hipótesis sobre el hash hablaba del sustituto de este crate. Ahora
     las cinco implementaciones se extraen con `--opaque` y quedan declaradas
     con `opaque`: Lean conoce su tipo y nada más, así que ningún teorema
     puede depender de qué hash es. No agrega axiomas, y los 134 resultados de ese momento
     compilaron sin tocar una demostración. No es un enunciado "para todo
     hash" adentro de Lean, y no dice nada del hash real;
   - los controles negativos de las cuarenta demostraciones rehechas (29
     nov): trece, cada uno con la prueba tal cual está y la misma alterada.

   - lo que quedaba de las especificaciones exactas (29 nov, teoremas 37, 38
     y 39, namespaces `MVX`, `HDR` y `CMP`, dieciséis resultados):
     `poner_si_falta` y `sin`; `process_block_header`, que acepta exactamente
     los bloques que cumplen seis condiciones (siete, desde el parche), con el estado que deja y el
     error de cada rechazo; y `process_attestations` entera: las seis vueltas
     del lazo que faltaban, que el primer error corta y lo que sigue no toca
     nada, y los cuatro rechazos previos al lazo con su condición exacta. De
     paso quedó demostrado algo que su revisión ya señalaba: un bloque
     rechazado por `SlotGapTooLarge` puede dejar los checkpoints ya anclados.
     El teorema agrega que es el único rechazo del header que modifica el
     estado;
   - las dos piezas que `process_attestations` dejaba dichas como "lo que
     devuelve" (30 nov, teoremas 40 y 41, namespaces `DAT` y `SEG`, nueve
     resultados): `contar_datos_distintos` devuelve la cantidad de datos
     distintos del bloque, dicha como el largo de cualquier lista sin
     repetidos con exactamente esos datos; y el mapa de votos que se arma
     desde el estado tiene las raíces pendientes en orden, cada una con su
     tramo de la lista plana de votos. Esto último pide que las raíces
     pendientes no se repitan, que vale en todo estado alcanzable;
   - la ida y vuelta (30 nov, teorema 42, namespace `IDA`, cinco
     resultados): armar el mapa de votos desde el estado y volver a
     serializarlo devuelve el mismo estado. Hizo falta un invariante nuevo,
     que las raíces pendientes están en orden en todo estado alcanzable. De
     ahí sale el primer enunciado que da el estado final de
     `process_attestations` a partir de la lista de attestations, para la
     lista vacía: un bloque sin attestations deja el estado igual;
   - el lazo de attestations entero, attestation por attestation (30 nov,
     teorema 43, namespace `ESP`, siete resultados). `Paso` dice qué hace
     una attestation sobre el estado, el mapa de votos y el error anotado,
     en ocho casos con condiciones escritas sin `RustM`; el lazo es un
     `Paso` por attestation; y un bloque que `process_attestations` acepta
     deja el estado de armar el mapa, correr las attestations y serializar.
     Es el primer paso de la meta de fondo;
   - que esa descripción determina un único estado (30 nov, teorema 44,
     namespace `UNI`, cinco resultados): dos `Paso` desde lo mismo llegan a
     lo mismo, y un bloque aceptado deja el único estado que cumple la
     descripción. Hizo falta corregir el teorema 43: la entrada del target
     tenía que estar en la primera posición donde está la raíz, no en una
     cualquiera;
   - el mapa de votos como diccionario (30 nov, teorema 45, namespace `DIC`,
     nueve resultados): cada operación dicha como "los votos de tal raíz",
     el lazo entero (`PasoD`), de dónde parte y qué se escribe. Un bloque
     aceptado queda descrito de punta a punta sin las dos listas paralelas
     del crate;
   - qué raíces sobreviven a una finalización, sin el `HashMap` (30 nov,
     teorema 46, namespace `RTS`, seis resultados): el mapa de raíces a
     slots tiene, para cada raíz, el último slot posterior al finalizado
     donde aparece en el historial. Con eso el bloque aceptado queda
     descrito sin nombrar ninguna llamada;
   - el primer tramo del puente contra el modelo en Lean de la
     especificación (1 dic, teorema 47, namespace `MOD`, siete resultados,
     en `teoremas/ContraLeanSpec.lean`). El modelo es `formal-leanSpec`, de
     NyxFoundation, sumado al build como dependencia fijada a un commit: no
     tiene licencia, así que no se copia, y `regenerar.sh` lo baja. Lo
     demostrado hasta acá: la consulta a la ventana de slots justificados
     del modelo responde lo mismo que las dos primeras guardas de
     `is_valid_vote`;
   - las cinco guardas del voto contra el modelo (1 dic, teorema 48, seis
     resultados): un voto que cuenta pasa las cinco guardas del modelo, uno que
     el crate descarta deja el modelo como estaba, y uno que invalida el bloque
     también lo rechaza el modelo. Lleva una hipótesis: la distancia al
     finalizado menor que `2^62`, que es una diferencia real con la
     especificación;
   - del voto que cuenta a la decisión de los dos tercios, contra el modelo
     (1 dic, teorema 49, siete resultados): la suma de participantes y el
     conteo del modelo son los del crate; `Rep` relaciona el diccionario de
     votos del modelo con el nuestro; y en tres de los ocho casos de `PasoD`
     —sin participantes, un participante que no es validador, y sumar sin
     llegar a los dos tercios— el modelo hace lo mismo;
   - justificar sin finalizar, contra el modelo (1 dic, teorema 50, cinco
     resultados): el modelo deja lo mismo que el crate, con una hipótesis
     que es una diferencia real: que el target y el justificado vigente no
     tengan el mismo slot. Con slots iguales el modelo conserva el
     justificado viejo y el crate toma el target. `sin_empate` muestra que
     la hipótesis sale de un invariante;
   - ese invariante (1 dic, teorema 51, namespace `JB`, cinco resultados,
     en `ProofObligations/Lazo.lean`): el slot del justificado vigente está
     marcado como justificado en todo estado alcanzable desde el génesis, y
     por eso ahí un voto que cuenta nunca tiene el target en ese slot. El
     empate no ocurre;
   - finalizar, y los ocho casos del paso juntos, contra el modelo (1 dic,
     teorema 52, seis resultados): `paso_modelo` dice que, para una
     attestation, si el crate no anota error el modelo acepta y deja lo
     mismo, y si anota un error el modelo rechaza. El criterio del modelo
     para qué raíces sobreviven a una finalización resulta ser el del
     teorema 46;
   - el lazo entero contra el modelo (1 dic, teorema 53, tres resultados):
     `corre_modelo` encadena el paso sobre todas las attestations del
     bloque, contra el `foldlM` del modelo. Los dos cortan igual en el
     primer error;
   - la primera punta (1 dic, teorema 54, cinco resultados): si el crate
     pasa sus cuatro guardas previas al lazo, el modelo pasa las suyas, y
     arranca de un acumulador que corresponde al estado. Hubo que demostrar
     que la cuenta de datos distintos del modelo, que usa `eraseDups` sobre
     una igualdad booleana derivada, es la del crate;
   - la segunda punta (1 dic, teorema 55, siete resultados): el estado que
     el modelo escribe al final corresponde al que escribe el crate. El
     modelo ordena las raíces con `mergeSort`; no se comparan los dos
     algoritmos, sino que una lista ordenada y sin repetidos es única.
     Hubo que demostrar un hecho nuevo sobre el crate: cada lista de votos
     tiene exactamente tantos votos como validadores;
   - la función entera (1 dic, teorema 56, cinco resultados): sobre estados
     que se corresponden, si el crate acepta las attestations de un bloque
     el modelo las acepta y los estados que quedan se corresponden, y si el
     crate las rechaza el modelo las rechaza. De ahí sale la vuelta: lo que
     el modelo acepta, el crate no lo rechaza;
   - lo que el modelo acepta, el crate lo acepta (1 dic, teorema 57, cuatro
     resultados): junta lo anterior con el teorema de ausencia de pánico.
     Es la forma del enunciado que pide la revisión, para
     `process_attestations`. En un estado alcanzable quedan dos hipótesis:
     no más de 4096 attestations, y targets con slot
     menor que `2^62`;
   - el header (1 dic, teorema 58, tres resultados): si el crate acepta el
     header, el modelo lo acepta y los estados se corresponden. Va en una
     sola dirección: el modelo no calcula hashes, no chequea la raíz del
     padre, y acepta headers que el crate rechaza. Apareció una tercera
     diferencia entre el código y el modelo: al anclar los checkpoints en
     el primer bloque el código les deja el slot y el modelo lo pone en 0;
   - la transición entera (1 dic, teorema 59, siete resultados): si el
     crate acepta el bloque, el modelo lo acepta, y los estados que quedan
     se corresponden. Es un refinamiento en una dirección, y se puede
     aplicar bloque tras bloque;
   - la hipótesis del anclaje (1 dic, teorema 60, seis resultados): vale en
     todo estado alcanzable. Sobre un estado alcanzable, a la transición
     contra el modelo le queda una hipótesis: targets con slot menor que `2^62`;
   - desde el génesis (1 dic, teorema 61, tres resultados): toda secuencia
     de bloques que el crate acepta desde el génesis, el modelo la acepta
     desde el suyo, y los estados finales se corresponden. El puente
     termina acá.

   Con esto están las ocho especificaciones funcionales que listaba la
   revisión, las que habían quedado afuera, y una descripción del lazo de
   attestations que determina un único estado final, dicha sobre un
   diccionario y sin nombrar ninguna llamada. Del puente contra el
   modelo de la especificación no queda ninguna hipótesis sin demostrar: la
   raíz cero del checkpoint del génesis se probó el 3 dic (teorema 64). El
   teorema de que si el bloque es válido según la especificación se acepta
   está para
   `process_attestations`. Para la transición entera no se puede enunciar
   contra este modelo, que no calcula hashes: ahí lo demostrado es que el
   código es por lo menos tan estricto, y que cuando acepta deja lo mismo. La
   diferencia que había ante un empate de slots (el modelo conserva el
   justificado viejo y el código de ethlambda tomaba el target) la cerró el
   parche del 14 dic.

   Queda, en el orden que ellos recomiendan:
   - el refinamiento hacia producción. Para el mapa de votos está la
     especificación sin estructuras de datos y su unicidad (1 dic, teorema
     62, siete resultados): cualquier implementación que la cumpla deja el
     mismo estado. Desde el 3 dic cubre también el rechazo (teorema 65,
     cuatro resultados): mismo resultado, mismo error y mismo estado. Desde
     el 4 dic está para la transición entera, aceptando y rechazando
     (teorema 68, nueve resultados). Que el `HashMap`
     de producción la cumple no se puede
     demostrar desde acá, porque ese código no está en Lean. Del hash
     queda lo que no se puede hacer sin cambiar el Rust: que las funciones
     lo reciban como argumento, para poder enunciar "para todo hash";
   - del costo: nada está demostrado, sólo medido. `sin` y `filtrado`
     dejaron de copiar el mapa el 3 dic (pasan cada lista de votos sin
     copiarla; justificar costaba el doble que ethlambda y ahora tarda lo
     mismo; mismos enunciados, sin resultados nuevos). El último caso que
     costaba el cuadrado de la cantidad de raíces pendientes, un estado que
     las trae desordenadas, que la STF
     no escribe pero un ancla de checkpoint-sync puede traer (38 segundos
     con 65.536 raíces, casi once minutos con 262.100), se sacó el 3 dic
     (teorema 66, ocho resultados): se ordenan los índices de las raíces por
     mezcla, un chequeo demostrado valida ese orden y el mapa se arma con
     las claves en orden. Las mismas entradas tardan 21 y 107 ms. Que el
     ordenamiento por mezcla ordena se demostró el 4 dic (teorema 67, siete
     resultados): el chequeo responde que sí siempre, y el camino cuadrático,
     que sigue escrito como respaldo, no corre en ningún estado. Antes (2
     dic, teorema 63, cuatro
     resultados) se había demostrado que en todo estado alcanzable el mapa
     de votos se arma por el camino de una pasada. Qué contiene el mapa
     cuando hay raíces pendientes repetidas tiene enunciado desde el 14
     dic (teorema 70, cinco resultados): los votos de la última aparición,
     en cualquier estado. Ningún estado alcanzable las tiene repetidas.
     Y un bloque rechazado por traer demasiados datos distintos
     costaba el doble que en ethlambda (14,5 ms contra 7,8), porque el
     error informa cuántos son y los contaba cada uno contra los
     anteriores. Desde el 4 dic los ordena y cuenta dónde cambian (teorema
     69, nueve resultados): tarda 8,0 ms, y está demostrado que el número
     es el mismo.

   Las cinco mejoras que proponen para el código de ethlambda (el empate de
   `max_by_key`, el anclaje antes de `SlotGapTooLarge`, las sumas chequeadas,
   los `as usize`, llevar los tests a su crate) las hicieron ellos, más una
   sexta, el slot de los checkpoints en el primer bloque. Mandaron el parche
   como archivo; no lo van a publicar como commit. El 14 dic se incorporó a
   `mini-stf`: se rehicieron las demostraciones y se repitió la comparación,
   sin diferencias. Contra la especificación en Python tampoco queda ninguna.
   El 15 dic se sacaron las cinco hipótesis que el parche volvió
   innecesarias: en `ST-7`, en el puente, y en que el header y
   `try_finalize` no entran en pánico. `ST-7` quedó con la única hipótesis
   del catálogo.
   El 16 dic se buscaron las demás que sobraban: ningún resultado pide ya
   `usize` de 64 bits (lo pedían 89).

## Entorno

Todo vive en esta carpeta. El build se rehízo el 12 nov 2026 con `elan` (Lean)
y `uv` (Python 3.12; el repo pide >= 3.10). `~/.elan/bin` y `~/.local/bin` no
están en el `PATH` por defecto.

```bash
cd ~/eth-crypto-study
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake build                                          # verde: 3444 jobs
.venv/bin/python docs/bls_smoke.py                  # ALL CHECKS PASSED
.venv/bin/python -c "from eth_cryptography_specs import bls, kzg"
lake env lean docs/native_axioms.lean               # qué teoremas dependen de native axioms (~3 min)
```

Si se borra `.lake/`: `lake exe cache get && lake build` (lo primero baja
Mathlib ya compilado; sin eso, compilarlo lleva horas).
Si se borra `.venv/` (el `python3 -m venv` de antes ya no sirve: hace falta
Python >= 3.10):

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv "pytest==9.0.3" "ruamel.yaml==0.19.1" "py_ecc==8.0.0" "setuptools>=68" wheel
PATH="$HOME/.elan/bin:$PATH" uv pip install --python .venv --no-build-isolation -e .
```

El último paso dispara `lake build` vía `setup.py`.

Para correr la suite de vectores, dos cosas aprendidas a golpes —con
`caffeinate` y sin que el equipo se suspenda, o no avanza; y no extrapolar
el ritmo, porque los datos de prueba se comparten en una caché (`lru_cache`) y
los primeros casos de
cada handler pagan todo el cómputo:

```bash
cd ~/eth-crypto-study
caffeinate -i -s .venv/bin/python -m pytest -q      # completa, ~3 h
caffeinate -i -s .venv/bin/python -m pytest bindings/python/tests/kzg -k compute_challenge
caffeinate -i -s -w <PID>                           # si ya está corriendo
```

## Cómo retomar

1. Pasarle **`~/eth-crypto-study`** como carpeta de trabajo.
   Es la única que hace falta: acá están las fuentes, el build, el venv y los
   vectores. No hace falta agregar `~/cryptography-specs`.
2. Leer [`docs/RETOMAR.md`](docs/RETOMAR.md) — el estado detallado y los comandos.
3. Elegir una de las tareas de **Qué falta** de acá arriba.
4. Recordar la regla: se commitea y pushea **solo** en este repo. Nunca a
   `ethereum/cryptography-specs`.

## Documentación generada

- [`docs/propuesta-foda.html`](docs/propuesta-foda.html): la propuesta, cómo se implementa, FODA y preguntas abiertas
- [`docs/leaner-stf-spec.html`](docs/leaner-stf-spec.html): el EVM en Lean (`leanerSTFSpec`), los cinco lenguajes que encadena y la regla que prohíbe los native axioms
- [`docs/verified-zkevm.html`](docs/verified-zkevm.html): el paraguas Verified zkEVM y el puente Rust ↔ Lean (`hax`, Aeneas), con ejemplos reales
- [`docs/gasper-lean4.html`](docs/gasper-lean4.html): Casper FFG demostrado en Lean, los tres repos de Nyx Foundation y los dos bugs críticos que el Lean encontró en la spec
- [`docs/verified-consensus.html`](docs/verified-consensus.html): el protocolo de consenso candidato (*decoupled consensus*) formalizado entero, el 2% del repo que lee un humano, los testigos contra el teorema vacío y las tres vías para atarlo a un cliente Rust
- [`docs/ethlambda-por-donde-empezar.md`](docs/ethlambda-por-donde-empezar.md): **qué pedazo de ethlambda sería candidato a la vía Rust → Lean**. El mapa de pureza de los crates, el archivo de 89 líneas que propongo como primer experimento, sus cuatro teoremas, y la alternativa barata del oráculo
- [`docs/repos-comparados.md`](docs/repos-comparados.md): cuadro sinóptico de los cinco repos en una sola página
- [`docs/mapa-completo.html`](docs/mapa-completo.html): big picture, spec ejecutable vs teoremas, pisos de estudio
- [`docs/fp-paso-a-paso.html`](docs/fp-paso-a-paso.html): guía del piso 1, `Bls/Fp.lean` y sus teoremas
- [`docs/RETOMAR.md`](docs/RETOMAR.md) — dónde quedamos y cómo volver a arrancar
- [`docs/notas-investigacion.md`](docs/notas-investigacion.md) — todo lo aprendido del repo
- [`docs/architecture-map.html`](docs/architecture-map.html) — mapa de arquitectura: módulos por dentro y por qué spec-first
- [`docs/bls_smoke.py`](docs/bls_smoke.py) — verificación end-to-end de BLS contra `py_ecc`
- [`docs/native_axioms.lean`](docs/native_axioms.lean) — lista los teoremas que dependen de native axioms
- [`docs/README-upstream.md`](docs/README-upstream.md) — README original del proyecto
