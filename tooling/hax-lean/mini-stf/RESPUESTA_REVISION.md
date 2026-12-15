# Respuesta a la revisión de `mini-stf`, punto por punto

Estado al **14 dic 2026**, con el parche de ethlambda incorporado.

Este documento recorre la revisión que nos devolvieron el 26 nov 2026, en el
mismo orden y con los mismos números, y dice para cada punto qué objetaba, qué
hicimos y qué quedó sin resolver. El detalle de cada cosa está en
[`PROPUESTA.md`](PROPUESTA.md) ([`PROPOSAL.md`](PROPOSAL.md) en inglés); acá va
sólo lo necesario para ubicarlo.

El paquete hoy: 30 tests de Rust, 329 resultados demostrados en Lean, cero
`sorry`, y una base de confianza de 15 axiomas distintos, listada y chequeada
en cada build. Cuando se entregó eran 13 tests y 102 resultados.

**Contra qué código.** Desde el 14 dic todo está rehecho contra su código **con
el parche que nos mandaron**: `ethlambda` en `db13562` más el parche, que está
copiado sin tocar en
[`../mini-stf-diferencial/parche/`](../mini-stf-diferencial/parche/). Lo
traducido, las demostraciones, la comparación ejecutada y los casos por la
especificación son de esa versión. Lo que abajo tiene una fecha anterior se
corrió contra `35c074b`, sin el parche.

## Resumen

| # | Punto de la revisión | Estado |
|---|---|---|
| 1 | La brecha entre el modelo verificado y el Rust real | **Resuelto en parte.** Demostrar que el código de producción hace lo mismo que nuestro Rust adaptado no lo podemos hacer nosotros: ese código no está en Lean, y lo que hay es la comparación ejecutada. Lo que sí podíamos está hecho, para la transición entera: una descripción de qué tiene que hacer que no nombra ninguna estructura de datos, con la demostración de que nuestro Rust la cumple y de que determina el resultado y el estado |
| 2 | La regresión de rendimiento estaba subestimada | **Resuelto**, con mediciones y no con una cota demostrada. El último caso que costaba el doble, el bloque rechazado por demasiados datos distintos, tarda ahora lo mismo que en ethlambda |
| 3 | El chequeo de axiomas no impedía agujeros nuevos | **Resuelto**, salvo la CI, que decidimos no poner |
| 4 | Cobertura de seguridad y terminación, no de corrección funcional | **Resuelto** para `process_attestations`; para la transición entera, en la dirección que el modelo de la especificación permite |
| 5 | Los tests no comparaban las dos implementaciones | **Resuelto** |
| 6 | "No entra en pánico" necesitaba una formulación más precisa | **Resuelto**: se corrigió la redacción. Ahora dice que el resultado es sobre el programa traducido, bajo sus hipótesis, y lista lo que no cubre |
| 7 | `ST-5` no debía contarse como transferida | **Resuelto**: se corrigió la redacción. La matriz tiene una columna "sobre el código de producción", y ahí `ST-5` figura como no enunciada y no demostrada |
| — | Cinco mejoras para el código de ethlambda, y una sexta que apareció después | **Hechas por ustedes, en el parche, e incorporadas acá.** Las seis están en la versión que este paquete traduce, con las demostraciones y la comparación rehechas. El parche no está publicado en su repositorio |
| — | Mantenimiento y reproducibilidad | Cinco de seis hechas y una en parte: la CI |

## Hallazgos principales

### 1. La brecha entre el modelo verificado y el Rust real

**Qué objetaba.** Tres cosas. Que "no es un fork ni una reimplementación" era
demasiado fuerte. Que la hipótesis sobre el hash hablaba del sustituto de este
crate, sin una generalización enunciada. Y que faltaba una interfaz abstracta
para hash, colecciones y mapas, con un refinamiento demostrado entre el Rust de
producción, el Rust adaptado y lo extraído a Lean.

**Qué hicimos.**

- El texto. La propuesta dice "copia adaptada de la STF, hecha para poder
  traducirla; no es el código de producción", y lista los sustitutos.
- El hash. Del lado de Lean ya no tiene definición: las cinco implementaciones
  se extraen con `--opaque` y quedan declaradas con `opaque`. Lean conoce su
  tipo y nada más, así que ningún teorema puede depender de qué hash es.
- La comparación ejecutada contra su crate
  ([`../mini-stf-diferencial/`](../mini-stf-diferencial/)): los fuentes de
  `mini-stf` al lado de `ethlambda-state-transition` en `db13562` con el parche,
  con el hash de ustedes enchufado. Son 16.009 transiciones, sobre estados
  alcanzables y mal formados, comparando resultado y estado final, sin ninguna
  diferencia.
- Una especificación sin estructuras de datos (teorema 62, namespace `ABS`).
  `ABS.DejaA` dice qué deja un bloque que `process_attestations` acepta sin
  nombrar el mapa de votos del crate ni el `HashMap` de la biblioteca estándar.
  `ABS.acepta_dejaA` prueba que el crate la cumple y que deja **un único
  estado posible**. Cualquier otra implementación que la cumpla deja ese mismo
  estado.
- La misma especificación para la función entera, con el rechazo (teorema
  65). `ABS.HaceA` dice todo lo que `process_attestations` puede devolver y
  el estado que deja, acepte o rechace. `ABS.process_attestations_haceA`
  prueba que el crate la cumple y que determina **un único resultado y un
  único estado**: cualquier otra implementación que la cumpla acepta y rechaza
  lo mismo, con el mismo error, y deja el mismo estado.
- La misma especificación para la transición entera (teorema 68, namespace
  `TRA`). `TRA.TransicionA` dice todo lo que `state_transition` puede
  devolver y el estado que deja, acepte o rechace: el slot, la raíz que se
  guarda en el header, el header, las attestations y el chequeo de la raíz
  del estado, en ese orden. No nombra el mapa de votos, ni el `HashMap`, ni
  ninguna función del crate; del hash no supone nada.
  `TRA.state_transition_transicionA` prueba que nuestro Rust adaptado la
  cumple y que determina **un único resultado y un único estado**.
- La propuesta dice ahora en qué se apoya cada eslabón:

  | Eslabón | En qué se apoya |
  |---|---|
  | Rust de producción ↔ Rust adaptado | la comparación ejecutada: evidencia, no demostración |
  | Rust adaptado ↔ definiciones en Lean | hax, Charon y Aeneas: confianza en las herramientas |
  | definiciones en Lean ↔ especificación abstracta | demostración |

**Qué quedó sin resolver, y por qué.**

- Que el código de producción cumple la especificación abstracta. No se puede
  enunciar desde acá: ese código no está en Lean. Cinco de las doce funciones
  de la transición y tres de las seis de la ventana no se traducen tal cual, y
  por eso se reescribieron. Antes del parche eran cuatro y ninguna: los chequeos
  que agrega usan `usize::try_from` y closures, que no se traducen.
- "Para todo hash". Las funciones de la STF no reciben el hash como argumento,
  así que en Lean no hay sobre qué cuantificar. Pide cambiar el Rust.
- La serialización y la merkleización SSZ reales. Los teoremas hablan de las
  listas, no de la representación.
- Los modelos escritos a mano de la biblioteca estándar (`HashMap`, `isqrt`,
  `mem::take`, `bool::then`, la comparación de arreglos). Son definiciones
  nuestras de lo que hace la std.

### 2. La regresión de rendimiento estaba subestimada

**Qué objetaba.** Que la propuesta nombraba un solo costo y había más:
`contar_datos_distintos` cuadrática, `construir_mapa_de_votos` cuadrática,
`claves_ordenadas` con ordenamiento por inserción, `sin` y `filtrado` que
copian, y cuatro búsquedas sin corte temprano.

**Qué hicimos.**

- Medirlo contra su crate (`medir.sh` en `mini-stf-diferencial`). Con 65.536
  raíces pendientes y un bloque vacío, `mini-stf` tardaba 8 segundos contra
  32 ms de ethlambda, y crecía con el cuadrado.
- Arreglar lo que se podía sin cambiar lo demostrado. Las cuatro búsquedas
  cortan al encontrar. Cada dato se compara con los distintos ya vistos, que
  en un bloque válido son a lo sumo ocho. El mapa de votos se arma sin buscar
  cuando las raíces vienen en orden. La serialización averigua las posiciones
  de una vez. El mismo caso tarda 15 ms.
- Demostrar que los atajos no cambian lo que se calcula (teorema 36,
  namespace `ATA`).
- Demostrar qué camino de `construir_mapa_de_votos` corre en un estado
  alcanzable (teorema 63, namespace `RAP`). `RAP.camino_rapido_alcanzable`:
  en todo estado alcanzable desde el génesis el mapa de votos se arma por el
  camino de una pasada. `RAP.camino_lento_no_alcanzable`: si no se toma ese
  camino, el estado no es alcanzable.
- Sacar el último caso que costaba el cuadrado de la cantidad de raíces
  pendientes, el de un estado que las trae **desordenadas** (teorema 66).
  La STF nunca escribe un estado así, pero un ancla de checkpoint-sync mal
  formada puede traerlo. Ahora, cuando las raíces no vienen en orden, se
  ordenan sus índices por mezcla, un chequeo valida ese orden y el mapa se
  arma con las claves en orden. Con las raíces al revés, 65.536 pasaron de
  38 segundos a 21 ms, y 262.100 de casi once minutos a 107 ms; ethlambda
  tarda 28 y 144 ms.
  `NP6.orden_valido_total`: si el chequeo dice que sí, el orden nombra cada
  índice una vez y recorre las raíces sin bajar.
  `SEG.construir_mapa_entradas`: por cualquiera de los caminos, el mapa tiene
  una entrada por raíz pendiente, con sus votos, y nada más.
- Demostrar que el ordenamiento por mezcla ordena (teorema 67, namespace
  `MZ`), que era lo que el paso anterior dejaba sin demostrar.
  `MZ.ordenar_indices_ordena`: lo que devuelve tiene todos los índices, una
  vez cada uno, en orden por raíz y, a igual raíz, por índice.
  `MZ.orden_valido_de_ordenar`: el chequeo le responde que sí, siempre.
  `MZ.construir_mapa_sin_buscar`: armar el mapa de votos es, en cualquier
  estado, el camino de una pasada o el que arma desde el orden. El camino
  cuadrático sigue escrito como respaldo y no corre en ningún estado, tampoco
  en uno cargado de afuera. El código no cambió.
- El ordenamiento por inserción de `claves_ordenadas` es el mismo, y dejó de
  costar el cuadrado. Por cualquiera de los dos caminos el mapa de votos se
  arma con las claves en orden, así que al serializar quedan fuera de lugar
  sólo las raíces que agregó el bloque, a lo sumo ocho. Esto sale de cómo
  está escrito el código y de las mediciones: no es un teorema.
- Sacar la copia de `sin` y `filtrado`, que era lo último de la lista.
  Armaban el mapa nuevo copiando cada lista de votos; ahora la sacan del
  mapa viejo y la pasan sin copiarla (`tomar_votos`). Justificar costaba el
  doble que ethlambda y en las mediciones ahora tarda lo mismo: con 16.384
  raíces pendientes, 4,4 ms contra 4,9; con 4.096 raíces y 1.024
  validadores, 8,2 ms contra 8,3. Los enunciados sobre `sin` y `filtrado`
  son los mismos, vueltos a demostrar sobre el código nuevo, y los axiomas
  de los resultados no cambiaron.
- Sacar las 8.386.560 comparaciones del bloque rechazado por traer
  demasiados datos distintos, que la revisión nombraba (teorema 69). El
  error informa cuántos son, así que hay que contarlos todos. Ahora, apenas
  los distintos pasan de ocho, se ordenan los índices de los datos por
  mezcla, un chequeo valida ese orden y se cuentan las posiciones donde el
  dato cambia. Con 4096 attestations distintas pasó de 14,5 ms a 8,0;
  ethlambda tarda 7,8. En un bloque válido corre lo de antes.
  `DAT.contar_datos_exacta`: el enunciado es el de antes, palabra por
  palabra, y vale por los dos caminos: lo que devuelve es el largo de una
  lista sin repetidos con exactamente los datos del bloque.
  `NP6.orden_de_datos_valido_total`: si el chequeo dice que sí, cada
  attestation aparece en el orden y cada dato va después del anterior o es
  igual. Que este ordenamiento ordena no está demostrado ni hace falta: si
  el chequeo dijera que no, se cuenta por el camino de antes.
- Escribir el costo completo en la propuesta, con los números.
- Enunciar qué contiene el mapa de votos con raíces pendientes repetidas
  (14 dic, teorema 70). `REP.construir_mapa_ultima` vale para cualquier
  estado, sin hipótesis: el mapa no repite claves, sus claves son las raíces
  pendientes, y los votos de cada raíz son el segmento de su última
  aparición, como en el `collect` de ustedes. Antes lo cubrían sólo los
  tests y la comparación ejecutada. Ningún estado alcanzable las tiene
  repetidas, así que es sobre estados que la STF no escribe.

**Qué quedó sin resolver.**

- Los teoremas 63, 66, 67 y 69 dicen qué camino corre y qué deja, no cuánto
  tarda. El costo no está modelado en Lean: los tiempos salen de las
  mediciones.
- Una raíz pendiente nueva recorre el mapa entero antes de agregarse. Son a
  lo sumo ocho por bloque: con 65.536 raíces pendientes y ocho nuevas, 21 ms
  contra 33 de ethlambda.
- De lo que recomendaba la revisión está el ordenamiento eficiente y
  traducible, que es la mezcla, para las raíces y para los datos. La
  estructura con índice auxiliar no está: el mapa de votos es una lista, y
  de ahí sale el punto anterior.

La recomendación de la revisión sigue en pie en lo que toca al costo: está
medido sobre entradas elegidas por nosotros, no acotado. Antes de producción
habría que medirlo en su entorno.

### 3. El chequeo de axiomas no impedía agujeros nuevos

**Qué objetaba.** Que `axiomas.py` clasificaba todo axioma desconocido como
"modelo" y sólo fallaba ante `sorryAx`, que `regenerar.sh` no lo corría, y que
hacía falta un chequeo que fallara ante cuatro cosas, dentro de
`regenerar.sh` y en CI.

**Qué hicimos.**

- `chequear-axiomas.sh`, que `regenerar.sh` corre al final contra
  `axiomas-esperados.txt`. Falla ante cada una de las cuatro cosas pedidas:

  | Pedido | Cubierto |
  |---|---|
  | cualquier axioma fuera de una lista exacta | sí |
  | cambios en las dependencias de cada teorema | sí |
  | teoremas faltantes, duplicados o adicionales | sí |
  | referencias no completamente calificadas a funciones extraídas | sí |

  Falla también ante un `sorry` y ante una declaración `axiom` u `opaque`
  nueva en los archivos escritos a mano.
- `verificar.sh`: tests de Rust, extracción, build de Lean y chequeo de
  axiomas en un solo comando, con un solo código de salida. Probado sobre un
  clon limpio del repositorio tres veces. El 2 dic, con el paquete de ese día:
  18 tests, build de 1759 jobs, 277 resultados, salida 0; con un test roto a
  propósito, sale con error. Y el 4 dic, con el commit `240d368`: 19 tests,
  build de 1759 jobs, 311 resultados, 16 axiomas, salida 0. Y el 10 dic,
  con el commit `b17bde9`, que ya trae el teorema 69: 20 tests, build de
  1759 jobs, 320 resultados, 16 axiomas, salida 0.
- `../ejecutar-todo.sh` (11 dic): un comando que se corre afuera del
  contenedor y no pide más que Docker y red. Arma la imagen si no está,
  corre `verificar.sh` y después las demás comprobaciones que se entregan (la
  comparación contra su crate, los mismos casos por la especificación y el
  chequeo de los archivos copiados), y sale con 0 sólo si todas dieron bien.
  No agrega chequeos. Probado sobre un clon limpio y con volúmenes de Docker
  nuevos: siete pasos en `ok`, salida 0, 45 minutos y medio. Repetido el
  15 dic con el parche de ustedes, armando también la imagen de cero: siete
  pasos en `ok`, salida 0, 51 minutos.
- `../Dockerfile.paquete` (11 dic): una imagen, `mini-stf-todo`, con las
  herramientas y el código adentro. `docker run` sobre ella corre esos
  mismos pasos sin clonar ni montar nada. Corrida recién armada: siete
  pasos en `ok`, salida 0, 28 minutos y medio. No está publicada en un
  registro: se arma con `bash armar-paquete.sh`. El 13 dic la corrieron
  ustedes en otra máquina, con el commit `73174d9`: los siete pasos en `ok`.

**Qué quedó sin resolver.** La CI. No la pusimos: el paquete es un producto
mínimo y una CI no agrega nada a lo demostrado, sólo corre ese mismo comando.
Si la quieren en la suya es un paso: armar la imagen del `Dockerfile` y correr
`bash verificar.sh` adentro.

### 4. Cobertura de seguridad y terminación, no de corrección funcional

**Qué objetaba.** Que una implementación que rechace todos los bloques cumple
buena parte de lo demostrado. Pedía un teorema de refinamiento —"si el bloque
cumple las condiciones de validez de la especificación, la transición lo
acepta y produce exactamente el estado especificado"— y, como pasos
intermedios, ocho especificaciones exactas.

**Qué hicimos: las ocho especificaciones.**

| Pedido | Teorema | Namespace |
|---|---|---|
| `slot_is_justifiable_after`, incluido el overflow | 28 | `EX` |
| `attestation_data_matches_chain`, caracterización completa | 29 | `EX` |
| `is_valid_vote`, en función de sus cinco guardas | 30 | `EX` |
| conteo y agregación de votos | 34 | `VOT` |
| justificación al alcanzar la supermayoría | 35 | `VOT` |
| finalización sin slots justificables intermedios | 31 | `FIN` |
| serialización completa del estado | 33 | `SER` |
| `process_slots` contra el lazo de la especificación | 32 | `PS` |

Después se sumaron las que no estaban en la lista: `process_block_header` y
`process_attestations` enteras, rama por rama, y el lazo de attestations
attestation por attestation (teoremas 37 a 46); y `process_block` y
`state_transition`, qué devuelven en cada una de sus ramas (teorema 68).

**Qué hicimos: el refinamiento.** Lo demostramos contra un objeto formal: el
modelo en Lean de leanSpec que mantiene NyxFoundation (`formal-leanSpec`),
importado sin tocarlo y fijado a un commit. Está en
[`teoremas/ContraLeanSpec.lean`](teoremas/ContraLeanSpec.lean), teoremas 47
a 61, más el 64, que cierra la última hipótesis y está en
`teoremas/ProofObligations/Genesis.lean`.

- **`process_attestations`.** Es la frase de la revisión, para esta función.
  `MOD.modelo_acepta_crate_acepta`: si el modelo de la especificación acepta
  las attestations de un bloque, el crate las acepta y deja el estado
  correspondiente. `MOD.acepta_sii_modelo`: el crate acepta exactamente lo
  que acepta el modelo.
- **La transición entera.** `MOD.transicion_modelo_desde_genesis` y
  `MOD.desde_genesis_modelo`: todo bloque, y toda secuencia de bloques desde
  el génesis, que el crate acepta, el modelo lo acepta, y los estados finales
  se corresponden.

**Qué quedó sin resolver.**

- Para la transición entera la frase de la revisión **no se puede demostrar
  contra ese modelo**, y lo que hay es la dirección contraria. El modelo no
  calcula hashes: no chequea la raíz del padre, ni la raíz del estado final,
  ni tiene el límite del historial. Acepta bloques que el crate rechaza. Lo
  demostrado es que el crate es por lo menos tan estricto, y que cuando
  acepta deja lo mismo.
- Las hipótesis que quedan son dos: `usize` de 64 bits, y los targets del
  bloque con slot menor que `2^62`. Había una tercera, sólo para arrancar del
  génesis: que la raíz del checkpoint inicial es la raíz cero. Está
  demostrada (teorema 64, `GZ.genesis_raiz`) y ya no se pide.
- La correspondencia entre estados mira los campos que usan las funciones.
  Quedan afuera la config, el contenido de los validadores, y las raíces y el
  proponente del último header.
- Se compara aceptar contra rechazar, no el tipo de error.
- El modelo es de terceros. Que sea fiel al leanSpec en Python no se
  demuestra acá. Desde el 10 dic se los corre a los dos sobre los 26.144
  casos de la comparación ejecutada, con leanSpec en `cce7955`: dejan el mismo
  estado en 16.132 bloques aceptados y otro en 44, que traen una raíz
  pendiente repetida en el estado de entrada. Ahí el modelo no hace lo que
  hace el Python. No pasa en un estado alcanzable, y el teorema ya pide
  raíces pendientes sin repetir. El detalle está en
  [`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md).

### 5. Los tests no comparaban las dos implementaciones

**Qué objetaba.** Que los 13 tests corrían sólo nuestro Rust adaptado, que
faltaban dos caminos concretos, y que hacía falta un arnés diferencial.

**Qué hicimos.**

- Cinco tests nuevos por caminos que ninguno ejercitaba; con el del ordenamiento
  del punto 2 eran 19. Hoy son 30, con diez de los que trae el parche de
  ustedes. Entre esos cinco están los dos que nombraba la revisión: el error que
  propaga `is_valid_vote` (`JustifiedSlotOutOfRange`), y
  `TooManyAttestationData` con duplicados, con ocho datos distintos y con nueve,
  mirando el `count` del error.
- El arnés diferencial, que era la primera prioridad de la revisión. Contra
  cada cosa pedida:

  | Pedido | Cubierto |
  |---|---|
  | `Ok`/`Err` y la variante exacta del error | sí: 13 de los 14 errores; el que falta, `SlotMismatch`, no se alcanza desde `state_transition` |
  | el estado completo, también al rechazar | sí: de 6.430 rechazos, 5.116 dejan el estado modificado, y se compara |
  | raíces duplicadas | sí, entre los estados mal formados |
  | targets en el mismo slot | sí: el empate se ejercita sobre estados mal formados, que es donde puede darse |
  | ventanas cortas | sí; y 14.414 pedidos que no caben en la ventana, que con el parche tienen que dar el mismo error en los dos lados |
  | bits vacíos y fuera de rango | sí |
  | límites de capacidad | sí: un bloque que llena el historial justo y dos que lo pasarían |
  | finalización y poda con raíces repetidas en el historial | sí, con dos casos armados a mano: la poda en el borde, y un historial que repite dos raíces, una las dos veces antes del slot que se finaliza y otra una vez antes y otra después |

  El último renglón se completó el 4 dic: el caso con raíces repetidas en el
  historial no estaba, y se sumó. Con la regla rota a propósito (de una raíz
  repetida, quedarse con el primer slot) era el único de los 29 tests de
  entonces que fallaba. Hoy son 39, porque la comparación corre también los de
  `mini-stf` con el hash real.

**Qué quedó sin resolver.** La generación es al azar con semilla fija, sobre
estados de hasta 9 validadores y unas decenas de slots; no es un framework
property-based con reducción de casos. Las raíces repetidas en el historial
no salen del generador: son un solo caso armado a mano. Qué hace este crate
con cualquier historial está demostrado (`RTS.construir_rts_exacta`: a cada
raíz le toca el último slot posterior al finalizado donde aparece). Y es una
comparación ejecutada contra una versión, `db13562` con el parche: no es una
demostración.

### 6. "No entra en pánico ni se cuelga" necesitaba una formulación más precisa

**Qué objetaba.** Que el teorema dice que la traducción no produce `fail` ni
`div` bajo sus hipótesis, y el titular sonaba a una afirmación sobre el nodo.

**Qué hicimos.** El texto. La propuesta dice que el resultado es sobre el
programa traducido, bajo sus hipótesis, y que no cubre quedarse sin memoria,
ni el tiempo, ni el logging y las métricas reales, ni el hash real, ni un
error de la cadena de herramientas al traducir. Sí cubre el desborde
aritmético, y explica por qué ahí un build de debug y uno de release hacen lo
mismo.

**Qué quedó sin resolver.** Nada del texto. Los límites son los que son.

### 7. `ST-5` no debía contarse como transferida

**Qué objetaba.** Que `ST-5` es `rfl` en Lean y no dice nada del determinismo
del Rust real; y que al teorema de canonicalidad le faltaba la relación con
los recorridos concretos del `HashMap` original.

**Qué hicimos.** La matriz por proposición tiene una columna "sobre el código
de producción". `ST-5` figura como no enunciada y no demostrada, y todas las
filas dicen "no transferida". Sobre la canonicalidad: está demostrado que la
serialización no depende del orden del mapa (teorema 27), y ahora que el
resultado no depende de la estructura de datos (teoremas 62, 65 y 68).

**Qué quedó sin resolver.** La relación con el `HashMap` original, por lo
mismo que en el punto 1: ese código no está en Lean.

## Mejoras que la revisión sugiere para `ethlambda`

Las cinco son sobre su código. Las implementaron ustedes en el parche, junto con
una sexta que apareció al comparar con el modelo de la especificación, y acá
están incorporadas. Qué cambió en lo demostrado:

| # | Mejora | Qué hace el parche | Qué cambió en lo demostrado |
|---|---|---|---|
| 1 | Alinear el empate de checkpoints con la especificación | `>` estricto en lugar de `max_by_key` | Ante un empate queda el justificado vigente. Los 87 casos en que el Python difería desaparecieron. `ST-7` y el puente conservan una hipótesis cada uno que con esto debería sobrar; no rehicimos esas demostraciones sin ella |
| 2 | No modificar checkpoints antes de terminar las validaciones del header | el anclaje va después de todos los chequeos | `HDR.process_block_header_rechaza`: un header rechazado deja el estado como estaba, sin excepciones. Antes `SlotGapTooLarge` era la excepción |
| 3 | Aritmética chequeada antes de calcular capacidades | `checked_add` en el header y en `source.slot + 1` | Los dos desbordes que la propuesta señalaba dejaron de existir |
| 4 | Eliminar la dependencia implícita de `usize` de 64 bits | `usize::try_from`, y un índice que no entra da un error en vez de leerse como "ya finalizado" | La consulta, el marcado y la extensión de la ventana devuelven un error donde las dos últimas abortaban: `NP.set_justified_devuelve`, `TRA.extiende_no_cabe`. Los teoremas siguen pidiendo 64 bits donde lo pedían: en 32 no están demostrados |
| 5 | Llevar los tests nuevos al crate real | 18 tests nuevos en `lib.rs` y uno en `justified_slots_ops.rs` | Los que no teníamos están copiados acá, diez en total, y pasan |
| — | Al anclar los checkpoints en el primer bloque, poner el slot en 0 | lo pone | `ST-3` y `ST-6` piden ahora la misma condición que el catálogo, `AnchorWF`: que con el último header en el slot 0 los checkpoints también lo estén. Vale en todo estado alcanzable (`MOD.alcanzable_ancla`) |

## Mejoras de mantenimiento y reproducibilidad

| Pedido | Estado |
|---|---|
| Fijar y chequear el hash de toda la superficie copiada | **Hecho.** `copia-esperada.txt` tiene el SHA-256 completo de los siete archivos en `db13562`, y el de los dos que el parche cambia, ya con el parche. `chequear-copia.sh` los baja en ese commit y en `main`, compara, y sale distinto de cero si alguno cambió sin que el cambio esté revisado y anotado. Necesita red y por eso va aparte de `verificar.sh`. Corrido el 14 dic, `main` era ese mismo commit |
| Fijar el commit de leanSpec usado para las comparaciones | **Hecho.** Además `regenerar.sh` fija el commit del modelo en Lean y corta si no es ese. Desde el 10 dic el Python también se ejecuta, fijado en `cce7955` |
| Fijar la imagen base de Docker por digest y documentar los hashes de las herramientas | **Hecho.** La imagen base va por digest en el `Dockerfile`. Los binarios de Charon y de Aeneas tienen su SHA-256 en `herramientas-esperadas.txt`, y `regenerar.sh` corta si no son esos. El 10 dic la imagen se reconstruyó desde cero y `verificar.sh` pasa con ella. No quedan fijados los paquetes de `apt` ni las versiones de Rust estable y de `elan` que se instalan al construir. Sin hash propio quedan los instaladores de `rustup` y de `elan` y el compilador de Lean, que va fijado por versión en `lean-toolchain` |
| Separar `ProofObligations.lean` en módulos por dominio | **Hecho** (14 dic). Trece módulos en `teoremas/ProofObligations/`: `Base`, `Checkpoints`, `Ventana`, `TerminacionPiezas`, `MapaDeVotos`, `Terminacion`, `Genesis`, `Ordenamiento`, `Raices`, `Exactas`, `Lazo`, `Especificacion` y `OrdenamientoPorMezcla`. `ProofObligations.lean` queda como índice de 280 líneas. Es un corte sin cambios: ningún enunciado ni demostración se tocó, y el chequeo de axiomas pasa contra el mismo `axiomas-esperados.txt`. Dos temas quedaron en dos módulos porque dependen uno del otro por etapas. Ese mismo día se sumó un módulo más, `RaicesRepetidas`, con el teorema nuevo del punto 2: son catorce |
| Una matriz con columnas separadas | **Hecho** |
| Tests, extracción, build de Lean y axiomas en CI, como una única operación | **Hecho en parte.** La operación única está (`verificar.sh`), y desde el 11 dic `../ejecutar-todo.sh` la corre junto con las demás comprobaciones, desde afuera del contenedor y sin pasos a mano; la CI no. Ver el punto 3 |

## El orden de trabajo que recomendaba la revisión

| # | Paso | Estado |
|---|---|---|
| 1 | Equivalencia diferencial y tests faltantes | Hecho |
| 2 | Lista permitida de axiomas en CI | La lista permitida, hecha, y frena el build. En CI no está |
| 3 | Correcciones pequeñas en `ethlambda` | Hechas por ustedes en el parche, e incorporadas acá |
| 4 | Abstracción y refinamiento de hash, mapas y SSZ | Hecho para los mapas: la especificación de la transición entera no nombra ninguno, y el Rust adaptado la cumple. El hash quedó sin definición del lado de Lean; "para todo hash", SSZ y el eslabón hacia producción no se pueden cerrar de nuestro lado |
| 5 | Especificaciones funcionales contra leanSpec | Hecho |
| 6 | Revisión de complejidad antes de cualquier integración productiva | Hecho con mediciones: el caso de raíces desordenadas dejó de ser cuadrático, y justificar y el bloque rechazado por demasiados datos distintos ya no cuestan el doble. Está demostrado qué camino corre, no cuánto tarda: no hay cota demostrada |

## Lo que queda abierto, todo junto

Antes de la lista, la cuenta de los siete puntos:

| Estado | Puntos |
|---|---|
| Resueltos por completo | 5, 6 y 7 |
| Resuelto lo que se pedía, salvo una parte que no hicimos | 2 (el costo está medido, no demostrado) y 3 (la CI) |
| Resuelto hasta donde el modelo de la especificación permite | 4 |
| Resuelto en parte | 1 |

Por qué cada uno está donde está:

- **5, 6 y 7.** Se hizo lo que pedían. En el 5 la revisión sumaba, como
  complemento ideal, generación property-based; eso no está.
- **3.** El chequeo que frena el build cubre las cuatro cosas pedidas, y hay
  un comando único que lo corre junto con los tests y el build. La CI
  decidimos no ponerla.
- **4.** Las ocho especificaciones exactas están todas. El teorema de
  refinamiento está completo para `process_attestations`. Para la transición
  entera va en una sola dirección, porque el modelo de la especificación no
  calcula hashes; ese límite no es de este paquete.
- **1.** Tiene dos partes. La primera no la podemos cerrar nosotros. La revisión
  pedía demostrar que el Rust de producción hace lo mismo que nuestro Rust
  adaptado, y para demostrar algo sobre un programa en Lean ese programa tiene
  que estar en Lean. El de producción no está: ocho de sus funciones no se
  traducen tal cual, y por eso se reescribieron. Entre el original y nuestro
  Rust adaptado hay una comparación ejecutada, que es evidencia y no
  demostración.

  La segunda sí estaba a nuestro alcance, y está hecha. Es una
  especificación que dice qué tiene que hacer la transición sin nombrar
  ninguna estructura de datos, ni nuestro mapa de votos ni el `HashMap` de
  ustedes. Sirve de puente: cualquier implementación que la cumpla da el
  mismo resultado y deja el mismo estado. Está escrita y demostrada para la
  transición entera (`process_slots`, el header, las attestations y el
  chequeo de la raíz del estado), para el bloque aceptado y para el
  rechazado. Que el código de producción la cumple es la primera parte, y
  sigue abierta.
- **2.** El costo se midió y se arregló: con las raíces pendientes en
  cualquier orden, en las mediciones crece como el de ethlambda, y justificar
  tarda lo mismo. Está demostrado que el camino cuadrático que sigue escrito
  no corre en ningún estado. El bloque rechazado por traer demasiados datos
  distintos, que costaba el doble que en ethlambda, tarda lo mismo, y está
  demostrado que contarlos ordenando da el mismo número. Queda que cuánto
  tarda lo que sí corre no está demostrado: son mediciones. Qué contiene el
  mapa de votos con raíces pendientes repetidas, que ningún estado
  alcanzable tiene, está enunciado y demostrado desde el 14 dic.

Lo que sigue es todo lo que queda sin resolver, junto y ordenado por quién lo
puede cerrar. Incluye también lo que la revisión proponía como ideal y no como
requisito, para que no falte nada.

### Pendiente de nuestro lado

Se puede hacer. No lo hicimos.

| Punto | Qué falta |
|---|---|
| — | Sacar las hipótesis que el parche volvió innecesarias, entre ellas el justificado en el historial en `ST-7` y la ausencia de empate en el puente. Los teoremas valen; piden más de lo necesario |
| 3 | Correr el chequeo en CI. El comando único está; la CI decidimos no ponerla en un producto mínimo |
| 5 | La comparación genera casos al azar con semilla fija; no usa un framework property-based con reducción de casos. La revisión lo proponía como complemento ideal, no como requisito |

### Lo que no se puede cerrar de nuestro lado

| Punto | Qué falta | Qué haría falta |
|---|---|---|
| 1 | Que el código de producción cumple lo demostrado | Ese código en una forma que la cadena de herramientas traduzca, o demostrarlo del lado de ustedes |
| 1 | Un enunciado "para todo hash" | Que las funciones de la STF reciban el hash como argumento |
| 1 | La serialización y la merkleización SSZ reales | Un modelo de esa serialización en Lean |
| 1 y 7 | Que los modelos escritos a mano de la biblioteca estándar (`HashMap`, `isqrt`, `mem::take`, `bool::then`, la comparación de arreglos) se comportan como la real, y la relación con el recorrido del `HashMap` original | Que los modelos de la biblioteca estándar que trae la cadena de herramientas cubran esas operaciones |
| 2 | Cuánto tardan las funciones, demostrado | Un modelo de costo en Lean. Hoy los tiempos salen de mediciones |
| 4 | "Válido según la especificación, entonces aceptado" para la transición entera | Un modelo de la especificación que calcule hashes. El que usamos no chequea la raíz del padre ni la del estado |
| 4 | Que el modelo en Lean es fiel al leanSpec en Python | Es de quienes mantienen ese modelo |
| 5 | Que la comparación ejecutada valga para otra versión del código | Volver a correrla. Está hecha contra `db13562` con el parche |

En el punto 4 quedan además cuatro condiciones del resultado, que no son
tareas: vale con `usize` de 64 bits; vale con los targets del bloque en slots
menores que `2^62`, y por encima el código y la especificación difieren de
verdad; compara aceptar contra rechazar, no el tipo de error; y la
correspondencia entre estados mira los campos que usan las funciones: quedan
afuera la config, el contenido de los validadores, y las raíces y el
proponente del último header.

### Lo que es de ustedes

Las seis mejoras están hechas en el parche. Queda publicarlo en su repositorio,
si deciden hacerlo. `chequear-copia.sh` lo va a notar: compara `main` contra los
hashes de la versión con el parche.
