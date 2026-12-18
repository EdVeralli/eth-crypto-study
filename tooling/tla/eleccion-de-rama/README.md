# Elección de rama de ethlambda en TLA+

Un modelo chico de cómo un nodo de ethlambda (red Lean) elige qué rama seguir,
qué bloques da por finalizados y qué datos borra. Código modelado:
[`lambdaclass/ethlambda`](https://github.com/lambdaclass/ethlambda) en
`a1a6bd30` (17 dic 2026).

## Qué encontramos

**El nodo puede borrar un estado que después necesita para arrancar.**

1. El nodo toma el punto finalizado del estado de su cabeza. Si la cabeza cambia
   a una rama que finalizó menos, el punto finalizado **retrocede**. Es a
   propósito: lo cambiaron en
   [ethlambda#437](https://github.com/lambdaclass/ethlambda/pull/437) para
   igualar a leanSpec.
2. Cuando la finalización avanza y cruza un múltiplo de 1024 turnos, el nodo
   **borra** los estados anteriores (`prune_finalized_states`). El comentario de
   esa función lo justifica así: todo estado que se pueda pedir es el del
   finalizado o el de un descendiente.
3. Si después el finalizado retrocede por debajo de ese múltiplo, el estado del
   finalizado ya no está. Al reiniciar, `verify_anchor_states` lo exige: el nodo
   **no arranca**, salvo que tenga configurada una URL para sincronizar desde
   un punto de control.

Los pasos que encontró TLC, con cuatro bloques y sin nadie que haga trampa:

```text
0 --- 1 --- 2 --- 3     al importar el 3: finalizado = 1, se borra el estado del 0
             \
              4         quien propone el 4 no había visto el 3
                        la cabeza pasa al 4: finalizado = 0, y su estado no está
```

**Está reproducido con el código de ellos.** [`finalidad_baja.rs`](finalidad_baja.rs)
repite esos pasos con turnos reales (992, 1024, 1028, 1029 y 1030):

```text
antes:   finalizado 1024
despues: finalizado 992
en memoria, el nodo en marcha tiene el estado: true
al reiniciar: the state for the checkpoint at slot 992 (...) is missing;
wipe the data directory, or configure a checkpoint-sync URL to re-anchor
```

### Qué tan grave es

Es un caso poco frecuente, y no afecta la seguridad de la red:

- El borrado cruza un múltiplo de 1024 una vez cada 68 minutos, con turnos de
  4 segundos. El cambio de cabeza tiene que caer justo ahí.
- El nodo tiene que reiniciarse antes de que la finalización vuelva a avanzar.
- Mientras sigue en marcha, el nodo suele tener el estado en memoria. Si ya no
  lo tuviera, `get_latest_finalized_state` haría `unwrap()` sobre un valor
  vacío. Eso lo leímos en el código; no lo reprodujimos.

### La corrección, probada en Rust

Decidir qué borrar según el finalizado que figura **en el estado del
justificado**, en vez del finalizado de la cabeza. La cabeza siempre desciende
del justificado, y en una misma rama la finalización no retrocede.

Eso vale mientras el justificado no cambie de rama. Si cambia, la corrección no
alcanza: está más abajo, en "El caso que la corrección no cubre".

[`poda-prudente.patch`](poda-prudente.patch) lo aplica sobre ethlambda
`a1a6bd30`. Cambia sólo la poda de la red Lean; la de la red actual queda igual.
Trae una prueba de regresión en inglés. Está propuesto a ethlambda en el
[pull request 1137](https://github.com/lambdaclass/ethlambda/pull/1137). Lo que
se comprobó:

| Comprobación | Resultado |
|---|---|
| La regresión, sin la corrección | falla con `AnchorStateLost` |
| La regresión, con la corrección | pasa |
| Formato y `clippy -D warnings` de los dos crates | sin avisos |
| Pruebas que ya tenían `ethlambda-storage` y `ethlambda-blockchain` | pasan: 383 y 537 (2 y 46 están marcadas por ellos para no correr) |
| Todas las pruebas de ethlambda (`make test`), corridas aparte sobre la rama del pull request | pasan las 6298 |
| La regla en el modelo (`Poda = "prudente"`), con 4 turnos y con la historia de 5 | se cumple |
| La misma regla, con la historia de 7 turnos | **se rompe**: ver "El caso que la corrección no cubre" |

**Cuánto más se guarda.** Los estados se borran un poco más tarde, porque el
dato del justificado va unos turnos atrás del de la cabeza. Medido sobre 2200
turnos, un bloque por turno, con votos de 3 de 4 validadores:

| Votos | Máximo de turnos guardados, antes | Con la corrección |
|---|---|---|
| en todos los bloques | 1026 | 1027 |
| en 1 de cada 4 bloques | 1040 | 1044 |
| en 8 de cada 64 turnos | 1031 | 1088 |

En estas mediciones el atraso es más o menos el tiempo entre dos
finalizaciones. Con la red finalizando seguido es un turno. Si la finalización
se frena, ninguna de las dos formas borra nada.

### El caso que la corrección no cubre

**La corrección no alcanza si el justificado pasa a una rama que finalizó
menos.** El nodo ya borró según la rama anterior, y vuelve a quedarse sin el
estado del finalizado. El código sin la corrección falla en este caso también.

Para que pase, dos tercios de los validadores tienen que votar por una rama,
después por la otra, volver a la primera y terminar en la segunda:

```text
0 --- 1 --- 2 --- 4 --- 5        rama X: finaliza el 1 y justifica el 4
             \
              3 --- 6 --- 7      rama Y: justifica el 6 y no finaliza nada
```

1. Con la rama X el nodo tiene justificado el 4. El estado del 4 da por
   finalizado el 1, así que la corrección borra el estado del 0.
2. Llega la rama Y, que justifica el 6. Como el 6 es más nuevo que el 4, el
   justificado pasa a Y, y la cabeza lo sigue.
3. La rama Y nunca finalizó nada: el finalizado vuelve al 0, y su estado no está.

En esa historia cada validador vota una sola vez por turno, y ningún voto
encierra a otro suyo (fuente anterior y destino posterior). No hace falta el
tipo de voto doble que se suele castigar. El modelo no dice si validadores
honestos llegarían a votar así: eso depende de qué ve cada uno de la red, y no
está modelado.

[`CambioDeJustificado.tla`](CambioDeJustificado.tla) arma esa historia con las reglas del modelo
y TLC encuentra la falla. [`cambio_de_justificado.rs`](cambio_de_justificado.rs) la repite con el
código de ethlambda y la corrección puesta, con turnos reales:

```text
antes:   justificado 1036, finalizado 1024, borrado lo anterior a 1024
despues: justificado 1048, finalizado 992
al reiniciar: the state for the checkpoint at slot 992 (...) is missing;
wipe the data directory, or configure a checkpoint-sync URL to re-anchor
```

La corrección sigue siendo una mejora: nunca borra más que el código actual, y
cubre el caso de un solo cambio de cabeza, que no necesita nada raro. Cerrar
este otro caso pide otra clase de cambio, por ejemplo conservar aparte el
estado de cada finalizado que todavía figure en un estado guardado. No lo
probamos.

## Qué se comprobó

| Regla | Resultado |
|---|---|
| El finalizado es ancestro de la cabeza | se cumple |
| La cabeza desciende del justificado | se cumple |
| El finalizado no pasa al justificado | se cumple |
| El justificado nunca se poda de la elección de rama | se cumple |
| El justificado no retrocede | se cumple |
| La cabeza y el justificado conservan su estado | se cumple |
| El finalizado no retrocede | **se rompe**, a propósito de ellos |
| El finalizado conserva su estado | **se rompe** |

Con 3 validadores y 4 turnos TLC agota los estados: 894.254 distintos. Cada
corrida se repite con los dos desempates posibles entre ramas de igual peso.

`Bifurcacion.tla` agrega una historia de 5 turnos con votos contradictorios.
Ahí las reglas también se cumplen, y la corrección aguanta.

`CambioDeJustificado.tla` agrega una historia de 7 turnos donde el justificado cambia de
rama. Las siete primeras reglas se cumplen. La última se rompe también con la
corrección. Una configuración aparte comprueba que esa historia se puede armar.

**Controles.** Cuatro errores puestos a propósito, y TLC encuentra los cuatro:
guardar el mayor finalizado visto (lo que ethlambda corrigió en #437), guardar
el último justificado, buscar la cabeza desde el finalizado y podar de más.

Dos configuraciones más repiten las reglas con la memoria del nodo, que se
explica en la sección que sigue. Se cumplen igual.

## El modelo contra corridas del código

El modelo está escrito a mano. Para saber si describe lo que hace ethlambda, y
no lo que creemos que hace, se lo compara con corridas reales. Es lo que en
`spawned` llaman validar trazas.

**Cómo.** [`trazas.rs`](trazas.rs) arma 100 historias al azar: bloques con
bifurcaciones, votos, y entregas en desorden o demoradas. Se las entrega a un
nodo real y anota una traza: por cada entrega, si el nodo la aceptó, y qué
cabeza, justificado y finalizado le quedaron y hasta dónde borró.
[`TrazaEleccionDeRama.tla`](TrazaEleccionDeRama.tla) le hace dar al modelo los
mismos pasos. Una traza se acepta si en cada paso el modelo acepta y rechaza lo
mismo que el código, y queda con los mismos cuatro valores. Aparte compara,
bloque por bloque, qué justifica y qué finaliza según el modelo y según el
código.

Las historias salen de una semilla: son las mismas en cada corrida. Una de cada
tres empieza en el génesis. Las otras empiezan en el turno 1028, para que el
nodo cruce el 1024 y borre.

| | Código como está | Con la corrección |
|---|---|---|
| Trazas que el modelo acepta | 100 de 100 | 100 de 100 |
| Entregas seguidas paso a paso | 2.874 | 2.874 |
| Historias donde el nodo borra estados | 32 | 17 |
| Historias donde el finalizado queda sin estado | 4 | 0 |

La última fila es el hallazgo de arriba, que acá aparece solo: en 4 de las 100
historias al azar el nodo termina sin el estado del finalizado. Con la
corrección, en ninguna.

En las trazas hay 1.240 bloques, 215 bifurcaciones, 95 cambios de rama de la
cabeza, 7 pasos donde el finalizado retrocede y 956 entregas que el nodo
rechaza.

**Controles.** Si el modelo aceptara cualquier cosa, la comparación no probaría
nada. Por eso se repite con ocho errores puestos a propósito en el modelo. Los
ocho se detectan, con las trazas de las dos versiones:

| Error puesto en el modelo | Código como está | Con la corrección |
|---|---|---|
| guardar el mayor finalizado visto | rechaza 6 trazas | rechaza 6 |
| guardar el último justificado | rechaza 77 | rechaza 77 |
| buscar la cabeza desde el finalizado | rechaza 43 | rechaza 43 |
| podar de más | rompe una regla | rompe una regla |
| olvidar los turnos justificables de la forma n·(n+1) | la transición no coincide | la transición no coincide |
| desempatar por el bloque menor | rechaza 53 | rechaza 53 |
| podar de la otra forma | rechaza 32 | rechaza 32 |
| no contar la memoria del nodo | rechaza 8 | rechaza 3 |

### Lo que encontró la comparación

Una diferencia entre el modelo y el código. El nodo guarda en memoria los
últimos 32 estados que usó, y borrar del disco no vacía esa memoria. Por eso
acepta un bloque atrasado cuyo padre ya no tiene estado en disco. El modelo
decía que no podía.

Pasó en 8 de las 100 historias (en 3 con la corrección, que borra menos).
Siempre es un bloque que no desciende del finalizado: sale de una rama que se
separó antes.

Se corrigió el modelo. La constante `Memoria` dice si el nodo todavía puede
leer los estados que borró. Con `Memoria` el modelo acepta las 100 trazas; sin
ella rechaza esas 8.

Con `Memoria`, la exploración de 3 validadores y 4 turnos da lo mismo que sin
ella: las reglas se cumplen igual y se llega a los mismos 894.254 estados. A
ese tamaño, todo bloque que el nodo importa tarde lo podría haber importado
antes. No sabemos si vale para historias más largas.

En el código, el comentario de `has_state` dice que un estado en memoria ya
borrado del disco no molesta, "because nothing below finality is ever asked for
as a parent again". Las trazas muestran que sí se pide: lo pide un bloque
atrasado de otra rama. En estas corridas eso no cambió la cabeza, el
justificado ni el finalizado. Lo que cambia es que el mismo bloque se acepta o
se rechaza según el nodo haya reiniciado o no. No está avisado a ethlambda.

## Cómo correrlo

Hace falta Docker. Ni Java ni Rust tienen que estar instalados.

```bash
bash correr-todo.sh
```

Corre las 17 configuraciones y compara con lo esperado (unos 8 minutos).

```bash
bash probar-en-ethlambda.sh
```

Baja ethlambda y corre la prueba contra su código. La primera vez compila todas
sus dependencias, y eso tarda bastante más que las siguientes.

```bash
bash probar-correccion.sh todo
```

Aplica la corrección a esa copia y comprueba lo de la tabla de arriba, la
medición y el caso que no cubre. Sin `todo` saltea las pruebas que ya tenía
ethlambda, que son lo más lento.

```bash
bash validar-trazas.sh actual
```

```bash
bash validar-trazas.sh prudente
```

Genera las 100 trazas con el código real (`actual`) o con la corrección
(`prudente`), y las compara con el modelo y con los ocho controles. Una vez
compilado ethlambda, cada una tarda unos 6 minutos.

## Qué no cubre

- **Es un modelo escrito a mano**, no una traducción del código como la de
  `mini-stf`. Puede tener errores propios. Por eso el hallazgo se reprodujo
  aparte con el código real, y el modelo se compara con trazas.
- **Las trazas no son el nodo entero.** La prueba llama a las funciones del
  nodo, no al programa completo. Tres cosas que hace el programa alrededor se
  repiten a mano en la prueba: descartar los bloques de turnos ya finalizados,
  borrar al terminar de importar, y contar los votos nuevos al final del turno.
- **Que el modelo acepte 100 trazas** dice que esas corridas coinciden con él.
  No dice nada de las que no se corrieron. Son historias de unos 12 turnos, con
  4 validadores, y cada voto dentro de un bloque trae los dos tercios.
- **Es chico**: 3 validadores y 4 turnos. No dice nada seguro de tamaños mayores.
  Las historias de 5 y de 7 turnos son una sola cada una, elegida a mano: TLC
  recorre todos los órdenes de llegada, no todas las historias de ese largo.
- **Los votos están simplificados**: en cada turno votan todos lo mismo o no
  vota nadie. El nodo los recibe de a uno, en cualquier orden, o nunca.
- **Los votos a medio juntar no pasan de un bloque a otro**: un bloque trae los
  dos tercios completos, o no justifica nada.
- **El intervalo de borrado es 1** en el modelo. En el código es 1024, y con
  ese valor se comparan las trazas.
- **No están** las firmas, el reloj dentro del turno, el objetivo seguro, la
  agregación ni la escritura a disco en otro hilo.
- **La prueba en Rust** usa el disco en memoria que traen las pruebas de
  ethlambda, y no verifica firmas.
- **La corrección** se probó con un caso y con las pruebas de ethlambda, no en
  una red. No cubre el cambio de rama del justificado, como se explica arriba.
- **La medición** es una simulación con cuatro validadores, sin bifurcaciones.

## Archivos

| Archivo | Qué es |
|---|---|
| `EleccionDeRama.tla` | el modelo y las reglas |
| `Bifurcacion.tla` | la historia con votos contradictorios |
| `CambioDeJustificado.tla` | la historia donde el justificado cambia de rama |
| `configs/` | una configuración por pregunta |
| `correr.sh`, `correr-todo.sh` | una corrida, o todas |
| `finalidad_baja.rs`, `probar-en-ethlambda.sh` | la prueba contra el código real |
| `poda-prudente.patch` | la corrección y su prueba de regresión |
| `retencion.rs`, `probar-correccion.sh` | la medición, y el script que prueba la corrección |
| `cambio_de_justificado.rs` | el caso que la corrección no cubre, contra el código real |
| `TrazaEleccionDeRama.tla`, `traza.cfg` | el modelo siguiendo, paso a paso, una corrida real |
| `trazas.rs`, `generar-trazas.sh` | las historias al azar contra el código real |
| `validar-trazas.sh` | la comparación de esas trazas con el modelo, y sus controles |
