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
| La regla en el modelo (`Poda = "prudente"`) | se cumple |

**Cuánto más se guarda.** Los estados se borran un poco más tarde, porque el
dato del justificado va unos turnos atrás del de la cabeza. Medido sobre 2200
turnos, un bloque por turno, con votos de 3 de 4 validadores:

| Votos | Máximo de turnos guardados, antes | Con la corrección |
|---|---|---|
| en todos los bloques | 1026 | 1027 |
| en 1 de cada 4 bloques | 1040 | 1044 |
| en 8 de cada 64 turnos | 1031 | 1088 |

En estas mediciones el atraso es más o menos el tiempo entre dos
finalizaciones. Con la red finalizando seguido es un turno. Si la finalización se frena, ninguna de las
dos formas borra nada.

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
Ahí las reglas también se cumplen.

**Controles.** Cuatro errores puestos a propósito, y TLC encuentra los cuatro:
guardar el mayor finalizado visto (lo que ethlambda corrigió en #437), guardar
el último justificado, buscar la cabeza desde el finalizado y podar de más.

## Cómo correrlo

Hace falta Docker. Ni Java ni Rust tienen que estar instalados.

```bash
bash correr-todo.sh
```

Corre las 12 configuraciones y compara con lo esperado (unos 6 minutos).

```bash
bash probar-en-ethlambda.sh
```

Baja ethlambda y corre la prueba contra su código. La primera vez compila todas
sus dependencias, y eso tarda bastante más que las siguientes.

```bash
bash probar-correccion.sh todo
```

Aplica la corrección a esa copia y comprueba lo de la tabla de arriba. Sin
`todo` saltea las pruebas que ya tenía ethlambda, que son lo más lento.

## Qué no cubre

- **Es un modelo escrito a mano**, no una traducción del código como la de
  `mini-stf`. Puede tener errores propios. Por eso el hallazgo se reprodujo
  aparte con el código real.
- **Es chico**: 3 validadores y 4 turnos. No dice nada seguro de tamaños mayores.
- **Los votos están simplificados**: en cada turno votan todos lo mismo o no
  vota nadie. El nodo los recibe de a uno, en cualquier orden, o nunca.
- **Los votos a medio juntar no pasan de un bloque a otro**: un bloque trae los
  dos tercios completos, o no justifica nada.
- **El intervalo de borrado es 1** en el modelo. En el código es 1024.
- **No están** las firmas, el reloj dentro del turno, el objetivo seguro, la
  agregación ni la escritura a disco en otro hilo.
- **La prueba en Rust** usa el disco en memoria que traen las pruebas de
  ethlambda, y no verifica firmas.
- **La corrección** se probó con un caso y con las pruebas de ethlambda, no en
  una red. Tampoco con varias bifurcaciones seguidas de votos contradictorios.
- **La medición** es una simulación con cuatro validadores, sin bifurcaciones.

## Archivos

| Archivo | Qué es |
|---|---|
| `EleccionDeRama.tla` | el modelo y las reglas |
| `Bifurcacion.tla` | la historia con votos contradictorios |
| `configs/` | una configuración por pregunta |
| `correr.sh`, `correr-todo.sh` | una corrida, o todas |
| `finalidad_baja.rs`, `probar-en-ethlambda.sh` | la prueba contra el código real |
| `poda-prudente.patch` | la corrección y su prueba de regresión |
| `retencion.rs`, `probar-correccion.sh` | la medición, y el script que prueba la corrección |
