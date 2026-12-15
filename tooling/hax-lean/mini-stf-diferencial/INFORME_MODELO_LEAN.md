# La spec en Lean de Nyx contra la spec original en Python

Informe del 10 dic 2026, para ethlambda. Trabajo posterior a la revisión de
`mini-stf`: no responde a ninguno de sus puntos. Es el resumen, en un solo
documento, de la sección "Los mismos casos, por la especificación" del
[`README.md`](README.md) de esta carpeta.

> **Nota del 14 dic 2026.** Los números de este informe son los del 10 dic,
> contra ethlambda en `35c074b`. Con el parche que ethlambda mandó después, los
> 87 casos del empate de slots coinciden con el Python, y los de la raíz
> repetida son 44 en lugar de 41. La conclusión sobre el modelo en Lean no
> cambia. Las cifras al día están en el [`README.md`](README.md).

## Resumen

Corrimos la especificación en Lean de Nyx
([`formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec)) y la
especificación original en Python
([`leanSpec`](https://github.com/leanEthereum/leanSpec)) sobre los mismos
26.144 casos.

- **Coinciden en todo lo comparable, salvo en una situación.** Cuando el
  estado de entrada trae una raíz pendiente repetida, el modelo en Lean no
  hace lo que hace el Python.
- **ethlambda hace lo mismo que el Python** en ese caso.
- **No es una vulnerabilidad.** Es un dato sobre la fidelidad del modelo.
- **Se puede comprobar con un solo comando de Docker**, sin usar nada nuestro
  ni de ethlambda.

## Por qué lo hicimos

El modelo de Nyx es una traducción a mano del Python, y su propio
repositorio dice que no tiene tests, sólo demostraciones. Nadie había
comprobado que los dos hicieran lo mismo. Nuestros teoremas se apoyan en ese
modelo, así que quisimos validarlo antes de seguir.

## De dónde salen los casos

No son los vectores de la especificación: los generamos nosotros. Son los
casos (estado + bloque) de la comparación ejecutada contra el crate de
ustedes, y existen por la revisión del 26 nov. Ahí pedían cubrir, entre
otros, "raíces duplicadas", y sugerían generar estados bien y mal formados.

| Casos | Grupo |
|---:|---|
| 11.784 | bloques al azar desde el génesis, válidos e inválidos |
| 486 | un recorrido armado a mano desde el génesis |
| 13.871 | estados mal formados a propósito, con un bloque encima |
| 3 | casos de borde: la poda y el tope del historial |

El azar usa semillas fijas: cada corrida genera los mismos casos. Esos mismos
casos se pasaron por el Python y por el modelo en Lean.

## Qué dio

ethlambda contra el Python:

| Casos | ethlambda | Python |
|---:|---|---|
| 16.089 | acepta | acepta, con la misma raíz del estado final |
| 9.967 | rechaza | rechaza, con el motivo que corresponde |
| 87 | acepta | llega al final con otro estado |
| 1 | rechaza por el tope del historial | excepción al armar la lista |

Los 87 son la diferencia que ya estaba documentada: el empate de slots
cuando el checkpoint justificado no figura marcado en la ventana.

El modelo en Lean contra el Python:

| Casos | Python | Modelo en Lean |
|---:|---|---|
| 16.048 | acepta | acepta, con el mismo estado, campo por campo |
| 41 | acepta | acepta, con otro estado |
| 8.482 | rechaza, sin hash de por medio | rechaza, con el error que corresponde |
| 1.572 | rechaza por una raíz que no coincide | no tiene ese chequeo: no se compara |
| 1 | excepción | no se compara |

**En los estados alcanzables desde el génesis no hay ninguna diferencia entre
los tres.**

## La diferencia

Los 41 casos tienen lo mismo: la misma raíz más de una vez en
`justifications_roots` del estado de entrada. Todos vienen del grupo de
estados mal formados.

| | Cómo arma el mapa de votos | Qué pasa con una raíz repetida |
|---|---|---|
| Python | un diccionario raíz → votos | queda una sola vez, con los votos de su última aparición |
| Modelo en Lean | una lista (`unpackJustifications`), sin juntar repetidas | queda dos veces, las dos con los votos de la primera aparición |
| ethlambda | un mapa | lo mismo que el Python |

Ejemplo mínimo: un validador, la misma raíz dos veces, votos
`[true, false]`, ninguna attestation.

| | Raíces pendientes al final | Votos |
|---|---:|---|
| Python | 1 | `[false]` |
| Modelo en Lean | 2 | `[true, true]` |

## Cómo comprobarlo

Hace falta `git` y Docker. El comando baja el Python y el modelo de Nyx de
sus repositorios, en los commits fijados, y el compilador de Lean que pide
el modelo. Corre el mismo ejemplo por los dos.

```bash
git clone https://github.com/EdVeralli/eth-crypto-study.git
```

```bash
cd eth-crypto-study/tooling/hax-lean
```

```bash
docker run --rm --platform linux/amd64 -v "$PWD:/hax:ro" -v raiz-repetida:/spec ghcr.io/astral-sh/uv:python3.12-bookworm-slim bash /hax/mini-stf-diferencial/raiz-repetida/reproducir.sh
```

Tiene que terminar así, con código de salida 0:

```text
  leanSpec en Python  (cce7955):  raices=1 votos=[false]
  modelo en Lean      (ba72845):  raices=2 votos=[true, true]

Reproducido: el Python junta la raiz repetida y el modelo en Lean no.
```

- Tarda unos minutos la primera vez. El repositorio se monta de sólo
  lectura.
- Los dos archivos del ejemplo son cortos y se leen en un minuto:
  [`ejemplo.py`](raiz-repetida/ejemplo.py)
  y
  [`Ejemplo.lean`](raiz-repetida/Ejemplo.lean).
- Como control: con la raíz una sola vez del lado de Lean, los dos dan
  `raices=1 votos=[false]` y el script sale con 1.
- La corrida completa de los 26.144 casos, con sus tres comandos y el
  detalle de cada diferencia, está en el
  [`README.md` de la comparación](README.md),
  sección "Los mismos casos, por la especificación".

## Alcance

- **La diferencia es del modelo, no del cliente.** ethlambda coincide con el
  Python.
- **No pasa en un estado alcanzable desde el génesis.** La transición siempre
  deja las raíces pendientes sin repetir. Sólo podría entrar con un estado
  que viene de afuera, por ejemplo un ancla de checkpoint sync mal formada.
- **Nuestros teoremas no cambian.** Ya piden raíces pendientes sin repetir.
- **No está reportado.** Revisamos los 76 issues y PRs de Nyx, sus ramas y
  documentos, y los issues del Python. Nyx no lo lista entre las diferencias
  conocidas de su modelo.

## Límites

- **Son casos corridos, no una demostración.** Que el modelo sea fiel al
  Python sigue sin estar demostrado. Ahora está probado sobre estos casos,
  con una diferencia encontrada.
- **El Python de la corrida completa tiene dos adaptaciones.** Se reemplaza
  la biblioteca de firmas por un módulo vacío, porque la transición no la
  usa. Y las claves se leen de 32 bytes, que son las de ethlambda. El ejemplo
  mínimo sólo tiene la primera.
- **Del modelo se compara lo que el modelo tiene.** No calcula hashes ni
  tiene el tope del historial; Nyx lo declara, y esos casos quedaron fuera de
  la cuenta.
- **El programa que compara es nuestro.** Si lee mal un campo, compara mal.
- **No corrimos los tests propios del Python por el modelo en Lean.** Sería
  una comprobación distinta y complementaria.

## Versiones

| Qué | Commit |
|---|---|
| `formal-leanSpec` (modelo en Lean) | `ba72845`, 30 jul 2026 |
| `leanSpec` (Python) | `cce7955`, 30 jul 2026 |
| ethlambda | `35c074b` |
| `eth-crypto-study` | `32c3f3e` |

El repositorio del Python está archivado desde el 29 nov 2026. Entre el
commit usado y esa fecha la transición de estado no cambió.

## Lo que sigue

Hay un reporte redactado para Nyx, con el ejemplo para reproducirlo. Si les
parece, lo abrimos como issue en su repositorio.
