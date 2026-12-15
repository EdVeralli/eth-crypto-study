# El parche de ethlambda

`lean-stf-checkpoint-hardening.patch` no es nuestro: lo escribió el equipo de
ethlambda después de la revisión de `mini-stf` y lo mandó como archivo, sin
publicarlo como commit. Está acá sin tocar, byte por byte, porque es contra
ese código que se compara y contra el que están hechas las demostraciones.

- Se aplica sobre el commit `db13562` de `lambdaclass/ethlambda` (el `main`
  de ese momento). Lo hace `../ethlambda-con-parche.sh`.
- Toca cuatro archivos de su árbol. Dos son de la transición de estado, que
  es lo que `mini-stf` copia: `crates/blockchain/state_transition/src/lib.rs`
  y `justified_slots_ops.rs`.
- ethlambda se publica con licencia MIT (Copyright (c) 2025 Lambdaclass); el
  parche es código de ellos y va bajo esa licencia.

Si ethlambda publica estas correcciones en su repositorio, esta carpeta
sobra: se fija la comparación en ese commit y se borra.
