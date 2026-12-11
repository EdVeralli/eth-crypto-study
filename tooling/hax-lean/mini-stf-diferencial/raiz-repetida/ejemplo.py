"""El ejemplo minimo, por la especificacion en Python (leanSpec).

Un validador, la misma raiz pendiente dos veces, votos [true, false] y
ninguna attestation. Imprime cuantas raices pendientes quedan y sus votos.

Lo corre reproducir.sh. La biblioteca de firmas se reemplaza por un modulo
vacio, igual que en ../python/correr_spec.py: leanSpec la importa al cargar
sus tipos, compilarla pide Rust, y process_attestations no la llama.
"""

import sys
import types

firmas = types.ModuleType("lean_multisig_py")
for nombre in (
    "aggregate_single_message",
    "merge_many_single_message_proof",
    "split_multi_message_proof_by_message",
    "verify_multi_message_proof_with_messages",
    "verify_single_message_proof",
):
    setattr(firmas, nombre, None)
firmas.setup_prover = lambda **_: None
sys.modules["lean_multisig_py"] = firmas

from lean_spec.spec.forks.lstar.containers import State, Validator, Validators  # noqa: E402
from lean_spec.spec.forks.lstar.containers.state import (  # noqa: E402
    JustificationRoots,
    JustificationValidators,
)
from lean_spec.spec.forks.lstar.spec import LstarSpec  # noqa: E402
from lean_spec.spec.ssz import Boolean, Bytes32, Bytes52, Uint64  # noqa: E402

spec = LstarSpec()

validador = Validator(
    attestation_public_key=Bytes52(b"\x00" * 52),
    proposal_public_key=Bytes52(b"\x00" * 52),
)
genesis: State = spec.generate_genesis(Uint64(0), Validators(data=[validador]))

raiz = Bytes32(b"\x01" * 32)
estado = genesis.model_copy(
    update={
        "justifications_roots": JustificationRoots(data=[raiz, raiz]),
        "justifications_validators": JustificationValidators(
            data=[Boolean(True), Boolean(False)]
        ),
    }
)

final = spec.process_attestations(estado, [])

votos = ", ".join("true" if v else "false" for v in final.justifications_validators.data)
print(f"raices={len(final.justifications_roots.data)} votos=[{votos}]")
