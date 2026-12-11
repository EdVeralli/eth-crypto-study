"""Corre los casos de la comparacion por la especificacion en Python (leanSpec).

Lee el archivo de casos que vuelca la comparacion contra ethlambda (ver
`../src/volcar.rs`), corre cada uno por `state_transition` de leanSpec y:

- escribe un renglon por caso con lo que dio el Python, para que el oraculo en
  Lean lo compare con el modelo (`../../mini-stf/teoremas/Oraculo.lean`);
- compara lo que dio el Python con lo que dio ethlambda, e imprime la tabla.

Renglones de salida, uno por caso y en el mismo orden:

    A <raiz del estado final>     el Python acepto; el renglon que sigue es
                                  el estado final, en el formato de los casos
    R <RejectionReason>           el Python rechazo
    X <excepcion>                 otra excepcion: el estado o el bloque no se
                                  pueden construir, o el Python aborto

Dos cosas que NO son la especificacion tal cual, y por que:

1. `lean_multisig_py`, la biblioteca de firmas, se reemplaza por un modulo
   vacio. La transicion de estado no verifica firmas ni la llama; leanSpec la
   importa al cargar los contenedores, y compilarla pide Rust.
2. Las claves de los validadores se leen de 32 bytes, que es lo que usa el
   ethlambda de la comparacion; leanSpec las declara de 52. La transicion no
   mira las claves: solo entran en la raiz del estado. Con 32 bytes las raices
   del Python son las mismas que las de ethlambda y se pueden comparar.

Se corre con `python.sh`.
"""

from __future__ import annotations

import sys
import types
from collections import Counter
from multiprocessing import Pool


def _sin_firmas(*_a, **_k):
    raise RuntimeError("la transicion de estado no deberia llamar a las firmas")


_falso = types.ModuleType("lean_multisig_py")
for _n in (
    "aggregate_single_message",
    "merge_many_single_message_proof",
    "split_multi_message_proof_by_message",
    "verify_multi_message_proof_with_messages",
    "verify_single_message_proof",
):
    setattr(_falso, _n, _sin_firmas)
# leanSpec prepara el probador al importar el modulo de firmas: aca no hace nada.
_falso.setup_prover = lambda *_a, **_k: None
sys.modules["lean_multisig_py"] = _falso

from typing import Self  # noqa: E402

from pydantic import model_validator  # noqa: E402

from lean_spec.spec.crypto.merkleization import hash_tree_root  # noqa: E402
from lean_spec.spec.forks.lstar.config import VALIDATOR_REGISTRY_LIMIT  # noqa: E402
from lean_spec.spec.forks.lstar.containers import (  # noqa: E402
    AggregatedAttestation,
    AggregatedAttestations,
    AttestationData,
    Block,
    BlockBody,
    BlockHeader,
    Checkpoint,
    GenesisConfig,
    State,
)
from lean_spec.spec.forks.lstar.containers.identifiers import ValidatorIndex  # noqa: E402
from lean_spec.spec.forks.lstar.containers.participation import AggregationBits  # noqa: E402
from lean_spec.spec.forks.lstar.containers.state import (  # noqa: E402
    HistoricalBlockHashes,
    JustificationRoots,
    JustificationValidators,
    JustifiedSlots,
)
from lean_spec.spec.forks.lstar.errors import SpecRejectionError  # noqa: E402
from lean_spec.spec.forks.lstar.slot import Slot  # noqa: E402
from lean_spec.spec.forks.lstar.spec import LstarSpec  # noqa: E402
from lean_spec.spec.ssz import Boolean, Bytes32, Container, SSZList, Uint64  # noqa: E402
from lean_spec.spec.ssz.exceptions import SSZValueError  # noqa: E402


class Validador(Container):
    """El `Validator` de leanSpec, con las claves de 32 bytes."""

    attestation_public_key: Bytes32
    proposal_public_key: Bytes32
    index: ValidatorIndex = ValidatorIndex(0)


class Validadores(SSZList[Validador]):
    """El `Validators` de leanSpec, con el mismo chequeo de indices."""

    LIMIT = int(VALIDATOR_REGISTRY_LIMIT)

    @model_validator(mode="after")
    def _require_index_matches_position(self) -> Self:
        for posicion, validador in enumerate(self.data):
            if int(validador.index) != posicion:
                raise SSZValueError("validator index must equal the list position")
        return self


class Estado(State):
    """El `State` de leanSpec, con el registro de arriba."""

    validators: Validadores


SPEC = LstarSpec()

# Que `RejectionReason` del Python corresponde a cada clase de error de
# ethlambda.
PAREJAS = {
    "target_slot": "BLOCK_SLOT_NOT_IN_FUTURE",
    "parent_slot": "BLOCK_OLDER_THAN_LATEST_HEADER",
    "no_validators_in_state": "EMPTY_VALIDATOR_REGISTRY",
    "invalid_proposer": "WRONG_PROPOSER",
    "parent_root_mismatch": "PARENT_ROOT_MISMATCH",
    "state_root_mismatch": "STATE_ROOT_MISMATCH",
    "block_carries": "TOO_MANY_ATTESTATION_DATA",
    "aggregated_attestation_has_no_participants": "EMPTY_AGGREGATION_BITS",
    "aggregation_bit_set_at_index": "VALIDATOR_INDEX_OUT_OF_RANGE",
    "justified_slot": "JUSTIFIED_SLOT_OUT_OF_RANGE",
    "zero_hash_found_in_justifications_roots": "ZERO_HASH_JUSTIFICATION_ROOT",
    "justification_vote_list_length": "JUSTIFICATION_VOTES_LENGTH_MISMATCH",
}


class Lector:
    """Los campos de un renglon, de a uno."""

    def __init__(self, renglon: str, letra: str) -> None:
        self.t = renglon.split()
        if self.t[0] != letra:
            raise ValueError(f"esperaba {letra}: {renglon[:60]}")
        self.i = 1

    def palabra(self) -> str:
        self.i += 1
        return self.t[self.i - 1]

    def numero(self) -> int:
        return int(self.palabra())

    def raiz(self) -> Bytes32:
        return Bytes32(bytes.fromhex(self.palabra()))

    def punto(self) -> Checkpoint:
        r = self.raiz()
        return Checkpoint(root=r, slot=Slot(self.numero()))

    def bits(self) -> list[Boolean]:
        p = self.palabra()
        return [] if p == "-" else [Boolean(c == "1") for c in p]

    def raices(self) -> list[Bytes32]:
        return [self.raiz() for _ in range(self.numero())]


def estado(renglon: str) -> Estado:
    r = Lector(renglon, "E")
    genesis = r.numero()
    slot = r.numero()
    header = BlockHeader(
        slot=Slot(r.numero()),
        proposer_index=ValidatorIndex(r.numero()),
        parent_root=r.raiz(),
        state_root=r.raiz(),
        body_root=r.raiz(),
    )
    justificado = r.punto()
    finalizado = r.punto()
    validadores = []
    for _ in range(r.numero()):
        a = r.raiz()
        p = r.raiz()
        validadores.append(
            Validador(
                attestation_public_key=a,
                proposal_public_key=p,
                index=ValidatorIndex(r.numero()),
            )
        )
    historial = r.raices()
    ventana = r.bits()
    pendientes = r.raices()
    votos = r.bits()
    return Estado(
        config=GenesisConfig(genesis_time=Uint64(genesis)),
        slot=Slot(slot),
        latest_block_header=header,
        latest_justified=justificado,
        latest_finalized=finalizado,
        historical_block_hashes=HistoricalBlockHashes(data=historial),
        justified_slots=JustifiedSlots(data=ventana),
        validators=Validadores(data=validadores),
        justifications_roots=JustificationRoots(data=pendientes),
        justifications_validators=JustificationValidators(data=votos),
    )


def bloque(renglon: str, atts: list[str]) -> Block:
    r = Lector(renglon, "B")
    slot = r.numero()
    proponente = r.numero()
    padre = r.raiz()
    raiz_estado = r.raiz()
    lista = []
    for a in atts:
        q = Lector(a, "A")
        b = q.bits()
        lista.append(
            AggregatedAttestation(
                aggregation_bits=AggregationBits(data=b),
                data=AttestationData(
                    slot=Slot(q.numero()), head=q.punto(), target=q.punto(), source=q.punto()
                ),
            )
        )
    return Block(
        slot=Slot(slot),
        proposer_index=ValidatorIndex(proponente),
        parent_root=padre,
        state_root=raiz_estado,
        body=BlockBody(attestations=AggregatedAttestations(data=lista)),
    )


def tira(bits) -> str:
    return "".join("1" if b else "0" for b in bits) or "-"


def renglon_de_estado(s: Estado) -> str:
    """El estado en el formato de los casos (ver `../src/volcar.rs`)."""
    h = s.latest_block_header
    t = [
        "E", int(s.config.genesis_time), int(s.slot), int(h.slot), int(h.proposer_index),
        bytes(h.parent_root).hex(), bytes(h.state_root).hex(), bytes(h.body_root).hex(),
        bytes(s.latest_justified.root).hex(), int(s.latest_justified.slot),
        bytes(s.latest_finalized.root).hex(), int(s.latest_finalized.slot),
        len(s.validators.data),
    ]  # fmt: skip
    for v in s.validators.data:
        t += [bytes(v.attestation_public_key).hex(), bytes(v.proposal_public_key).hex(), int(v.index)]
    t.append(len(s.historical_block_hashes.data))
    t += [bytes(r).hex() for r in s.historical_block_hashes.data]
    t.append(tira(s.justified_slots.data))
    t.append(len(s.justifications_roots.data))
    t += [bytes(r).hex() for r in s.justifications_roots.data]
    t.append(tira(s.justifications_validators.data))
    return " ".join(str(x) for x in t)


def correr(caso: tuple[str, str, list[str]]) -> str:
    """Un caso: devuelve el renglon de salida."""
    e, b, atts = caso
    try:
        pre = estado(e)
        blo = bloque(b, atts)
    except Exception as x:  # noqa: BLE001
        return f"X construir:{type(x).__name__}"
    try:
        post = SPEC.state_transition(pre, blo)
    except SpecRejectionError as x:
        return f"R {x.reason.value}"
    except Exception as x:  # noqa: BLE001
        return f"X {type(x).__name__}"
    return f"A {bytes(hash_tree_root(post)).hex()}\n{renglon_de_estado(post)}"


def justificado_marcado(e: str) -> bool:
    """El slot del checkpoint justificado figura como justificado en la ventana.

    Vale en todo estado alcanzable desde el genesis. Donde no vale, ethlambda
    y la especificacion pueden dejar justificados distintos: con el mismo slot
    ethlambda toma el checkpoint nuevo y la especificacion conserva el viejo.
    Es una diferencia conocida, y no se da en estados alcanzables.
    """
    t = e.split()
    justificado, finalizado, nval = int(t[9]), int(t[11]), int(t[12])
    i = 13 + 3 * nval
    ventana = t[i + 1 + int(t[i])]
    if justificado <= finalizado:
        return True
    k = justificado - finalizado - 1
    return ventana != "-" and k < len(ventana) and ventana[k] == "1"


def leer(ruta: str):
    """Los casos del archivo: (test, salida de ethlambda, piezas)."""
    casos = []
    with open(ruta) as f:
        it = iter(f)
        for renglon in it:
            if renglon.startswith("SALTEADO"):
                continue
            if not renglon.startswith("CASO "):
                raise ValueError(f"renglon inesperado: {renglon[:60]}")
            test = renglon.split()[1]
            e = next(it)
            b = next(it)
            natts = int(b.split()[-1])
            atts = [next(it) for _ in range(natts)]
            s = next(it).split()
            if s[1] == "A":
                next(it)
                suyo = f"A {s[2]}"
            elif s[1] == "R":
                suyo = f"R {s[2]}"
            else:
                suyo = "P"
            casos.append((test, suyo, (e, b, atts)))
    return casos


def main() -> int:
    ruta, salida = sys.argv[1], sys.argv[2]
    limite = int(sys.argv[3]) if len(sys.argv) > 3 else None
    casos = leer(ruta)
    if limite:
        casos = casos[:limite]
    with Pool() as pool:
        dados = pool.map(correr, [c[2] for c in casos], chunksize=64)
    with open(salida, "w") as f:
        f.write("\n".join(dados) + "\n")

    tabla: Counter[str] = Counter()
    malos: Counter[str] = Counter()
    for (test, suyo, piezas), mio in zip(casos, dados):
        mio = mio.split("\n")[0]
        if suyo == "P":
            tabla[f"ethlambda: panico | python: {mio.split()[0]} {mio.split()[1].split(':')[0]}"] += 1
            continue
        if suyo.startswith("A"):
            if mio == suyo:
                tabla["ethlambda: acepta | python: acepta, misma raiz del estado"] += 1
            elif mio.startswith("A"):
                tabla["ethlambda: acepta | python: acepta, RAIZ DISTINTA"] += 1
                malos[f"[{test}] los dos aceptan, raiz del estado distinta"] += 1
            elif mio == "R STATE_ROOT_MISMATCH" and not justificado_marcado(piezas[0]):
                # El Python llego hasta el final y le quedo otro estado.
                tabla[
                    "ethlambda: acepta | python: otro estado final "
                    "(justificado sin marcar en la entrada: diferencia conocida)"
                ] += 1
            else:
                tabla[f"ethlambda: acepta | python: {mio}"] += 1
                malos[f"[{test}] ethlambda acepta y el python da {mio}"] += 1
        else:
            clase = suyo.split()[1]
            tabla[f"ethlambda: {clase} | python: {mio if not mio.startswith('A') else 'acepta'}"] += 1
            if clase == "slot_gap" and mio == "X SSZValueError":
                # El tope del historial: ethlambda lo rechaza antes de crecer y
                # en el Python salta al armar la lista.
                continue
            if mio != f"R {PAREJAS.get(clase)}":
                malos[f"[{test}] ethlambda rechaza con {clase} y el python da {mio.split()[0]} {mio.split()[1] if not mio.startswith('A') else ''}"] += 1
    print(f"casos: {len(casos)}")
    for k in sorted(tabla):
        print(f"{tabla[k]}\t{k}")
    print(f"diferencias no esperadas: {sum(malos.values())}")
    for k in sorted(malos):
        print(f"{malos[k]}\t{k}")
    return 1 if malos else 0


if __name__ == "__main__":
    sys.exit(main())
