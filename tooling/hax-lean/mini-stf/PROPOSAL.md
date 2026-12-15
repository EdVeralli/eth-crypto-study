# Getting ethlambda's state transition into Lean

This crate is a working demonstration. It holds the state transition function
from `crates/blockchain/state_transition`, and running the Rust → Lean
toolchain on it produces a Lean project that typechecks: all twelve functions
translated, no `sorry`.

It is an adapted copy of the STF, made so that it can be translated; it is not
the production code. Since Dec 2026 it is the copy of your code **with the patch
you sent us** applied; against which exact version is under **Which version this
is against**. Seven of the twelve functions are unchanged apart from comments;
the other five were rewritten, and this document says exactly what each one
needed and why. Around them there are stand-ins of ours: the copied types, the
SSZ lists, the vote map, the hash and the logging. Everything below is proved
over that copy, and what separates it from your code is under **Honest limits**.
That the copy does what the original does is not proved, but it is compared by
running both: 16,009 transitions on the same inputs, with no difference.

It also carries theorems, because a translation that typechecks is only half
the question — the other half is whether you can prove anything on the output.
They are not a coverage claim against any catalog. What they do cover is the
propositions that catalog has about the state transition, which are seven of
thirty-five. Two go end to end and say the most. One: neither checkpoint slot
goes backwards across the transition of a block — the property your own
regression test asserts by example after the devnet freeze at slot 27984. The
other: no checkpoint changes root without moving to a higher slot. The first
asks that, if the latest header is at slot 0, both checkpoints are too; the
second, that the justified checkpoint be in the history. Both conditions hold
in every state reached from genesis, the second from the first block on, and
that is proved. Of the other five, one is not stated because it is trivial;
which one is spelled out.

Outside the catalog there are four more, about the justified-slots window: the
ones we set ourselves on first reading your code. The last says that when
finality advances and the window shifts, no justified slot is lost. For that
module there is also the exact condition under which two of its functions return
an error, where before the patch they aborted. And a comment in your code about
that window is checked, with the hypothesis it was missing.

And there is a third end-to-end result: the whole transition, as translated,
does not panic or hang in any state reached from genesis. It is a claim about
the translated program: it says that it returns a value, not how much memory it
uses or how long it takes. What it still asks for is written down: a 64-bit
`usize`, that the block's attestation list respects the capacity of its type,
and something this package cannot prove, that the hash returns.

And two results about a comment in your code, the one that explains why
`serialize_justifications` sorts the roots. The hand-written sort we replaced
your `.sort()` with does sort. And what that function writes to the state does
not depend on the order the vote map held its entries in.

After the review sent back to us on 26 Nov, what it asked for and was missing
was added. What each function returns or leaves, exactly. A proved comparison
against the Lean model of the spec: for `process_attestations`, the code
accepts exactly what the spec accepts and leaves the state it says; for the
whole transition, everything the code accepts is a transition of the spec. And
a specification of the whole transition that names no data structure and
determines the result and the state, whether the block is accepted or
rejected. What was done with each point of the review, and what was left
open, is in [`RESPUESTA_REVISION.md`](RESPUESTA_REVISION.md), in Spanish.

And after the patch, all of the above was redone over the new code. Of the
points where your code departed from the spec, the patch closes two: the slot
tie and the slot of the checkpoints on the first block.

Every number here came from a run.

## What this package claims and what it does not

There are two different things here, and they should not be mixed up.

**The translation is complete.** All twelve functions of the STF are in Lean,
and Lean accepts them with no `sorry`. That says the program got written in
Lean. It does not say it is correct.

**The proofs are of specific properties.** A program is not "proved": statements
about it are. There are three hundred and twenty-nine here, listed under **What
you get**. Each says one precise thing, with its hypotheses in plain sight.

What is **not** proved, said once:

- **That the code never panics, unconditionally.** Absence of panic is proved
  for the twelve functions of the transition (`stf.rs`) and for the four of the
  window (`justified_slots_ops.rs`), and for the whole transition in every
  state reachable from genesis. There are still written hypotheses. One cannot
  be proved in this package and is asked for: that the hash returns. Another
  is about the block and is the limit of its type: that the attestation list
  has no more than 4096 elements. In Rust the type guarantees it; the
  translation to Lean does not keep it, and it has to be asked.
- **That the code is equivalent to the spec.** On arbitrary states it is not:
  we found five points where they behaved differently; the patch closed two —
  the slot tie and the slot of the checkpoints on anchoring — and the ones left
  are set out below. What is proved, against the Lean model
  of the spec, is narrower: for `process_attestations`, that they accept the
  same and leave the corresponding state; for the whole transition, only that
  what the code accepts the spec accepts. It is under **The bridge against the
  Lean model of the spec**.
- **That `ST-7` holds unconditionally.** On the states reachable from genesis it
  holds from the first accepted block onwards, which is how the catalog states
  it: in that first block the root changes at slot 0 on purpose. On an arbitrary
  state our statement also asks for the justified checkpoint to be in the
  history. With the code from before the patch that was needed; with the strict
  comparison it should no longer be, and we did not redo the proof to take it
  out. Everything else — the three invariants, the bound on validators, `ST-4`
  and absence of panic — is proved over every reachable state, with no
  exception.
- **That the Lean is faithful to your Rust.** There are two links. That our
  rewritten functions do what the originals do is backed by the tests, which run
  on this crate: yours, including the ones the patch brings, and ours. Reviewing
  against your code we also found one point where they did not do the same, with
  a repeated pending root, and fixed it. Both are under **A bug the rewrite
  introduced**. Apart from that there is an executed comparison: a crate next to
  this one runs these same sources and your crate on the same inputs, and
  demands the same result and the same final state. It is under **The executed
  comparison against your crate**. That the toolchain translates correctly is
  taken on trust from the toolchain.
- **That it holds for the production code.** The theorems are about the
  definitions that come out of translating this crate. Between this crate and
  yours there are stand-ins. That they behave the same is backed by the tests
  and by that comparison; there is no proof. The exact wording is "proved over
  the adapted copy". What there is on the Lean side is a specification of
  the whole transition that names no data structure and determines the result
  and the state: any implementation that meets it does the same as the copy.
  That yours meets it is not proved.

"No `sorry`" means there is no gap in what is claimed. It does not mean
everything is claimed.

## Which version this is against

`lambdaclass/ethlambda`, MIT, at `db13562` *(fix(rpc): validate sync committee
API requests, #1093)*, **with the patch you sent us in Dec 2026 applied on
top**. The patch is not published as a commit, so there is no hash of yours to
point at. What is pinned is the base commit and the patch byte by byte: it is
untouched in
[`../mini-stf-diferencial/parche/`](../mini-stf-diferencial/parche/), and
`../mini-stf-diferencial/ethlambda-con-parche.sh` downloads the commit, checks
the patch's SHA-256, applies it and checks the result.

Seven files come from there. From `state_transition/src/`, `lib.rs` and
`justified_slots_ops.rs`, the two the patch touches. From `common/types/src/`,
the type definitions in `src/tipos.rs`. With the start of their SHA-256:

| File | At `db13562` | With the patch |
|---|---|---|
| `state_transition/src/lib.rs` | `259d780d00000a31` | `de38f5889af2129f` |
| `state_transition/src/justified_slots_ops.rs` | `90f45203810beb6c` | `20d5b0428478c393` |
| `common/types/src/state.rs` | `248a46a211fcf623` | same |
| `common/types/src/checkpoint.rs` | `28071a1625d86c28` | same |
| `common/types/src/attestation.rs` | `d9047c0d23f8aacf` | same |
| `common/types/src/block.rs` | `8d47131e83fb540a` | same |
| `common/types/src/primitives.rs` | `209c800350add960` | same |

Until Dec 2026 this package was against `35c074b`. Between that commit and
`db13562`, six of the seven files did not change. `primitives.rs` did, twice:
the `HashTreeRoot` of `H256` went from derived to hand-written, and `H256` is
written in hex without an intermediate `String`. The definition of `H256`,
which is what we copy, is the same. So what changed from one delivery to the
other is the patch.

**What the patch changes in these two files.** The slot tie is decided with a
strict `>`. The first block anchors both checkpoints with slot 0. The header
checks everything before modifying the state. `set_justified` and
`extend_to_slot` return an error where they used to abort. And the sums and the
conversions to `usize` that could overflow or truncate are checked.

`chequear-copia.sh` downloads the seven files at `db13562` and at `main`,
compares them against the full hashes in `copia-esperada.txt`, and exits 0 only
if each one is identical or has a change already reviewed and recorded there.
Run on 14 Dec 2026, `main` was that same `db13562`. It is not part of
`verificar.sh`: it depends on the network and on what happens on `main`. If
`lib.rs` or `justified_slots_ops.rs` change there, for instance because you
publish the patch, compare what is published with the hashes in the third
column. If they are the same, everything below holds without touching anything.

Toolchain: `cargo-hax 0.4.2`, `charon nightly-2026.09.02`,
`aeneas build-183e4f0`, and `elan` for Lean. We ran on x86-64 Linux; the
toolchain does not support Intel macOS, so we used a `linux/amd64` container.

The base image of the container is pinned by digest in the `Dockerfile`:
`ubuntu:24.04` at `noble-20261110`, the one the tag pointed to when the image
everything was measured with was built. The Charon and Aeneas binaries that
hax downloads have their SHA-256 in `herramientas-esperadas.txt`, and
`regenerar.sh` stops if they are not those. On 10 Dec 2026 the image was
rebuilt from scratch with the pinned base, and `verificar.sh` passed with it:
the binaries downloaded that day are byte-identical, and the extraction came
out the same, so `lake` recompiled nothing. Not pinned: the `apt` packages,
and the versions of stable Rust and of `elan` that the `Dockerfile` installs
at build time: in the original image they are Rust 1.100.0 and `elan` 4.2.4,
and in the rebuilt one, 1.100.1 and 4.5.0. The translation does not use that
Rust but the nightly that Charon pins; Lean is pinned by `lean-toolchain`.

## Diff it yourself

The crate is at `tooling/hax-lean/mini-stf/` in
[`EdVeralli/eth-crypto-study`](https://github.com/EdVeralli/eth-crypto-study).
Compare `src/stf.rs` against your `lib.rs` with the patch applied:

```bash
diff -u ethlambda/crates/blockchain/state_transition/src/lib.rs \
        mini-stf/src/stf.rs
```

Four kinds of difference come out of it:

1. the `use` block — our types come from this crate instead of yours;
2. forty-one helper functions, new and ours, which the rewritten functions
   call, directly or through another helper;
3. the five functions in the table under **What changed in your code**;
4. the test module, which lives in this file: your six from before the patch,
   twelve of ours and nine of those the patch adds. The others the patch adds
   are your versions of ours.

Comments differ throughout, so to check the "seven of twelve unchanged" claim
specifically, strip comments and blank lines first:

```bash
plain() { sed 's://.*::' "$1" | grep -v '^[[:space:]]*$'; }
diff -u <(plain ethlambda/.../lib.rs) <(plain mini-stf/src/stf.rs)
```

That is a blunt instrument — it would also cut a `//` inside a string literal,
though there are none in either file. It is for reading, not for CI.

## Run it

### From nothing to the theorems

The only things you need installed are **Docker** and `git`. Rust, Lean, hax,
Charon and Aeneas are not installed on your machine: they live inside the
image. The whole sequence, from a terminal:

```bash
# 1. get the repo
git clone https://github.com/EdVeralli/eth-crypto-study.git
cd eth-crypto-study/tooling/hax-lean

# 2. build the image (once; it takes a while and several GB)
docker build --platform linux/amd64 -t hax-lean .

# 3. enter the container, with the crate mounted at /work
docker run --platform linux/amd64 -it \
  -v "$PWD/mini-stf:/work" \
  -v hax-cargo:/root/.cargo/registry \
  -v hax-cache:/root/.cache/hax \
  -v hax-elan:/root/.elan \
  hax-lean bash
```

Inside the container the prompt becomes `root@…` and you are already in
`/work`, which is the crate root:

```bash
# 4. the Rust tests
cargo test

# 5. translate to Lean and build the theorems
bash regenerar.sh 2>&1 | tee /tmp/build.log

# 6. count what came out
grep -c "depends on axioms" /tmp/build.log
grep -c sorryAx /tmp/build.log
```

What each step should give:

| Step | Result |
|---|---|
| 4 | `test result: ok. 30 passed` |
| 5 | `Build completed successfully (1772 jobs).`, then `chequeo de axiomas: ok (329 resultados, 15 axiomas, ninguno fuera de lo esperado)` and `=== listo ===` (one job more the first time on a clean checkout) |
| 6 | `329` — one axiom block per result — and `0` |

There is no separate "run the proofs" step. The theorems are in the fourteen
modules of `teoremas/ProofObligations/` and in `teoremas/ContraLeanSpec.lean`;
step 5 copies those files into the Lean project and `lake build` checks all of
them. If the build ends green, Lean accepted the three hundred and twenty-nine
proofs. At the end it prints which axioms each one depends on, and the same step
5 compares that output against `axiomas-esperados.txt`: if an axiom shows up
that was not there, or a result changes what it depends on, it fails. Step 6
counts the same thing by hand.

To convince yourself the check is real, break a statement by hand. In
`proofs/lean/MiniStf/Verification/ProofObligations/Checkpoints.lean`, inside
`ST3.state_transition_no_retrocede`, change the `≤` on `latest_justified.slot`
to a `<` and run:

```bash
cd /work/proofs/lean && lake build
```

It fails with `Type mismatch` at that theorem. `bash regenerar.sh` from `/work`
copies the good file back and leaves everything green again.

The rest of this section explains each step and what to do if you already have
the tools installed.

### The environment

The toolchain has no macOS-Intel build, so we ran it in a container. The
`Dockerfile` sits one level up from this crate, at `tooling/hax-lean/`, and it
pins `cargo-hax` to **0.4.2** — the version every number in this document was
measured against.

That pin matters more than it looks: `0.5.0` is already published, so an
unpinned build today would install it and would not reproduce this environment.
Charon's and Aeneas's versions follow from the hax version, which downloads them
itself; Lean's is fixed by each project's `lean-toolchain`, which is in version
control.

```bash
cd tooling/hax-lean
docker build --platform linux/amd64 -t hax-lean .
docker run --platform linux/amd64 -it \
  -v "$PWD/mini-stf:/work" \
  -v hax-cargo:/root/.cargo/registry \
  -v hax-cache:/root/.cache/hax \
  -v hax-elan:/root/.elan \
  hax-lean bash
```

The first build takes a while: it compiles `cargo-hax`, then pre-warms Charon,
Aeneas and the Rust nightly Charon asks for — several GB in all. The named
volumes mean later runs download nothing. If you already have the three tools at
those versions, skip this and go straight to the command below.

### One command

From the crate root:

```bash
bash regenerar.sh
```

It does five things in order, and **the second one is not optional**:

1. extract — `cargo hax into lean`, with the two flags below — and check
   that Charon and Aeneas are the binaries in `herramientas-esperadas.txt`;
2. restore the hand-written Lean;
3. add the model of the spec, `formal-leanSpec`, to the Lean project, pinned
   to a commit — see **The bridge against the Lean model of the spec**. The
   first time it fetches it from GitHub;
4. `lake build`, saving the output to `proofs/lean/build.log`;
5. `chequear-axiomas.sh` over that output — see **The trust base**.

Step 2 exists because `proofs/` is generated output and is not in version
control, while the Lean we wrote by hand is. On a fresh checkout hax seeds
`Assumptions/` from its own templates — skeletons, not our models of
`HashMap::get`, `U64::isqrt`, `mem::take` and the rest — so extraction followed
straight by `lake build` fails with unknown identifiers. The same happens after
any failed extraction, which clears those files. The three copies that matter
are tracked:

```
supuestos/TypesExternal.lean    →  proofs/lean/MiniStf/Assumptions/
supuestos/FunsExternal.lean     →  proofs/lean/MiniStf/Assumptions/
teoremas/ProofObligations.lean  →  proofs/lean/MiniStf/Verification/
teoremas/ProofObligations/      →  proofs/lean/MiniStf/Verification/
```

`regenerar.sh` also copies `supuestos/RevisarAxiomas.lean` next to the lakefile.
That one is not part of the build: it is the script that prints the axioms of
each translated function, run by hand with `lake env lean RevisarAxiomas.lean`.

By hand, the same four steps are:

```bash
cargo hax into lean \
  --charon-args="--opaque '{impl core::fmt::Debug for _}' \
                 --opaque '{impl core::fmt::Display for _}' \
                 --opaque '{impl mini_stf::tipos::HashTreeRoot for _}'"
cp supuestos/TypesExternal.lean supuestos/FunsExternal.lean \
   proofs/lean/MiniStf/Assumptions/
cp teoremas/ProofObligations.lean proofs/lean/MiniStf/Verification/
cp -R teoremas/ProofObligations proofs/lean/MiniStf/Verification/
(cd proofs/lean && lake build 2>&1 | tee build.log)
bash chequear-axiomas.sh proofs/lean/build.log
```

The first two `--opaque` are required: without them every `#[derive(Debug)]`
fails with `[Error] Unreachable`, and dropping the derive is not a way out
because `.expect()` needs it. The third leaves the hash untranslated, on
purpose: it is under **Honest limits**. The first `lake build` also compiles Aeneas, `CoreModels`
and the hax tactic library, which takes a while; later ones do not.

A successful run ends in `Build completed successfully`, with no `sorry` and
the twelve functions present as `def`s in
`proofs/lean/MiniStf/Extraction/Funs.lean`. The job count is 1772: this package's 1742, fourteen for the theorem modules, fifteen for the model of the spec
and one for the bridge. The very first build on a clean checkout reports one
more than every build after it.

The tests — your six, the ten the patch brings and fourteen of ours:

```bash
cargo test
```

Thirty pass.

### All together

The review asked two things about the axiom check: that it stop the build, and
that it run in CI together with the rest, as a single operation. The first has
been there since 27 Nov. Of the second, the single operation is there, and CI
is not.

```bash
bash verificar.sh
```

It runs the Rust tests and then `regenerar.sh`, which extracts, builds and
checks the trust base. It stops at the first step that fails and returns
non-zero. It does nothing those two commands do not do; it puts them together
so that "everything is fine" is a single exit code.

We did not put it in CI. This package is a minimum product: a CI adds nothing
to what is proved, and every run would have to build the image and download
Mathlib from scratch. If you want it in yours it is one step: build the image
from the `Dockerfile` and run that command inside.

What was checked, on 2 Dec: the same command on a clean clone of the
repository, with no `proofs/` and no Lean dependencies downloaded. It gave
eighteen tests, `Build completed successfully (1759 jobs).`, the axiom check
at `ok` with 277 results, and exit 0. With a Rust test broken on purpose, the
command exits with an error and does not get to build Lean.

Since 11 Dec there is also a command that runs outside the container and
puts that operation together with everything else that is delivered. It builds
the image if it is missing, runs `verificar.sh`, the comparison against your
crate, the same cases through the spec in Python and through its Lean model,
the minimal example of the duplicate pending root, and the check of the seven
copied files. From `tooling/hax-lean`:

```bash
bash ejecutar-todo.sh
```

It needs Docker and the network, nothing else. It ends with one line per step
and a single exit code: 0 if all seven passed. It adds no check: each step is
a command that was already there, and the script looks at its exit code. Run
on a clean clone and with fresh Docker volumes: all seven at `ok`, exit 0, 45
and a half minutes with the image already built. Repeated on 15 Dec with the
patch, building the image from scratch too: all seven at `ok`, 51 minutes. It
is still not a CI: it does not run by itself, whoever wants to check runs it. The steps, the times
and the disk it needs are in [`../README.md`](../README.md).

And there is an image with all of that inside, so nothing is cloned or mounted:

```bash
docker run --rm --platform linux/amd64 mini-stf-todo
```

`bash armar-paquete.sh` builds it from `tooling/hax-lean`. It carries the
tools, the code and Python; the heavy third-party parts are downloaded when
it runs, so it needs the network. Run freshly built: all seven steps at `ok`,
exit 0, 28 and a half minutes. It is not published to a registry. On 13 Dec
you ran it on another machine: all seven steps at `ok`.

### The comparison against your crate

It is a separate command, because it needs network and far more disk. From
`tooling/hax-lean`, outside the container:

```bash
docker run --rm --platform linux/amd64 \
  -v "$PWD:/hax" \
  -v dif-target:/target -e CARGO_TARGET_DIR=/target \
  -v dif-cargo-registry:/root/.cargo/registry \
  -v dif-cargo-git:/root/.cargo/git \
  -v dif-rustup:/root/.rustup \
  hax-lean bash /hax/mini-stf-diferencial/correr.sh
```

It has to end in `test result: ok. 39 passed`. The first time it downloads the
compiler you pin, your repo at `db13562` and its dependencies, applies the
patch, and builds it all: about ten minutes and around 15 GB in those four
volumes. Later runs take a minute and a half. What it compares is under **The
executed comparison against your crate**.

The cost measurements run the same way, with `medir.sh` in place of
`correr.sh`. They are under **What it costs you**.

## What the crate contains

Everything, with line counts as shipped.

| File | Lines | Origin |
|---|---|---|
| `src/stf.rs` | 2910 | **yours** — `state_transition/src/lib.rs`: seven of twelve functions unchanged, five rewritten, forty-one helpers of ours, and the test module: six of yours from before the patch, nine the patch brings and twelve of ours. |
| `src/justified_slots_ops.rs` | 170 | **yours** — three of six functions unchanged, three rewritten, one helper of ours (`a_usize`) and the test the patch brings. |
| `src/tipos.rs` | 529 | **your type definitions**, serialization derives removed, plus our stand-in `hash_tree_root`, which runs in the tests and is not translated to Lean, and `State::from_genesis`, copied unchanged. The five implementations of the stand-in carry a `#[cfg(not(hash_real))]`, which is where the comparison plugs in your hash. |
| `src/ssz.rs` | 154 | ours — stand-ins for `SszList` and `SszBitlist`. |
| `src/mapa.rs` | 362 | ours — an association list replacing one `HashMap`. |
| `src/stubs.rs` | 49 | ours — no-op `tracing` and metrics. |
| `src/lib.rs` | 54 | ours — module wiring. |
| `Cargo.toml` | 15 | ours. |
| `Cargo.lock` | 65 | ours, and versioned on purpose — it pins the dependency versions, the same concern as the `cargo-hax` pin in the Dockerfile. |
| `regenerar.sh` | 95 | ours — extract, check Charon and Aeneas, restore, add the model of the spec, build, check the trust base. |
| `verificar.sh` | 26 | ours — a single operation: the Rust tests and `regenerar.sh`. |
| `herramientas-esperadas.txt` | 8 | ours — the SHA-256 of the Charon and Aeneas binaries. `regenerar.sh` stops if they are not those. |
| `chequear-copia.sh` | 81 | ours — compares the seven copied files against ethlambda, at `db13562` and at `main`. Needs the network; kept apart from `verificar.sh`. |
| `copia-esperada.txt` | 26 | ours — the SHA-256 of those seven files, and of each later change already reviewed. |
| `oraculo.sh` | 26 | ours — runs `teoremas/Oraculo.lean` on a file of cases. Neither of the two above calls it. |
| `supuestos/TypesExternal.lean` | 49 | **ours, required** — models of `HashMap` and `RandomState`. |
| `supuestos/FunsExternal.lean` | 465 | **ours, required** — models of the `core`/`std` operations `CoreModels` does not cover, plus seventeen `fmt` signatures corrected by hand and the five of the hash, declared with no definition. |
| `supuestos/RevisarAxiomas.lean` | 26 | ours — prints the axioms each translated function depends on, with no theorem involved. |
| `teoremas/ProofObligations/` | 27703 | ours — the theorems, in fourteen modules by topic: `Base.lean` (242): no namespace: the pronic rule and a helper; `Checkpoints.lean` (2745): `ST3`, `ST3F`, `ST3H`, `ST3T`, `ST7`, `ST1`, `ST2`, `ST4`, `ST6`; `Ventana.lean` (3058): `JS`, `NP`, `VC`, `VI`, `HC`; `TerminacionPiezas.lean` (1297): `NP2`, `NP3`, `NP4`; `MapaDeVotos.lean` (1208): `MV`; `Terminacion.lean` (3395): `NP5`, `NP6`, `NP7`, `NP8`; `Genesis.lean` (931): `RV`, `GEN`, `G7`, `GZ`; `Ordenamiento.lean` (679): `ORD`; `Raices.lean` (1461): `RZ`; `Exactas.lean` (5888): `CAN`, `EX`, `FIN`, `PS`, `SER`, `VOT`, `ATA`, `MVX`, `HDR`, `CMP`, `DAT`, and the start of `RAP`; `Lazo.lean` (3609): `SEG`, `IDA`, `ESP`, `UNI`, `DIC`, `RTS`, `JB`; `Especificacion.lean` (1434): `ABS`, `RAP`, `TRA`; `OrdenamientoPorMezcla.lean` (1141): `MZ`; `RaicesRepetidas.lean` (615): `REP`. |
| `teoremas/ProofObligations.lean` | 291 | ours — the index: imports the fourteen modules and holds the `#print axioms`. |
| `teoremas/ContraLeanSpec.lean` | 3950 | ours — the bridge against the Lean model of the spec. It imports `formal-leanSpec`, which is not in this repository. |
| `teoremas/Oraculo.lean` | 462 | ours — a program, not theorems: it runs the cases of the executed comparison through the Lean model of the spec and compares. It is not part of the build or of the axiom check. |
| `axiomas.txt` | 3884 | ours — the `#print axioms` output, so the trust base can be read without building. Both ways round: each theorem with the axioms it uses, and each axiom with the theorems it appears in. |
| `axiomas.py` | 215 | ours — builds `axiomas.txt` from the build log. |
| `chequear-axiomas.sh` | 185 | ours — stops the build if the trust base is not the expected one. `regenerar.sh` runs it. |
| `axiomas-esperados.txt` | 382 | ours — what is expected: the fifteen axioms, the twenty hand-written `axiom` declarations and the five `opaque` ones, and each result with the axioms it depends on. |
| `r2.log`, `r3.log`, `r4.log`, `resultado.log` | 16 KB | ours — raw output of the first extraction attempts, kept for the record. The rules they produced are written up in `README.md`. |
| `README.md` | 4135 | ours — the working log: every obstacle in the order we hit it. |
| `PROPOSAL.md` | — | ours — this document. |
| `PROPUESTA.md` | — | ours — the same document in Spanish; the two are kept in step. |
| `RESPUESTA_REVISION.md` | — | ours — the 26 Nov review, point by point: what it objected to, what was done and what was left open. In Spanish. |
| `../mini-stf-diferencial/` | 1766 | ours, and outside this crate — the executed comparison against your crate and the cost measurements: nine Rust files, with its own `README.md`. It is not translated to Lean. Separately, a 374-line Python program that runs the same cases through leanSpec, and in `raiz-repetida/` a minimal example of the difference with the Lean model, run with one command, and the report of that comparison in `INFORME_MODELO_LEAN.md`. |
| `../ejecutar-todo.sh` | 411 | ours, and outside this crate — a single command, outside the container, that runs all of the above in order and builds the summary. It adds no checks. |
| `../Dockerfile.paquete` | 36 | ours, and outside this crate — the `mini-stf-todo` image: the tools, this folder and Python. Running it runs `ejecutar-todo.sh` inside. `../armar-paquete.sh` (25 lines) builds it. |
| `../QUE-SE-EJECUTA.md` | — | ours, and outside this crate — the map of what `ejecutar-todo.sh` runs: for each step, which script launches it, which code it runs and where it is. In Spanish. |

The two files marked **required** are not optional extras; see **Run it**.

## What changed in your code

Counted on the twelve functions with comments and blank lines removed;
*removed* and *added* come from a per-function unified diff against `db13562`
with the patch.

| Function | Yours | Ours | Removed | Added |
|---|---|---|---|---|
| `state_transition` | 13 | 13 | — | — |
| `process_slots` | 16 | 16 | — | — |
| `process_block` | 6 | 6 | — | — |
| `is_valid_vote` | 28 | 28 | — | — |
| `slot_is_justifiable_after` | 11 | 11 | — | — |
| `is_proposer` | 3 | 3 | — | — |
| `current_proposer` | 3 | 3 | — | — |
| `attestation_data_matches_chain` | 27 | 29 | 5 | 7 |
| `process_block_header` | 85 | 109 | 13 | 37 |
| `try_finalize` | 48 | 55 | 17 | 24 |
| `serialize_justifications` | 28 | 21 | 16 | 9 |
| `process_attestations` | 114 | 103 | 83 | 72 |
| **total** | **382** | **397** | **134** | **149** |

Plus forty-one helper functions of ours, 496 lines in all.

In `justified_slots_ops.rs`, which until the patch was an unchanged copy, three
functions of six are now rewritten:

| Function | Yours | Ours | Removed | Added |
|---|---|---|---|---|
| `relative_index` | 3 | 3 | — | — |
| `out_of_range` | 7 | 7 | — | — |
| `shift_window` | 17 | 17 | — | — |
| `is_slot_justified` | 13 | 16 | 4 | 7 |
| `set_justified` | 14 | 17 | 5 | 8 |
| `extend_to_slot` | 25 | 30 | 6 | 11 |

What is new comes from two constructions the patch uses and that do not
translate: `usize::try_from`, and the closures of `map_err`, `and_then` and
`ok_or_else`. The first is now `a_usize`, a seven-line helper that compares
against `usize::MAX` before the `as`; the others are written-out `match`es.
That is why the header and `attestation_data_matches_chain` differ more than
before: it is the same check in more lines.

Outside the STF there is one more function of yours: `State::from_genesis`,
from `crates/common/types/src/state.rs`, copied unchanged. It is the state the
transition starts from, and it is needed to state the results "from genesis".
It translated with no changes.

### The rules behind each change

None of these is in the hax manual. Each one cost a run to find.

**Iterator closures do not translate.** Anything with `.iter().map()`,
`.filter()`, `.any()`, `.find()`, `.enumerate()` or `.retain()` becomes an
index loop. `.find()` is the worst of them: it fails *inside `core`*, with a
lifetime error that aborts the whole extraction and writes no files at all.

**`return` inside a `for` is not supported.** `process_attestations` had two
literal `return Err(...)` inside its loop, plus the `?` on `is_valid_vote`,
which propagates the same way. Turning them into `break` is not enough either:
a loop with four exits — the normal end plus three breaks — fails with "Could
not match the contexts". The loop now has a single exit and carries the error in
a flag.

**A loop inside another loop does not translate**, but the same loop moved into
its own function does. That is why there are so many small helpers.

**A loop that mutates one collection cannot bind a reference taken from
another.** Either alone is fine; together they produce "Internal error". That is
why every read goes through a helper that returns a copy. The same happens,
with nothing mutated, in a `while` whose condition joins two tests with `&&`:
binding the `Some(c)` of a `.get()` inside it gives the same error. That is why
`posicion` compares through `clave_es`.

**`HashMap` cannot be iterated.** `justifications` is read with `.retain()`,
`.keys()` and indexing, and a `HashMap` has no order to index by, so it became
an association list (`src/mapa.rs`). `root_to_slot` is still a `HashMap`: it is
built with up to `HISTORICAL_ROOTS_LIMIT` entries and only ever queried with
`get`, never iterated.

**`std::iter::repeat_n` and `Vec::extend` have no model**: in
`process_block_header` there is a loop with `push` instead.

**Neither does `usize::try_from` on a `u64`**, nor the closures its errors are
chained with. It is what the patch uses so as not to truncate, and what forced
us to rewrite three functions of the window and two of the transition.

### A bug the rewrite introduced, and how we found it

What follows is from before the patch, when your module had six tests. Your six
tests passed before and after every rewrite. That was the evidence we had, and
it is weaker than it looks.

`process_attestations` has three error exits inside its loop: the `?` on
`is_valid_vote`, `EmptyAggregationBits`, and `AggregationBitsOutOfBounds`.
Because Aeneas rejects early returns inside loops, ours collects the error in a
flag — and the first version of that rewrite set the flag and never read it. It
returned `Ok(())` on a block your code rejects, and it called
`serialize_justifications`, which your code never reaches when it cuts. Two
divergences.

All six of your tests passed anyway. The two that check errors
(`process_attestations_rejects_justification_votes_length_mismatch`,
`process_attestations_rejects_empty_validator_registry`) cover the exits **before** the loop; none
cover the three inside it. So we added two that do:

| Test | What it forces |
|---|---|
| `process_attestations_rejects_empty_aggregation_bits` | the valid vote from your regression test, with no bit set → `EmptyAggregationBits` |
| `process_attestations_rejects_an_out_of_range_bit` | bits of length 6 with index 5 set over 4 validators → `AggregationBitsOutOfBounds { index: 5, validator_count: 4 }` |

Both were checked against the defect: with the fix removed, your six pass and
these two fail.

The third test of ours is of a different kind: it does not cover our rewrite
but a behaviour of your code. It is under **Checkpoint replacement**, further
down.

**`process_block_header` had no test, and now it does.** Your six tests call
`process_attestations` or `attestation_data_matches_chain`. That covered three
of the four functions rewritten until then, because `try_finalize` and
`serialize_justifications` are only called from `process_attestations`. The
fourth is `process_block_header`, where a loop with `push` replaces
`extend(repeat_n(...))`, and none of them calls it. We added
`process_block_header_fills_empty_slots_with_zero_hashes`: a block two slots
after the latest header, and another with no empty slots in between. The
history has to end up as it was, plus the parent root, plus one zero per empty
slot.

We checked it against the defect in two ways: with the loop doing one turn
fewer, and with the loop appending another root instead of the zero. In both
cases that test fails and the rest pass.

The patch adds four more tests on the header, which also run here: the
anchoring at slot 0, the gap that does not fit and leaves the state untouched,
the one that overflows, and the exact limit of the history.

Two limits. The expected value comes from reading what your
`extend(repeat_n(...))` does, not from running it: the original cannot be
executed inside this crate. And there is still no test that calls
`state_transition`, `process_block` or `process_slots`; those three are
unchanged apart from comments.

About that loop there are also two theorems: that it only appends to the
history and that it leaves exactly the expected length. That what is appended
is zeros is not proved; that is what the test looks at.

**A second difference, which we found reviewing against your code and
fixed.** You build the vote map with `.collect()` over the (root, votes) pairs
of the state. If `justifications_roots` carries a repeated root, a `HashMap`
built that way keeps the votes of the **last** occurrence. The first version of
`construir_mapa_de_votos` used `poner_si_falta` and kept those of the
**first**. With no repeated roots the two do the same, and in every state
reachable from genesis they are not repeated (`RZ.alcanzable_raices`). But you
treat a state with broken invariants as a possible input, and on such a state
they diverged. No test noticed.

It now uses `poner`, which does what `HashMap::insert` does: if the root was
already there, it replaces its votes. The test
`process_attestations_keeps_the_last_votes_of_a_repeated_justification_root`
pins it down: a state with the same root twice, each with its own run of votes,
and those of the second have to remain. With the previous version that test
fails and the rest pass. The expected value, again, comes from reading your
code and not from running it.

In Lean the change cost little: three lemmas for `poner`, twins of the ones for
`poner_si_falta`, and the three proofs that go through
`construir_mapa_de_votos` changed lemma without changing statement.

**Five more tests, on paths none exercised.** A review of yours and a
comparison of ours against your code pointed them out, both after delivery:

| Test | What it forces |
|---|---|
| `process_attestations_rejects_a_slot_past_the_justified_window` | the third error exit of the loop, the `?` on `is_valid_vote`: `JustifiedSlotOutOfRange`, with the target past the window and with the source past the window |
| `process_attestations_error_keeps_what_earlier_attestations_changed` | an error on the second attestation, after the first one justified and finalized: what the first did stays in the state, and the pending roots are not rewritten |
| `process_attestations_finalizes_shifts_the_window_and_prunes` | the path where `try_finalize` finalizes: the window shifts, and a root left on a finalized slot and one missing from the history are pruned |
| `process_attestations_writes_pending_roots_sorted_with_their_votes` | `serialize_justifications` with three roots: they come out sorted, each with its votes in its own segment |
| `process_attestations_counts_distinct_attestation_data` | the replacement of the `HashSet`: eight distinct data, each twice, pass; nine are rejected with `count: 9`; nine plus three repeats, also with `count: 9` |

We checked them against the defect with six deliberate changes: counting all
attestations instead of the distinct ones, swallowing the error from
`is_valid_vote`, not pruning the root missing from the history, pruning too
little, not advancing the segment when writing votes, and serializing despite
an error. Each one makes at least one of these five fail. The thirteen earlier
tests pass under all six: those paths were not covered.

The expected values, again, come from reading your code. Running the two
versions on the same input is what the next section does.

### The executed comparison against your crate

Everything above exercises this copy. `../mini-stf-diferencial/` does what was
missing: it runs these same sources next to `ethlambda-state-transition`,
at `db13562` with the patch applied, and compares.

**The hash was the obstacle, and five lines settle it.** With the stand-in
hash the two versions compute different roots and there is nothing to compare.
In `src/tipos.rs` the five implementations of the stand-in now carry
`#[cfg(not(hash_real))]`. In this crate that flag is never on. The harness
turns it on: it includes these files with `#[path]`, without copying them, and
puts in their place five implementations that convert the value to your type
and ask your code for the root. The attribute sits on a line that was blank,
so the translation does not notice: `Funs.lean` and `Types.lean` come out
byte-identical to before.

With the same hash, the whole `state_transition` is compared, which is public
in both crates and goes through the five rewritten functions. Equality is
demanded: the same result — accept, reject with the same error and the same
fields, or panic — and the same final state, field by field, on rejection
too.

| Test | What it compares | Cases |
|---|---|---|
| `el_genesis_es_el_mismo` | `State::from_genesis` on both sides | 5 |
| `guion_desde_el_genesis` | a hand-built chain up to slot 60, with skipped slots, and eight invalid blocks over each state | 486 transitions |
| `bloques_al_azar_desde_el_genesis` | 300 random chains from genesis, with 1 to 9 validators | 11,784 transitions |
| `estados_mal_formados` | 600 reachable states with one invariant broken, and random blocks on top | 3,734 transitions |
| `el_limite_del_historial` | a block that fills the history exactly, and two that would overflow it | 3 transitions |
| `la_poda_en_el_borde` | finality advances with one pending root on the finalized slot and another on the next one | 1 transition |
| `la_poda_con_raices_repetidas_en_el_historial` | the same finalization over a history that repeats two roots: one both times at or before the finalized slot, the other once before and once after | 1 transition |
| `funciones_publicas_sin_cambios` | `slot_is_justifiable_after`, `is_proposer` and `attestation_data_matches_chain`, called directly | 450,000 calls |
| `ventana_de_slots_justificados` | the four operations of `justified_slots_ops`, in random sequences; 14,414 of the requests do not fit in the window and have to give the same error | 80,000 operations |

That is 16,009 transitions: 9,579 accepted and 6,430 rejected. **None showed a
difference.** The same holds for the direct calls. The thirty tests of this
crate also pass with the real hash.

Separately there are the cost measurements. They build by hand states of up to
262,100 pending roots, which the generator does not produce, and besides
timing they require the same result and the same final state: twenty-two more
blocks, with no difference. They are under **What it costs you**.

Three things about how far it reaches:

- Of the fourteen errors `state_transition` can return, thirteen show up. The
  missing one, `SlotMismatch`, cannot be reached from there: `process_slots`
  sets the state's slot to the block's before the two are compared.
- Of the 6,430 rejections, 5,116 leave the state different from how it was.
  That half-modified state matches too.
- The malformed states are those of a broken checkpoint-sync anchor: twelve
  kinds, among them pending roots that are repeated, unsorted or zero, and the
  justified checkpoint pointing at a root that is not in the history. Over
  them there was no difference either, and no panics: the guards reject first.

**It confirms by another route what `ST-7` says.** In the 11,784 transitions
over reachable states the justified checkpoint never changed root without
changing slot. Nor in the malformed states: before the patch it happened 87
times, in both versions, and now the test demands that it never does.

**Controls.** They are from before the patch and were not repeated. We seeded
fourteen differences into these sources, one at a time, and ran the comparison:
it detected all fourteen. Four were not detected by any of the tests this crate
had then: the supermajority with a strict `>`, never
seeing a justifiable slot between source and target, reporting the last
out-of-range bit instead of the first, and also pruning the slot right after
the finalized one. And three only show up over malformed states: the slot tie
with `>`, keeping the first occurrence of a repeated root, and not pruning a
root missing from the history. The first version of the generator let two of
the fourteen through; that is why there is a hand-built case for pruning at
the boundary, and votes with several out-of-range bits at once. On 4 Dec we
seeded one more, in the map from roots to slots: keeping the first slot of a
root repeated in the history. Only the case of pruning with repeated roots
detects it; it was added that day because it was on the review's list and
missing.

The random cases come from a generator with a fixed seed, so every run compares
exactly the same thing and the figures above are the ones it prints. The
detail, and what this comparison does not say, is in
[`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md) and
under **Honest limits**.

**The same cases, through the spec.** Since 10 Dec the cases of this
comparison are also run through the Python spec (leanSpec at `cce7955`) and
through the Lean model in `formal-leanSpec`, the one the bridge uses. There
are 26,144 cases. Against the Python, ethlambda with the patch accepts 16,176
blocks with the same final state root and rejects the other 9,968: 9,967 for
the same reason, and one, the history that does not fit, where the Python stops
with an exception of its list type. **No difference is left.** Before the patch
there were 87, all because of the slot tie. Against the Python, the Lean model
leaves the same state in 16,132 accepted blocks and a different one in 44.

Those 44 are a finding about the model, not about your code: with a pending
root repeated in the input state, the Python keeps it once and the model
twice. ethlambda does what the Python does. It does not happen in a reachable
state and does not touch what is proved, which already asks for pending roots
with no repeats. It is a test on those cases, not a proof. How to run it and
the detail of each difference are in the comparison's `README.md`.

## What you get

Between them, `teoremas/ProofObligations/` and
`teoremas/ContraLeanSpec.lean` hold three hundred and twenty-nine named results:

| Result | What it is |
|---|---|
| `pronic_iff_cuadrado` | the identity your own comment asserts |
| `chequeo_de_paridad_redundante` | its corollary: the parity check beside it can never fail |
| `try_finalize_no_retrocede` | finality does not roll back |
| `try_finalize_no_toca_justified` | `try_finalize` leaves `latest_justified` alone |
| `ST3.process_attestations_loop_no_retrocede` | justification does not roll back, over the whole attestation loop |
| `ST3.process_attestations_no_retrocede` | the same, over the whole function |
| `ST3F.process_attestations_fin_no_retrocede` | finality does not roll back either, over the whole of `process_attestations` |
| `ST3.process_slots_no_toca_checkpoints` | `process_slots` leaves both checkpoints alone |
| `ST3H.process_block_header_no_mueve_slots` | `process_block_header` keeps both checkpoint slots; on the first block, if they were already at 0 |
| `ST3T.process_block_no_retrocede` | neither slot rolls back across `process_block` |
| `ST3.state_transition_no_retrocede` | **neither slot rolls back across `state_transition`** — the whole one-block transition —, if with the latest header at slot 0 the checkpoints are too |
| `ST7.h256_eq_true` | the translated equality on `H256` is equality |
| `ST7.process_attestations_adelante` | no checkpoint changes root without moving to a higher slot, over the whole of `process_attestations` |
| `ST7.process_block_header_no_toca_checkpoints` | outside genesis anchoring, `process_block_header` leaves both checkpoints whole and only appends to the history |
| `ST7.state_transition_adelante` | **no checkpoint changes root without moving to a higher slot across `state_transition`**, if the justified one is in the history |
| `ST1.process_slots_avanza` | if `process_slots` accepts, the state is at the requested slot |
| `ST1.process_slots_rechaza` | if the requested slot is not in the future, it rejects and leaves the state untouched |
| `ST2.process_block_header_slot` | if `process_block_header` accepts, the latest header is at the block's slot |
| `ST2.state_transition_conserva_no_genesis` | if the latest header was not the genesis one, it still is not after `state_transition` |
| `ST4.state_transition_justificado_ge_finalizado` | **if the finalized slot does not exceed the justified one before `state_transition`, it does not after** |
| `ST6.finalizacion_irreversible` | finality does not roll back across `state_transition` — the `ST-3` half, under its own name |
| `JS.set_luego_is_justified` | after `set_justified(s)`, `is_slot_justified(s)` returns `Ok(true)` |
| `JS.extend_to_slot_no_pierde_bits` | `extend_to_slot` changes no bit's value or place |
| `JS.extend_to_slot_conserva_respuestas` | whatever `is_slot_justified` answered before extending, it answers after |
| `JS.shift_window_corre` | after `shift_window`, the bit at `i` is the one that was at `i + delta` |
| `JS.finalizar_conserva_justificados` | **when finality advances and the window shifts, every slot above the new boundary is reported as before** |
| `NP.is_slot_justified_total` | `is_slot_justified` never panics |
| `NP.set_justified_total` | if `is_slot_justified` answers `Ok`, `set_justified` returns |
| `NP.set_justified_rechaza` | if it answers `Err`, `set_justified` returns an error and does not touch the list |
| `NP.set_justified_devuelve` | `set_justified` never panics |
| `VC.extend_to_slot_error` | if `extend_to_slot` gives an error, the list is left as it was |
| `NP.set_justified_tras_voto_valido` | after a valid vote, `set_justified` on its target returns |
| `NP.extend_to_slot_devuelve` | `extend_to_slot` returns, if the requested slot is no more than 262144 from the finalized one |
| `NP.shift_window_devuelve` | `shift_window` returns, if the list is no longer than 262144 bits |
| `NP.finalizar_conserva_justificados_total` | **the composite, with no panic conditional** |
| `VC.tras_header_cubre` | after `process_block_header`, `is_slot_justified` answers `Ok` for every slot before the block's |
| `VC.tras_header_rechaza` | and answers `Err` from the block's slot onwards, if the input window was not longer than it should be |
| `VI.state_transition_conserva_ventana` | the transition preserves that the window does not reach past the last materialized slot |
| `VI.state_transition_ventana_justa` | **after an accepted block, the window ends exactly at the slot before the block's** |
| `VI.tras_header_rechaza_inv` | the "exactly" in the `is_valid_vote` comment, with that invariant instead of the loose hypothesis |
| `HC.header_acepta_slot_acotado` | **`process_block_header` accepts no block with a slot above 262144** |
| `HC.state_transition_conserva_acotado` | the transition preserves both invariants: where the window ends, and one hash per slot with the slot bounded |
| `HC.shift_window_no_falla` | with those invariants, `shift_window` on the state's window returns |
| `NP2.current_proposer_eq` | `current_proposer` always returns: `None` with no validators, `Some(slot % n)` with validators |
| `NP2.is_proposer_total` | `is_proposer` never panics |
| `NP2.slot_is_justifiable_total` | `slot_is_justifiable_after` never panics |
| `NP2.matches_chain_total` | `attestation_data_matches_chain` never panics |
| `NP2.is_valid_vote_total` | **`is_valid_vote` never panics, for any state and any vote** |
| `NP3.process_slots_devuelve` | `process_slots` does not panic, if the state hash returns |
| `NP3.process_block_header_devuelve` | **`process_block_header` does not panic**, with one hash per slot in the history and if its two hashes return |
| `NP4.h256_cmp_devuelve` | comparing two `H256` always returns |
| `NP4.claves_ordenadas_devuelve` | the hand-written sort of the roots terminates and does not change how many there are |
| `NP4.serialize_justifications_devuelve` | **`serialize_justifications` does not panic**, with the vote map within the limits |
| `MV.construir_mapa_acotado` | the vote map built from the state has no list longer than `validator_count` |
| `MV.loop_conserva_acotado` | the attestation loop preserves that bound |
| `MV.serialize_tras_attestations_devuelve` | with the map `process_attestations` leaves, `serialize_justifications` returns with one hypothesis fewer |
| `NP5.filtrado_devuelve` | `filtrado`, the replacement for `retain`, does not panic |
| `NP5.try_finalize_devuelve` | **`try_finalize` does not panic**, with the source before the target and the window within capacity |
| `NP5.try_finalize_devuelve_inv` | the same, with the window's capacity taken from the transition's invariants |
| `NP6.contar_datos_devuelve` | counting a block's distinct attestation data does not panic |
| `NP6.hay_raiz_cero_devuelve` | looking for the zero root does not panic |
| `NP6.primer_bit_devuelve` | looking for the first out-of-range bit does not panic |
| `NP6.votos_vacios_devuelve` | `votos_vacios(n)` returns, and returns `n` votes |
| `NP6.poner_si_falta_devuelve` | adding a root to the map does not panic if there is room, and adds at most one |
| `NP6.marcar_votos_devuelve` | marking an aggregation's votes does not panic nor change how many entries there are |
| `NP6.cuenta_votos_devuelve` | counting a root's votes does not panic |
| `NP6.sin_devuelve` | dropping a root from the map does not panic nor leave more entries |
| `NP6.construir_mapa_devuelve` | building the vote map from the state does not panic, if `roots * validator_count` does not overflow |
| `NP6.hashmap_devuelve` | the three operations of the root-to-slot `HashMap` always return |
| `NP6.construir_rts_devuelve` | building the root-to-slot `HashMap` does not panic |
| `NP7.process_attestations_devuelve` | **`process_attestations` does not panic**, with the limits of its types |
| `NP7.process_attestations_devuelve_inv` | the same, with the window and finality taken from the transition's invariants |
| `NP8.process_block_devuelve` | `process_block` does not panic, with the hypotheses put together |
| `NP8.state_transition_devuelve` | **the whole state transition does not panic**, under written hypotheses |
| `RV.state_transition_no_toca_validadores` | the transition does not change the validators, whether it accepts the block or rejects it |
| `RV.state_transition_conserva_hipotesis` | the three hypotheses on the state are preserved from one block to the next |
| `GEN.genesis_devuelve` | `from_genesis` returns if there are at most 4096 validators, and returns the initial state |
| `GEN.genesis_exige_validadores` | the converse: if `from_genesis` returns, there were at most 4096 validators |
| `GEN.genesis_cumple_hipotesis` | the initial state meets the two invariants, the bound on validators and the base case of `ST-4` |
| `GEN.alcanzable_cumple` | in every state reachable from genesis the two invariants, the bound on validators and `ST-4` hold |
| `GEN.st4_alcanzable` | `ST-4`, complete: inductive step and base case |
| `GEN.state_transition_devuelve_alcanzable` | **the transition does not panic in any state reachable from genesis** |
| `G7.aceptar_saca_del_genesis` | if `process_block_header` accepts, the latest header stops being the genesis one |
| `G7.state_transition_conserva_inv7` | the transition preserves the `ST-7` invariant: either no block has been accepted yet, or the justified checkpoint is in the history |
| `G7.alcanzable_inv7` | that invariant holds in every state reachable from genesis |
| `G7.justificado_en_el_historial` | the hypothesis `ST-7` was missing, established: past the anchoring, the justified checkpoint is in the history |
| `G7.st7_alcanzable` | **`ST-7` over every state reachable from genesis**, with the catalog's hypothesis and no other about the state |
| `ORD.comparacion_es_lexicografica` | the translated `<` between two `H256` is the lexicographic order of their bytes |
| `ORD.claves_ordenadas_ordena` | **the hand-written sort of the roots sorts**: it returns the same roots, in order |
| `ORD.claves_ordenadas_canonica` | two maps with the same roots, in any order, give the same sorted list |
| `ORD.serialize_escribe_ordenado` | what `serialize_justifications` leaves in `justifications_roots` is sorted and is the map's roots |
| `ORD.serialize_raices_canonicas` | `justifications_roots` does not depend on the order the map held the roots in |
| `RZ.h256_eq_iff` | the translated equality on `H256` is equality, in both directions |
| `RZ.poner_si_falta_no_repite` | `poner_si_falta` does not repeat keys |
| `RZ.state_transition_conserva_raices` | the transition preserves the invariant on pending roots: not repeated, and in the history |
| `RZ.alcanzable_raices` | that invariant holds in every state reachable from genesis |
| `RZ.raices_pendientes_acotadas` | in every reachable state there are at most 262144 pending roots |
| `RZ.process_attestations_devuelve_con_invariante` | `process_attestations` does not panic, with that invariant in place of the per-block bound |
| `RZ.state_transition_devuelve_con_invariante` | the same for the whole transition |
| `RZ.state_transition_devuelve_desde_genesis` | **the transition does not panic in any reachable state, and of the block only the limit of its type is asked** |
| `CAN.volcar_votos_mismas` | laying out the votes of a root gives the same from two maps with the same entries |
| `CAN.serialize_no_depende_del_orden` | **`serialize_justifications` does not depend on the order of the map's entries**: it is the same computation |
| `CAN.serialize_canonica` | two maps with the same entries, in any order, leave the same state |
| `EX.slot_is_justifiable_exacta` | **what `slot_is_justifiable_after` returns**: `true` exactly when the slot is not before the finalized one and the distance meets the rule |
| `EX.slot_is_justifiable_regla` | below `2^62` slots of distance, that rule is the one in the comment and in the spec |
| `EX.slot_is_justifiable_pronic_grande` | above it, not: there is a pronic distance on which the code answers `false` |
| `EX.matches_chain_exacta` | **what `attestation_data_matches_chain` returns**: `true` exactly when no root is zero and the three checkpoints match the history |
| `EX.coincide_64` | with a 64-bit `usize`, "matches" reads directly on the slot |
| `EX.is_valid_vote_guardas` | what `is_valid_vote` returns, from what its five guards answer |
| `EX.is_slot_justified_exacta` | what the window answers about a slot, in its three cases, with the matching error |
| `EX.is_valid_vote_acepta_iff` | **`is_valid_vote` answers `Ok(true)` exactly when the vote counts** |
| `EX.is_valid_vote_error_iff` | it returns an error exactly when a slot falls outside the window, and says which error |
| `EX.is_valid_vote_rechaza_iff` | the same, without the content of the error |
| `EX.is_valid_vote_descarta_iff` | in every other case it drops the vote without rejecting the block |
| `FIN.hay_slot_justificable_exacta` | `hay_slot_justificable` answers `true` exactly when there is a justifiable slot in the range |
| `FIN.quedaB_iff` | a tool: the flag for "the root stays" says the same as its statement |
| `FIN.try_finalize_no_finaliza` | **when it does not finalize, `try_finalize` touches nothing**: neither the state nor the vote map |
| `FIN.try_finalize_finaliza` | **when it finalizes, what it leaves**: the finalized checkpoint is the source, the window loses the bits left behind, the rest of the state does not change, and of the map the roots after the source stay, with their votes |
| `FIN.try_finalize_raices` | the roots that stay are the map's roots that `root_to_slot` places after the source, in the same order |
| `FIN.try_finalize_exacta` | all of it together, with the function returning |
| `PS.process_slots_exacta` | **what `process_slots` leaves**: the state from before with the requested slot and the state root stored in the header, and nothing else |
| `PS.process_slots_es_el_lazo` | **`process_slots` does the same as the spec's loop**, if the state's hash is not zero |
| `PS.process_slots_no_es_el_lazo` | and that condition is needed: with a zero hash, the loop and the code leave different states |
| `SER.voto_exacta` | a tool: reading a vote is the bit of its list, and `false` if there is no such bit |
| `SER.serialize_exacta` | **what `serialize_justifications` writes**: the sorted roots and, for each one, a segment with its votes, bit by bit |
| `VOT.cuenta_votos_exacta` | `cuenta_votos` returns the number of set votes in the list |
| `VOT.marcar_votos_exacta` | `marcar_votos` adds the attestation's participants to a vote list, and touches nothing else |
| `VOT.agregar_bit` | that addition, bit by bit: the "or" of the vote that was there and the participation bit |
| `VOT.agregar_y_contar` | after adding an attestation, the count is the number of validators that had already voted or vote now |
| `VOT.vuelta_sin_supermayoria` | **below the supermajority, the loop iteration does not touch the state** |
| `VOT.vuelta_con_supermayoria` | **with the supermajority, the iteration justifies the target and tries to finalize**, and the justified checkpoint left is the target unless its slot is lower |
| `ATA.poner_es_agregar` | a tool: if the root is not in the map, `poner` is the same program as `agregar` |
| `ATA.construir_mapa_directo_es_buscando` | with no repeated pending roots, building the map without searching is the same program as building it by searching |
| `ATA.posiciones_de_es_posicion` | with no repeated roots in the map, finding the positions in one pass gives the same as searching for each root |
| `MVX.ne_h256_exacta` | a tool: the translated inequality of `H256` is inequality |
| `MVX.poner_si_falta_exacta` | **what `poner_si_falta` does**: if the root was there, nothing, and it returns where; if not, it appends it with its vote list |
| `MVX.sin_exacta` | **what `sin` does**: the roots other than the removed one stay, in order and with their votes, and the removed one does not |
| `HDR.process_block_header_exacta` | **what `process_block_header` does**, branch by branch: which error it rejects with and which state it leaves in each case |
| `HDR.process_block_header_acepta_iff` | **`process_block_header` accepts exactly the blocks that meet seven conditions**, in both directions |
| `HDR.process_block_header_deja` | when it accepts, what it leaves: the new header, the checkpoints anchored if the parent was the genesis header, the history with the parent root and the zeros, and the window extended |
| `HDR.process_block_header_rechaza` | when it rejects, the state is left as it was |
| `CMP.vuelta_fin` | when no attestations remain, the loop returns what it had |
| `CMP.vuelta_ya_fallo` | with an error already recorded, the iteration does nothing |
| `CMP.vuelta_voto_descartado` | if the vote does not count, the iteration touches nothing |
| `CMP.vuelta_voto_invalida` | if `is_valid_vote` returns an error, the iteration records it and nothing else changes |
| `CMP.vuelta_bits_vacios` | a vote that counts and carries no participants records `EmptyAggregationBits` |
| `CMP.vuelta_bit_fuera` | a vote that counts and carries an out-of-range bit records `AggregationBitsOutOfBounds`, with the first one |
| `CMP.lazo_tras_error` | **the first error stops it**: once recorded, the rest of the loop touches nothing |
| `CMP.hay_raiz_cero_exacta` | `hay_raiz_cero` answers `true` exactly when the zero root is among the pending ones |
| `CMP.process_attestations_exacta` | **what the whole `process_attestations` does**: four rejections before looking at a vote, each with its condition, and then the loop, which either records an error or finishes and gets serialized |
| `DAT.attdata_eq_iff` | a tool: the translated equality of `AttestationData` is equality |
| `DAT.dato_es_exacta` | a tool: the comparison with the datum at one position of the list |
| `DAT.dato_visto_exacta` | the search among the data already seen answers `true` exactly when the datum is there |
| `DAT.contar_datos_exacta` | **what `contar_datos_distintos` returns**: the length of a list without repeats holding exactly the block's data |
| `DAT.contar_datos_cualquiera` | and it is the length of any such list: the number of distinct data in the block |
| `SEG.votos_del_segmento_exacta` | the votes read from the state for a pending root are its stretch of the flat list |
| `SEG.construir_mapa_exacta` | **what is in the vote map built from the state**, with the pending roots in order and not repeating: those roots in that order, each with its stretch |
| `SEG.construir_mapa_votos` | the same entry by entry |
| `SEG.construir_mapa_alcanzable` | and in every state reachable from genesis, without those hypotheses |
| `IDA.state_transition_conserva_orden` | the transition preserves the order of the pending roots, accepting or rejecting |
| `IDA.alcanzable_orden` | in every state reachable from genesis the pending roots are in order |
| `IDA.ida_y_vuelta` | **building the vote map from the state and serializing it back returns the same state**, with the roots in order and not repeating and the flat list of the matching length |
| `IDA.ida_y_vuelta_alcanzable` | the same in every reachable state, asking only for the length of the flat list |
| `IDA.sin_attestations_no_cambia` | **in every reachable state, a block with no attestations leaves `process_attestations` with the state unchanged** |
| `ESP.votos_vacios_exacta` | `votos_vacios` returns `n` votes set to `false` |
| `ESP.bits_en_uno_exacta` | `bits_en_uno_en` returns the number of set bits of the attestation |
| `ESP.primer_bit_exacta` | `primer_bit_fuera_de_rango` returns the first set bit from a position on, or nothing if there is none |
| `ESP.bit_del_target` | with a vote that counts, `set_justified` sets exactly the target's bit |
| `ESP.vuelta_es_paso` | **every iteration of the attestation loop is a `Paso`**: one of eight cases, with its conditions written without `RustM` |
| `ESP.lazo_corre` | **what the loop returns is what running the attestations one by one leaves** |
| `ESP.process_attestations_acepta_es_correr` | **what state a block that `process_attestations` accepts leaves**: build the map, run the attestations, serialize |
| `ESP.poner_si_falta_primera` | when the root was already there, the position `poner_si_falta` returns is the first one where it is |
| `UNI.paso_unico` | **what one attestation leaves is determined**: two `Paso` from the same place reach the same place |
| `UNI.corre_unico` | and so is what the whole loop leaves |
| `UNI.deja_unico` | the description of the state an accepted block leaves is satisfied by at most one state |
| `UNI.acepta_deja` | **if `process_attestations` accepts the block, the state it leaves is the only one satisfying the description** |
| `DIC.dic_voto` | a vote that counts, over the dictionary: the target is left with its votes and the participants added, and the other roots as they were |
| `DIC.dic_sacada` | removing a root, over the dictionary: that root is gone and the others stay |
| `DIC.dic_finalizado` | finalizing, over the dictionary: the roots satisfying `Queda` stay |
| `DIC.paso_a_dic` | **every `Paso` over the map is a `PasoD` over its dictionary** |
| `DIC.corre_a_dic` | and so is the whole loop |
| `DIC.dic_inicial` | the dictionary the loop starts from: each pending root with its stretch, and nothing else |
| `DIC.serializa_dic` | what is written, stated with the dictionary |
| `DIC.acepta_deja_dic` | **an accepted block, with the vote map as a dictionary end to end** |
| `DIC.acepta_deja_dic_alcanzable` | the same in every reachable state, with no hypothesis on the roots |
| `RTS.hm_buscar_exacta` | the `HashMap`'s `get`, exact, over the list of pairs it is modelled with |
| `RTS.hm_poner_exacta` | the `HashMap`'s `insert`, exact |
| `RTS.construir_rts_exacta` | **what the root-to-slot map holds**: for each root, the last slot after the finalized one where it appears in the history |
| `RTS.queda_pura` | **which roots survive a finalization, stated over the history** and not with a query to the `HashMap` |
| `RTS.acepta_deja_puro` | a block accepted by `process_attestations`, naming no call |
| `RTS.acepta_deja_puro_alcanzable` | the same in every reachable state |
| `JB.paso_conserva` | one attestation preserves that the slot of the current justified checkpoint is marked as justified |
| `JB.corre_conserva` | and so does the whole loop |
| `JB.state_transition_conserva_just` | a block's transition preserves it, accepting or rejecting |
| `JB.alcanzable_just` | it holds on every state reachable from genesis |
| `JB.sin_empate_alcanzable` | **on a reachable state there is no slot tie**: a vote that counts does not have its target at the slot of the current justified checkpoint |
| `MOD.indice_modelo` | the index of a slot in the window of justified slots is, in the model of the spec, the same number the crate uses |
| `MOD.consulta_modelo` | **the query to that window, in the model, over the crate's same list of bits** |
| `MOD.justificado_modelo` | the model's query answers `true` exactly when the slot is `Justificado` |
| `MOD.sin_justificar_modelo` | it answers `false` exactly when it is `SinJustificar` |
| `MOD.fuera_modelo` | and it errors exactly when it is `FueraDeLaVentana` |
| `MOD.aRaiz_inj` | distinct roots of the crate are distinct in the model |
| `MOD.aRaiz_beq` | the model's equality of roots is the crate's |
| `MOD.aRaiz_zero` | the crate's zero root is the model's |
| `MOD.coincide_modelo` | the model's `liesOnChain` answers `true` exactly when the vote matches the history |
| `MOD.regla_modelo` | the model's justifiability rule is the crate's, below `2^62` |
| `MOD.voto_cuenta_modelo` | **with a vote that counts, the model passes the five guards** |
| `MOD.voto_descartado_modelo` | **if the crate discards the vote, the model leaves the accumulator as it was** |
| `MOD.voto_invalida_modelo` | **if the vote invalidates the block for the crate, the model rejects it too** |
| `MOD.sumar_modelo` | adding the participants, in the model, is `agregar` |
| `MOD.contar_modelo` | the model's vote count is the number of votes set to `true` |
| `MOD.rep_buscar` | querying the model's vote dictionary is querying ours |
| `MOD.rep_insertar` | putting an entry in the model's is changing that root in ours |
| `MOD.paso_sin_participantes_modelo` | in the `sin_participantes` case of `PasoD`, the model rejects the block |
| `MOD.paso_bit_fuera_modelo` | in the `bit_fuera` case, the model rejects the block |
| `MOD.paso_suma_modelo` | **in the `suma` case, the model does the same**: it stores the added votes and nothing else |
| `MOD.sin_justificable_modelo` | "no justifiable slot between source and target", in the model, is what the crate says, below `2^62` |
| `MOD.rep_borrar` | removing a root from the model's dictionary is removing it from ours |
| `MOD.sin_empate` | if the current justified checkpoint is marked as justified, a vote that counts does not have its target at that same slot |
| `MOD.justificar_modelo` | the model's `applyJustification` leaves what the crate leaves on justifying without finalizing, if there is no slot tie |
| `MOD.paso_justifica_modelo` | **in the `justifica` case, the model does the same, if there is no slot tie** |
| `MOD.rootToSlot_exacta` | the model's `rootToSlot` gives the last slot from a position on where the root appears in the history |
| `MOD.queda_modelo` | the criterion by which the model keeps a root after finalizing is `QuedaPura` |
| `MOD.rep_filtrar` | keeping the entries of the model's dictionary that satisfy a criterion is keeping those of ours |
| `MOD.finalizar_modelo` | the model's `applyJustification` leaves what the crate leaves on justifying and finalizing |
| `MOD.paso_finaliza_modelo` | in the `finaliza` case, the model does the same |
| `MOD.paso_modelo` | **one attestation, in the crate and in the model**: if the crate records no error the model accepts and leaves the same; if it records an error, the model rejects |
| `MOD.att_en` | what the crate reads from attestation `i` is what the model's one holds |
| `MOD.paso_historial` | one attestation does not touch the history of hashes |
| `MOD.corre_modelo` | **the whole attestation loop, in the crate and in the model**: if the crate records no error the model accepts and leaves the same; if it records an error, the model rejects |
| `MOD.aDatos_beq` | the model's equality of attestation data, over the translated data, is the crate's |
| `MOD.distintos_modelo` | the number of distinct data the model counts is the one the crate counts |
| `MOD.tramo_modelo` | the stretch of votes the model takes from the flat list for each root is the crate's |
| `MOD.rep_inicial` | the dictionary the model starts from represents the one the crate builds from the state |
| `MOD.arranque_modelo` | **the first end: if the crate passes its four guards before the loop, the model passes its own, and starts from an accumulator corresponding to the state** |
| `MOD.lexLe_modelo` | the order the model sorts the roots by, over translated roots, is the order the crate sorts them by |
| `MOD.ordenadas_modelo` | the model's `mergeSort` over the roots of its dictionary gives the list of roots the crate writes |
| `MOD.exacto_inicial` | the map the crate builds from the state has, per root, exactly as many votes as validators |
| `MOD.corre_exacto` | the whole loop keeps every list at exactly as many votes as validators |
| `MOD.corre_validadores` | the loop does not touch the validators |
| `MOD.empaquetar_modelo` | appending each root's votes in that order gives the flat list the crate writes |
| `MOD.cierre_modelo` | **the second end: the state the model writes at the end corresponds to the one the crate writes** |
| `MOD.process_attestations_modelo` | **the whole of `process_attestations` against the model: if the crate accepts, the model accepts and the states correspond; if the crate rejects, the model rejects** |
| `MOD.acepta_modelo` | if the crate accepts the block, the model accepts it, and the states left correspond |
| `MOD.rechaza_modelo` | if the crate rejects the block, the model rejects it |
| `MOD.modelo_acepta` | **if the model accepts and the crate returns, the crate accepts, and leaves a state corresponding to the model's** |
| `MOD.process_attestations_modelo_alcanzable` | the same over a reachable state, with no hypothesis on the state |
| `MOD.modelo_acepta_crate_acepta` | **what the model accepts, the crate accepts, and leaves a state corresponding to the model's** |
| `MOD.acepta_sii_modelo` | **the crate accepts exactly what the model accepts** |
| `MOD.modelo_acepta_crate_acepta_alcanzable` | what the model accepts, the crate accepts, over a reachable state |
| `MOD.acepta_sii_modelo_alcanzable` | the crate accepts exactly what the model accepts, over a reachable state |
| `MOD.extender_modelo` | extending the window of justified slots in the model is extending it in the crate |
| `MOD.anclado_checkpoints` | the anchoring of the two checkpoints on the first block is the model's, if both were at slot 0 before |
| `MOD.header_modelo` | **`process_block_header` against the model: if the crate accepts the header, the model accepts it, and the states left correspond** |
| `MOD.process_block_acepta` | when `process_block` accepts, the header accepted and the attestations accepted, one after the other |
| `MOD.state_transition_acepta` | when `state_transition` accepts, `process_slots`, the header and the attestations accepted, and the state left is the one the attestations leave |
| `MOD.atts_no_toca` | a block `process_attestations` accepts leaves the slot and the latest header as they were |
| `MOD.slots_modelo` | `process_slots` against the model: the states left correspond |
| `MOD.bloque_modelo` | `process_block` against the model: if the crate accepts, the model accepts and the states correspond |
| `MOD.transicion_modelo` | **the whole transition against the model: if the crate accepts the block, the model accepts it, and the states left correspond** |
| `MOD.transicion_modelo_alcanzable` | the same over a reachable state |
| `MOD.process_block_hizo` | which state `process_block` leaves, accepting or rejecting: the header's, or the attestations' if the header accepted |
| `MOD.state_transition_hizo` | which state `state_transition` leaves, accepting or rejecting: the one from `process_slots`, or the one from `process_block` run afterwards |
| `MOD.header_ancla` | the header keeps `AnclaBien`, accepting or rejecting; and if it accepts, the latest header is left at a slot above 0 |
| `MOD.transicion_ancla` | a block's transition keeps `AnclaBien`, whether it accepts the block or rejects it |
| `MOD.alcanzable_ancla` | **on every reachable state, if the latest header is at slot 0, the two checkpoints are at slot 0** |
| `MOD.transicion_modelo_desde_genesis` | **the whole transition against the model, over a reachable state, with no hypothesis on the state** |
| `MOD.genesis_modelo` | the crate's genesis corresponds to the model's |
| `MOD.secuencia_modelo` | from a reachable state, every sequence of blocks the crate accepts, the model accepts, and the final states correspond |
| `MOD.desde_genesis_modelo` | **every sequence of blocks the crate accepts from genesis, the model accepts from its own, and the final states correspond** |
| `ABS.pasoD_a_abstracto` | the description of one attestation that had a `HashMap` as a witness meets the one that names no data structure |
| `ABS.pasoA_unico` | what one attestation leaves is determined, said with no data structures |
| `ABS.correA_unico` | what the attestation loop leaves is determined, said with no data structures |
| `ABS.escribeD_unico` | given the state and the dictionary the loop ends with, what gets written is a single thing |
| `ABS.dejaA_unico` | **the specification of an accepted block determines the state: at most one meets it** |
| `ABS.acepta_dejaA` | **the crate meets the specification with no data structures, and any other implementation that meets it leaves the same state** |
| `ABS.acepta_dejaA_alcanzable` | the same on every reachable state |
| `RAP.raices_en_orden_exacta` | the function that picks the path answers yes exactly when each pending root is less than the next |
| `RAP.camino_rapido` | with the pending roots in order and with no repeats, building the vote map is the one-pass version |
| `RAP.camino_rapido_alcanzable` | **on every state reachable from genesis the one-pass path is taken: the quadratic one does not run** |
| `RAP.camino_lento_no_alcanzable` | if the one-pass path is not taken, the state is not reachable |
| `GZ.h256_default_cero` | what `H256::default()` gives, translated, is `H256::ZERO`: thirty-two zero bytes |
| `GZ.checkpoint_default_cero` | the default checkpoint has the zero root and slot 0 |
| `GZ.genesis_raiz` | **in the genesis state, the justified and the finalized checkpoints have the zero root** |
| `ABS.cumple_haceA` | the crate meets the whole specification of `process_attestations`, with no data structures, accepting or rejecting |
| `ABS.haceA_unico` | that specification determines the result and the state |
| `ABS.process_attestations_haceA` | **the crate meets the whole specification, also when rejecting, and any other implementation that meets it gives the same result and the same state** |
| `ABS.process_attestations_haceA_alcanzable` | the same on every reachable state |
| `SEG.construir_mapa_entradas` | **the vote map without the quadratic case**: with the pending roots not repeating, by any of the three paths, the map has one entry per pending root, with its stretch, and nothing else |
| `SEG.construir_mapa_desde_orden_exacta` | the same for the path that builds the map from an order, if the order satisfies `OrdenBien` |
| `NP6.orden_valido_total` | `orden_valido` does not panic, and if it answers yes the order satisfies `OrdenBien`: it names each index once and walks the roots without going down |
| `NP6.ordenar_indices_total` | the merge sort does not panic and returns as many indices as there are roots |
| `NP6.construir_mapa_desde_orden_total` | building the map from an order with its indices in range does not panic |
| `MV.poner_al_final_formas_spec` | `poner_al_final` appends the entry at the end, with the map empty or the last key smaller, or leaves the keys as they were |
| `MV.construir_mapa_desde_orden_acotados_spec` | the map built from an order meets the bound on votes per root |
| `RZ.construir_mapa_desde_orden_buenas` | and it does not repeat keys, and all of them are pending roots |
| `MZ.construir_mapa_sin_buscar` | **the merge sort sorts**: building the vote map is, on any state, the one-pass version or the one that builds from the order; the searching path, the quadratic one, never runs |
| `MZ.orden_valido_de_ordenar` | the check answers yes to what the sort returns, always |
| `MZ.ordenar_indices_ordena` | what the merge sort returns has every index, once each, in order: by root, and for equal roots by index |
| `MZ.orden_valido_si` | to such an order `orden_valido` answers yes; `NP6.orden_valido_total` is the other direction: what holds when it answers yes |
| `MZ.pasada_exacta` | one pass of the sort merges the blocks in pairs |
| `MZ.mezclar_exacta` | `mezclar` appends to the output the merge of the two stretches, which is `List.merge` |
| `MZ.mezcla_ordenada` | the merge of two sorted stretches is sorted, if the indices of the first are smaller than those of the second |
| `TRA.state_transition_transicionA` | **the whole transition, specified with no data structures**: the crate meets the specification, accepting or rejecting, and any other implementation that meets it gives the same result and the same state |
| `TRA.state_transition_transicionA_alcanzable` | the same in every reachable state, with no hypothesis on the roots |
| `TRA.cumple_transicionA` | the whole transition meets the specification |
| `TRA.transicionA_unico` | that specification determines the result and the state |
| `TRA.state_transition_exacta` | what `state_transition` returns in terms of what it calls, in its four branches |
| `TRA.process_block_exacta` | what `process_block` returns in terms of what it calls, in its three branches |
| `TRA.headerHaceA_unico` | the specification of the header determines the result and the state |
| `TRA.header_haceA` | `process_block_header` meets its specification with the window said as a list |
| `TRA.extiende_pura` | the window `extend_to_slot` leaves is the input one with zeros at the end, up to the length needed |
| `DAT.contar_corridas_exacta` | **with an order that passed the check, counting runs is counting distinct data** |
| `DAT.corridas_nodup` | if each element comes after the previous one or is equal, the runs are the distinct elements |
| `DAT.datoAntes_estricto` | the order of the data is transitive and no datum comes before itself |
| `DAT.dato_antes_da` | if `dato_antes` answers yes, the first one comes before in that order |
| `DAT.contar_buscando_exacta` | the path that searches returns the number of distinct data: the statement from before, now about `contar_buscando` |
| `NP6.orden_de_datos_valido_total` | the check of the order of the data does not panic, and if it says yes, the indices are in range, every attestation appears, and each datum comes after the previous one or is equal |
| `NP6.ordenar_datos_total` | sorting the data does not panic and returns as many indices as there are attestations |
| `NP6.contar_corridas_total` | counting the runs does not panic |
| `NP6.pasa_el_tope_total` | asking whether the distinct data exceed eight does not panic |
| `REP.construir_mapa_ultima` | **in any state, the vote map has no repeated keys, its keys are the pending roots, and the votes of each root are the segment of its last occurrence** |
| `REP.construir_mapa_desde_orden_ultima` | the same for the path that walks the roots in a given order, if that order goes by root and, for equal roots, by index |
| `REP.entradas_de_ultima` | with no repeated roots, that statement is the earlier one (`SEG.Entradas`) |
| `REP.construir_mapa_desde_orden_loop_ultima` | the loop invariant: after each iteration, the votes of each key are those of the last iteration in which that root showed up |
| `REP.poner_al_final_exacta_spec` | what `poner_al_final` does, exactly: it appends the key if it is greater than the last one, replaces the votes if it is the last one, and otherwise touches nothing |
| `bind_da_ok` | a tool: opens one `RustM` bind |

They were not picked for count. Between them they cover arithmetic, branching
and record updates, induction over a loop, composition across a whole
function with early exits and a `match`, composition of five functions up to
the entry point, a property that depends on the contents of a list and not
only on guards and assignments, exact statements about two copy loops, total
correctness — that the function returns, termination included — for the whole
transition, invariants carried from genesis, that two hand-written sorts
sort, what each function returns or leaves, exactly, the comparison with a
model of the spec that we did not write, a specification that names no data
structure, and equalities between programs.

### The arithmetic

Your comment in `slot_is_justifiable_after` asserts an identity:

```rust
// Mathematical insight: For pronic delta = n(n+1), we have:
//   4*delta + 1 = 4n(n+1) + 1 = (2n+1)^2
```

It is now a theorem, resting on Lean's three standard axioms and nothing else:

```lean
theorem pronic_iff_cuadrado (n : ℕ) :
    (∃ m, m * m = 4 * n + 1) ↔ (∃ k, n = k * (k + 1))
```

Writing it surfaced something small: the parity check beside it (`m % 2 == 1`)
**can never fail**, because `4·delta + 1` is always odd and so is its root. Not
a bug, but a condition that does nothing.

### Finality does not roll back

```lean
theorem try_finalize_no_retrocede
    (state state' : tipos.State) (source target : tipos.Checkpoint) ... :
    stf.try_finalize state source target j rts = ok (state', j') →
    state.latest_finalized.slot ≤ state'.latest_finalized.slot
```

The proof is short because your guard is the property:

```rust
if source.slot <= state.latest_finalized.slot { return; }
...
state.latest_finalized = source;
```

A companion result goes with it, and the other half needs it:

```lean
theorem try_finalize_no_toca_justified
    ... :
    stf.try_finalize state source target j rts = ok (state', j') →
    state'.latest_justified = state.latest_justified
```

`try_finalize` is called from inside the loop that moves `latest_justified`, so
proving that field never regresses there requires knowing this one leaves it
alone.

### Justification does not roll back

`latest_justified` moves inside the loop, so this one needed induction over the
loop. It is proved not only about the loop but about the function you call:

```lean
theorem ST3.process_attestations_no_retrocede
    (state state' : tipos.State) (atts : ...) (res : ...) :
    stf.process_attestations state atts = ok (res, state') →
    state.latest_justified.slot ≤ state'.latest_justified.slot
```

Note the hypothesis: these statements are conditional on the call returning
`ok` — and that `ok` is the toolchain's, not Rust's. Aeneas wraps every
translated function in `RustM`, which has three outcomes: `ok`, `fail` (a panic
— an arithmetic overflow, an index out of range) and `div` (non-termination).
`process_attestations` translates to `RustM (Result<(), Error> × State)`, so a
block your code rejects is `ok (Err e, state')` and **is covered**: the
justified slot does not go backwards on that path either.

What the statements leave out is the runs that panic or do not terminate. That
is a real limit and not a matter of shape: a panic in the STF does not reject a
block, it takes the node down. Absence of panic is a separate and much larger
theorem. It is further down: for the justified-slots window under **The window
does not panic**, and for the twelve functions of the transition in the
sections after that one, up to **The whole transition does not panic**.

This is the property your own test asserts by example, in
`latest_justified_does_not_regress_within_block`. Its comment says why it
exists: on devnet at slot 27984 a block carried three supermajority
attestations targeting slots 27978, 27981 and 27974 in that order, the
unconditional assignment kept the last, and the chain froze. The test covers
that scenario; the theorem covers every input on
which the function returns at all, whether it accepts the block or rejects it.

### The whole transition

The two halves above are each about the component where a field moves. Three
more lemmas carry them up to the function you call per block:

- `process_slots` leaves both checkpoints untouched;
- `process_block_header` keeps both checkpoint **slots**, if on the first block
  they were already at 0;
- finality, proved above for `try_finalize` alone, carried through the
  attestation loop and the rest of `process_attestations`.

Composed through `process_block`, they give:

```lean
theorem ST3.state_transition_no_retrocede
    (state state' : tipos.State) (block : tipos.Block) (res : ...)
    (hgen : ST3T.EnGenesisEnCero state) :
    stf.state_transition state block = ok (res, state') →
    state.latest_justified.slot ≤ state'.latest_justified.slot ∧
    state.latest_finalized.slot ≤ state'.latest_finalized.slot
```

The same conditional applies: `ok` is `RustM`'s, so rejected blocks are covered
and panics are not.

**The hypothesis `hgen` is new, and the patch brought it.** On the first block
after genesis your code anchors both checkpoints:

```rust
if is_genesis_parent {
    state.latest_justified = Checkpoint { slot: 0, root: parent_root };
    state.latest_finalized = Checkpoint { slot: 0, root: parent_root };
}
```

It used to write only the root and leave the slot, and the statement held for
every state. Now it also sets the slot to 0, like the spec. If a state has its
latest header at slot 0 and a checkpoint further ahead, the first block rolls
it back, and the bare statement is false. `hgen` leaves those states out:

```lean
def EnGenesisEnCero (state : tipos.State) : Prop :=
  state.latest_block_header.slot = 0#u64 →
    state.latest_justified.slot = 0#u64 ∧ state.latest_finalized.slot = 0#u64
```

It is not a defect of the patch: it is the same condition the catalog calls
`AnchorWF` and asks for in its own theorem, for this same reason. It holds in
every state reachable from genesis (`MOD.alcanzable_ancla`).

### Checkpoint replacement

`ST-3` bounds only the slots. It still admits a transition that swaps a
checkpoint's **root** without moving its slot. The catalog closes that with
`ST-7`: across a transition each checkpoint is either unchanged as a whole —
root included — or moves to a strictly higher slot.

In the catalog's model that holds for every post-genesis state, because the
spec compares with a strict `>`:

```python
# leanSpec, state_transition.py
if target.slot > latest_justified.slot:
    latest_justified = target
```

With the patch, your code does the same:

```rust
if target.slot > state.latest_justified.slot {
    state.latest_justified = target;
}
```

**Before the patch it did not, and there `ST-7` was false.** It used
`max_by_key`, which returns the **second** argument when the keys tie: given a
target at the same slot as the justified checkpoint it kept the target, and the
root changed without the slot moving. A test of ours showed it, on a state that
is not reached from genesis but that a malformed checkpoint-sync anchor can
carry. That test now checks the opposite and is called
`a_same_slot_tie_keeps_the_current_justified_root`. The patch brings yours,
`same_slot_supermajority_preserves_the_current_justified_checkpoint`, which
also runs here.

The statement that is proved:

```lean
theorem ST7.state_transition_adelante
    (state state' : tipos.State) (block : tipos.Block) (res : ...)
    (hnz : state.latest_block_header.slot ≠ 0#u64)
    (hhist : ST7.EnElHistorial state.historical_block_hashes
               state.latest_justified) :
    stf.state_transition state block = ok (res, state') →
    (state'.latest_justified = state.latest_justified ∨
       state.latest_justified.slot < state'.latest_justified.slot) ∧
    (state'.latest_finalized = state.latest_finalized ∨
       state.latest_finalized.slot < state'.latest_finalized.slot) ∧
    ST7.EnElHistorial state'.historical_block_hashes state'.latest_justified
```

`hnz` is the catalog's hypothesis: it excludes genesis anchoring, the one place
where the root changes on purpose. `hhist` is ours: `EnElHistorial hist c` says
`hist[c.slot] = c.root`, that is, the justified checkpoint is the block the
history holds at that slot. The third part of the conclusion says `hhist` is
preserved.

**`hhist` is now superfluous, and we did not take it out.** With `max_by_key` it
was needed: what saved the code on a tie was that `is_valid_vote` only lets
through a target that matches the history, and then the target and the
justified checkpoint were the same one. With `>` a tie assigns nothing, and the
statement should go through without that hypothesis, as in the catalog. The
theorem above holds as written; it asks for more than it needs. Redoing it
without `hhist` is not done.

The finality half does not need `hhist`: `try_finalize` assigns only if
`source.slot > latest_finalized.slot`.

Three things this needed that are useful beyond this theorem:

- **The translated equality on `H256` is equality.** `==` on `[u8; 32]`
  translates to a `CoreModels` loop comparing byte by byte. `ST7.h256_eq_true`
  proves that if it returns `true` the two values are equal. Without it you
  cannot get from "the code compared and got equal" to an equality in Lean.
- **`mem::take` is no longer an axiom.** `process_block_header` takes
  `historical_block_hashes` out of the state with `std::mem::take`, appends the
  parent root and stores it back. With `take` as a contentless signature it was
  impossible to prove the old history is still there. It is now a definition —
  it returns what was there and leaves the `Default` — and it is one of the
  five modeling claims we make, next to `isqrt`, `bool::then`, array
  comparison and the `HashMap`.
- **`process_block_header` only appends to the history**, and outside the
  anchoring it leaves both checkpoints whole
  (`ST7.process_block_header_no_toca_checkpoints`).

What this theorem alone does not say: that `hhist` ever starts to hold. In the
initial state it is false. That the first accepted block establishes it, and
that it therefore holds in every state reachable from genesis, is proved
further down, under **`ST-7` from genesis**. The other hypothesis is preserved
too: that `hnz` carries from one block to the next is proved with `ST-2`.

### The other four state-transition propositions

The catalog has seven propositions about the state transition. With the two
above, these complete the list.

**`ST-1`, slot advancement.** The catalog states it with `slot ≤ target`,
because its model of `process_slots` returns a state and does not reject. The
Python spec and your code both reject when `slot >= target`, so here it is two
statements: if it accepts, the state is at the requested slot
(`ST1.process_slots_avanza`); and if the requested slot is not in the future,
it returns `StateSlotIsNewer` and the state untouched
(`ST1.process_slots_rechaza`). The second is not conditional: it says what is
returned.

**`ST-2`, the header.** If `process_block_header` accepts, the latest header is
at the block's slot. The same lemma gives what `ST-7` was missing: if the latest
header was not the genesis one, it still is not, accepted or rejected. That is
lifted to the whole transition (`ST2.state_transition_conserva_no_genesis`),
which needed a proof that the rest of `state_transition` leaves
`latest_block_header` alone.

**`ST-4`, justified ≥ finalized.**

```lean
theorem ST4.state_transition_justificado_ge_finalizado
    (state state' : tipos.State) (block : tipos.Block) (res : ...)
    (hinv : state.latest_finalized.slot ≤ state.latest_justified.slot) :
    stf.state_transition state block = ok (res, state') →
    state'.latest_finalized.slot ≤ state'.latest_justified.slot
```

In the catalog this is an invariant of reachable states. This is its inductive
step, and it holds for every state: if it holds before the transition, it holds
after. The reason is in plain sight in your code. `try_finalize` only runs right
after a target is justified; what it finalizes is that vote's `source`; and
`is_valid_vote` requires `target.slot > source.slot`. The new finalized slot is
therefore below the target, which in turn does not exceed the new justified
slot. No reasoning about the `justified_slots` bitlist was needed.

As a negative control we ran the same script with an `is_valid_vote` lemma that
says nothing. Exactly the two cases where finality moves to the `source` stay
open, asking for `source.slot ≤` the new justified slot.

The base case is further down, under **Genesis and the reachable states**:
`GEN.st4_alcanzable` is `ST-4` complete, over every state reached from
genesis.

**`ST-6`, finality is irreversible.** The catalog itself says it is the
`latest_finalized` half of `ST-3`. `ST6.finalizacion_irreversible` gives it a
name.

**`ST-5`, purity, is not stated.** In the catalog it is
`transition s b = transition s b`, proved by `rfl`. That holds of any Lean
function, your translated one included, and adding it would say nothing about
the code.

### The justified-slots window

`justified_slots_ops` is the bitlist that records which slots are justified,
indexed relative to the finalized slot. The results above went around it: they
come from guards, assignments and the history. These go in.

They are not from the catalog. They are the four we set ourselves on 22
October, on first reading your code and before translating anything:

| | Statement |
|---|---|
| round trip | after `set_justified(s)`, `is_slot_justified(s)` returns `Ok(true)` |
| `extend_to_slot` | the new list is the old one plus zeros at the end: no bit changes value or place |
| `shift_window` | the new list is the old one without its first `delta` bits |
| the composite | when finality advances from `f` to `f'` and the window shifts by `f' − f`, every slot above `f'` is reported as before |

The last one is what justified the exercise:

```lean
theorem JS.finalizar_conserva_justificados
    (slots slots' : ssz.SszBitlist ...) (f f' s : U64) (delta : Usize) (b : Bool)
    (hff : f.val ≤ f'.val) (hfs : f'.val < s.val)
    (hdelta : delta.val = f'.val - f.val)
    (hfit : s.val - f.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    is_slot_justified slots f s = ok (Ok b) →
    shift_window slots delta = ok slots' →
    is_slot_justified slots' f' s = ok (Ok b)
```

It involves three functions and two index systems. Slot `s` sits at position
`s − f − 1` before and at `s − f' − 1` after, and `shift_window` must have moved
exactly that bit. It is not something you check by reading.

Four things differ from everything above.

**The statements are exact.** They do not say "does not go backwards" but which
list results: `slots ++ zeros` for `extend_to_slot`, `slots.drop delta` for
`shift_window`.

**Two of the conclusions are not conditional.** The round trip and the composite
conclude that `is_slot_justified` *returns* `Ok`. That required proving, as
equations, what `get`, `set`, `len` and `relative_index` return — for instance
`get s i = ok (s.bits[i]?)` — going down through the `core` models to the
bottom: slice indexing, `vec![false; n]`, overflowing subtraction. The first
call in each statement (`set_justified`, `shift_window`) is still conditional,
as everywhere else.

**The copy loops have their invariant in plain Lean.** `Copiado` and
`Desplazado` are predicates on lists, and their step lemmas mention nothing
about Rust. The translated loop leaves three goals — bit set, bit clear, end of
range — and each one is a step lemma.

**The composite asks that the distance fit in a `usize`.** The hypothesis
`hfit` comes from before the patch, when `relative_index` did `idx as usize`:
on 32 bits that cast truncated, and two slots 2³² apart shared a bit. With the
patch the index is a `u64` and the conversion is checked: if it does not fit,
it is an error. On 64 bits `hfit` always holds.

This module had three `.expect()` and one `.unwrap()`. The patch turned into
errors the ones that depended on the input. It is the subject of the next
section.

### The window does not panic

Everything above says "if the function returns, then…". This is the other
thing: that it **returns**. It is done for the four functions of
`justified_slots_ops`.

| Function | What is proved |
|---|---|
| `is_slot_justified` | always returns |
| `set_justified` | always returns; `Ok` exactly when `is_slot_justified` answers `Ok` for that slot |
| `extend_to_slot` | with a 64-bit `usize` always returns; it gives an error exactly when the window does not fit |
| `shift_window` | returns if the list is no longer than 262144 bits |

**This changed with the patch.** `set_justified` used to abort if the slot was
outside the window, and there was a theorem proving that panic happened. Now
the same case gives an error:

```lean
theorem NP.set_justified_total ... :
    is_slot_justified slots f t = ok (Ok b) →
    ∃ slots', set_justified slots f t = ok (Ok (), slots')

theorem NP.set_justified_rechaza ... :
    is_slot_justified slots f t = ok (Err e) →
    ∃ e' slots', set_justified slots f t = ok (Err e', slots') ∧
      slots'.bits.val = slots.bits.val
```

`NP.set_justified_devuelve` says it with no hypothesis: for every list and
every pair of slots, it returns.

The same goes for `extend_to_slot`. "Does not fit" means that the requested
slot is above the finalized one, that it would take more bits than the list
has, and more than 262144. In that case it gives `JustifiedSlotOutOfRange` and
does not touch the list (`TRA.extiende_no_cabe`); in any other, it returns `Ok`
(`TRA.extiende_cabe`).

**At the call site the error of `set_justified` does not appear.** The
`process_attestations` loop calls it on a vote's target only after
`is_valid_vote` accepted it, with the same state between the two calls.
`NP.set_justified_tras_voto_valido` proves that is enough: `is_valid_vote`
returns `Ok(true)` only if `is_slot_justified` answered `Ok(false)` for the
target, that is, the target is inside the window.

**The composite becomes unconditional.** With `shift_window` returning,
`NP.finalizar_conserva_justificados_total` says that when finality advances the
window shifts *and* every slot above the new boundary is reported as before.

How the technique changes. The earlier triples use `PostCond.mayThrow`, which
tolerates panic and divergence. These use `⇓`, which tolerates neither, so every
point where the code could abort shows up as a goal to prove: that the index is
in range, that the addition does not overflow, that what is asked for fits the
capacity. The loop has to be given a real termination measure (`end − start`)
instead of the constant that was enough before. The rest is the same: the same
list invariants and the same step lemmas.

As a negative control we ran the `shift_window` proof without the capacity
hypothesis. It stops at one goal, the `expect` on `with_length`: it cannot show
that what remains fits in 262144.

**What is not here.** That the capacity hypotheses hold on every reachable
state: that the window never exceeds 262144 bits and that no slot ends up
further than that from the finalized one. Those are invariants of the whole
state, not of this module, and they are under **Where the window ends** and
**The window stays within capacity**. The other functions of the STF have their
own sections further down.

### A comment of yours about the window, checked

The comment on `is_valid_vote` says:

```rust
/// After `process_block_header` the window covers up to
/// `block.slot - 1`, so this is exactly a vote whose source or target slot is
/// at or beyond the importing block's own slot.
```

It is a claim about what `process_block_header`, `extend_to_slot` and
`is_slot_justified` do together. It is now two theorems, one per half of the
sentence.

**"Covers up to `block.slot − 1`".** If `process_block_header` accepts, then for
every slot before the block's `is_slot_justified` answers `Ok`
(`VC.tras_header_cubre`). It holds for any input state.

**"Exactly".** From the block's slot onwards it answers `Err`, which is
`JustifiedSlotOutOfRange` (`VC.tras_header_rechaza`). This half **does not hold
for every state**: it asks that the input window did not already reach past the
slot before the block.

```lean
(hlen : state.justified_slots.bits.val.length +
          state.latest_finalized.slot.val + 1 ≤ block.slot.val)
```

With a window longer than it should be, a vote with a slot after the block
would not be rejected as out of range. So the comment's "exactly" is true under
an invariant the comment does not mention: that the window ends right at the
last materialized slot. That this invariant is preserved across the transition
is proved in the next section.

As a negative control we ran the second proof without `hlen`. It fails at the
two places where it is used, and nowhere else.

What it took was the exact length `extend_to_slot` leaves — the maximum of what
it had and what was asked for — which was not among the window results, and
which window `process_block_header` leaves: the input one passed through
`extend_to_slot` up to `block.slot − 1`, with the same finalized slot.

That `hlen` is preserved from one block to the next is the subject of the next
section.

### Where the window ends

The previous section left a loose hypothesis: that the input window did not
reach past the slot before the block. Here it is as an invariant of the whole
transition.

There are two predicates on the state:

- `VentanaNoPasa`: the window's length plus the finalized slot does not exceed
  the latest header's slot. It holds at genesis, where the window is empty and
  the finalized slot is zero.
- `VentanaJusta`: length + finalized + 1 is exactly the latest header's slot.
  That is, the window covers finalized + 1 up to the header's slot − 1, not one
  bit more and not one less.

```lean
theorem VI.state_transition_conserva_ventana ...
    (h64 : UScalarTy.Usize.numBits = 64) :
    VentanaNoPasa state →
    stf.state_transition state block = ok (res, state') →
    VentanaNoPasa state'

theorem VI.state_transition_ventana_justa ...
    (h64 : UScalarTy.Usize.numBits = 64) :
    VentanaNoPasa state →
    stf.state_transition state block = ok (Ok (), state') →
    VentanaJusta state'
```

The first holds whether the block is accepted or rejected. The second says
that after an accepted block the window is exact. Since `VentanaJusta` implies
`VentanaNoPasa`, the invariant carries from one block to the next, and with it
the "exactly" in the `is_valid_vote` comment no longer needs a loose hypothesis
(`VI.tras_header_rechaza_inv`).

Why it holds. `process_block_header` extends the window up to `block.slot − 1`,
which makes it exact. Then, in the attestation loop, `set_justified` does not
change the length, and `try_finalize` moves both things at once: finality
advances by `source.slot − finalized`, and `shift_window` shortens the window by
that same amount. The sum does not change. For the arithmetic to close the
source has to be inside the window, and `is_valid_vote` guarantees that: it only
accepts the vote if `is_slot_justified` answered `Ok(true)` for the source.

As a negative control we ran the loop without that fact about the source. The
cases where nothing is finalized still close; exactly the two where something
is stay open.

**This whole result assumes a 64-bit `usize`.** With the patch the conversions
are checked and no longer truncate, but on 32 bits those that do not fit give
an error or a capped value, and the arithmetic above is not done for those
cases.

That the window does not exceed 262144 bits is the subject of the next section.

### The window stays within capacity

The previous section leaves the window bounded by the latest header's slot.
That slot still has to be bounded, and the bound comes from a second invariant,
about the hash history:

- `HistorialAcotado`: `historical_block_hashes` has exactly one hash per slot —
  its length is the latest header's slot — and that slot does not exceed
  262144, which is `HISTORICAL_ROOTS_LIMIT`.

It holds at genesis and is preserved by `state_transition`, whether the block is
accepted or rejected. `process_block_header` appends to the history the parent
root and one zero per empty slot between the parent and the block:
`block.slot − parent.slot` elements in all, so if there was one per slot there
still is. And before appending them it checks that the total does not exceed
`HISTORICAL_ROOTS_LIMIT`. That total **is** the block's slot.

Two things follow.

**No block with a slot above 262144 is accepted.**

```lean
theorem HC.header_acepta_slot_acotado ...
    (h64 : UScalarTy.Usize.numBits = 64)
    (hlen : state.historical_block_hashes.items.val.length =
              state.latest_block_header.slot.val) :
    stf.process_block_header state block = ok (Ok (), state') →
    block.slot.val ≤ 262144
```

This is not a difference from the spec: the cap is the same in leanSpec
(`2**18`) and in your code. It is a consequence of that cap, and worth having
written down: with one hash per slot since genesis, the chain does not go past
slot 262144. The check you added to
avoid an unbounded allocation (`SlotGapTooLarge`) is what enforces it.

**The window does not exceed 262144 bits.** With both invariants, this
section's and the previous one's, `HC.ventana_en_capacidad` gives the bound,
and `HC.shift_window_no_falla` uses it: on the window of such a state,
`shift_window` returns. It is the capacity hypothesis of **The window does not
panic**, discharged. `HC.state_transition_conserva_acotado` says the two
invariants together carry from one block to the next.

As a negative control we ran the slot bound without the one-hash-per-slot
hypothesis. It fails at the final arithmetic.

What it took was the exact length left by the loop that fills in the empty
slots — before there was only that it appends — and that
`process_attestations` leaves the history alone, with no hypothesis.

**Where it is used.** In absence of panic for `try_finalize` and for
`process_block_header`, further down: they are the two functions that call
`shift_window` and `extend_to_slot`.

### Five functions of the transition do not panic

**The window does not panic** did it for the helper module. This starts on the
transition proper, with the five small functions of `stf.rs`:

| Function | Result |
|---|---|
| `current_proposer` | always returns: `None` with no validators, `Some(slot % n)` with validators |
| `is_proposer` | always returns |
| `slot_is_justifiable_after` | always returns |
| `attestation_data_matches_chain` | always returns |
| `is_valid_vote` | always returns, for any state and any vote |

None carries a hypothesis: they hold for every input.

Where a panic could have been and why there is none:

- `current_proposer` divides by the number of validators. Your
  `(n > 0).then(…)` is what prevents it, and the statement says it in full:
  with zero validators it returns `None`, it does not abort.
- `slot_is_justifiable_after` squares an integer square root, twice. It does
  not overflow because the square of the integer root does not exceed the
  original number. The rest of its arithmetic already uses `checked_mul` and
  `checked_add`.
- `attestation_data_matches_chain` reads three positions of the history. All
  three are checked against the length before reading.
- `is_valid_vote` combines the above with two `?`. When the `?` cuts, what it
  propagates is an `Err`, and that is enough for it not to abort.

As a negative control we ran `slot_is_justifiable_after` with an `isqrt` lemma
that says it returns but not what. Exactly the two squarings stay open.

**`bool::then` is no longer an axiom.** `current_proposer` is
`(n > 0).then(|| slot % n)`, and with `then` as a contentless signature not
even "it returns" could be proved. It is now a definition — it calls the
closure only if the boolean is true and wraps the result in `Some` — and it is
the third modeling claim we make.

**These five results depend only on Lean's three axioms.** No native axiom and
no contentless declaration: they are the first results about the translated
code in this package where `#print axioms` lists nothing else. That does not
mean they assume nothing. They still lean on two of our modeling claims,
`bool::then` and `isqrt`, which are definitions and so do not show up as
axioms.

### `process_slots` and `process_block_header` do not panic

Next come the two functions of `stf.rs` that hash.

| Function | Result | Hypotheses |
|---|---|---|
| `process_slots` | always returns | that the state hash returns |
| `process_block_header` | always returns | 64-bit `usize`; one hash per slot in the history; that the hash of the previous header and the hash of the block body return |

**The hash is a hypothesis, on purpose.** The `hash_tree_root` in this crate is
a stand-in for yours, and on the Lean side it is not even defined: it is a
declared function. Each statement carries "this call to the hash returns" in
writing, once per call. It is the only thing these two results ask of the
hash, and there is nothing else they could ask of it.

Where a panic could have been and why there is none:

- In `process_slots`, the subtraction `target_slot - state.slot`. The check
  above has already ruled out `state.slot >= target_slot`.
- In `process_block_header`, `block.slot - parent_header.slot - 1`. The
  `ParentSlotIsNewer` check guarantees the difference is at least one.
- `current_len + 1 + num_empty_slots`. With the patch these are checked sums:
  if they overflow, the result is `SlotGapTooLarge`.
- The `push` calls and the loop that fills in the empty slots. The loop
  terminates — now with a termination measure — and leaves exactly `new_total`
  entries.
- The `expect("pre-validated: total does not exceed limit")`. The comment is
  right: at that point the vector has `new_total` entries, which already passed
  the check against `HISTORICAL_ROOTS_LIMIT`, and `try_from` gives `Ok`.
- `block.slot - 1`. The block's slot is greater than the previous header's.
- `extend_to_slot`. If the window does not fit it returns an error, and the
  header rejects the block.

**A precondition the code took for granted, and no longer does.** Before the
patch `new_total` was added without checking before being compared against the
limit, and with a history longer than the previous header's slot it could
overflow. We noted it here and the patch closed it with `checked_add`. The "one
hash per slot" hypothesis, which was what prevented it, is still written in the
statement: the proof was redone without looking for which of its hypotheses had
stopped being needed.

`NP3.process_slots_devuelve` depends only on Lean's three axioms.
`NP3.process_block_header_devuelve` depends on six: those three, two
native ones, and the `fmt` signature of the error that the `expect` formats.

### `serialize_justifications` does not panic

This is the function that writes the vote map back into the two state fields.
It sorts the roots, asks for a bitlist of `roots * validator_count` bits, dumps
each root's votes into its own stretch, and stores the roots.

It has three `expect`s, and each one is tied to a hypothesis of the statement:

| `expect` | What makes it true |
|---|---|
| `"maximum validator justifications reached"` | at most 262144 roots and at most 4096 validators: the two limits of your types, whose product is exactly the bitlist's capacity |
| `"we just updated the capacity"` | that no vote list is longer than `validator_count`: then each vote's bit falls inside its root's stretch |
| `"justifications_roots limit exceeded"` | at most 262144 roots |

With the two limits `roots * validator_count` does not overflow either, nor
does the `base` that advances one stretch per root.

**`H256` comparison stopped being a hypothesis.** The sort compares roots with
`<`, and `H256` is `[u8; 32]`. Array comparison was a contentless signature, so
not even "it returns" could be proved, and the statement asked for it. It is
now a definition: the lexicographic order of the elements, which is what the
`core` documentation says it does. With that, `NP4.h256_cmp_devuelve` proves
that comparing two `H256` always returns, and the hypothesis is gone from this
result and from the three that use it (`process_attestations`, `process_block`
and `state_transition`). It is the fourth modeling claim we make.

**The hand-written sort terminates.** `claves_ordenadas` replaces your
`sort()` with an insertion sort written with explicit loops.
`NP4.claves_ordenadas_devuelve` says it terminates, does not abort, and returns
as many roots as the map has keys, with no hypothesis. That it also leaves them
sorted is proved further down, under **The sort of the roots sorts**; it needed
the comparison to be a definition.

Negative controls, two. Without the hypothesis on the vote lists a goal shows
up that does not close: that the vote fits in its stretch. Without the bound
on validators, the bitlist's capacity and the product stay open.

`NP4.h256_cmp_devuelve` and `NP4.claves_ordenadas_devuelve` depend only on
Lean's three axioms. `NP4.serialize_justifications_devuelve` depends on seven:
those three, three native ones, and the `fmt` signature of the error that the
`expect`s format.

**What is not here.** That the map `process_attestations` builds meets those
hypotheses. The one on the vote lists is in the next section; the one on the
roots, under **The bound on roots comes from an invariant**; and the one on
the validators comes from genesis.

### The vote map meets one of those hypotheses

Of the three hypotheses of `serialize_justifications`, one is about the vote
lists: that none is longer than `validator_count`. The map is built by
`process_attestations`, and here it is proved that it builds it that way.

| Result | What it says |
|---|---|
| `MV.construir_mapa_acotado` | the map that comes out of `construir_mapa_de_votos` meets the bound |
| `MV.loop_conserva_acotado` | the attestation loop preserves it |
| `MV.serialize_tras_attestations_devuelve` | with that map, `serialize_justifications` returns asking only for the other two hypotheses |

Why it holds:

- `construir_mapa_de_votos` builds each list from one root's stretch, which is
  exactly `validator_count` long.
- In the loop, the only thing that adds a list is a new vote, and it adds it
  with `validator_count` votes set to false.
- Marking a vote changes a bit, not the length.
- Dropping an already justified root, and filtering on finalization, only move
  lists that were already there into the new map.

These are "if it returns" results: they do not say the loop terminates, they
say what map it leaves when it does. That is what discharging a hypothesis
needs.

As a negative control we took away from the loop the fact that the new list is
`validator_count` long. The proof stops closing.

**What is still asked for.** Two hypotheses:

- At most 4096 validators. `validator_count` is `state.validators.len()` and
  4096 is that type's limit, but the `SszList` in this crate does not carry the
  limit as an invariant.
- At most 262144 roots in the map. This is the hard one. The loop can add one
  root per attestation, so the easy count gives "the state's roots plus the
  attestations", which is not enough. The real bound comes from elsewhere: the
  map's roots are all distinct and all in the history, which has at most 262144
  entries. That invariant is proved further down, under **The bound on roots
  comes from an invariant**.

`MV.construir_mapa_acotado` depends only on Lean's three axioms.
`MV.loop_conserva_acotado` depends on ten and
`MV.serialize_tras_attestations_devuelve` on thirteen; the breakdown is in the
table under **The trust base**.

### `try_finalize` does not panic

This is the function that, when a justification closes a stretch with no
justifiable slots in between, advances finality, shifts the window and drops
from the vote map the roots left behind.

| Hypothesis | What for |
|---|---|
| the `source` is before the `target` | before the patch, so that `source.slot + 1` does not overflow |
| the window does not exceed 262144 bits | so that `shift_window` does not abort |

**`source.slot + 1` can no longer overflow.** It had been under **Honest
limits** from the start: with `source.slot = u64::MAX` the increment panicked.
The patch turned it into `checked_add`, and in that case it does not finalize.
The hypothesis that the source is before the target stayed in the statement. In
the one place where `try_finalize` is called it is already guaranteed, because
`is_valid_vote` checks it.

**The window's capacity comes from the invariants.**
`NP5.try_finalize_devuelve_inv` is the same result, asking for the two
invariants the transition preserves instead of the capacity.

**The `HashMap` stopped being a hypothesis.** The lookup was a contentless
signature, and the statement asked that it return. The `HashMap` is now
modeled as a list of key-value pairs, and that the lookup returns is proved.
The detail of the model, and what it costs to believe it, is under **The trust
base**.

What had to be proved anew:

- `filtrado`, the replacement for your `retain`, terminates and does not
  abort, with no hypothesis. That is `NP5.filtrado_devuelve`.
- Copying a vote list terminates and does not abort. In the translation
  `Vec::clone` is a loop.
- Stepping a `u64` range. The hax library ships that lemma for `usize` and for
  `i32`, not for `u64`, and slots are iterated here.

Negative control: without the capacity, the precondition of `shift_window`
stays open.

The two results on `try_finalize` depend on ten axioms: Lean's three, three
native ones and four declarations. `NP5.filtrado_devuelve` depends only
on Lean's three.

### The pieces of `process_attestations` do not panic

`process_attestations` is the big function, and the one we rewrote the most:
its iterators and closures became helper functions with explicit loops. Before
going through all of it, each of those helpers has to be known to return. Ten
results:

| Function | Hypotheses |
|---|---|
| `contar_datos_distintos` | none |
| `hay_raiz_cero` | none |
| `primer_bit_fuera_de_rango` | none |
| `votos_vacios` | none |
| `marcar_votos` | none |
| `cuenta_votos` | none |
| `sin` (drop a root from the map) | none |
| `poner_si_falta` (add a root) | that there is room for one more entry |
| `construir_mapa_de_votos` | that `roots * validator_count` does not overflow |
| `construir_root_to_slot` | that `finalized + 1` does not overflow |

Seven ask for nothing. The ones that count carry a counter, or a list, that
never exceeds what has been traversed, which is why their `+ 1` and their
`push` do not overflow. The ones
that read do so with `get`, which returns `None` out of range instead of
aborting.

**The `HashMap`, all of it and proved.** `try_finalize` only looks it up.
`construir_root_to_slot` creates it and fills it, so it uses all three
operations: `new`, `get` and `insert`. All three were contentless signatures
and that they return was a hypothesis. They are now definitions over a list of
pairs, and `NP6.hashmap_devuelve` proves they return, for every map.

**Several results also say how big what they return is**: how many entries
are left in the map, how many votes a list has. That is what chaining them in
the loop needs, where each `push` has to know there is room.

Negative controls, three. Without the bounded product, the overflow of
`(i + 1) * validator_count` stays open. Without `finalized + 1` bounded, that
overflow stays open. Without room in the keys, the `push` does not close.

Nine of the ten depend only on Lean's three axioms. The one on
`construir_root_to_slot` depends on six: those three and three declarations
that the `HashMap` takes as arguments and does not use.

**Where they are used.** In the next section, which puts them together.

### `process_attestations` does not panic

This is the big function of the transition: it goes through the block's
attestations, counts votes, justifies and finalizes, and at the end writes the
vote map back into the state.

| Hypothesis | What for |
|---|---|
| at most 4096 validators | so that `3 * votes` and `2 * validator_count` do not overflow, and the vote bitlist fits its capacity |
| the state's roots plus the block's attestations do not exceed 262144 | so that there is room in the vote map and in `justifications_roots` |
| the window does not exceed 262144 bits | so that `shift_window` does not abort |
| `finalized + 1` does not overflow | used by `construir_root_to_slot` |

`NP7.process_attestations_devuelve_inv` is the same result, with the last two
taken from the invariants the transition preserves.

**What is carried along the loop.** Four things: the window does not grow; no
vote list is longer than `validator_count`; the map grows by at most one entry
per iteration; and the processed-attestations counter does not exceed the
number traversed.

**The delicate point is `set_justified`.** It gives an error if the target falls
outside the window (before the patch, it aborted). That does not happen, because
it is only called after an `is_valid_vote` that returned `true` on the same
state, and that check has already read that slot. This is a result from **The
window does not panic**, put to use. The same vote gives that the source is
before the target, which is what `try_finalize` asks for.

**The bound on roots is stronger than needed, and we say so.** "The state's
roots plus the block's attestations" is a sufficient condition on what goes
into the function: the loop adds at most one root per attestation. It is not
an invariant of reachable states. A state with many pending roots and a full
block falls outside this result, which does not mean it aborts: it means it is
not proved here. The fine bound, that the map's roots are distinct and in the
history, is further down, under **The bound on roots comes from an
invariant**.

The loop body leaves 170 conditions to check, one for each point where
something could fail on each possible path. They fall into eight classes and
are closed by class.

Negative controls, three. Without the bound on validators, the two products
stay open. Without the bound on roots, the product `roots * validator_count`,
the room in the map and the roots limit stay open. Without what
`is_valid_vote` says, `set_justified` and the order between source and target
stay open.

Both results depend on thirteen axioms: Lean's three, six native ones and
four declarations.

**Where it is used.** In the next section, which closes the transition.

### The whole transition does not panic

`process_block` and `state_transition` are the last two of the twelve. With
them the result is about the function you export:

> For every state and every block that meet the hypotheses below,
> `state_transition` returns.

"Returns" includes returning an error. An invalid block is rejected with
`Err`. What the result rules out is a panic, and the function not terminating.

| Hypothesis | What it is |
|---|---|
| 64-bit `usize` | the platform |
| the window does not go past the last header; one hash per slot in the history | two invariants, which the transition preserves |
| at most 4096 validators | the limit of its type |
| the pending roots plus the block's attestations do not exceed 262144 | a sufficient condition on what goes in |
| the three `hash_tree_root`s return | the hash is not defined on the Lean side |

The two functions only chain others that were already done. What is new is the
glue, that what each step asks for still holds after the previous one:

- `process_slots` and `process_block_header` do not touch the validators or
  the pending roots. So the hypotheses of `process_attestations` about the
  registry hold on the state it receives.
- Both preserve the window and history invariants. That is where
  `process_block_header` gets that the history is aligned, and
  `process_attestations` the window's capacity.

**What it does not say.** That all the hypotheses can be dropped. The three
about the state are preserved from one block to the next and hold at genesis
(the next two sections), so over reachable states they no longer have to be
asked. The bound on roots, in this result, is a condition on the inputs and
not an invariant; further down it is replaced by one. And that the hash returns
cannot be proved here.

Negative controls, two. Without the history invariant, the header's
precondition stays open. If the header does not say it leaves the registry as
it was, the two hypotheses of `process_attestations` about validators and
roots stay open.

Both results depend on fifteen axioms, exactly the same ones as the
definition of `state_transition` with no theorem in between.

### The hypotheses on the state are preserved

The result above asks three things of the input state: the two invariants and
at most 4096 validators. If they had to be assumed again for every block, the
result would be of little use. They do not:

| Result | What it says |
|---|---|
| `RV.state_transition_no_toca_validadores` | after the transition the validators are the same, whether it accepts the block or rejects it |
| `RV.state_transition_conserva_hipotesis` | if the three hypotheses hold before the block, they hold after |

The two invariants were already known to be preserved. The third was missing,
and it comes the shortest way: no function of the transition writes to
`validators`. `try_finalize` changes finality and the window;
`serialize_justifications` changes the pending roots and the flat vote list.
Mind that name: `justifications_validators` is the vote list, not the
validator registry.

**What it is for.** Chaining blocks. It is enough to assume the three
hypotheses once, on the state you start from, and they keep holding block
after block.

**What this chaining does not cover.** The bound on pending roots plus
attestations, which depends on each block and is not an invariant; it is
replaced under **The bound on roots comes from an invariant**. The starting
point, genesis, is in the next section.

These are "if it returns" results. As a negative control we took away from the
attestation loop what it knows about `try_finalize`: exactly the goals about
the validators stay open.

Both depend on the same fifteen axioms.

### Genesis and the reachable states

Up to here almost everything said "if it held before the block, it holds
after". The starting point was missing. We added `State::from_genesis` to the
crate, copied unchanged from `crates/common/types/src/state.rs`, and it
translated with no changes.

About genesis:

| Result | What it says |
|---|---|
| `GEN.genesis_devuelve` | it returns if there are at most 4096 validators, and what it returns is the initial state: slot zero, no history, no window, no pending roots |
| `GEN.genesis_exige_validadores` | the converse: if it returns, there were at most 4096 validators |
| `GEN.genesis_cumple_hipotesis` | the initial state meets the two invariants, the bound on validators and the base case of `ST-4` |

**The `unwrap` in genesis.** `from_genesis` does
`SszList::try_from(validators).unwrap()`. With more than 4096 validators that
aborts, and the first two results say so from both sides. We are not
presenting it as a defect: it is a start-up function and the limit is its
type's. But it is a panic reachable with a badly built input, and it is
written down.

About what is reached from there. A state is *reachable* if it is the one
`from_genesis` gives, or the one `state_transition` leaves when applied to a
reachable state. It also counts the state left when a block is rejected,
because the transition modifies the state in place. That is the most demanding
reading.

| Result | What it says |
|---|---|
| `GEN.alcanzable_cumple` | in every reachable state the two invariants, the bound on validators and `ST-4` hold |
| `GEN.st4_alcanzable` | `ST-4`, complete |
| `GEN.state_transition_devuelve_alcanzable` | the transition does not panic in any reachable state |

**What changes.** The result on the whole transition asked three things of the
state. Over reachable states they no longer have to be asked: they come from
genesis. What it still asks for is three things: a 64-bit `usize`; that the
hash returns; and that the pending roots plus the block's attestations do not
exceed 262144. The first two are not about the state. The third is, together
with the block, and it goes away further down, under **The bound on roots comes
from an invariant**.

**`ST-7` is separate.** Its hypothesis, that the justified checkpoint is in the
history, is false in the initial state, which has no history. It does not come
out of genesis like the others: the first accepted block establishes it. That
is the next section.

As a negative control we took the bound on validators away from
`from_genesis`. Exactly that bound stays open.

The three results on genesis depend on four axioms: Lean's three and the `fmt`
signature of the `unwrap`'s error. The three on reachable states depend on the
fifteen of `state_transition`.

### `ST-7` from genesis

`ST-7` asked two things of the state. One is the catalog's: that the latest
header is not the genesis one (`hnz`). The other was ours: that the justified
checkpoint is in the history (`hhist`). It was proved that `hhist` is
preserved, and not that it ever starts to hold. In the initial state it is
false, because there is no history.

The first accepted block establishes it. In `process_block_header`, if the
latest header is the genesis one, your code does the anchoring: it sets the
root of the justified and the finalized checkpoint to that header's root. A few
lines further down it appends **that same root** to the history, which was
empty. It lands at position 0, and the justified checkpoint is at slot 0. That
is `hhist`.

So the invariant that is proved has two cases:

| Case | What it says of the state |
|---|---|
| initial | the latest header is the genesis one, the history is empty and the justified checkpoint is at slot 0 |
| anchored | the latest header is not the genesis one and the justified checkpoint is in the history: the two hypotheses of `ST-7` |

The state moves from the first to the second in one place only, and never back.

| Result | What it says |
|---|---|
| `G7.aceptar_saca_del_genesis` | if `process_block_header` accepts, the latest header stops being the genesis one |
| `G7.state_transition_conserva_inv7` | the transition preserves the invariant, accepted or rejected |
| `G7.alcanzable_inv7` | the invariant holds in every reachable state |
| `G7.justificado_en_el_historial` | `hhist`, established: in every reachable state past the anchoring, the justified checkpoint is in the history |
| `G7.st7_alcanzable` | `ST-7` over the reachable states |

```lean
theorem G7.st7_alcanzable (st st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h64 : UScalarTy.Usize.numBits = 64) (ha : Alcanzable st)
    (hnz : st.latest_block_header.slot ≠ 0#u64)
    (h : stf.state_transition st block = ok (res, st')) :
    (st'.latest_justified = st.latest_justified ∨
      st.latest_justified.slot < st'.latest_justified.slot) ∧
    (st'.latest_finalized = st.latest_finalized ∨
      st.latest_finalized.slot < st'.latest_finalized.slot)
```

**`hnz` stays, and has to.** In the block that anchors, the root of the
justified checkpoint changes at slot 0 on purpose. `ST-7` is false for that
step, and the catalog states it outside genesis for that very reason. From when
`hnz` holds is also stated: from the first accepted block
(`G7.aceptar_saca_del_genesis`) and from then on always
(`ST2.state_transition_conserva_no_genesis`).

**What changed with the patch.** The reachable states were the only ones where
`ST-7` held of your code, and this section was the one that proved it. Now the
tie is settled in the comparison itself. What is proved here still stands.

And the anchoring is done after all the checks. The first block could be
rejected with `SlotGapTooLarge` with the checkpoint roots already changed; it
was the only header rejection that did not leave the state as it was. There is
none left.

As negative controls we changed the anchoring statement in two ways: comparing
against the root the justified checkpoint had *before*, and dropping the
hypothesis that the latest header is the genesis one. In both cases the same
goal stays open: that this root is the one appended to the history. And without
the "if it accepts" condition, `aceptar_saca_del_genesis` stays open in the
branches that reject.

The four results over the transition ask for a 64-bit `usize`, because of the
history invariant, and depend on the fifteen axioms of `state_transition`.
`G7.aceptar_saca_del_genesis` depends on six: Lean's three, two native ones
and the `fmt` signature.

### The sort of the roots sorts

`serialize_justifications` sorts the roots before writing them to the state,
and the comment in your code says why: *"Sorting ensures that every node
produces identical state representation"*. You call `.sort()` there. We
replaced it with a hand-written insertion sort, `claves_ordenadas`, because
`sort` has no model. It was proved that the replacement terminates. What was
missing is that it sorts, and a hand-written sort that does not sort is exactly
the mistake a rewrite can introduce without any test noticing.

| Result | What it says |
|---|---|
| `ORD.comparacion_es_lexicografica` | the translated `<` between two `H256` returns `true` exactly when the first is smaller in the lexicographic order of its bytes |
| `ORD.claves_ordenadas_ordena` | what it returns is in order, and is a permutation of the map's keys |
| `ORD.claves_ordenadas_canonica` | two maps with the same roots, in any order, give the same list |
| `ORD.serialize_escribe_ordenado` | what ends up in `state.justifications_roots` is sorted and is the map's roots |
| `ORD.serialize_raices_canonicas` | and it does not depend on the order the map held them in |

```lean
theorem ORD.claves_ordenadas_ordena (m : mapa.MapaVotos)
    (r : alloc.vec.Vec tipos.H256)
    (h : mapa.MapaVotos.claves_ordenadas m = ok r) :
    r.val.Pairwise MenorIgual ∧ r.val.Perm m.claves.val
```

**Both halves are needed.** "It is in order" alone is also met by a function
that returns the empty list. "It is a permutation" says no root was lost,
invented or duplicated. And `Pairwise` is the strong form of "in order": each
element is less than or equal to *all* the ones after it, not just its
neighbour.

**The order is not one we defined.** `MenorIgual a b` means that the bytes of
`b`, as a list of naturals, are not smaller than those of `a` under the `<`
Lean ships for lists, which is the lexicographic one. We did not invent an
order and then prove we sort by it.

**The last result is your comment, for that field.** Two nodes that reach the
same pending roots having inserted them in a different order write the same
`justifications_roots`. It follows from a sorted list with the same elements
being unique, and that needs the order to be antisymmetric: two `H256` neither
of which is smaller than the other are the same.

**What it depends on, stated carefully.** The first three results depend only
on Lean's three axioms. But they lean on a modeling claim of ours: that the
`Ord` of `[u8; 32]` is the lexicographic order. It is a definition, and
`#print axioms` does not list it. Until now that definition was used only to
say the comparison returns; this is the first result that uses *what* it
returns. If the real `Ord` of arrays were a different one, these theorems would
be about a program that is not yours. The `core` documentation says it is the
lexicographic one.

**What is not here.** That `justifications_validators` — the votes, laid out
in the same order as the roots — also agrees between two nodes, and therefore
that the whole state does. It is two sections further down, under
**`serialize_justifications` does not depend on the order of the map**.

As negative controls, two. Without the hypothesis that the prefix was already
sorted, the insertion invariant does not start: `MenorIgual a b` stays open for
any two positions of the prefix. And with the comparison stated the other way
round, none of the three `Ordering` cases closes.

The two results on `serialize_justifications` depend on seven axioms: Lean's
three, three native ones and the `fmt` signature.

### The bound on roots comes from an invariant

Absence of panic asked one thing of each block: that the state's pending roots
plus the block's attestations did not exceed 262144. It was a sufficient and
coarse condition, and it had to be assumed block by block. Here it is replaced
by an invariant.

**The invariant.** The state's pending roots (`justifications_roots`) are not
repeated, and all of them are in the hash history. The bound follows by
pigeonhole: there cannot be more pending roots than hashes in the history, and
the history holds at most 262144.

**Why it holds of your code.** Roots enter the vote map from two places: the
ones the state already had, and the target root of each valid vote. And
`is_valid_vote` only accepts a vote if
`historical_block_hashes[target.slot] == target.root`. Everything that enters,
enters through `poner` or `poner_si_falta`, and neither repeats. The rest (`sin`, and
the `filtrado` in `try_finalize`) only removes. At the end
`serialize_justifications` writes exactly the map's keys to the state, which is
what the previous section says: that is why it was needed first.

| Result | What it says |
|---|---|
| `RZ.h256_eq_iff` | the translated equality on `H256` is equality, in both directions |
| `RZ.poner_si_falta_no_repite` | `poner_si_falta` does not repeat keys |
| `RZ.state_transition_conserva_raices` | the transition preserves the invariant, accepted or rejected |
| `RZ.alcanzable_raices` | the invariant holds in every reachable state |
| `RZ.raices_pendientes_acotadas` | in every reachable state there are at most 262144 pending roots |
| `RZ.process_attestations_devuelve_con_invariante` | `process_attestations` does not panic, with the invariant in place of the per-block bound |
| `RZ.state_transition_devuelve_con_invariante` | the same for the whole transition |
| `RZ.state_transition_devuelve_desde_genesis` | the transition does not panic in any reachable state |

```lean
theorem RZ.state_transition_devuelve_desde_genesis (st : tipos.State)
    (block : tipos.Block)
    (h64 : UScalarTy.Usize.numBits = 64) (hd : HashDevuelve)
    (ha : Alcanzable st)
    (hatts : block.body.attestations.items.val.length ≤ 4096) :
    ∃ r, stf.state_transition st block = ok r
```

**What is still asked of the block, and why it is not the same as before.** One
thing: that its attestation list has no more than 4096 elements. That is the
limit of its type. In the Rust it does not have to be asked: the field of
`SszList` is private, and a list is only built empty or with `try_from`, which
checks the capacity. The translation to Lean does not keep that guarantee —
there `SszList` is a structure with a free field — and so it shows up as a
hypothesis. It is used so that the counter of the attestation loop does not
overflow. The old hypothesis was about the contents of the state and the block
together; this one is a type limit the Rust already meets.

**Equality on `H256`, the other way.** For `ST-7` we had proved that if the
translated equality returns `true`, the two values are equal. To know that
`poner_si_falta` does not repeat, the converse is needed: that two equal roots
give `true`, that is, that the linear search finds them. `RZ.h256_eq_iff` puts
the two halves together.

**What does not change.** It still asks for a 64-bit `usize` and that the hash
returns. And the earlier results, with the per-block bound, are still there:
they are of use for a state that did not come from genesis but meets their
hypotheses.

Negative controls, two. Without knowing that the target of a valid vote is in
the history, the attestation loop does not close. And without knowing that the
search not finding the key means it is not there, `poner_si_falta` is left with
one goal open: that the key was not there.

The first two results depend only on Lean's three axioms. The one on
`process_attestations`, on thirteen. The other five, on the fifteen of
`state_transition`.

### `serialize_justifications` does not depend on the order of the map

The section on the sort left one half: `justifications_roots` does not depend
on the order the map held the roots in. `serialize_justifications` writes one
more field, `justifications_validators`: the flat vote list, laid out root by
root following the already sorted roots. That one was missing.

In your code `justifications` is a `HashMap`, and a `HashMap` is traversed in
an order that is not fixed. Sorting the roots is what makes two nodes write the
same state, which is what your comment says. Here the map is a list of pairs,
and the statement is the same: two lists with the same entries, in any order,
give the same state.

| Result | What it says |
|---|---|
| `CAN.volcar_votos_mismas` | laying out the votes of a root gives the same from either map, each with the position where it holds that root |
| `CAN.serialize_no_depende_del_orden` | `serialize_justifications` on the two maps is the same computation |
| `CAN.serialize_canonica` | the state left behind is the same, as a whole |

```lean
theorem CAN.serialize_no_depende_del_orden {m1 m2 : mapa.MapaVotos}
    (he : MismasEntradas m1 m2) (s : tipos.State) (vc : Std.Usize) :
    stf.serialize_justifications s m1 vc = stf.serialize_justifications s m2 vc
```

**It is an equality between programs.** It does not say "if both return, they
return the same". It says the two calls are the same computation: if one
aborts, so does the other.

**What it asks of the two maps.** `MismasEntradas m1 m2` says they represent
the same dictionary: the lists of (root, votes) pairs are a permutation of each
other, the roots are not repeated, and there are as many roots as vote lists.
The last two are what makes a list of pairs a dictionary; without them, "the
same map in a different order" does not mean anything.

**How, because it can be reused.** We do not describe bit by bit what is
written. `voto` and `largo_votos` only look at the vote list of the position
they are given, so the loop that lays out a root depends on nothing but that
list; and the vote list of a root is the same in both maps. With that the two
loops are the same program, with no invariants and no index arithmetic. The
technique applies whenever a function looks at a collection only through a
search.

**What it depends on.** On the same modeling claim as the sort: it uses that
the sorted roots agree, and that leans on the `Ord` of `[u8; 32]` being the
lexicographic one.

**What is not there.** Two things. That the map `process_attestations` builds
has as many roots as vote lists: that the roots are not repeated is there, in
the previous section. And the relation between our list of pairs and your
`HashMap`, which is what it would take to say anything about a particular
traversal of that `HashMap`.

Negative controls, two. Without using that the two positions hold the same vote
list, the bodies of the two loops do not agree. And if the search returned the
position after the key's, the search lemma does not close.

`CAN.volcar_votos_mismas` depends on five axioms: Lean's three, one native one
and the `fmt` signature. The other two, on seven.

### What three functions return, exactly

Almost everything above is of two kinds: an invariant that is preserved, or
that a function does not panic. Code that rejects every block satisfies both
too. To talk about functional correctness one has to say **what each function
returns**. Here are the first three, the smallest ones.

**`slot_is_justifiable_after`.** It always returns, and it answers `true`
exactly when the slot is not before the finalized one and the distance meets
the rule:

```lean
def Regla (delta : ℕ) : Prop :=
  delta ≤ 5 ∨ (∃ k, delta = k * k) ∨ (delta < 2 ^ 62 ∧ ∃ k, delta = k * (k + 1))

theorem EX.slot_is_justifiable_exacta (s f : Std.U64) :
    ∃ b, stf.slot_is_justifiable_after s f = ok b ∧
      (b = true ↔ f.val ≤ s.val ∧ Regla (s.val - f.val))
```

Those are the three rules of your comment — up to 5, perfect square, pronic —
with a cap on the third. Below `2^62` slots of distance the cap changes
nothing, and the code answers what the comment says
(`EX.slot_is_justifiable_regla`).

**Above it, the code and the spec answer differently.** The third rule is
checked with `delta.checked_mul(4).and_then(|v| v.checked_add(1))`. When
`4·delta` does not fit in 64 bits that gives `None`, and the function answers
`false`. `EX.slot_is_justifiable_pronic_grande` shows it on one case: the
distance `2^31 · (2^31 + 1)` is pronic, and the code says it is not
justifiable. leanSpec's `is_justifiable_after` converts the distance to a
Python integer, with no cap, and answers `True` there; we read that off its
code at `0b7d33e`, we did not run it. It is not a live bug: `2^62` four-second
slots are more than five billion centuries. But it is the behaviour under
overflow, and until now it was not written down anywhere. The comparison
against your crate looks at that case on the Rust of both sides, and it agrees
with the theorem.

**`attestation_data_matches_chain`.** It always returns, and it answers `true`
exactly when none of the three roots — source, target, head — is zero and each
of the three checkpoints matches the history at its slot
(`EX.matches_chain_exacta`). "Matches" is a single condition: the slot has an
entry in the history and that entry is the checkpoint's root. A slot past the
history matches nothing.

**`is_valid_vote`.** It has three outcomes — the vote counts, the vote is
dropped, the whole block is invalidated — and all three are characterized.
First, with no hypothesis, what it returns as a function of what its five
guards answer (`EX.is_valid_vote_guardas`):

```lean
def veredicto (rs rt : Result Bool stf.Error) (historial orden regla : Bool) :=
  match rs with
  | .Err e => .Err e                  -- the source falls outside the window
  | .Ok false => .Ok false            -- the source is not justified
  | .Ok true =>
    match rt with
    | .Err e => .Err e                -- the target falls outside the window
    | .Ok true => .Ok false           -- the target is already justified
    | .Ok false => .Ok (historial && orden && regla)
```

Then, with a 64-bit `usize`, the same thing said about the state:

| It returns | Exactly when | Result |
|---|---|---|
| `Ok(true)` | the source is justified, the target is in the window and not justified, the three checkpoints match the history, the target is later than the source, and the target's distance to the finalized slot meets the rule | `EX.is_valid_vote_acepta_iff` |
| `Err(e)` | the source falls outside the window, or the source is justified and it is the target that falls outside; `e` is `JustifiedSlotOutOfRange` with that slot, the finalized slot and the length of the window | `EX.is_valid_vote_error_iff` |
| `Ok(false)` | in every other case | `EX.is_valid_vote_descarta_iff` |

"Justified" is what your comment says: the slot does not exceed the finalized
one, or its bit in the window is set (`EX.is_slot_justified_exacta`).

The order is now stated, and it is not obvious. If the source is not justified
the vote is dropped **even if the target falls outside the window**: the
target's error only shows up once the source has passed. A vote with an
unjustified source and a target in the future does not invalidate the block.

Negative controls, three. With the rule saying "up to 4" instead of "up to 5",
the proof for `slot_is_justifiable_after` does not close. Asking twice for the
target's match instead of the head's, neither does the one for
`attestation_data_matches_chain`. And with a verdict that accepts an already
justified target, the one for the guards fails.

The eleven results depend only on Lean's three axioms.

**What is not there.** This says what the code returns, not that it is what
the spec asks for: apart from the `2^62` point, that comparison is still by
reading.

### What `try_finalize` does, exactly

The three functions above do not touch the state. `try_finalize` does, and it
is the first of those with an exact specification. What there was about it were
invariants: that finality does not go back, that it does not touch the
justified checkpoint. That does not say **when** it finalizes or **what it
leaves**.

**When it finalizes.** Exactly when the source is above the finalized slot and
there is no justifiable slot between the source and the target:

```lean
def Finaliza (state : tipos.State) (source target : tipos.Checkpoint) : Prop :=
  state.latest_finalized.slot.val < source.slot.val ∧
  ¬ HayJustificable (source.slot.val + 1) target.slot.val
      state.latest_finalized.slot.val
```

`HayJustificable a b f` says there is a slot in `[a, b)` that meets the rule of
the previous section, counting from `f`. That the loop looking for it answers
that, both ways, is `FIN.hay_slot_justificable_exacta`.

**What it leaves.**

| Case | What it returns | Result |
|---|---|---|
| it does not finalize | the state and the vote map, as they were | `FIN.try_finalize_no_finaliza` |
| it finalizes | the finalized checkpoint becomes the source; the justified-slots window loses exactly the bits of the slots left behind; **every other field of the state stays the same**; of the vote map, the roots that `root_to_slot` places after the source stay, in their order and each with its vote list | `FIN.try_finalize_finaliza` |

About the roots, without positions (`FIN.try_finalize_raices`):

```lean
r.2.claves.val = j.claves.val.filter (quedaB rts source.slot)
```

where "stays" means that `root_to_slot` gives the root a slot later than the
new finalized one. A root that `root_to_slot` does not have does not stay: that
is the branch of your `warn!`.

`FIN.try_finalize_exacta` puts it all together with the function returning,
under the two hypotheses with which `try_finalize` does not panic: that the
source is earlier than the target and that the window is within capacity. Since
the patch the other three also ask that the source be earlier than the target:
with `source.slot = u64::MAX` the code now does not finalize, and `Finaliza`
does not consider that case.

**How.** There are three loops, and each needed its exact invariant: the one
looking for a justifiable slot, the one deciding which roots stay, and the one
in `filtrado`. For the votes, `filtrado` takes each list out of the old map
with `tomar_votos`, and its loop also carries that the positions not yet
visited keep theirs.

Negative controls, three. With `Finaliza` asking for "finalized ≤ source"
instead of "<", the proof does not close. With "stays" accepting a slot equal
to the finalized one, neither. And with the window shifted one place too many,
the window part fails.

`FIN.hay_slot_justificable_exacta` depends on Lean's three axioms. The four
results about `try_finalize`, on the same ten as its `def`.

**What is not there.** "Stays" is said about what the translated lookup,
`slot_de_raiz`, answers, without opening the `HashMap` model. They ask for a
64-bit `usize`.

### `process_slots` is the spec's loop

About `process_slots` there were two statements, those of `ST-1`: if it
accepts, the state ends up at the requested slot; and if the requested slot is
not in the future, it rejects without touching the state. What state it leaves
was not said.

**What it leaves.** `PS.process_slots_exacta`: the state from before with two
changes and nothing else. The slot becomes the requested one, and the latest
header ends up with the state root stored: the state's hash if the header did
not have it, and the one it already had if it did.

**A comment of yours, verified.** The spec advances one slot at a time, in a
`while`. Your code jumps straight to the requested slot, and the comment above
the function says that is equivalent and gives three reasons. We wrote that
`while` in Lean, as it stands in leanSpec at `0b7d33e`:

```lean
def lazo (H : tipos.State → tipos.H256) : ℕ → tipos.State → Std.U64 → tipos.State
  | 0, s, _ => s
  | k + 1, s, t => if h : s.slot.val < t.val then lazo H k (paso H s t h) t else s
```

where `paso` stores the hash in the header if the header has no root, and adds
one to the slot. `PS.process_slots_es_el_lazo` says that what `process_slots`
returns is what that loop returns. It asks for a condition the comment does not
mention: that, if the header did not have the root stored, **the state's hash
is not zero**.

**The condition is needed** (`PS.process_slots_no_es_el_lazo`). Both the code
and the spec tell whether the root is already stored by asking if it is zero.
If the state's hash came out zero, storing it leaves the header as it was; on
the next iteration the spec computes the hash again, now over the state with
the slot already incremented, and your code does not. Two different states
result. With SHA-256 that does not happen in practice. But the first of the
comment's three reasons — that the root is only cached on the first iteration —
is assuming it.

The hash comes in as an arbitrary function, with a single hypothesis: that the
hash of the starting state returns that value. Nothing else about it is used,
nor could it be: on the Lean side the hash has no definition.

Negative controls, two. With the two fields of the error swapped, the exact
specification does not close. And with a loop that stores the hash on every
iteration, neither does the equivalence.

The three results depend only on Lean's three axioms.

### The serialization, exactly

About `serialize_justifications` there were three things: that the roots come
out sorted, that the result does not depend on the order of the map, and that
it does not panic. None says **which bits** are written.

`SER.serialize_exacta` does. Of the state, only the two fields of the pending
justifications change. The roots end up sorted and are those of the map. And
the flat vote list has a segment of `vc` bits per root, in that same order:

```lean
def TramoBien (bits : List Bool) (m : mapa.MapaVotos) (vc i : ℕ)
    (root : tipos.H256) : Prop :=
  ∀ p k, m.claves.val[p]? = some root → k < vc →
    bits[i * vc + k]? = some (decide ((votosDe m p)[k]? = some true))
```

Bit `k` of segment `i` is vote `k` of the root that ended up in place `i`, and
`false` if that root has no vote `k`.

It asks two things of the map: that the roots are not repeated and that no vote
list is longer than `vc`. Both are proved for the map `process_attestations`
builds. Without the second, one root's votes would overwrite the next root's
segment.

Negative control: with the segment shifted by one bit, the loop's proof does
not close. `SER.serialize_exacta` depends on the same seven axioms as the
`def`.

### The vote: aggregation, counting and justification

It is the heart of `process_attestations`: what one iteration of the loop does
when the vote counts.

**Adding and counting.** About the map's operations there were bounds and
absence of panic. Now there is what they do:

| Result | What it says |
|---|---|
| `VOT.cuenta_votos_exacta` | `cuenta_votos` returns the number of set votes in the list |
| `VOT.marcar_votos_exacta` | the target's vote list becomes the one that was there, plus the attestation's participants; the keys and the other lists do not change |
| `VOT.agregar_bit` | that addition is, bit by bit, the "or" of the vote that was there and the participation bit; a participation bit past the length of the list adds nothing |
| `VOT.agregar_y_contar` | both together: the count is the number of validators that had already voted or vote now |

**Justification.** `VotoQueCuenta` names the earlier steps of the iteration:
the vote passes the guards of `is_valid_vote`, has at least one participant and
no out-of-range bit; the target's entry is looked up or created, the votes are
added to it and counted. With `c` that count and `vc` the number of validators,
the iteration does one of two things, and a single comparison decides it:

| If | The iteration | Result |
|---|---|---|
| `3 · c < 2 · vc` | does not touch the state: the added votes stay in the map and nothing else | `VOT.vuelta_sin_supermayoria` |
| `3 · c ≥ 2 · vc` | the justified checkpoint becomes the target, if its slot is greater than that of the previous one, and stays if not; the target's bit is set in the window; the target's root leaves the vote map; and `try_finalize` runs on that | `VOT.vuelta_con_supermayoria` |

The threshold is over integers, and exactly two thirds is enough: with 3
validators 2 votes are enough, with 4 it takes 3.

The new justified checkpoint is chosen with `>`: facing a target at the same
slot as the justified one, the one that was there stays, as in the spec. Before
the patch it was `≥`, and **Checkpoint replacement** told it.

With this the pieces fit: `is_valid_vote` says whether the vote counts, these
results say what happens when it does, and `try_finalize` says what happens
afterwards.

Negative controls, three. Counting the unset votes instead of the set ones, the
proof of the count does not close. Choosing the justified checkpoint with the
other comparison, the reduction of the iteration fails. And claiming that at the
exact threshold nothing is justified, the case without supermajority fails.

The four results on adding and counting depend only on Lean's three axioms. The
two on the iteration, on the same ten as the loop body.

**What was not here, and where it is now.** The iterations where the vote does
not count and a statement about the whole function are under **The whole of
`process_attestations`**. The exact ones for `poner_si_falta` and `sin`, under
**`poner_si_falta` and `sin`, exact**. That of `process_block_header`, under
**What `process_block_header` does, exactly**. What is still missing: this says
what the code does, and that it is what the spec asks for is still by
reading.

### The cost shortcuts do not change what is computed

Two of the rewrites were quadratic in the number of pending roots, and each
now has a shortcut. The measurements are under **What it costs you**. Here is what
it takes to trust the shortcut: that it gives the same as the long way
round.

**Building the vote map.** `construir_mapa_de_votos` used to search the map
for each root of the state before putting it in. It now checks first whether
the roots come in strictly increasing order, and if they do it appends them
without searching. The earlier code was left untouched under the name
`construir_mapa_buscando`.

```lean
theorem ATA.construir_mapa_directo_es_buscando (st : tipos.State) (vc : Std.Usize)
    (hnd : st.justifications_roots.items.val.Nodup) :
    stf.construir_mapa_directo st vc = stf.construir_mapa_buscando st vc
```

It is an equality between programs: with no repeated roots, appending without
searching and searching before putting are the same computation. The shortcut
is taken only when the roots are in order, and in order they do not repeat.
What runs when they do not come in order is under **The vote map without the
quadratic case**.

**Writing it back.** `serialize_justifications` used to search the map for
each sorted root in order to lay out its votes. Now `posiciones_de` finds where
each one is in a single pass: it first tries one position, which moves forward
on every hit, and only on a miss does it search end to end.
`ATA.posiciones_de_es_posicion` says that, with no repeated roots in the map,
it returns for each root the same as `posicion`. That the map of
`process_attestations` does not repeat them is under **The bound on roots comes from an invariant**.

| Result | What it says |
|---|---|
| `ATA.poner_es_agregar` | if the root is not in the map, `poner` and `agregar` are the same program |
| `ATA.construir_mapa_directo_es_buscando` | with no repeated pending roots, building the map without searching is the same program as building it by searching |
| `ATA.posiciones_de_es_posicion` | with no repeated roots in the map, `posiciones_de` returns for each root what `posicion` returns |

**The searches that now stop early needed no new statements.** The ones there
were about `posicion` and `hay_slot_justificable` — if it finds a position the
root is there, if it finds none the root is absent, and it answers `true`
exactly when there is a justifiable slot in the range — are proved again over
the code that stops early, word for word. The same goes for those of
`serialize_justifications`: which bits it writes, and that it does not depend
on the order of the map.

**How, because it can be reused.** The two loops that build the map have the
same state and differ in one call. Two loops are the same program if their
bodies agree on the states that satisfy an invariant, the invariant is
preserved, and something decreases on every iteration
(`ATA.loop_igual_bajo_invariante`). The invariant is that the roots in the map
are the ones already traversed.

**What it depends on.** That increasing order means no repeats comes from the
lexicographic order of the bytes: the same modelling claim as the sort.

**What is not there.** None of this is about time: that the shortcut is faster
is measured, not proved. `hay_raiz_cero` and `primer_bit_fuera_de_rango`
changed too, and for them there is still only that they do not panic: that
they find the same as before is backed by the tests and the executed
comparison. `contar_datos_distintos` changed too, and what it returns is
under **How many distinct data the block carries**. And when the roots of
the state do not come in order another path runs, which has its own
section: **The vote map without the quadratic case**.

Controls, six, on the Rust and not on the proofs. We seeded six differences
in the new code, one at a time, and ran the comparison against your crate: it
detects all six. Among them, accepting equal adjacent roots as if they were in
order, always taking the path without the search, and not searching when the
hint misses. They are in
[`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md). And
two on the proofs: without the hypothesis that the roots do not repeat, in
both equalities exactly that one is left open.

The three results depend only on Lean's three axioms.

### On a reachable state the fast path is taken

This answers what was left of the second finding of the review, the cost, in
the part that can be proved.

`construir_mapa_de_votos` picks its path by looking at the state's pending
roots. If they come in strict order, it builds the map in one pass. If not, it
takes another, which when this was written was searching for each root before
putting it, at quadratic cost. What was missing is when each one runs.

```lean
theorem camino_rapido_alcanzable (st : tipos.State) (vc : Std.Usize)
    (halc : GEN.Alcanzable st) :
    stf.construir_mapa_de_votos st vc = stf.construir_mapa_directo st vc
```

| Result | What it says |
|---|---|
| `RAP.camino_rapido_alcanzable` | **on every state reachable from genesis the one-pass path is taken** |
| `RAP.camino_lento_no_alcanzable` | if the one-pass path is not taken, the state is not reachable |
| `RAP.camino_rapido` | with the pending roots in order and with no repeats, building the map is the one-pass version |
| `RAP.raices_en_orden_exacta` | the function that picks the path answers yes exactly when each root is less than the next |

It says which path runs, not how long it takes. Cost is not modelled in Lean,
and the timings still come from the measurements against your crate. What is
proved is that this function's other paths are confined to states the
transition never writes, such as a malformed checkpoint-sync anchor.

Negative controls, six. Without asking that the roots not repeat, or without
asking that they be in order, the fast path does not go through. With the
order reversed, the relation between consecutive roots does not go through.
Saying that on a reachable state the searching path is taken does not go
through. And the function that picks does not answer yes with roots in
non-strict order.

`raices_en_orden_exacta` and `camino_rapido` depend only on Lean's three
axioms; the other two, on fifteen.

**What is not there.** The same for the insertion sort and for the search for
positions when serializing: they do not have two paths, but a cost that
depends on the input. The unordered case stopped being quadratic after this:
it is under **The vote map without the quadratic case**.

### `poner_si_falta` and `sin`, exact

These are the two vote-map operations an iteration of the loop uses when the
vote counts: find or create the target's entry, and remove it when it gets
justified. There were bounds, absence of panics and that they do not repeat
roots. What they do was missing.

| Result | What it says |
|---|---|
| `MVX.poner_si_falta_exacta` | if the root was already there, the map does not change and the position returned is one where it is; if it was not, the root and its vote list go at the end and the position returned is the last |
| `MVX.sin_exacta` | the roots other than the removed one stay, in the same order, each with its vote list; and the removed one does not stay |
| `MVX.ne_h256_exacta` | a tool: the translated inequality of `H256` is inequality |

`sin` is the same loop as `filtrado` with another condition, and the proof is
the one under **What `try_finalize` does, exactly** with another criterion.

Negative controls, two. Saying the new position is one past the last,
`poner_si_falta_exacta` does not close. And claiming the removed root stays,
neither does `sin_exacta`.

All three depend only on Lean's three axioms.

**What is not there.** In `sin_exacta` the roots that stay are given by
position, not as a filter of the list.

### What `process_block_header` does, exactly

For the header there was that it does not go backwards, that it preserves the
invariants and that it does not panic. When it accepts, which error it rejects
with and which state it leaves were missing.

**When it accepts.** With `pr` the root of the state's last header, exactly
when the block meets seven conditions:

```lean
def HeaderAcepta (state : tipos.State) (block : tipos.Block) (pr : tipos.H256) : Prop :=
  block.slot = state.slot ∧
  state.latest_block_header.slot.val < block.slot.val ∧
  state.validators.items.val.length ≠ 0 ∧
  block.proposer_index.val = block.slot.val % state.validators.items.val.length ∧
  block.parent_root = pr ∧
  state.historical_block_hashes.items.val.length +
    (block.slot.val - state.latest_block_header.slot.val) ≤ 262144 ∧
  VentanaEntra state block
```

The last one comes from the patch: `VentanaEntra` says that `extend_to_slot` up
to the slot before the block's returns `Ok`. Before, that case was a panic.

`HDR.process_block_header_acepta_iff` says it in both directions: if it
accepts, the block meets them; if the block meets them, it accepts.

**What it leaves when it accepts** (`HDR.process_block_header_deja`). The new
header, with the slot, the proposer and the parent root the block carries, the
body root and `state_root` zeroed. The two checkpoints with the parent root and
slot 0, if the parent was the genesis header; otherwise as they were. The
history with the parent root appended and one zero per skipped slot. The window
extended up to the slot before the block's. And nothing else.

**Which error it rejects with** (`HDR.process_block_header_exacta`). In the
order it checks:

| If | Error | State |
|---|---|---|
| the block's slot is not the state's | `SlotMismatch` | untouched |
| the previous header is not from a lower slot | `ParentSlotIsNewer` | untouched |
| there are no validators | `NoValidators` | untouched |
| the proposer is not `slot % validators` | `InvalidProposer`, with the expected one and the one found | untouched |
| the parent root is not that of the previous header | `InvalidParent`, with both roots | untouched |
| the history plus the slot gap exceeds 262,144 | `SlotGapTooLarge` | untouched |
| the window of justified slots does not fit | `JustifiedSlotOutOfRange` | untouched |

**A rejected header leaves the state as it was, always**
(`HDR.process_block_header_rechaza`). Your review had pointed out the exception
there was: the genesis anchoring happened before the `SlotGapTooLarge` check.
The patch moved it to the end, and the theorem no longer carries it.

It asks for 64-bit `usize`, because of the two conversions between `u64` and
`usize`. The hash comes in as what it returns: the statements name the root of
the previous header and that of the body, and say nothing about them.

Negative controls, two. Without the proposer condition, "if the block meets
them, it accepts" does not close: the `InvalidProposer` branch is left open.
And before the patch, claiming that a rejection always leaves the state as it
was failed exactly in the `SlotGapTooLarge` branch; with the patch, it closes.

The four results depend on the same six axioms as the `def`.

**What is not there.** The window that is left is given as what
`extend_to_slot` returns, not bit by bit: that is under **The justified-slots window**.
And this says what the code does: that the seven conditions are the spec's is by
reading.

### The whole of `process_attestations`

**The vote** says what an iteration of the loop does when the vote
counts. The other iterations and a statement about the whole function were
missing.

**Every iteration is one of eight.** Each is an equality on the loop
body:

| Iteration | What it does | Result |
|---|---|---|
| no attestations remain | the loop returns what it had | `CMP.vuelta_fin` |
| an error was already recorded | nothing | `CMP.vuelta_ya_fallo` |
| the vote does not count | nothing | `CMP.vuelta_voto_descartado` |
| `is_valid_vote` returns an error | records it, and nothing else changes | `CMP.vuelta_voto_invalida` |
| the vote counts and carries no participants | records `EmptyAggregationBits` | `CMP.vuelta_bits_vacios` |
| the vote counts and carries an out-of-range bit | records `AggregationBitsOutOfBounds`, with the first one | `CMP.vuelta_bit_fuera` |
| the vote counts, no supermajority | adds the votes | `VOT.vuelta_sin_supermayoria` |
| the vote counts, with supermajority | justifies and tries to finalize | `VOT.vuelta_con_supermayoria` |

**The first error stops it.** `CMP.lazo_tras_error`: once an error is recorded,
the rest of the loop touches nothing, however many attestations remain. It is
what makes the state of a rejected block be the one left by the attestations
before the failing one, no more and no less.

**The whole function** (`CMP.process_attestations_exacta`). Before looking at
a vote there are four rejections, each with its exact condition and with the
state untouched:

| If | Error |
|---|---|
| the block's distinct data are more than 8 | `TooManyAttestationData`, with the count |
| there are no validators | `NoValidators` |
| the flat vote list is not `roots × validators` long | `JustificationVotesLengthMismatch`, with both lengths |
| there is a zero pending root | `ZeroHashInJustificationRoots` |

Then the loop runs. If it recorded an error, the function returns that error
and the state is the loop's, with no serialization. If not, it serializes, and
what it writes is under **The serialization, exactly**. `CMP.hay_raiz_cero_exacta` is the
fourth condition: `hay_raiz_cero` answers `true` exactly when the zero root is
among the pending ones.

Negative controls, three. Claiming that a dropped vote records an error, the
equality for that iteration does not close. Without the recorded error,
`lazo_tras_error` does not hold: the iteration can change the state. And with
`hay_raiz_cero` answering the other way round, its proof fails at both exits.

The seven on the loop depend on the same ten axioms as the body;
`hay_raiz_cero_exacta`, on Lean's three; and the whole function, on the
thirteen of `process_attestations`.

**What is not here, and where it is.** The loop comes into this statement as
what it returns; what it returns, attestation by attestation, is under **The
attestation loop, attestation by attestation**. The number of distinct data
and the map the loop starts from come in as what `contar_datos_distintos` and
`construir_mapa_de_votos` return; what they are is in the two sections that
follow this one.

### How many distinct data the block carries

**The whole of `process_attestations`** says the block is rejected with
`TooManyAttestationData` when what `contar_datos_distintos` returns exceeds 8.
What that number is was missing.

```lean
theorem contar_datos_cualquiera (atts) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c)
    (l : List tipos.AttestationData) (hl : l.Nodup)
    (hm : ∀ d, d ∈ l ↔ d ∈ datosDe atts) : c.val = l.length
```

`datosDe atts` is the `data` of the block's attestations, in order.

| Result | What it says |
|---|---|
| `DAT.contar_datos_exacta` | there is a list without repeats holding exactly the data of the block's attestations, and what the function returns is its length |
| `DAT.contar_datos_cualquiera` | and it is the length of any list without repeats holding exactly those data: the number of distinct data, however it is counted |
| `DAT.dato_visto_exacta` | the search among the data already seen answers `true` exactly when the datum is there |
| `DAT.dato_es_exacta` | a tool: the comparison with the datum at one position |
| `DAT.attdata_eq_iff` | a tool: the translated equality of `AttestationData` is equality |

The loop carries the list of the data already seen. The invariant says it has
no repeats and that its elements are those of the attestations visited so
far. The second result follows from the first because two lists without
repeats and with the same elements are permutations of each other. Since
4 Dec the function counts through two paths, and the statement holds for
both: **Counting the distinct data of a rejected block**.

Read together with `CMP.process_attestations_exacta`, the first rejection is
now stated on the list: `TooManyAttestationData` comes out exactly when the
block carries more than eight distinct data. It is not written as a separate
theorem; these are two results read together.

Negative controls, three. With the search answering the other way round, its
proof fails at both exits. Without asking that the list have no repeats,
`contar_datos_cualquiera` does not close. And claiming the seen ones are as
many as the attestations — counting with repeats — the loop does not close.

All five depend only on Lean's three axioms.

**What is not there.** The number is given as the length of a list without
repeats, not through a counting function. And that the function always
returns is another result, `NP6.contar_datos_devuelve`.

### What is in the vote map built from the state

`process_attestations` starts by building the vote map from two lists of the
state: the pending roots and the flat list of votes. About
`construir_mapa_de_votos` there was that it does not repeat roots, that it
meets the bound and that appending without searching is the same program as
searching (**The cost shortcuts do not change what is computed**). What is
inside was missing.

```lean
def segmento (bits : List Bool) (i vc : ℕ) : List Bool :=
  (List.range vc).map (fun j => decide (bits[i * vc + j]? = some true))
```

It is the stretch of root `i`: `vc` bits of the flat list starting at
`i * vc`. A place that does not exist counts as `false`.

| Result | What it says |
|---|---|
| `SEG.construir_mapa_exacta` | if the state's pending roots are in order and do not repeat, the map has those roots, in the state's order, and as votes, in the same order, the stretch of each |
| `SEG.construir_mapa_votos` | the same entry by entry: the votes at position `k` are stretch `k` |
| `SEG.construir_mapa_alcanzable` | in every state reachable from genesis the two hypotheses are not needed: there the pending roots are in order and do not repeat |
| `SEG.votos_del_segmento_exacta` | the votes read for root `i` are its stretch |

It is proved on the path that appends without searching, with an invariant
giving the map's two lists after `i` roots. With the roots in order and not
repeating, that is the path `construir_mapa_de_votos` takes. Without asking
for the order, a statement that names no positions holds, under **The vote map
without the quadratic case**.

Negative controls, three. With the stretch shifted by one place, the read
does not close. Without the hypothesis that the roots do not repeat,
`construir_mapa_exacta` does not close: there is no way over to the path that
appends without searching. And claiming the roots end up in reverse order,
the loop does not close.

Three depend only on Lean's three axioms. `construir_mapa_alcanzable` depends
on all fifteen, because it uses the invariant of the pending roots over the
reachable states.

**What is not there.** The case with repeated pending roots: there the last
occurrence wins, as in the original's `collect`, and that is not stated. No
state reachable from genesis has them repeated. That building the map and
serializing it back returns the state one started from is in the section that
follows.

### Building the map and serializing it back leaves the state as it was

**The serialization, exactly** says what `serialize_justifications` writes
from the map, and the previous section, what map comes out of the state.
Putting one after the other was missing.

```lean
theorem ida_y_vuelta (st st' : tipos.State) (vc : Std.Usize) (m : mapa.MapaVotos)
    (hm : stf.construir_mapa_de_votos st vc = ok m)
    (hs : stf.serialize_justifications st m vc = ok st')
    (hnd : st.justifications_roots.items.val.Nodup)
    (hord : RaicesOrdenadas st)
    (hlen : st.justifications_validators.bits.val.length =
              st.justifications_roots.items.val.length * vc.val) :
    st' = st
```

| Result | What it says |
|---|---|
| `IDA.ida_y_vuelta` | with the pending roots in order and not repeating, and the flat list of votes of the matching length, serializing the freshly built map returns the same state |
| `IDA.ida_y_vuelta_alcanzable` | in a state reachable from genesis the two hypotheses about the roots are not needed; the one about the length remains |
| `IDA.sin_attestations_no_cambia` | **in every reachable state, a block with no attestations leaves `process_attestations` with the state unchanged**, accepted or rejected |
| `IDA.alcanzable_orden` | in every reachable state the pending roots are in order |
| `IDA.state_transition_conserva_orden` | the transition preserves that order, accepting or rejecting |

The order is a new invariant. It follows the mold of the one about roots not
repeating (**The bound on roots comes from an invariant**) and is easier: what
the serialization writes is in order whatever the map, and nothing else
touches the pending roots.

For the roots: the ones that remain are a permutation of the ones there were
and both lists are in order, so they are the same list. For the bits: place
`j` is `i * vc + k`, stretch `i` carries the votes of root `i`, and those
votes are stretch `i` of the list one started from.

`sin_attestations_no_cambia` is the first statement giving the final state of
`process_attestations` from the list of attestations, and only for the empty
list. It asks nothing about the length of the flat list: the function's third
guard checks it.

Negative controls, four. Without asking that the roots be in order, the round
trip does not close. Without the length of the flat list, neither. Without
asking that the block come empty, the loop does not reduce. And claiming the
serialization writes in decreasing order, its lemma does not close.

`ida_y_vuelta` depends on the seven axioms of `serialize_justifications`. The
other four, on all fifteen.

**What is not there.** That the flat list measures `roots × validators` in
every reachable state: it is not proved as an invariant. With the roots out
of order or repeated the round trip does not hold, because the serialization
sorts them. For a block with attestations, what there is is in the section
that follows.

### The attestation loop, attestation by attestation

**The whole of `process_attestations`** describes the function, but the loop
came in as what it returns. And each iteration was stated in terms of what the
calls inside it returned. A statement about the whole loop that names no call
was missing: it is the missing step toward what your review asks for as a
specification of the final state.

**One attestation is one `Paso`.** `Paso` relates what the loop carries before
and after one attestation: the state, the vote map and the recorded error. It
has eight cases, and the conditions of each are written over lists and
numbers, with no `RustM`:

| Case | When | What it leaves |
|---|---|---|
| `ya_fallo` | an error was already recorded | everything as it was |
| `descartado` | the vote does not count and does not invalidate the block | everything as it was |
| `invalida` | the source or the target falls outside the window | records `JustifiedSlotOutOfRange` |
| `sin_participantes` | the vote counts and carries no set bit | records `EmptyAggregationBits` |
| `bit_fuera` | the vote counts and carries a set bit that is not a validator's | records `AggregationBitsOutOfBounds`, with the first one |
| `suma` | the vote counts and with it two thirds are not reached | the target's votes, with the participants added |
| `justifica` | two thirds are reached and nothing is finalized | in addition: the new justified checkpoint, the target's bit set in the window, and the target's root out of the map |
| `finaliza` | two thirds are reached and there is no justifiable slot between source and target | in addition: the source finalized, the window shifted, and the roots left behind out of the map |

"The vote counts" is `VotoCuenta`, the five guards of **What three functions
return, exactly**.

**The loop is one `Paso` per attestation.** `Corre` chains one `Paso` for each
attestation of the block, in order.

```lean
theorem process_attestations_acepta_es_correr (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    ∃ vc j0 rts stL jL,
      vc.val = state.validators.items.val.length ∧
      stf.construir_mapa_de_votos state vc = ok j0 ∧
      stf.construir_root_to_slot state = ok rts ∧
      Corre atts vc rts (state, j0, none) atts.items.val.length (stL, jL, none) ∧
      stf.serialize_justifications stL jL vc = ok st'
```

An accepted block leaves the state that comes out of three stretches, and
there is now an exact description of all three: building the map (**What is
in the vote map built from the state**), running the attestations (`Corre`)
and serializing (**The serialization, exactly**).

| Result | What it says |
|---|---|
| `ESP.process_attestations_acepta_es_correr` | if the function accepts the block, the state it leaves is that of building the map, running the attestations one by one with none recording an error, and serializing |
| `ESP.lazo_corre` | what the loop returns is what `Corre` leaves |
| `ESP.vuelta_es_paso` | every iteration of the loop with an attestation ahead is a `Paso` |
| `ESP.bit_del_target` | with a vote that counts, `set_justified` sets exactly the target's bit |
| `ESP.votos_vacios_exacta` | `votos_vacios` returns `n` votes set to `false` |
| `ESP.bits_en_uno_exacta` | `bits_en_uno_en` returns the number of set bits of the attestation |
| `ESP.primer_bit_exacta` | `primer_bit_fuera_de_rango` returns the first set bit from a position on, or nothing if there is none |

How. Each iteration is split into cases with what was already there: the
calls at the start always return, and what they return decides which of the
equalities under **The vote** and **The whole of `process_attestations`**
applies. In the case of the vote that counts, that the later calls returned
follows from the iteration having returned. Each result is carried to its
exact statement. The loop, by induction on what is left of the range. It asks
for a 64-bit `usize`, like the statements about `is_valid_vote`.

Negative controls, seven. With the empty votes set to `true`, counting the
unset bits, or asking that the first set bit not be set either, the three
small pieces do not close. With the target's bit shifted by one place, neither
does its lemma. Claiming the new justified checkpoint is always the target, or
that adding leaves the votes as before, `vuelta_es_paso` does not close. And
taking the bits of the next attestation, the loop does not close.

The three small pieces depend only on Lean's three axioms; `bit_del_target`,
too; `vuelta_es_paso` and `lazo_corre`, on the ten of the loop body;
and the one about the accepted block, on the thirteen of
`process_attestations`.

**What is not there.** This says what state an accepted block leaves, on this
crate's model. It is not yet the refinement you ask for. That `Paso`
determines a single result is in the section that follows. What is missing, in order:

- The map as a dictionary is under **The vote map, as a dictionary**, and
  which roots survive a finalization without the `HashMap`, under **Which
  roots survive a finalization, without the `HashMap`**.
- That `Paso` is what leanSpec asks for is by reading.
- The other half: that a block valid according to the spec is accepted.

### What one attestation leaves is determined

The previous section describes the loop with a relation, `Paso`. A relation
may admit several results for the same input, and then "the specified state"
would not be a state. Here it is proved that it admits only one.

```lean
theorem acepta_deja (h64 : UScalarTy.Usize.numBits = 64) (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st')) :
    Deja state atts st' ∧ ∀ st'', Deja state atts st'' → st'' = st'
```

`Deja state atts st'` puts the three stretches of an accepted block —
building the map, running the attestations, serializing — into one
description.

| Result | What it says |
|---|---|
| `UNI.paso_unico` | two `Paso` from the same place, with the same attestation, reach the same place |
| `UNI.corre_unico` | the same for the whole loop |
| `UNI.deja_unico` | at most one state satisfies `Deja` |
| `UNI.acepta_deja` | if `process_attestations` accepts the block, the state it leaves satisfies `Deja`, and is the only one that does |
| `ESP.poner_si_falta_primera` | when the root was already there, the position `poner_si_falta` returns is the first one where it is |

How. Each piece of a `Paso` determines what it leaves, and two different cases
cannot both hold: the conditions of one negate those of the other.

**The previous section had to be corrected.** `Paso` said the target's entry
sits at "a position where the root is", which is what **`poner_si_falta` and
`sin`, exact** proved. With a repeated root in the map that admits two
answers, and the relation did not determine the result. The map does not
repeat roots, but a statement that depends on that without saying so is
badly written. Now `Paso` asks for the first position, and
`poner_si_falta_primera` proves it is the one the code returns.

Negative controls, five. With "a position where it is" instead of the first,
the entry does not come out unique. Without asking that two maps have the
same number of entries, it is not enough that the votes at each position
agree. Starting from two different states, `Deja` does not give the same
result. Asking that the returned position not hold the root either, the
search does not close. And if adding and justifying overlap at the edge of two
thirds, `paso_unico` does not close.

`poner_si_falta_primera` depends only on Lean's three axioms; `paso_unico`
and `corre_unico`, on six; `deja_unico`, on ten; and `acepta_deja`, on the
thirteen of `process_attestations`.

**What is not there.** `Deja` still names three calls. For
`construir_mapa_de_votos` and `serialize_justifications` there is an exact
description; for `construir_root_to_slot`, there is not. It does not say the
block is accepted: it says what state it leaves if it is. The map as a
dictionary is in the section that follows.

### The vote map, as a dictionary

The three descriptions of the vote map — where it comes from, what each
attestation does to it, what is written from it — spoke of this crate's two
parallel lists: roots and vote lists, by position. The spec speaks of a
dictionary. Here the same is said over the dictionary.

`dic m k` is the votes of root `k` in map `m`, or nothing if it is not there.

**Each operation, over the dictionary.**

| Operation | What it does to the dictionary | Result |
|---|---|---|
| a vote that counts | the target is left with the votes it had, or `vc` set to `false` if it had no entry, and the participants added; the other roots, as they were | `DIC.dic_voto` |
| justifying | the target's root goes out; the others stay | `DIC.dic_sacada` |
| finalizing | the roots satisfying `Queda` stay, with what they had | `DIC.dic_finalizado` |

**The loop, over the dictionary.** `PasoD` is `Paso` with the map as a
dictionary: the same eight cases, and the map shows up only as "the votes of
such a root". A simplification comes out that the lists hid: on justifying,
the dictionary left is the earlier one without the target's root. The added
votes only count for deciding whether two thirds are reached.

**The two ends.**

```lean
def EscribeD (stL : tipos.State) (D : Dic) (vc : ℕ) (st' : tipos.State) : Prop :=
  st' = { stL with justifications_roots := st'.justifications_roots,
                   justifications_validators := st'.justifications_validators } ∧
  st'.justifications_roots.items.val.Pairwise ORD.MenorIgual ∧
  st'.justifications_roots.items.val.Nodup ∧
  (∀ r, r ∈ st'.justifications_roots.items.val ↔ D r ≠ none) ∧
  st'.justifications_validators.bits.val.length =
    st'.justifications_roots.items.val.length * vc ∧
  ∀ i r v, st'.justifications_roots.items.val[i]? = some r → D r = some v →
    ∀ k, k < vc →
      st'.justifications_validators.bits.val[i * vc + k]? =
        some (decide (v[k]? = some true))
```

| Result | What it says |
|---|---|
| `DIC.acepta_deja_dic` | **an accepted block, end to end over the dictionary**: where it starts, `CorreD`, and `EscribeD`; it asks that the pending roots do not repeat |
| `DIC.acepta_deja_dic_alcanzable` | the same in every state reachable from genesis, without that hypothesis |
| `DIC.dic_inicial` | the dictionary the loop starts from has each pending root with its stretch of the flat list, and nothing else |
| `DIC.serializa_dic` | what is written satisfies `EscribeD`: the roots that have an entry, in order and not repeating, and for each one a stretch with its votes |
| `DIC.paso_a_dic` | every `Paso` over the map is a `PasoD` over its dictionary, and leaves a well-formed map |
| `DIC.corre_a_dic` | the same for the whole loop |

How. With the roots not repeating, the votes of a root are those at the
position where it is. Removing a root and finalizing are the same case:
keeping a list of positions. Two invariants are carried along `Paso`: that the
map does not repeat roots and has one vote list per root, and that no list
exceeds `vc` votes, which is what the serialization needs.

Negative controls, five. Without asking that the roots not repeat, "the votes
at the position where it is" does not close. Claiming the removed root stays,
or that a new entry is born with the votes set to `true`, neither. Without the
bound on votes the serialization does not close. And if on justifying the
target's root stayed in the dictionary, the step from `Paso` to `PasoD` does
not close.

`dic_voto`, `dic_sacada` and `dic_inicial` depend only on Lean's three axioms;
`dic_finalizado`, `paso_a_dic` and `corre_a_dic`, on six; `serializa_dic`, on
seven; `acepta_deja_dic`, on the thirteen of `process_attestations`; and the
one about reachable states, on all fifteen.

**What is not there.** `Queda` is still stated here with the `root_to_slot`
`HashMap`; without it, it is in the section that follows. `PasoD` is not proved functional on its own: `Paso` is, and `PasoD`
is obtained from it. And that `PasoD` is what leanSpec asks for is still by
reading; what changes is that the two things being read now speak of the same.

### Which roots survive a finalization, without the `HashMap`

Which roots stay in the vote map after finalizing was stated with `Queda`: a
query to the `root_to_slot` `HashMap`. It was the only thing in the
description of the loop that named a call. Here it is stated over the state's
history.

```lean
def QuedaPura (st : tipos.State) (fs : ℕ) (root : tipos.H256) : Prop :=
  ∃ s, st.latest_finalized.slot.val < s ∧ fs < s ∧
    st.historical_block_hashes.items.val[s]? = some root

theorem queda_pura (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (rts : MapaSlots) (h : stf.construir_root_to_slot st = ok rts)
    (fs : Std.U64) (root : tipos.H256) :
    Queda rts fs root ↔ QuedaPura st fs.val root
```

The root stays if it appears in the history at a slot after the finalized
slot of the state the map was built from, and after the slot being finalized.

| Result | What it says |
|---|---|
| `RTS.queda_pura` | `Queda`, stated over the state's history |
| `RTS.construir_rts_exacta` | **what the map built by `construir_root_to_slot` holds**: for each root, the last slot after the finalized one where it appears in the history; and nothing if it does not appear |
| `RTS.hm_buscar_exacta` | the `HashMap`'s `get`, exact: the value of the first pair with that key |
| `RTS.hm_poner_exacta` | the `HashMap`'s `insert`, exact: the key is left with the new value and the others with what they had |
| `RTS.acepta_deja_puro` | the accepted block of **The vote map, as a dictionary**, naming no call |
| `RTS.acepta_deja_puro_alcanzable` | the same in every state reachable from genesis |

How. The loop visits the slots in increasing order, and the invariant says,
for each root, what the map holds after the slots visited. Since slots grow,
the one already there is always smaller than the new one: the code's "keep the
old one" branch is never taken, and is closed by contradiction.

Negative controls, four. Claiming that inserting also leaves the inserted key
as it was, or that the query reads the list backwards, the two about the
`HashMap` do not close. Without asking that the slot be after the finalized
one, `queda_pura` does not close. And with the first slot instead of the
last, the loop does not close.

`hm_buscar_exacta` and `hm_poner_exacta` depend only on Lean's three axioms;
`construir_rts_exacta` and `queda_pura`, on six; `acepta_deja_puro`, on the
thirteen of `process_attestations`; and the one about reachable states, on
all fifteen.

**What is not there.** The `HashMap` still appears in the statement as a
witness: what is known about it is the one property that is used. And all of
this is over the model of the `HashMap` as a list of pairs, which is a
hand-written assumption: that Rust's `HashMap` behaves that way is not
proved. It asks for a 64-bit `usize`.

### An accepted block, specified with no data structures

This answers the first finding of the review: the gap between what is proved
and the production Rust, and the request for an abstract interface for maps
with a proved refinement. It answers it as far as can be done from here, and
it is worth saying first where that limit is.

The review names three levels. Between them there are two links, and this
section adds a third.

| Link | What it rests on |
|---|---|
| production Rust ↔ adapted Rust | on the executed comparison (`mini-stf-diferencial`): the same states and blocks through both implementations. It is evidence, not proof |
| adapted Rust ↔ definitions in Lean | on hax, Charon and Aeneas. It is not proved inside Lean; it is trust in the tools |
| definitions in Lean ↔ abstract specification | on proof: it is what follows |

The first link cannot be closed by a theorem of ours: the production code is
not in Lean. Four of its functions do not translate, and that is why they
were rewritten. What can be done is to leave a specification that depends on
no data structure, and prove that it determines the result. Then any
implementation that meets it, with the production `HashMap` or with anything
else, leaves the same state as the adapted crate.

```lean
def DejaA (state : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize) (st' : tipos.State) : Prop :=
  ∃ (vc : Std.Usize) (D0 DL : Dic) (stL : tipos.State),
    vc.val = state.validators.items.val.length ∧
    (∀ i r, state.justifications_roots.items.val[i]? = some r →
       D0 r = some (SEG.segmento state.justifications_validators.bits.val i vc.val)) ∧
    (∀ r, r ∉ state.justifications_roots.items.val → D0 r = none) ∧
    CorreA state atts vc (state, D0, none) atts.items.val.length (stL, DL, none) ∧
    EscribeD stL DL vc.val st'

theorem acepta_dejaA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (h : stf.process_attestations state atts = ok (.Ok (), st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    DejaA state atts st' ∧ ∀ st'', DejaA state atts st'' → st'' = st'
```

`DejaA` names neither the crate's vote map nor the standard library's
`HashMap`. The vote map is a function from roots to votes. `CorreA` is the
attestation loop said that way, and which roots survive a finalization is
said over the state's history.

| Result | What it says |
|---|---|
| `ABS.acepta_dejaA` | **the crate meets the specification, and the specification leaves a single state** |
| `ABS.acepta_dejaA_alcanzable` | the same on every reachable state, with no hypothesis on the roots |
| `ABS.dejaA_unico` | **the specification determines the state: at most one meets it** |
| `ABS.pasoA_unico` | what one attestation leaves is determined |
| `ABS.correA_unico` | what the loop leaves is determined |
| `ABS.escribeD_unico` | given the dictionary the loop ends with, what gets written is a single thing |
| `ABS.pasoD_a_abstracto` | the description that still had a `HashMap` as a witness meets the one that does not |

The four uniqueness results depend only on Lean's three axioms: they do not
go through any declaration of the `HashMap`.

Negative controls, six. With another dictionary, what gets written is not
the same. With other participation bits, the step does not leave the same.
Running one more attestation, the loop does not leave the same. With another
list of attestations, the specification does not give the same state.
Without asking that the pending roots not repeat, or without the property
that replaces the `HashMap`, the proofs do not go through.

**Rejection, too.** The above specifies the accepted block. `HaceA` specifies
the whole function: everything it can return and the state it leaves,
accepting or rejecting.

```lean
theorem process_attestations_haceA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (h : stf.process_attestations state atts = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    HaceA state atts res st' ∧
    ∀ res'' st'', HaceA state atts res'' st'' → res'' = res ∧ st'' = st'
```

`HaceA` has five branches, in the order the function checks. Four are the
rejections before the loop, each with its exact condition and its error, and
they leave the state as it was. The fifth is the loop: if an attestation
records an error, that error is returned with the state as it was at that
point; if none does, the state is written. The number of distinct data in the
block is said as the length of any list with no repeats holding those data.

| Result | What it says |
|---|---|
| `ABS.process_attestations_haceA` | **the crate meets the whole specification, and the specification leaves a single result and a single state** |
| `ABS.process_attestations_haceA_alcanzable` | the same on every reachable state |
| `ABS.cumple_haceA` | the crate meets the specification, accepting or rejecting |
| `ABS.haceA_unico` | the specification determines the result and the state |

Any other implementation that meets it accepts and rejects the same, with the
same error, and leaves the same state, also when it rejects halfway.
`haceA_unico` depends only on Lean's three axioms.

Negative controls, five. Saying the state left is always the one before does
not go through: a rejection inside the loop leaves the state modified. With
another list of attestations, the specification does not give the same.
Without asking that the pending roots not repeat, or saying the crate always
accepts, that it meets it does not go through. And uniqueness does not go
through if it is claimed with the state before.

**What is not there, and who it depends on.**

- That the production code meets `DejaA`. It would take that code in a form
  that can be translated.
- "For every hash". The STF's functions do not take the hash as an argument,
  so in Lean there is nothing to quantify over; here the hash is opaque and
  no theorem uses its value. Stating it asks for changing the Rust.
- The SSZ lists. The theorems speak of the lists inside, not of the
  representation; they say nothing about the real serialization and
  merkleization.
- The hand-written models of the standard library (`HashMap`, `isqrt`,
  `mem::take`, `bool::then`, the comparison of arrays). They are our
  definitions of what std does; that the real std behaves that way is not
  proved.
- A specification like this for the whole transition was not there when
  this section was written. Now it is, under **The whole transition,
  specified with no data structures**.

### The bridge against the Lean model of the spec

Everything above says what the code does. That this is what leanSpec asks for
was by reading. Here the comparison against a formal object begins: the Lean
model of leanSpec maintained by NyxFoundation,
[`formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec), the
same one as the catalog of propositions.

**How it comes in.** As a dependency of the Lean project, pinned to commit
`ba72845`, the one your review cites. It is imported as is: neither copied
nor touched. That project has no dependencies, and although it declares Lean
4.29.1 it builds unchanged with this package's 4.31.0. It has no license, and
that is why none of its code is in this repository: `regenerar.sh` fetches it.
The bridge theorems live in a separate file, `teoremas/ContraLeanSpec.lean`.

**The first stretch.** `aSlot` and `aRaiz` take a slot and a root of this
crate to the model's.

```lean
theorem consulta_modelo (bits : List Bool) (f t : Std.U64) :
    LeanSpec.Forks.Lstar.JustifiedSlots.isSlotJustified bits.toArray (aSlot f) (aSlot t) =
      if t.val ≤ f.val then .ok true
      else match bits[t.val - f.val - 1]? with
        | some b => .ok b
        | none => .error (.justifiedSlotOutOfRange (aSlot f) (aSlot t))
```

| Result | What it says |
|---|---|
| `MOD.consulta_modelo` | the model's query to the window of justified slots, over the same list of bits the crate holds |
| `MOD.indice_modelo` | the index of a slot in that window is, in the model, the same number the crate uses |
| `MOD.justificado_modelo` | the model's query answers `true` exactly when the slot is `Justificado` |
| `MOD.sin_justificar_modelo` | it answers `false` exactly when it is `SinJustificar` |
| `MOD.fuera_modelo` | and it errors exactly when it is `FueraDeLaVentana` |
| `MOD.aRaiz_inj` | distinct roots of the crate are distinct in the model |
| `MOD.aRaiz_beq` | the model's equality of roots is the crate's |

`Justificado`, `SinJustificar` and `FueraDeLaVentana` are the conditions of
**What three functions return, exactly**: they decide the first two guards of
`is_valid_vote`. With this, those two guards of the code and the model's
answer the same over the same state.

Negative controls, three. With the index shifted by one place, the query does
not close. Claiming it answers `false` when the slot is justified, neither.
And with a translation of roots that drops bits, it cannot be proved that
distinct roots stay distinct.

All seven depend only on Lean's axioms: `indice_modelo` and `consulta_modelo`
on two, the other five on the three.

**The second stretch: the five guards.** The other three guards of
`is_valid_vote`, and all five against the model's `processAttestation`.

```lean
theorem voto_cuenta_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (d : tipos.AttestationData) (acc) (hist) (att) (vc) (rootSlot)
    (hl : Enlazado st d acc hist att)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hc : VotoCuenta st d) :
    LeanSpec.Forks.Lstar.State.processAttestation vc hist rootSlot acc att =
      cola vc rootSlot acc att
```

`Enlazado` says the model's accumulator, its history and its attestation
speak of the same state and the same vote as the crate. `cola` is the end of
`processAttestation`: what the model does with a vote that has passed the
guards.

| Result | What it says |
|---|---|
| `MOD.voto_cuenta_modelo` | with `VotoCuenta`, the model passes the five guards and goes on with what it would do with that vote |
| `MOD.voto_descartado_modelo` | if the crate discards the vote, the model leaves the accumulator as it was |
| `MOD.voto_invalida_modelo` | if the vote invalidates the block for the crate, the model rejects it too |
| `MOD.coincide_modelo` | the model's `liesOnChain` answers `true` exactly when the vote matches the history |
| `MOD.regla_modelo` | the model's justifiability rule is the crate's, below `2^62` |
| `MOD.aRaiz_zero` | the crate's zero root is the model's |

**Two hypotheses, and one of them is a real difference.** A 64-bit `usize`:
the crate reads the history with the slot converted to `usize`. And the
distance between the target and the finalized slot below `2^62`: from there
up the crate does not accept pronic numbers, because `4·δ + 1` overflows, and
the model does. It is the difference **What three functions return, exactly**
already told; here it shows up as the hypothesis without which the model's
rule and the crate's do not agree.

Negative controls, three more. Without the `2^62` bound, `regla_modelo` does
not close. Reading the history one place further on, neither does the match.
And without asking that the vote not invalidate the block, it cannot be
concluded that the model discards it.

These six depend only on Lean's axioms: `regla_modelo` on two, the others on
the three.

**The third stretch: from the vote that counts to two thirds.** What the model
does with a vote that has passed the guards, up to deciding whether two
thirds are reached, against three of the eight cases of `PasoD`.

```lean
def Rep (D : Dic) (js : List (LeanSpec.Root × Array Bool)) : Prop :=
  (js.map (·.1)).Nodup ∧
  (∀ p ∈ js, ∃ r v, p = (aRaiz r, List.toArray v) ∧ D r = some v) ∧
  (∀ r v, D r = some v → (aRaiz r, List.toArray v) ∈ js)
```

`Rep D js` says the model's list of pairs represents our dictionary: it does
not repeat roots, each pair is an entry, and each entry is there.

| Result | What it says |
|---|---|
| `MOD.paso_suma_modelo` | in the `suma` case, the model accepts the vote, touches nothing but its dictionary, and that dictionary goes on to represent ours after the vote |
| `MOD.paso_sin_participantes_modelo` | in the `sin_participantes` case, the model rejects the block |
| `MOD.paso_bit_fuera_modelo` | in the `bit_fuera` case, the model rejects the block |
| `MOD.rep_buscar` | querying the model's dictionary is querying ours |
| `MOD.rep_insertar` | putting an entry in the model's is changing that root in ours |
| `MOD.sumar_modelo` | adding the participants, in the model, is `agregar` |
| `MOD.contar_modelo` | the model's vote count is the number of votes set to `true` |

Negative controls, four more. Claiming that adding leaves the votes as they
were, or that inserting does not change the dictionary, they do not close.
With the two-thirds threshold reversed, the `suma` case does not close. And
with the error of the `sin_participantes` case put in the `bit_fuera` one,
neither.

These seven depend only on Lean's axioms: `contar_modelo` on two, the others
on the three.

**The fourth stretch: justifying without finalizing, and the tie.** The
`justifica` case of `PasoD`: two thirds are reached, the target is justified
and its root goes out of the dictionary.

```lean
def Acum (st : tipos.State) (D : Dic) (acc : LeanSpec.Forks.Lstar.State.JFAcc) : Prop :=
  acc.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  acc.latestFinalized = aCheckpoint st.latest_finalized ∧
  acc.latestJustified = aCheckpoint st.latest_justified ∧
  Rep D acc.justifications
```

`Acum st D acc` says the model's accumulator corresponds to the crate's state
and dictionary.

| Result | What it says |
|---|---|
| `MOD.paso_justifica_modelo` | in the `justifica` case, the model accepts the vote and leaves an accumulator corresponding to the state and dictionary the crate leaves, **if there is no slot tie** |
| `MOD.justificar_modelo` | the same, over the model's `applyJustification` |
| `MOD.sin_empate` | if the current justified checkpoint is marked as justified, a vote that counts cannot have its target at that same slot |
| `MOD.sin_justificable_modelo` | the model's "no justifiable slot between source and target" is what the crate says, below `2^62` |
| `MOD.rep_borrar` | removing a root from the model's dictionary is removing it from ours |

**The tie was a real difference, and the patch closed it.** The model keeps the
target only if its slot is greater than the current justified one's. Your code
also kept it with both slots equal, and that is why the statement carries the
hypothesis that there is no tie. Now the two comparisons are the same and the
hypothesis should no longer be needed; it is still written because we did not
redo the statement without it. On a reachable state it costs nothing: there is
no tie there, which is **On a reachable state there is no slot tie**, further
down.

Negative controls, four more, from before the patch. Without the tie hypothesis,
`justificar_modelo` did not close, and it failed exactly at the case of equal
slots. Without the `2^62` bound the finalization condition does not close.
Claiming that removing a root does not change the dictionary, neither. And
without asking that the current justified checkpoint be marked, the tie cannot
be excluded.

These five depend only on Lean's axioms: `sin_justificable_modelo` on two, the
others on the three.

**The fifth stretch: finalizing, and the eight cases together.** The
`finaliza` case was the last one. With it, one attestation is covered whole.

```lean
theorem paso_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (h : PasoD rts vc d bits (st, D, none) (st', D', f'))
    (acc) (att) (rootSlot)
    (hacc : Acum st D acc) (hd : att.data = aDatos d)
    (hb : att.aggregationBits = bits.toArray)
    (hrs : Raices rootSlot rts)
    (hcota : d.target.slot.val - st.latest_finalized.slot.val < 2 ^ 62)
    (hj : JB.JustBien st) :
    (f' = none → ∃ acc', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .ok acc' ∧
        Acum st' D' acc') ∧
    (∀ e, f' = some e → ∃ e', LeanSpec.Forks.Lstar.State.processAttestation vc.val
        (aHist st.historical_block_hashes.items.val) rootSlot acc att = .error e')
```

If the crate's step records no error, the model's `processAttestation`
accepts and leaves an accumulator corresponding to what the crate leaves. If
it records an error, the model rejects.

| Result | What it says |
|---|---|
| `MOD.paso_modelo` | **one attestation, in the crate and in the model: the eight cases of `PasoD`** |
| `MOD.paso_finaliza_modelo` | in the `finaliza` case, the model leaves the source finalized, the window shifted and the dictionary filtered, as the crate does |
| `MOD.finalizar_modelo` | the same, over the model's `applyJustification` |
| `MOD.queda_modelo` | the criterion by which the model keeps a root after finalizing is `QuedaPura`: it appears in the history after the initial state's finalized slot and the slot being finalized |
| `MOD.rootToSlot_exacta` | the model's `rootToSlot` gives the last slot from a position on where the root appears in the history, or nothing |
| `MOD.rep_filtrar` | keeping the entries of the model's dictionary that satisfy a criterion is keeping those of ours |

`paso_modelo` carries three hypotheses. A 64-bit `usize`. The distance from
the target to the finalized slot below `2^62`. And `JB.JustBien`, which
excludes the tie and holds on every reachable state. `Raices` says the model's
`rootSlot` function and the crate's root-to-slot map decide the same;
`queda_modelo` and **Which roots survive a finalization, without the
`HashMap`** give it.

Negative controls, four more. Without the tie hypothesis finalizing does not
close. Without asking that the slot be after the initial state's finalized
one, `queda_modelo` does not close. Claiming that filtering does not change
the dictionary, neither. And without `JustBien`, `paso_modelo` does not close.

`rootToSlot_exacta`, `queda_modelo` and `rep_filtrar` depend only on Lean's
three axioms; the other three, on six.

**The sixth stretch: the whole loop.** `paso_modelo` compares one attestation.
`corre_modelo` chains it over all of the block's, against the model's
`foldlM`.

```lean
theorem corre_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (h : Corre atts vc rts s0 n s) (acc0) (rootSlot)
    (hn : n ≤ atts.items.val.length) (hf0 : s0.2.2 = none)
    (hb0 : Bien s0.2.1) (hacc : Acum s0.1 (dic s0.2.1) acc0)
    (hrs : Raices rootSlot rts) (hj : JB.JustBien s0.1)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62) :
    s.1.historical_block_hashes = s0.1.historical_block_hashes ∧
    Bien s.2.1 ∧ JB.JustBien s.1 ∧
    (s.2.2 = none → ∃ acc,
       ((aAtts atts).take n).foldlM
         (LeanSpec.Forks.Lstar.State.processAttestation vc.val
           (aHist s0.1.historical_block_hashes.items.val) rootSlot) acc0 = .ok acc ∧
       Acum s.1 (dic s.2.1) acc) ∧
    (∀ e, s.2.2 = some e → ∃ e', ... = .error e')
```

Running the first `n` attestations in the crate and folding the model's
`processAttestation` over the same ones give the same. If the crate recorded
no error, the model accepts and its accumulator corresponds to the crate's
state and dictionary. If it recorded an error, the model rejects.

| Result | What it says |
|---|---|
| `MOD.corre_modelo` | **the crate's attestation loop and the model's `foldlM` give the same** |
| `MOD.att_en` | what the crate reads from attestation `i`, its data and its participation bits, is what the model's one holds |
| `MOD.paso_historial` | one attestation does not touch the history of hashes; the model uses a single one for the whole loop |

The `2^62` hypothesis gets simpler here: it is enough to ask that the slots of
the block's targets be below `2^62`, because the distance to the finalized
slot does not exceed the slot. With an error already recorded the crate does
nothing, and the model's `foldlM` had already stopped: both stop alike.

Negative controls, four more. Without the bound on the targets, or without
`JustBien`, the loop does not close. Taking the bits of the next attestation,
neither does what the crate reads. And claiming that after an error the fold
goes on with the attestation, the lemma about stopping does not close.

`att_en` depends only on Lean's three axioms; the other two, on six.

**The seventh stretch: the first end.** What the model does before the loop:
four guards, and building the accumulator it starts from.

```lean
def Corresponde (st : tipos.State) (s : LeanSpec.Forks.Lstar.State) : Prop :=
  s.validators.size = st.validators.items.val.length ∧
  s.historicalBlockHashes = aHist st.historical_block_hashes.items.val ∧
  s.justifiedSlots = st.justified_slots.bits.val.toArray ∧
  s.latestJustified = aCheckpoint st.latest_justified ∧
  s.latestFinalized = aCheckpoint st.latest_finalized ∧
  s.justificationsRoots = aHist st.justifications_roots.items.val ∧
  s.justificationsValidators = st.justifications_validators.bits.val.toArray
```

`Corresponde` says the model's state corresponds to the crate's in what
`process_attestations` looks at.

| Result | What it says |
|---|---|
| `MOD.arranque_modelo` | **if the crate passes its four guards before the loop, the model passes its own**, the accumulator it starts from corresponds to the crate's state and dictionary, and what it computes is folding the attestations from there and closing |
| `MOD.distintos_modelo` | the number of distinct data the model counts is the one the crate counts |
| `MOD.rep_inicial` | the dictionary the model starts from represents the one the crate builds from the state |
| `MOD.tramo_modelo` | the stretch of votes the model takes from the flat list for each root is the crate's |
| `MOD.aDatos_beq` | the model's equality of attestation data, over the translated data, is the crate's |

The model counts distinct data with `eraseDups`, and its attestation data only
has a derived boolean equality, without the properties the library's lemmas
use. They had to be proved for what comes out of the translation.

Negative controls, five more. Counting with repeats, the count does not
match. With the next root's stretch, neither. Without asking that the pending
roots not repeat, the initial dictionary does not represent ours. Without
asking that there be no zero root, or allowing nine distinct data, the model
does not pass its guards.

`arranque_modelo` depends on six axioms; the other four, only on Lean's three.

**The eighth stretch: the second end.** What the model does after the loop:
sorting the roots of its dictionary and packing the votes into the flat list.

```lean
theorem cierre_modelo (stL st' : tipos.State) (D : Dic) (vc : ℕ)
    (s : LeanSpec.Forks.Lstar.State) (acc : LeanSpec.Forks.Lstar.State.JFAcc)
    (hval : s.validators.size = stL.validators.items.val.length)
    (hhist : s.historicalBlockHashes = aHist stL.historical_block_hashes.items.val)
    (hacc : Acum stL D acc) (hesc : EscribeD stL D vc st')
    (hex : ∀ r v, D r = some v → v.length = vc) :
    Corresponde st' (cierre s acc)
```

`stL` and `D` are the state and the dictionary the crate leaves the loop with;
`st'` is what `serialize_justifications` writes.

| Result | What it says |
|---|---|
| `MOD.cierre_modelo` | **if the model's accumulator corresponds to the state and the dictionary the crate leaves the loop with, the state the model writes corresponds to the one the crate writes** |
| `MOD.lexLe_modelo` | the order the model sorts the roots by, over translated roots, is the order the crate sorts them by |
| `MOD.ordenadas_modelo` | the model's `mergeSort` over the roots of its dictionary gives the list of roots the crate writes |
| `MOD.empaquetar_modelo` | appending each root's votes in that order gives the flat list the crate writes |
| `MOD.exacto_inicial` | the map the crate builds from the state has, per root, exactly as many votes as validators |
| `MOD.corre_exacto` | the whole loop keeps that |
| `MOD.corre_validadores` | the loop does not touch the validators |

One sorting algorithm is not compared with the other. Both results are
sorted, have no repeats and have the same roots, and such a list is unique.
For that it had to be proved that the model's order is transitive, total and
antisymmetric over every root of the model, not only over the translated
ones.

The exact length of the vote lists is a new fact about the crate. Up to here
there was only the bound, which was enough to serialize. The model appends
the lists as they come, without padding, and with the bound alone the packing
does not match.

Negative controls, six more. With the order reversed, `lexLe_modelo` does not
go through. Without asking that the written roots not repeat, the sorting
does not match. With one vote too many per list, the initial length does not
go through. Saying the loop does not touch the window of justified slots,
instead of the validators, fails in the case that justifies. And with the
bound in place of the exact length neither the packing nor the closing goes
through.

`corre_exacto` and `corre_validadores` depend on six axioms; the other five,
only on Lean's three.

**The ninth stretch: the whole function.** It puts together the start, the
loop and the closing.

```lean
theorem process_attestations_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (res : core.result.Result Unit stf.Error)
    (hco : Corresponde st s)
    (hnd : st.justifications_roots.items.val.Nodup)
    (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (h : stf.process_attestations st atts = ok (res, st')) :
    (res = .Ok () → ∃ s',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s' ∧
       Corresponde st' s') ∧
    (∀ e, res = .Err e → ∃ e',
       LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .error e')
```

| Result | What it says |
|---|---|
| `MOD.process_attestations_modelo` | **over states that correspond, what the crate does with a block's attestations is what the model does**: if it accepts, the model accepts and the states left correspond; if it rejects, the model rejects |
| `MOD.acepta_modelo` | the first half alone |
| `MOD.rechaza_modelo` | the second half alone |
| `MOD.modelo_acepta` | **the way back**: if the model accepts and the crate returns, the crate accepts, and leaves a state corresponding to the model's |
| `MOD.process_attestations_modelo_alcanzable` | the same over a reachable state, where the two hypotheses on the state hold by themselves |

The rejection covers the five places where the crate can reject: its four
guards before the loop, each against the model's, and a vote inside the loop.

`modelo_acepta` is the step towards what the review asks for. It needed no
proof of its own: it follows from the two halves, because the crate cannot
reject something the model accepts.

Three hypotheses remain, all three known. A 64-bit `usize`. The block's
targets with slot below `2^62`: above that, the crate's justifiability rule
and the model's really differ. And two on the state —the pending roots do not
repeat, and the current justified checkpoint is marked in the window—, which
hold on every reachable state.

Negative controls, six more. Without any of the three hypotheses —the roots
not repeating, the justified one marked, the `2^62` bound— the proof does not
go through. Neither if the state left is said to correspond to the one
before, nor if on a rejection by the crate the model is said to accept, nor
if what the model accepts is another block.

The first four depend on thirteen axioms: Lean's three, six native ones and
four declarations. The one on the reachable state, on fifteen.

**The tenth stretch: what the model accepts, the crate accepts.** It puts the
previous stretch together with the no-panic theorem.

```lean
theorem modelo_acepta_crate_acepta_alcanzable (h64 : UScalarTy.Usize.numBits = 64)
    (st : tipos.State) (s s' : LeanSpec.Forks.Lstar.State)
    (atts : ssz.SszList tipos.AggregatedAttestation 4096#usize)
    (halc : GEN.Alcanzable st)
    (hco : Corresponde st s)
    (hatts : atts.items.val.length ≤ 4096)
    (hcota : ∀ d ∈ DAT.datosDe atts, d.target.slot.val < 2 ^ 62)
    (hm : LeanSpec.Forks.Lstar.State.processAttestations s (aAtts atts) = .ok s') :
    ∃ st', stf.process_attestations st atts = ok (.Ok (), st') ∧ Corresponde st' s'
```

| Result | What it says |
|---|---|
| `MOD.modelo_acepta_crate_acepta` | **if the model of the spec accepts a block's attestations, the crate accepts them, and leaves a state corresponding to the one the model leaves** |
| `MOD.acepta_sii_modelo` | **the crate accepts exactly what the model accepts** |
| `MOD.modelo_acepta_crate_acepta_alcanzable` | the first one over a reachable state, with no hypothesis on the state |
| `MOD.acepta_sii_modelo_alcanzable` | the second one over a reachable state |

It is the shape of the statement the review asks for —"if the block meets the
validity conditions of the spec, the transition accepts it and produces
exactly the specified state"—, for this function. The previous stretch asked
in addition that the crate return. Here that comes from the theorem saying
`process_attestations` always returns, under the state's invariants.

In the version over a reachable state three hypotheses remain: a 64-bit
`usize`, that the block not carry more than 4096 attestations, and that the
targets have slot below `2^62`.

Negative controls, six more. Without the bound of 4096 attestations or
without the window invariant, it cannot be claimed that the crate returns.
Without the hypothesis that the model accepts, or without the `2^62` bound,
it does not go through either. And it does not go through if the state left
is said to correspond to the model's state before, nor if the equivalence is
stated with the model looking at another block.

The first two depend on thirteen axioms; the two over a reachable state, on
fifteen.

**The eleventh stretch: the header.** The other half of `process_block`.

```lean
theorem header_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (h : stf.process_block_header st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.processBlockHeader s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s'
```

`CorrespondeH` is `Corresponde` plus what the header looks at: the state's
slot and the slot of the latest header. `aBloque` is the crate's block as a
block of the model.

| Result | What it says |
|---|---|
| `MOD.header_modelo` | **if the crate accepts the block's header, the model accepts it, and the states left correspond** |
| `MOD.extender_modelo` | extending the window of justified slots in the model is extending it in the crate |
| `MOD.anclado_checkpoints` | the anchoring of the two checkpoints on the first block is the same |

It goes one way only, and the other way is false. The model computes no hash,
so its header does not check that the parent root the block carries is the
root of the state's latest header; nor does it have the capacity limit of the
history. It accepts headers the crate rejects. What is proved is that the
crate is at least as strict as the model, and that when it accepts it leaves
the same.

There was one more difference between the code and the model, in the anchoring,
and the patch closed it. On the first block the crate changed the root of the
two checkpoints and left their slot; the model sets their slot to 0. Now they do
the same. The hypothesis `AnclaBien` — before the first block both were at slot
0, the condition the model calls `AnchorWF` — was what made them agree, and it
is still written in these statements although it is no longer used for that.

Negative controls, five more, from before the patch. Without `AnclaBien` neither
the anchoring nor the header went through. Neither if the state left is said to
correspond to the one before, if the window is extended with the two slots
swapped, or if extending it is said to leave it unchanged.

`header_modelo` depends on six axioms; `extender_modelo`, on five;
`anclado_checkpoints`, on Lean's three.

**The twelfth stretch: the whole transition.** It puts together
`process_slots`, the header and the attestations.

```lean
theorem transicion_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (hco : CorrespondeH st s) (hancla : AnclaBien st)
    (hnd : st.justifications_roots.items.val.Nodup) (hj : JB.JustBien st)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s'
```

| Result | What it says |
|---|---|
| `MOD.transicion_modelo` | **if the crate accepts the block, the model of the spec accepts it, and the states left correspond** |
| `MOD.transicion_modelo_alcanzable` | the same over a reachable state |
| `MOD.bloque_modelo` | the same for `process_block` |
| `MOD.slots_modelo` | `process_slots` against the model |
| `MOD.state_transition_acepta` | in the crate, an accepted transition is `process_slots`, the header and the attestations, each accepting, one after the other; the state-root check does not touch the state |
| `MOD.process_block_acepta` | the same for `process_block` |
| `MOD.atts_no_toca` | a block `process_attestations` accepts leaves the slot and the latest header as they were |

It is a refinement, in one direction. Everything the crate accepts is a valid
transition of the model, with the same result. The other direction is false,
for what the previous stretch says: the model accepts blocks the crate
rejects because of the parent root, the state root or the capacity of the
history.

The correspondence left at the end is the same one asked for at the start.
The statement can be applied block after block.

In the model `processSlots` only changes the slot. In the crate it also
stores the state root in the latest header, which the correspondence does not
look at.

Negative controls, seven more. Without `AnclaBien`, without the justified
one marked or without the `2^62` bound, the proof does not go through.
Neither if the state left is said to correspond to the one before; if
`process_slots` is said to leave the model as it was; if the decomposition is
claimed for a transition that may have rejected; or if the attestations are
said not to touch the justified checkpoint.

`slots_modelo` depends on Lean's three axioms; `atts_no_toca`, on thirteen;
the other five, on fifteen.

**The thirteenth stretch: `AnclaBien` on every reachable state.** It closes
the hypothesis the previous stretch was left with. It is a fact about the
crate alone.

```lean
theorem transicion_modelo_desde_genesis (h64 : UScalarTy.Usize.numBits = 64)
    (st st' : tipos.State) (s : LeanSpec.Forks.Lstar.State) (blk : tipos.Block)
    (halc : GEN.Alcanzable st)
    (hco : CorrespondeH st s)
    (hcota : ∀ d ∈ DAT.datosDe blk.body.attestations, d.target.slot.val < 2 ^ 62)
    (h : stf.state_transition st blk = ok (.Ok (), st')) :
    ∃ s', LeanSpec.Forks.Lstar.State.transition s (aBloque blk) = .ok s' ∧
      CorrespondeH st' s'
```

| Result | What it says |
|---|---|
| `MOD.transicion_modelo_desde_genesis` | **the whole transition against the model, over a reachable state, with no hypothesis on the state** |
| `MOD.alcanzable_ancla` | **on every reachable state, if the latest header is at slot 0, the two checkpoints are at slot 0** |
| `MOD.transicion_ancla` | a block's transition keeps that, whether it accepts the block or rejects it |
| `MOD.header_ancla` | the header keeps it, accepting or rejecting; and if it accepts, the latest header is left at a slot above 0 |
| `MOD.state_transition_hizo` | which state `state_transition` leaves, accepting or rejecting: the one from `process_slots`, or the one from `process_block` run afterwards |
| `MOD.process_block_hizo` | which state `process_block` leaves, accepting or rejecting: the header's, or the attestations' if the header accepted |

It is not immediate. The attestations, by themselves, do not keep the
condition: with the latest header at slot 0 they can justify a later slot.
Inside `process_block` they run after an accepted header, which leaves the
latest header at the block's slot, above 0; the attestations do not touch the
header, so the condition becomes vacuous. And a rejected header does not move
the checkpoints' slots.

In the version over a reachable state two hypotheses remain: a 64-bit
`usize`, and the block's targets with slot below `2^62`.

Negative controls, six more. Saying the header always leaves the latest
header at a slot above 0, also when it rejects, does not go through. Without
starting from `AnclaBien` the transition does not give it. Saying that on
every reachable state the two checkpoints are at slot 0, without the
condition on the header, does not go through. Neither if `process_block` is
said to leave either the state before or the attestations'; if
`state_transition` is said to always leave the state from `process_block`; or
if the final theorem is stated without asking that the state be reachable.

`header_ancla` depends on six axioms; the other five, on fifteen.

**The last stretch: from genesis.** The statement no longer starts from two
states that already correspond.

```lean
theorem desde_genesis_modelo (h64 : UScalarTy.Usize.numBits = 64)
    (t : Std.U64) (vs : alloc.vec.Vec tipos.Validator) (st0 st' : tipos.State)
    (vsm : LeanSpec.Forks.Lstar.Validators) (blks : List tipos.Block)
    (hvs : vsm.size = vs.val.length)
    (hg : tipos.State.from_genesis t vs = ok st0)
    (hac : Acepta st0 blks st')
    (hcota : ∀ blk ∈ blks, ∀ d ∈ DAT.datosDe blk.body.attestations,
      d.target.slot.val < 2 ^ 62) :
    ∃ s', (blks.map aBloque).foldlM LeanSpec.Forks.Lstar.State.transition
        (LeanSpec.Forks.Lstar.State.generateGenesis (UInt64.ofNat t.val) vsm) = .ok s' ∧
      CorrespondeH st' s'
```

`Acepta st blks st'` says the crate accepts the blocks of the list, one after
the other, and ends in `st'`.

| Result | What it says |
|---|---|
| `MOD.desde_genesis_modelo` | **every sequence of blocks the crate accepts from genesis, the model accepts from its own, and the final states correspond** |
| `MOD.secuencia_modelo` | the same from any reachable state |
| `MOD.genesis_modelo` | the crate's genesis corresponds to the model's |

In the first version of this stretch one hypothesis remained: that the root of
the checkpoint the crate starts with is the zero root. It is now proved, and
the statement above does not ask for it.

| Result | What it says |
|---|---|
| `GZ.genesis_raiz` | **in the genesis state, the justified and the finalized checkpoints have the zero root** |
| `GZ.checkpoint_default_cero` | the default checkpoint has the zero root and slot 0 |
| `GZ.h256_default_cero` | what `H256::default()` gives, translated, is `H256::ZERO` |

The description of the genesis the package had stated the slot and not the
root. The root comes from the default array of 32 bytes, which in the
translation the hax library builds by calling a closure 32 times. Evaluating
it does not terminate, and the specification the library ships for that
function does not finish applying either. What goes through is an induction on
the number of elements: with that closure, the helper function gives `n`
zeros, and it is used with `n` equal to 32 without unfolding it.

Negative controls, five more. Without the zero root or without asking for the same
number of validators, the genesis does not correspond. Without asking that
the starting state be reachable, the sequence does not go through. Neither
with the blocks in reverse order, nor saying the model's final state
corresponds to the genesis.

`genesis_modelo` depends on four axioms; the other two, on fifteen.

The bridge ends here. It answers finding 4 of the review as far as the model
reaches: for `process_attestations`, what the spec accepts the crate accepts;
for the whole transition, what the crate accepts is a transition of the spec.

**What is not there.** `Corresponde` and `CorrespondeH` speak of the fields the
functions look at, they are not an equality of whole states: the config, the
contents of the validators, and the roots and the proposer of the latest
header are left out. The model is the one in `formal-leanSpec`: that it is
faithful to the Python leanSpec is not proved here. The two were run on the
cases of the executed comparison and they agree, except when the input state
carries a repeated pending root. And the error the model rejects with is not
compared with the crate's: they are different types, and the model's does not
carry the index.

### On a reachable state there is no slot tie

The bridge carries a hypothesis in plain sight: that the target and the current
justified checkpoint do not have the same slot. Here it is proved that on a
state reachable from genesis they do not. Before the patch this was what said
that the difference from the spec could not show up there; with the strict
comparison the difference no longer exists in any state, and this stays as a
fact about the reachable ones.

```lean
def JustBien (st : tipos.State) : Prop :=
  Justificado st st.latest_justified.slot.val

theorem sin_empate_alcanzable (h64 : UScalarTy.Usize.numBits = 64) (st : tipos.State)
    (d : tipos.AttestationData) (ha : Alcanzable st) (hc : VotoCuenta st d) :
    st.latest_justified.slot.val ≠ d.target.slot.val
```

`JustBien` says the slot of the current justified checkpoint is marked as
justified: it does not exceed the finalized one, or its bit in the window is
set. A vote that counts has its target not justified, so it cannot be that
slot.

| Result | What it says |
|---|---|
| `JB.sin_empate_alcanzable` | **on a reachable state, a vote that counts does not have its target at the slot of the current justified checkpoint** |
| `JB.alcanzable_just` | `JustBien` holds on every state reachable from genesis |
| `JB.state_transition_conserva_just` | a block's transition preserves it, accepting or rejecting |
| `JB.paso_conserva` | one attestation preserves it, whatever the case of `Paso` |
| `JB.corre_conserva` | and so does the whole loop |

Why it is preserved. Justifying sets the target's bit, or leaves the old
justified checkpoint with its bit. Finalizing shifts the window, and the
justified checkpoint's place shifts with it. The header extends the window
without losing bits, and on anchoring it leaves both checkpoints at slot 0.
`process_slots` and the serialization touch none of this. The loop is reasoned
over `Paso`, which names no calls.

**`ST-7` from genesis** already said that on a reachable state the tie does
not change the justified checkpoint's root. This is more direct: there the tie
does not occur.

Negative controls, four. Without asking that the window be the same, the
invariant does not pass from one state to another. Without knowing which bit
was set, it is not preserved on justifying. Without having it before
finalizing, it does not come out after. And without asking that the vote
count, the tie cannot be excluded.

`paso_conserva` and `corre_conserva` depend on six axioms; the other three, on
all fifteen.

**What is not there.** Inside the loop the intermediate states are not
"reachable" in the sense of `Alcanzable`; for them the invariant comes from
`corre_conserva`. The bridge's other two hypotheses, the `2^62` one and the
64-bit `usize` one, remain hypotheses.

### The vote map without the quadratic case

This removes the last case that cost the square of the number of pending
roots. What still costs more than in your code is in **What it costs you**. A
state with its pending roots out of order cost the square: 38 seconds per
block with 65,536 roots. **On a reachable state the fast path is taken**
proves the transition never writes such a state, but one loaded from outside
can bring it in. Such a state now costs what sorting costs.

`construir_mapa_de_votos` has three paths:

| When | What it does |
|---|---|
| the pending roots come in strict order | it appends them in one pass, as before |
| they do not come in order | it merge-sorts the indices of the roots, checks that order, and builds the map walking them from smallest to largest |
| the check says no | it searches for each root before putting it, as before: this is the quadratic path, and it is proved not to happen |

On the second path each root is compared only with the last key of the map:
if it is larger it is appended, and if it is equal its votes are replaced
(`poner_al_final`). The keys end up in increasing order, so what comes after,
`posiciones_de` and the insertion sort of the serialization, does not pay the
square either.

**That the merge sort sorts is in the next section.** What is proved here is
the check that runs after it:

```lean
def OrdenBien (roots : List tipos.H256) (o : List Std.Usize) : Prop :=
  o.length = roots.length ∧
  (∀ k, k < roots.length → indiceDe o k < roots.length) ∧
  (∀ k1 k2, k1 < k2 → k2 < roots.length → indiceDe o k1 ≠ indiceDe o k2) ∧
  ∀ k, 1 ≤ k → k < roots.length → ∀ x y,
    roots[indiceDe o (k - 1)]? = some x → roots[indiceDe o k]? = some y →
    core.cmp.PartialOrd.lt.default tipos.H256.Insts.CoreCmpPartialOrdH256 y x = ok false

theorem orden_valido_total (roots : ssz.SszList tipos.H256 262144#usize)
    (orden : alloc.vec.Vec Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ stf.orden_valido roots orden
    ⦃ ⇓ r => ⌜ r = true → OrdenBien roots.items.val orden.val ⌝ ⦄
```

`OrdenBien` says the order names each index exactly once and walks the roots
without going down. The theorem holds for any `orden` vector, wherever it
comes from, so what follows does not depend on the sort being written
correctly. That it is, and that the check never answers no, is **The merge
sort sorts**.

```lean
theorem construir_mapa_entradas (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m)
    (hnd : st.justifications_roots.items.val.Nodup) :
    Entradas st vc.val m
```

`Entradas` says what is in the map without saying in what order: the keys do
not repeat, they are exactly the pending roots, and the votes of the root that
sits at place `i` in the state are stretch `i` of the flat list. It holds by
all three paths.

| Result | What it says |
|---|---|
| `SEG.construir_mapa_entradas` | **with the pending roots not repeating, by any of the three paths, the map has one entry per pending root, with its stretch, and nothing else** |
| `SEG.construir_mapa_desde_orden_exacta` | the same for the path that builds the map from an order, if the order satisfies `OrdenBien` |
| `NP6.orden_valido_total` | `orden_valido` does not panic, and if it answers yes the order satisfies `OrdenBien` |
| `NP6.ordenar_indices_total` | the merge sort does not panic and returns as many indices as there are roots |
| `NP6.construir_mapa_desde_orden_total` | building the map from an order with its indices in range does not panic |
| `MV.poner_al_final_formas_spec` | `poner_al_final` appends the entry at the end, with the map empty or the last key smaller, or leaves the keys as they were |
| `MV.construir_mapa_desde_orden_acotados_spec` | the map built from an order meets the bound on votes per root |
| `RZ.construir_mapa_desde_orden_buenas` | and it does not repeat keys, and all of them are pending roots |

**What changed in what was already there.** `ATA.construir_mapa_es_buscando`
said the function was always the searching program. That stopped being true
and it is gone: with the roots out of order the keys now end up in another
order. `SEG.construir_mapa_exacta` and `SEG.construir_mapa_votos`, which say
in what order they end up, now also ask that the roots come in order. The
statements about reachable states did not change. Neither did the ones that
rest on the map: that it does not repeat keys, that it meets the bound, that
building it does not panic, the initial dictionary and the bridge against the
model are proved again over the three paths, with the same statement.

On execution: the comparison against your crate passes as before, with the
cases of unordered and repeated roots the generator already had, and there is
a new test comparing the map of the second path with that of the third. With
the roots in decreasing order, 65,536 went from 38,593 ms to 20.7 ms, and
262,100 from 648,823 ms to 107 ms; your code takes 27.6 and 144 ms. And we
seeded two differences in the new code, one at a time: keeping the first
occurrence of a repeated root, and reading the votes of another stretch. The
comparison detects both.

Negative controls, eight. Had `orden_valido` not answered yes, `OrdenBien`
does not follow. With one index too many in what the sort returns, it does
not close. Saying that `poner_al_final` appends when the last key is not
smaller, it does not close. Loosening by one the range of the order's indices,
that the keys are pending roots does not follow. Without asking that the roots
not repeat, `Entradas` by the order path, `Entradas` by all three, and that
the checked order is strict do not follow. And without asking for the order,
`construir_mapa_exacta` does not follow.

The eight results depend only on Lean's three axioms.

**What is not there.** That the merge sort sorts is separate, in the next
section. Nothing about cost: that the second path is `n log n` comes from
reading the code and from measurement. And with repeated pending roots the
last occurrence wins, as in the original's `collect`: that has a statement
since 14 Dec, under **The vote map with repeated pending roots**.

### The merge sort sorts

This is what the previous section left unproved. With the pending roots out of
order, `construir_mapa_de_votos` sorts their indices, checks that order and,
should the check say no, would build the map by searching, which is the
quadratic path. It was proved that if the check says yes, the order is good.
Now it is proved that it always says yes:

```lean
theorem ordenar_indices_ordena (roots : ssz.SszList tipos.H256 262144#usize)
    (o : alloc.vec.Vec Std.Usize) (h : stf.ordenar_indices roots = ok o) :
    o.val.Pairwise (Antes roots.items.val) ∧
    (o.val.map (·.val)).Perm (List.range roots.items.val.length)

theorem orden_valido_de_ordenar (roots : ssz.SszList tipos.H256 262144#usize)
    (o : alloc.vec.Vec Std.Usize) (h : stf.ordenar_indices roots = ok o) :
    stf.orden_valido roots o = ok true
```

`Antes` is the order `orden_valido` demands: by root, and for equal roots by
index. The first theorem says that what the sort returns has every index, once
each, in that order. The second, that the check then answers yes. They ask
nothing of the roots: they hold with repeated roots too.

```lean
theorem construir_mapa_sin_buscar (st : tipos.State) (vc : Std.Usize) :
    stf.construir_mapa_de_votos st vc =
      (do
        let b ← stf.raices_en_orden st.justifications_roots
        if b then stf.construir_mapa_directo st vc
        else do
          let orden ← stf.ordenar_indices st.justifications_roots
          stf.construir_mapa_desde_orden st vc orden)
```

It is an equality between programs, with no hypotheses: building the vote map
is, on any state, the one-pass version or the one that walks the roots in the
order the sort gave. The searching path never runs. **On a reachable state the
fast path is taken** said that of the states the transition writes; this says
it of all of them, including one loaded from outside.

**How it is done.** The array of indices is seen as a list of blocks. At the
start each block holds one index. Each pass merges the blocks in pairs and
doubles the width, and when the width covers everything one block is left.
Two things are kept from one pass to the next: each block is sorted, and the
indices of a block are smaller than those of the blocks after it. The second
is what makes comparing roots enough: for equal roots the merge keeps the one
on the left, which has the smaller index. The merge of two stretches is
`List.merge`, from Lean's library, and it is proved that the translated
function `mezclar` computes exactly that.

| Result | What it says |
|---|---|
| `MZ.construir_mapa_sin_buscar` | **building the vote map is, on any state, the one-pass version or the one that builds from the order: the searching path never runs** |
| `MZ.orden_valido_de_ordenar` | **the check answers yes to what the sort returns, always** |
| `MZ.ordenar_indices_ordena` | what the merge sort returns has every index, once each, in order: by root, and for equal roots by index |
| `MZ.orden_valido_si` | to such an order `orden_valido` answers yes; `NP6.orden_valido_total` is the other direction: what holds when it answers yes |
| `MZ.pasada_exacta` | one pass merges the blocks in pairs |
| `MZ.mezclar_exacta` | `mezclar` appends to the output the merge of the two stretches, which is `List.merge` |
| `MZ.mezcla_ordenada` | the merge of two sorted stretches is sorted, if the indices of the first are smaller than those of the second |

**The code did not change**, except for a comment. The check and the searching
path are still written, and what is proved is that the path is not taken.
Removing them from the Rust would not change what runs, and the searching
version is also the reference of a theorem and of a test. The comparison
against your crate passes as before, and there are no new measurements because
what runs is the same as before.

Negative controls, eleven. Without asking that the indices of the first
stretch be smaller than those of the second, the sorted merge does not follow.
Without asking that the stretch fit in the array, `mezclar` is not the merge.
Without asking that the blocks have the width of the pass, the pass is not
merging them in pairs; and asking only that each block be sorted, without the
order between blocks, the pass does not keep them. With the order reversed,
what the sort returns does not close. Without the indices once each, or
without the order, the check does not answer yes; inside it, without asking
that they not repeat the loop that marks them does not go through, and asking
for the order only from the second pair the one that compares neighbours does
not. Saying that the check answers no, it does not close. And with the
searching path in place of the one that builds from the order, the equality
does not follow.

The seven results depend only on Lean's three axioms.

**What is not there.** Nothing about cost: that the remaining path is
`n log n` comes from reading the code and from measurement. What the map
holds when pending roots repeat was stated later, on 14 Dec: it is under
**The vote map with repeated pending roots**. The last occurrence wins, as
in the original's `collect`.

### The whole transition, specified with no data structures

**An accepted block, specified with no data structures** gave, for
`process_attestations`, a description of what it has to do that names neither
the vote map nor the `HashMap`. For the whole transition it was missing. Now
it is there, for the accepted block and for the rejected one:

```lean
theorem state_transition_transicionA (h64 : UScalarTy.Usize.numBits = 64)
    (state st' : tipos.State) (block : tipos.Block)
    (res : core.result.Result Unit stf.Error)
    (h : stf.state_transition state block = ok (res, st'))
    (hnd : state.justifications_roots.items.val.Nodup) :
    TransicionA state block res st' ∧
    ∀ res'' st'', TransicionA state block res'' st'' → res'' = res ∧ st'' = st'
```

`TransicionA` says everything `state_transition` can return and the state it
leaves. It follows the order in which the code checks. First, the slot of the
block against that of the state: if it is not in the future, it rejects and
the state does not change. Then the root stored in the latest header: the
hash of the state if the header did not have it, the one it had if it did.
Then the header, with its seven rejections and what it leaves when it accepts
(`HeaderHaceA`). Then the attestations, with the specification that was
already there (`ABS.HaceA`). And last, the state root the block carries
against the hash of the state that was left. For each rejection it says which
error comes out and how the state is left, which halfway through is no longer
the one before.

It names neither the vote map, nor the `HashMap`, nor any function of the
crate. It speaks of the fields of the state and of the block as lists, and of
the three hash functions, which in Lean are declared with no definition. For
that, the window of justified slots the header leaves had to be said as a
list; before, it was said by naming `extend_to_slot`:

```lean
def ventanaTras (w : List Bool) (f t : Nat) : List Bool :=
  if t ≤ f then w
  else w ++ List.replicate (max w.length (t - f) - w.length) false
```

`w` is the window, `f` the finalized slot and `t` the slot before the
block's. `extiende_pura` proves that `extend_to_slot` leaves exactly that when
it returns `Ok`. The new rejection, when the window does not fit, is also
stated without naming the function, with `NoCabe`: `extiende_no_cabe` and
`extiende_cabe` prove that it is there, and only there, that it gives an error.

The second half of the theorem is the one that works as a bridge: any other
implementation that meets `TransicionA` accepts and rejects the same blocks,
with the same error, and leaves the same state.
`state_transition_transicionA_alcanzable` says the same in every reachable
state, asking nothing of the roots.

| Result | What it says |
|---|---|
| `TRA.state_transition_transicionA` | **the whole transition meets its specification, accepting or rejecting, and the specification leaves a single result and a single state** |
| `TRA.state_transition_transicionA_alcanzable` | the same in every reachable state, with no hypothesis on the roots |
| `TRA.cumple_transicionA` | the whole transition meets the specification |
| `TRA.transicionA_unico` | the specification determines the result and the state |
| `TRA.state_transition_exacta` | what `state_transition` returns in terms of what it calls, in its four branches |
| `TRA.process_block_exacta` | what `process_block` returns in terms of what it calls, in its three branches |
| `TRA.headerHaceA_unico` | the specification of the header determines the result and the state |
| `TRA.header_haceA` | `process_block_header` meets its specification with the window said as a list |
| `TRA.extiende_pura` | the window `extend_to_slot` leaves is the input one with zeros at the end, up to the length needed |
| `TRA.extiende_no_cabe` | if the window does not fit, `extend_to_slot` gives `JustifiedSlotOutOfRange` and does not touch the list |
| `TRA.extiende_cabe` | if it fits, it returns `Ok` |

These are eleven results, built from the exact statements of `process_slots`,
of the header and of the attestations.

Negative controls, ten. With one bit less in the window, or without asking
for a 64-bit `usize`, `extiende_pura` does not follow. Saying that the header
always leaves the state from before does not follow, and neither does its
uniqueness with two different blocks. With the comparison of the state root
reversed, what `state_transition` returns does not close. Without asking that
the pending roots not repeat, or without a 64-bit `usize`, that the
transition meets the specification does not follow. Saying that a rejected
block leaves the state from before does not follow. And uniqueness does not
follow with two different blocks, nor claimed with the state from before.

The two uniqueness results depend only on Lean's three axioms.

**What is not there.** That the production code meets `TransicionA`: that
code is not in Lean, and what there is is the executed comparison. The
theorem is about what the function returns when it returns; that it returns
is under **The whole transition does not panic**. And the specification
follows the code branch by branch: it is not compared with the leanSpec
model, which is another result and only for the accepted block.

### Counting the distinct data of a rejected block

The review pointed out that `contar_datos_distintos` compared each datum
against all the earlier ones. In a valid block that no longer happened: the
distinct ones are at most eight. What was left was the block that is rejected
for carrying too many, because the error reports how many there are and all
of them have to be counted. Now the function has two paths:

```rust
fn contar_datos_distintos(attestations: &AggregatedAttestations) -> usize {
    if pasa_el_tope(attestations) {
        let orden = ordenar_datos(attestations);
        if orden_de_datos_valido(attestations, &orden) {
            contar_corridas(attestations, &orden)
        } else {
            contar_buscando(attestations)
        }
    } else {
        contar_buscando(attestations)
    }
}
```

`contar_buscando` is the loop from before. `pasa_el_tope` is that same loop,
which stops as soon as the distinct ones exceed eight. `ordenar_datos` sorts
the indices of the attestations by the content of the datum, with the same
merge sort used for the roots. `orden_de_datos_valido` checks that order and
`contar_corridas` counts the positions where the datum differs from the
previous one.

The statement is the one that was already there, word for word, proved again
on the new function:

```lean
theorem contar_datos_exacta (atts) (c : Std.Usize)
    (h : stf.contar_datos_distintos atts = ok c) :
    ∃ vistos : List tipos.AttestationData,
      vistos.Nodup ∧ (∀ d, d ∈ vistos ↔ d ∈ datosDe atts) ∧
      c.val = vistos.length
```

That is why nothing that leans on it changed: `contar_datos_cualquiera`, the
specification of `process_attestations`, that of the whole transition and
the bridge against the model are the same statements.

| Result | What it says |
|---|---|
| `DAT.contar_corridas_exacta` | **with an order that passed the check, counting runs is counting distinct data** |
| `DAT.corridas_nodup` | if each element comes after the previous one or is equal, the runs are the distinct elements |
| `DAT.datoAntes_estricto` | the order of the data is transitive and no datum comes before itself |
| `DAT.dato_antes_da` | if `dato_antes` answers yes, the first one comes before in that order |
| `DAT.contar_buscando_exacta` | the path that searches returns the number of distinct data: the statement from before, now about `contar_buscando` |
| `NP6.orden_de_datos_valido_total` | the check of the order of the data does not panic, and if it says yes, the indices are in range, every attestation appears, and each datum comes after the previous one or is equal |
| `NP6.ordenar_datos_total` | sorting the data does not panic and returns as many indices as there are attestations |
| `NP6.contar_corridas_total` | counting the runs does not panic |
| `NP6.pasa_el_tope_total` | asking whether the distinct data exceed eight does not panic |

That the sort sorts is not proved, and it does not need to be. What is used
of the order is what the check verifies; if the check said no, the count
goes through the path from before. A bug in the sort would cost time, not a
different number. The order of the data does not appear in any statement
either: it compares the slot, then the slots of `head`, `target` and
`source` and then their roots, and all that is used of it is that it is
transitive and that no datum comes before itself. With that, two equal data
cannot end up separated by a different one.

**The code changed**, so the comparison against your crate was run again:
twenty-nine tests, the same 16,009 transitions, no differences. There is a
new test in the crate, which compares the two paths on random data and
verifies that the check rejects a bad order. The measurement is under **What
it costs you**: the rejected block went from 14.5 ms to 8.0, against 7.8 for
your code.

Negative controls, nine. Claiming one distinct datum too many, the count
does not go through, and neither does the loop of runs. Without asking that
nothing comes before itself, or without the first pair in order, that the
runs are the distinct elements does not go through. With `dato_antes`
reversed it does not go through. Without asking for the tie in the
component-wise comparison, the order does not come out transitive. Without
the check, or with a check that does not ask for every attestation to
appear, counting runs does not give the number. And saying that the check
lets no two equal data through in a row does not go through.

All nine depend only on Lean's three axioms.

**What is not there.** How long it takes: it is a measurement, not a bound.
That `ordenar_datos` sorts. And with eight distinct data or fewer the path
from before runs, which compares each datum with the distinct ones already
seen.

### The vote map with repeated pending roots

This is what the review flagged under point 2 and, until 14 Dec, had no
statement. `SEG.construir_mapa_entradas` says what the map the STF builds
from the state holds, but asks that pending roots do not repeat. With a
repeated root the original keeps the votes of the last occurrence, because
it builds a `HashMap` with `.collect()`. That our Rust does the same was
covered by one test and by the executed comparison.

It is now a theorem, with no hypothesis on the state:

```lean
def EntradasUltima (st : tipos.State) (vc : ℕ) (m : mapa.MapaVotos) : Prop :=
  m.claves.val.Nodup ∧ m.claves.val.length = m.valores.val.length ∧
  (∀ r, r ∈ m.claves.val ↔ r ∈ st.justifications_roots.items.val) ∧
  ∀ (p i : ℕ) (r : tipos.H256), m.claves.val[p]? = some r →
    st.justifications_roots.items.val[i]? = some r →
    (∀ j, i < j → st.justifications_roots.items.val[j]? ≠ some r) →
    (m.valores.val[p]?).map (·.val) =
      some (segmento st.justifications_validators.bits.val i vc)

theorem construir_mapa_ultima (st : tipos.State) (vc : Std.Usize)
    (m : mapa.MapaVotos)
    (h : stf.construir_mapa_de_votos st vc = ok m) :
    EntradasUltima st vc.val m
```

In words: the map has no repeated keys; its keys are exactly the pending
roots of the state; and the votes of each root are the segment of the
position `i` such that no later position holds that root. With no repeated
roots the last occurrence is the only one, and the statement is the earlier
one (`REP.entradas_de_ultima`).

How it goes. With a repeated root `raices_en_orden` answers no, and by the
merge sort theorem the path that runs is the one that walks the roots in the
order that sort gave: by root and, for equal roots, by index. The occurrences
of one root end up together and the one with the highest index comes last.
`poner_al_final` replaces the votes of the last key when the incoming root is
that key, so the one with the highest index stays. It took stating exactly
what `poner_al_final` does (before, knowing which shapes the map can take
was enough) and a loop invariant that talks about the last iteration in
which each root showed up.

| Result | What it says |
|---|---|
| `REP.construir_mapa_ultima` | **in any state, the vote map has no repeated keys, its keys are the pending roots, and the votes of each root are the segment of its last occurrence** |
| `REP.construir_mapa_desde_orden_ultima` | the same for the path that walks the roots in a given order, if that order goes by root and, for equal roots, by index |
| `REP.entradas_de_ultima` | with no repeated roots, that statement is the earlier one (`SEG.Entradas`) |
| `REP.construir_mapa_desde_orden_loop_ultima` | the loop invariant: after each iteration, the votes of each key are those of the last iteration in which that root showed up |
| `REP.poner_al_final_exacta_spec` | what `poner_al_final` does, exactly: it appends the key if it is greater than the last one, replaces the votes if it is the last one, and otherwise touches nothing |

Negative controls, three. Claiming the first occurrence wins, it does not go
through. Claiming `poner_al_final` leaves the votes as they were when the
root is the last key, it does not go through. And without asking that, for
equal roots, the order goes by index, it does not go through: that is where
the stability of the sort is used.

All five depend only on Lean's three axioms.

**What is not there.** No reachable state has repeated pending roots, so
this theorem is about states the STF does not write: it says what the code
does if called with one. And it is about our Rust: that the original's
`.collect()` keeps the last occurrence comes from reading its code and from
what the executed comparison shows.

### What this is against the catalog, stated exactly

`ST-3` in
[`NyxFoundation/formal-leanSpec`](https://github.com/NyxFoundation/formal-leanSpec)
is stated over `State.transition` — the whole one-block transition — and bounds
both checkpoint slots at once (`State.checkpoint_monotone`).
`ST3.state_transition_no_retrocede` is that statement, about your
`state_transition` as the toolchain translates it. Two differences, so nobody
reads more into it than is there:

**It is about a different program.** The catalog proves the proposition of its
own Lean model of the spec. This proves it of the Rust in this crate, with the
stand-ins listed under **Honest limits**. Same proposition, different object: it
is not a proof of the catalog's theorem, and the catalog's is not a proof about
your code.

**It asks for `AnchorWF`, like the catalog.** The catalog's theorem carries the
hypothesis `AnchorWF s` — if the latest header is at slot 0, both checkpoints
are at slot 0 — because the genesis anchoring forces the checkpoints to slot 0,
which makes the bare statement false for adversarial states. Until the patch
your code assigned only the roots and the hypothesis was not needed. Now it
does the same as the spec, and ours carries it too: it is `EnGenesisEnCero`.
Checked against `formal-leanSpec` at `ba72845`.

**On an arbitrary state, our `ST-7` carries a hypothesis the catalog does not
have.** `State.checkpoint_forward` asks only that the latest header is not the
genesis one. `ST7.state_transition_adelante` asks for `hhist` as well. Before
the patch it was false without it, because of the slot tie. With the strict
comparison the difference is ours and not your code's: the statement without
`hhist` is not proved. On the reachable states there is no difference:
`G7.st7_alcanzable` asks for the same as the catalog. The spec's strict
comparison is in `Checkpoint.advance_to`, in `containers/checkpoint.py`, and in
`state_transition.py`, both under `src/lean_spec/spec/forks/lstar/`, read in
`leanSpec` at `0b7d33e`.

**`ST-4` is as in the catalog.** The catalog proves `justified_ge_finalized` by
induction over its reachable states. So do we:
`ST4.state_transition_justificado_ge_finalizado` is the step — if it holds
before a block, it holds after — and `GEN.st4_alcanzable` is the invariant over
the states reachable from `from_genesis`.

The count, proposition by proposition. The three columns say different things
and none stands in for another:

| Proposition | In Lean, over this crate | In every state reachable from genesis | Over the production code |
|---|---|---|---|
| `ST-1` | proved, as two statements, plus the exact state it leaves | asks nothing of the state | not transferred |
| `ST-2` | proved | asks nothing of the state | not transferred |
| `ST-3` | proved, over the whole transition, with the catalog's `AnchorWF` hypothesis | the hypothesis holds there | not transferred |
| `ST-4` | proved: the step and the invariant | proved | not transferred |
| `ST-5` | not stated: it is `rfl` for any Lean function | — | not proved: a Lean `def` being pure does not say the Rust is deterministic |
| `ST-6` | proved: it is half of `ST-3`, with the same hypothesis | the hypothesis holds there | not transferred |
| `ST-7` | proved with the hypothesis `hhist` | proved, from the first accepted block on | not transferred |

"Not transferred" means the same in every row: the theorem is about the adapted
copy, and between that copy and your code there are tests, a comparison by
reading and an executed comparison, not a proof.

The properties were not chosen because they looked provable. That catalog has
thirty-five propositions — seven about the state transition, the rest about
fork choice, SSZ, the validator, networking, storage and sync — and these are
the seven. The statements predate our work on them, which matters: picking your
own properties makes the exercise circular.

### The trust base

`#print axioms` on each result, with the output in `axiomas.txt`:

| Result | Total | Lean's | Native | Declarations |
|---|---|---|---|---|
| the two arithmetic ones | 3 | 3 | — | — |
| `bind_da_ok` | 1 | 1 | — | — |
| the two `try_finalize` ones | 10 | 3 | 3 | 4 |
| the loop theorem | 10 | 3 | 3 | 4 |
| `process_attestations`, justification and finality | 13 | 3 | 6 | 4 |
| `process_slots`, all three results | 3 | 3 | — | — |
| `process_block_header`, all three results | 6 | 3 | 2 | 1 |
| `process_block`, `state_transition` (`ST-3`) | 15 | 3 | 8 | 4 |
| equality on `H256` | 3 | 3 | — | — |
| `process_attestations` (`ST-7`) | 13 | 3 | 6 | 4 |
| `state_transition` (`ST-4`, `ST-6`, `ST-7`, header preservation) | 15 | 3 | 8 | 4 |
| the window: round trip | 3 | 3 | — | — |
| the window: `shift_window`, the composite | 5 | 3 | 1 | 1 |
| the window: `extend_to_slot`, both results | 5 | 3 | 1 | 1 |
| no panic: `is_slot_justified` | 3 | 3 | — | — |
| `set_justified`: always returns, when it accepts, when it rejects and after a valid vote | 3 | 3 | — | — |
| no panic: `shift_window`, the composite | 5 | 3 | 1 | 1 |
| no panic: `extend_to_slot` | 5 | 3 | 1 | 1 |
| `extend_to_slot`: if it gives an error it does not touch the list, and when it does, three results | 5 | 3 | 1 | 1 |
| the window after the header, all three results | 6 | 3 | 2 | 1 |
| the window invariant over `state_transition`, both | 15 | 3 | 8 | 4 |
| the slot bound in the header | 6 | 3 | 2 | 1 |
| both invariants together over `state_transition` | 15 | 3 | 8 | 4 |
| `shift_window` on the window of a state with the invariants | 5 | 3 | 1 | 1 |
| no panic: the five small functions of `stf.rs` | 3 | 3 | — | — |
| no panic: `process_slots` | 3 | 3 | — | — |
| no panic: `process_block_header` | 6 | 3 | 2 | 1 |
| `H256` comparison returns | 3 | 3 | — | — |
| no panic: `claves_ordenadas` | 3 | 3 | — | — |
| no panic: `serialize_justifications` | 7 | 3 | 3 | 1 |
| the vote map built from the state | 3 | 3 | — | — |
| the vote map along the attestation loop | 10 | 3 | 3 | 4 |
| `serialize_justifications` with the map from `process_attestations` | 13 | 3 | 6 | 4 |
| no panic: `filtrado` | 3 | 3 | — | — |
| no panic: `try_finalize`, both results | 10 | 3 | 3 | 4 |
| no panic: nine helpers of `process_attestations` | 3 | 3 | — | — |
| the three `HashMap` operations return | 6 | 3 | — | 3 |
| no panic: `construir_root_to_slot` | 6 | 3 | — | 3 |
| no panic: `process_attestations`, both results | 13 | 3 | 6 | 4 |
| no panic: `process_block` and `state_transition` | 15 | 3 | 8 | 4 |
| the validators and the hypotheses along `state_transition`, both | 15 | 3 | 8 | 4 |
| genesis, the three results | 4 | 3 | — | 1 |
| the reachable states, the three results | 15 | 3 | 8 | 4 |
| `ST-7` from genesis: the header leaves genesis | 6 | 3 | 2 | 1 |
| `ST-7` from genesis, the other four | 15 | 3 | 8 | 4 |
| the sort sorts: the comparison and `claves_ordenadas`, three results | 3 | 3 | — | — |
| the sort sorts: what `serialize_justifications` writes, two | 7 | 3 | 3 | 1 |
| equality on `H256` in both directions, and `poner_si_falta` does not repeat | 3 | 3 | — | — |
| the invariant on pending roots, the three results | 15 | 3 | 8 | 4 |
| no panic with that invariant: `process_attestations` | 13 | 3 | 6 | 4 |
| no panic with that invariant: the transition, the two results | 15 | 3 | 8 | 4 |
| `volcar_votos` from two maps with the same entries | 5 | 3 | 1 | 1 |
| `serialize_justifications` does not depend on the order, the two results | 7 | 3 | 3 | 1 |
| what `slot_is_justifiable_after`, `attestation_data_matches_chain` and `is_valid_vote` return, the eleven results | 3 | 3 | — | — |
| `hay_slot_justificable`, exact | 3 | 3 | — | — |
| the flag for "the root stays" | 6 | 3 | — | 3 |
| what `try_finalize` does, the four results | 10 | 3 | 3 | 4 |
| `process_slots`: what it leaves and that it is the spec's loop, the three results | 3 | 3 | — | — |
| reading a vote; counting and adding votes, the four results | 3 | 3 | — | — |
| what `serialize_justifications` writes | 7 | 3 | 3 | 1 |
| the loop iteration without and with supermajority | 10 | 3 | 3 | 4 |
| the cost shortcuts: `poner` is `agregar`, building the map without searching and the positions in one pass, the three results | 3 | 3 | — | — |
| `poner_si_falta` and `sin`, exact, and the inequality of `H256` | 3 | 3 | — | — |
| what `process_block_header` does, the four results | 6 | 3 | 2 | 1 |
| the six missing iterations of the attestation loop and the stop after the first error | 10 | 3 | 3 | 4 |
| `hay_raiz_cero`, exact | 3 | 3 | — | — |
| the whole of `process_attestations` | 13 | 3 | 6 | 4 |
| how many distinct data the block carries, the five results | 3 | 3 | — | — |
| what is in the vote map built from the state, three results | 3 | 3 | — | — |
| the same in every reachable state | 15 | 3 | 8 | 4 |
| the round trip of the vote map | 7 | 3 | 3 | 1 |
| the order of the pending roots as an invariant, the round trip in every reachable state and the block with no attestations, four results | 15 | 3 | 8 | 4 |
| the empty votes, the set bits and the first bit out of range, exact | 3 | 3 | — | — |
| `set_justified` sets the target's bit | 3 | 3 | — | — |
| one iteration of the loop is a `Paso`, and the whole loop | 10 | 3 | 3 | 4 |
| what state a block accepted by `process_attestations` leaves | 13 | 3 | 6 | 4 |
| the map's search returns the first position | 3 | 3 | — | — |
| one `Paso` and the whole loop determine what they leave | 6 | 3 | — | 3 |
| the description of the state an accepted block leaves is satisfied by at most one | 10 | 3 | 3 | 4 |
| an accepted block leaves the only state satisfying the description | 13 | 3 | 6 | 4 |
| the vote and removing a root over the dictionary, and the initial dictionary, three results | 3 | 3 | — | — |
| finalizing over the dictionary, and `Paso` and the loop as `PasoD`, three results | 6 | 3 | — | 3 |
| what is written, stated with the dictionary | 7 | 3 | 3 | 1 |
| an accepted block, over the dictionary | 13 | 3 | 6 | 4 |
| the same in every reachable state | 15 | 3 | 8 | 4 |
| the `HashMap`'s `get` and `insert`, exact | 3 | 3 | — | — |
| what the root-to-slot map holds, and which roots survive a finalization | 6 | 3 | — | 3 |
| an accepted block, naming no call | 13 | 3 | 6 | 4 |
| the same in every reachable state | 15 | 3 | 8 | 4 |
| one attestation and the loop preserve that the current justified checkpoint is marked | 6 | 3 | — | 3 |
| that invariant along the transition and on every reachable state, and that there is no tie there, three results | 15 | 3 | 8 | 4 |
| the bridge: the index and the query to the window, in the model | 2 | 2 | — | — |
| the bridge: the three answers of the query and the translation of roots, five results | 3 | 3 | — | — |
| the bridge: the justifiability rule, in the model | 2 | 2 | — | — |
| the bridge: the zero root, the match with the history and the five guards together, five results | 3 | 3 | — | — |
| the bridge: the vote count, in the model | 2 | 2 | — | — |
| the bridge: the sum, the dictionary and three cases of `PasoD`, six results | 3 | 3 | — | — |
| the bridge: the finalization condition, in the model | 2 | 2 | — | — |
| the bridge: removing a root, the tie and the `justifica` case, four results | 3 | 3 | — | — |
| the bridge: `rootToSlot`, the criterion for which roots stay and the filtering, three results | 3 | 3 | — | — |
| the bridge: the `finaliza` case and the eight cases together, three results | 6 | 3 | — | 3 |
| the bridge: what is read from each attestation | 3 | 3 | — | — |
| the bridge: the history does not change in the loop, and the whole loop | 6 | 3 | — | 3 |
| the bridge: the equality of data, the count of distinct ones and the initial dictionary, four results | 3 | 3 | — | — |
| the bridge: the model's start | 6 | 3 | — | 3 |
| the bridge: the order of the roots, the initial length, the packing and the closing, five results | 3 | 3 | — | — |
| the bridge: the exact length and the validators along the loop, two results | 6 | 3 | — | 3 |
| the bridge: the whole of `process_attestations` against the model, four results | 13 | 3 | 6 | 4 |
| the bridge: the same in every reachable state | 15 | 3 | 8 | 4 |
| the bridge: what the model accepts the crate accepts, and the equivalence | 13 | 3 | 6 | 4 |
| the bridge: those two in every reachable state | 15 | 3 | 8 | 4 |
| the bridge: extending the window, in the model | 5 | 3 | 1 | 1 |
| the bridge: the anchoring of the checkpoints | 3 | 3 | — | — |
| the bridge: the header against the model | 6 | 3 | 2 | 1 |
| the bridge: what an accepted transition is, in the crate, two results | 15 | 3 | 8 | 4 |
| the bridge: the attestations touch neither the slot nor the header | 13 | 3 | 6 | 4 |
| the bridge: `process_slots` against the model | 3 | 3 | — | — |
| the bridge: `process_block` and the whole transition against the model, three results | 15 | 3 | 8 | 4 |
| which state `process_block` and `state_transition` leave, accepting or rejecting, two results | 15 | 3 | 8 | 4 |
| the header keeps `AnclaBien` | 6 | 3 | 2 | 1 |
| `AnclaBien` along the transition and on every reachable state, and the transition against the model with no hypothesis on the state, three results | 15 | 3 | 8 | 4 |
| the bridge: the genesis | 4 | 3 | — | 1 |
| the bridge: a sequence of blocks, from a reachable state and from genesis, two results | 15 | 3 | 8 | 4 |
| the description with a `HashMap` as a witness meets the one that names no data structure | 6 | 3 | — | 3 |
| the specification with no data structures determines the state, four results | 3 | 3 | — | — |
| the crate meets that specification, and it is the only one | 13 | 3 | 6 | 4 |
| the same on every reachable state | 15 | 3 | 8 | 4 |
| when the one-pass path is picked, and that with roots in order it is taken, two results | 3 | 3 | — | — |
| on every reachable state the one-pass path is taken, two results | 15 | 3 | 8 | 4 |
| the default root and the default checkpoint, two results | 3 | 3 | — | — |
| in the genesis the checkpoints have the zero root | 4 | 3 | — | 1 |
| the whole specification, with rejection: the crate meets it, and it is the only one, two results | 13 | 3 | 6 | 4 |
| that specification determines the result and the state | 3 | 3 | — | — |
| the crate meets it and it is the only one, on every reachable state | 15 | 3 | 8 | 4 |
| the vote map without the quadratic case: the check of the order, the path that builds from an order and what is in the map by the three paths, the eight results | 3 | 3 | — | — |
| the merge sort sorts: the merge, the pass, the order it returns, the check answering yes and the map without the searching path, the seven results | 3 | 3 | — | — |
| the window `extend_to_slot` leaves, as a list, and the header with the window said that way, two results | 5 | 3 | 1 | 1 |
| the specification of the header and that of the whole transition determine the result and the state, two results | 3 | 3 | — | — |
| what `process_block` and `state_transition` return in terms of what they call, in every branch, two results | 15 | 3 | 8 | 4 |
| the whole transition meets its specification with no data structures, and it is the only one, also in every reachable state, three results | 15 | 3 | 8 | 4 |
| counting the distinct data by sorting: the sort, the check, the runs and the cap do not panic, four results | 3 | 3 | — | — |
| counting runs is counting distinct data, through both paths, five results | 3 | 3 | — | — |

Three categories, with three different weights.

**Lean's three** — `propext`, `Classical.choice`, `Quot.sound` — underpin any
classical proof and say nothing about this code.

**The native ones** are `_native.decide.ax_*`: facts the Lean kernel did not
check, computed by the compiler instead. Eight distinct ones appear across
the twelve functions. The whole-transition results depend on all eight; the
results about components depend on fewer, as the table shows.
They are not ours and not yours. Defining a function in Lean can require
proofs — a scalar literal carries a proof that it fits its type, indexing
carries a proof that the index is in range — and Aeneas generates those
obligations as it translates, then discharges the bound-related ones with
`native_decide`. Its tactic library is where that choice is made
(`Tactic/Simproc/BvSimprocs.lean`, `Tactic/Step/StepArraySpec.lean`), and no
flag turns it off. The names are prefixed with *your* functions because that is
where each appeared, not because anyone put it there.

They arrive with the **translated definitions**, before any theorem exists:

```
#print axioms mini_stf.stf.try_finalize   -- a `def`, no theorem involved
```

returns the same ten axioms as our `try_finalize` theorem, item for item.
Translate the STF with this toolchain and prove nothing at all, and you already
have them; proving on top of the output does not widen the trust base by one
entry. What we did not do is open each of the eight to name the fact it stands
for.

**The declarations** are ours, in `supuestos/FunsExternal.lean`: twenty axioms
that are signatures and no more — the `BuildHasher` trait type, the default
hasher, the `hash` of `[T; N]`, and seventeen `fmt` stubs — fourteen `Debug`,
three `Display`. They exist so the generated Lean compiles: Aeneas names those
operations in the output, `CoreModels` has no model for them, and without the
declaration the module dies with `Unknown identifier` and nothing builds.

Separately there are five `opaque` declarations, those of the hash. They are
not axioms and `#print axioms` does not show them, but `chequear-axiomas.sh`
lists them all the same, so that adding one stays visible.

That is a milder gap than the native axioms. An axiom that states nothing yields
nothing — you cannot derive a falsehood from it because you cannot derive
anything. What it costs is reach: any property depending on how the declared
thing behaves is out of bounds. Models *with* content buy those properties at
the price of asserting things that could be wrong. We take that trade when the
documentation says unambiguously what the operation does, and every time we
take it, it is counted here.

We make five real assertions. One is `U64::isqrt`, modeled as `Nat.sqrt`: both
are the floor of the square root. Another is `mem::take`, modeled as "returns
what was there and leaves `Default::default()`". The third is `bool::then`,
modeled as "calls the closure only if the boolean is true and wraps the result
in `Some`". The fourth is array comparison, modeled as the lexicographic order
of its elements. The fifth, and the largest, is the `HashMap`: a list of
key-value pairs, where `get` returns the value of the key equal to the one
asked for and `insert` replaces the value if the key was already there and
appends it if not. The last four are what their documentation says. We believe
all five, but they are our claims and not something the toolchain checked. All
but `isqrt` were contentless declarations at first; that is why the results on
`state_transition` now depend on fifteen axioms and not twenty-four.

Two more things have to be said about the `HashMap` model. It does not look at
the hash: it compares keys with `Eq` and nothing else. That agrees with a real
`HashMap` under the contract `HashMap` asks of its keys, that two equal keys
have the same hash. And it says nothing about cost: a list of pairs looks up in
linear time and a `HashMap` does not. The model is for reasoning about what is
returned, not about how long it takes.

None of the twenty carries weight in the theorems above: the properties come
from the guards, the assignments and the hash history, not from anything the
hasher or the formatter does.
Of the five modeling claims, `ST-3`
leans on none; `ST-7` over the whole transition and the history invariants lean
on the `mem::take` one, because they need the history to survive
`process_block_header`; absence of panic for `current_proposer` and
`slot_is_justifiable_after` leans on the `bool::then` and `isqrt` ones; that
of `process_block_header` on the `mem::take` and `bool::then` ones; that of
`serialize_justifications`, and everything that calls it, on the array
comparison one; so do the two sorts sorting, the one in
`serialize_justifications` and the merge sort, `serialize_justifications` not
depending on the order of the map, and what speaks of the order of the pending
roots (in what order they end up and which path the vote map takes), with one
difference: they use what the comparison returns and not just that it returns;
and that of `try_finalize`, `process_attestations` and
`state_transition` on the `HashMap` one. That is a claim about the proofs,
read off them. `#print
axioms` tells you what a theorem depends on, not whether it leans on that
dependency's behaviour, and that distinction is ours to argue rather than the
tool's to measure.

**The build stops if this base changes.** `#print axioms` reports, it does not
stop anything: with a new axiom the build would stay green, the count would stay
at three hundred and twenty-nine and there would be no `sorryAx`. So
`regenerar.sh` ends by running `chequear-axiomas.sh`, which builds three lists
from the build and compares them against `axiomas-esperados.txt`: the axioms
some result uses, the `axiom` declarations written by hand in `supuestos/` and
`teoremas/`, and each result with the axioms it depends on. It fails if an axiom
shows up that was not there, if a result changes what it depends on, if a result
is missing, extra or repeated, or if someone adds an `axiom` declaration. We
tested it by adding to the theorems file an axiom and a theorem that uses it:
the build compiles and `regenerar.sh` ends in error.

It also fails if the theorems file declares something under the name of a
translated module — a `def stf.something`, a `namespace stf` — which is how a
theorem could end up talking about a definition of ours and not about the
translated function without `#print axioms` noticing. That check is textual: it
covers declarations and `namespace`, not every way of shadowing a name.

Changing the base on purpose means running the script with `--fijar` and
committing `axiomas-esperados.txt`, so the change shows in the diff.

## Proving on the output

These theorems were not written by hand against raw equations. There is a
proving workflow for hax-generated Lean, it lands in your `.lake` as soon as you
build, and most of what we needed came from it —
[hax.cryspen.com/manual/lean/](https://hax.cryspen.com/manual/lean/). What each
piece did here:

| Piece | From | What it did |
|---|---|---|
| `hax_mvcgen` | hax | the workhorse. Splits a program into verification conditions and steps through every call that has a `@[spec]` lemma. For the attestation loop it leaves 52 open in a partial proof and 170 in the total-correctness one. |
| Hoare triples and `@[spec]` lemmas | hax, over `Std.Do` | the idiom: one lemma per function, and the tactic names the one that is missing. |
| `Aeneas.Std.loop_spec` | **Aeneas, not hax** | loop induction. This is the one to use. |
| `Hax.loop_range_spec_unsigned` | hax | tried, rejected — below. |
| `--charon-args="--start-from f"` | hax | tried, rejected — see **Folding this into your tree**. |
| `triple_mayThrow_of`, `of_triple_mayThrow` | ours | bridges between an equation and a Hoare triple. |
| `triple_total_of`, `of_triple_total` | ours | the same bridges for total-correctness triples, the ones that tolerate neither panic nor divergence. |
| `bind_da_ok` | ours | opens one `RustM` bind, for proofs done equationally. |

**Prefer Aeneas's loop lemma over hax's.** `Hax.loop_range_spec_unsigned` states
its step obligation with `⇓`, which demands the body **never fail**. On
`process_attestations` that turns "the justified slot does not go backwards"
into a far larger theorem: absence of panic in all twelve functions the body
calls, six of which contain loops of their own. `Aeneas.Std.loop_spec` takes a
full postcondition, with failure and divergence branches; choosing
`PostCond.mayThrow` discharges those for free, makes the
`attestations_processed + 1` overflow irrelevant, and — because divergence is
tolerated — removes the need for a termination measure. That is where the
conditional shape of the statements comes from — conditional on not panicking,
not on the block being accepted.

**Two bridges, and they are the reusable part.**

```lean
triple_mayThrow_of : (∀ v, x = ok v → P v) → ⦃True⦄ x ⦃mayThrow (⌜P ·⌝)⦄
of_triple_mayThrow : ⦃True⦄ x ⦃mayThrow (⌜P ·⌝)⦄ → x = ok v → P v
```

`triple_mayThrow_of` is the dual of `bind_da_ok`: it turns a theorem you already
have **as an equation** into the `@[spec]` lemma the tactic consumes, so a result
proved the hard way stays usable without being redone. The other direction
brings a triple back to an equation, which is how the statements above are
phrased. Twenty-three `@[spec]` lemmas feed the first two loop-related proofs,
those of `ST-3`; all but four have a trivially true postcondition, present only so the tactic can step
over a call that cannot move `latest_justified`. The four with content are
`is_none_spec`, `try_finalize_spec`, `serialize_spec`, and the loop theorem
itself, reused as a lemma for the whole function.

The lift to `state_transition` reused all of it and cost little. The finality
half is the justification proof again with a different invariant and a different
lemma for `try_finalize` — the two cannot be active at once, because the tactic
picks one lemma per call. `process_block_header` took fourteen more trivial
lemmas, one per call that neither takes nor returns the state, and with them
`hax_mvcgen` closed every verification condition by itself. `process_block` and
`state_transition` close the same way from the lemmas of what they call.

`ST-7` asked for two things `ST-3` did not. Lemmas with content for the `core`
and `alloc` operations the history goes through — `Vec::push`, `mem::take`, the
`try_from` and `expect` that store it back, `==` on `H256` — because there it
is no longer enough to get past the call: you need to know what it returns. And
a way to compose lemmas that carry hypotheses: the hypothesis goes as an
antecedent **inside** the postcondition (`⌜ hyp → conclusion ⌝`), not as an
argument of the lemma. That way `hax_mvcgen` consumes it like any other, and
the hypothesis is discharged where it is used, from what the previous step left
proved.

With that in place, the other state-transition propositions asked for nothing
new. `ST-4` is the loop script once more, with a different invariant,
an `is_valid_vote` lemma saying the vote goes forward and a `try_finalize` lemma
saying where it moves finality. The new proofs are long to write and short to
think: the work is in choosing the invariant and in saying what each call
returns.

**`hax_mvcgen` stops silently.** It decides whether work remains from the
*shape* of the goal: `goalNeedsMvcgen` recognizes a `Triple`, an `entails`
carrying a `wp`, or a `.down` carrying a `PredTrans.apply`. A `.down` carrying a
bare `WP.wp` matches none of the three, so the tactic treats the goal as a
finished verification condition and reports success — leaving the whole function
body wrapped in one `wp`. It does not report a missing spec, because it never
tried. If a goal comes back with a `wp` in it, the next move is yours.

Two smaller traps of the same kind. `core.option.Option.is_none` needs its own
`@[spec]` lemma — it is `let b ← is_some self; ok (b = false)`, and without the
lemma the tactic cannot get past it; the attestation loop chains four. And the
iterator spec is stated for the literal form `{ start := i, «end» := e }`, so a
`Range` arriving as a variable has to be destructured first or `mvcgen` will not
take the first step.

**A dead axiom can shadow a real definition, and nothing warns you.**
`Assumptions/FunsExternal.lean` still declared `axiom stf.process_attestations`
and `axiom stf.serialize_justifications` from when both were `--opaque`, with
their old signatures. They did not clash with the generated definitions, because
that file declares `stf.foo` while the generated code declares `mini_stf.stf.foo`
— two different names — and under `open mini_stf` the ambiguous `stf.foo`
resolves to the axiom. A theorem written that way compiles, proves nothing, and
looks right; only `#print axioms` reveals it. Both axioms are now gone, and
neither appears in the trust base of any result above.

The hazard is structural rather than careless: hax seeds that file once and never
revisits it, so dropping an `--opaque` leaves its axiom behind. When you remove
an `--opaque`, remove its axiom too.

## What it costs you

**Time, and it is now measured.** The rewrites trade structures with constant
expected cost for scans. The first version you received had several quadratic
scans and no measurement at all. There are now measurements against your
crate, and the two worst cases each have a shortcut.

The measurements run `process_block` of both versions on the same state and
the same block, built by hand so that each rewrite costs as much as possible,
and they also require the same result and the same final state. Times depend
on the machine: what matters is the ratio between the columns and how it grows
with size. "Before" is this crate in that first version.

| Case | Your code | Here, before | Here, now |
|---|---|---|---|
| 1,024 pending roots, empty block | 0.3 ms | 1.7 ms | 0.2 ms |
| 4,096 pending roots, empty block | 1.2 ms | 27.5 ms | 0.8 ms |
| 16,384 pending roots, empty block | 5.7 ms | 516 ms | 3.3 ms |
| 65,536 pending roots, empty block | 32 ms | 8,065 ms | 14.7 ms |
| 262,100 pending roots, empty block | 169 ms | not measured | 64 ms |
| 65,536 pending roots, eight votes for new roots | 33 ms | 8,244 ms | 21.3 ms |
| 16,384 pending roots, eight justifications | 4.9 ms | 515 ms | 4.4 ms |
| 4,096 pending roots and 1,024 validators, eight justifications | 8.3 ms | 45.4 ms | 8.2 ms |
| history of 262,100 slots, eight justifications with the source far from the target | 32 ms | 81.5 ms | 36.6 ms |
| 4096 attestations with eight distinct data (valid block) | 7.9 ms | 16.6 to 22.1 ms | 7.9 ms |
| 4096 attestations with 4096 distinct data (rejected block) | 7.8 ms | 11.9 ms | 8.0 ms |
| 65,536 pending roots in decreasing order, empty block | 27.6 ms | 43,504 ms | 20.7 ms |
| 262,100 pending roots in decreasing order, empty block | 144 ms | not measured | 107 ms |

**With the patch, measured again on 14 Dec.** The table is from before the
patch. The measurements were repeated against your code with the patch applied,
with the same result and the same final state in every case. The times came out
somewhat higher in both columns and the relation is the same: with 65,536
pending roots and the empty block, 42.3 ms for your code and 16.3 ms for this
one; with the roots in decreasing order, 37.3 and 25.4. Where this crate takes
longer is in the eight justifications with the source far from the target, 35.4
against 47.5 ms: 34% more, where in the table it was 15%. It is a single run, so
we do not know how much of that difference is noise.

**What got fixed.** The case that mattered is the one in the first rows. Any
block, even an empty one, builds the vote map from the state and writes it
back, and both used to search a list for each root. With 65,536 pending roots
that was eight seconds per block, 256 times yours, and it grew with the
square. It now grows like yours:

| Where | In your code | Here |
|---|---|---|
| `construir_mapa_de_votos` | `collect()` into a `HashMap` | if the roots of the state come in increasing order, it appends them without searching; if not, it merge-sorts their indices and appends them from smallest to largest |
| `serialize_justifications` | `get` on the `HashMap`, once per root | `posiciones_de` finds where each root is in a single pass, and searches end to end only for the ones the block added |
| `contar_datos_distintos` | `HashSet` | each datum is compared with the distinct ones seen before, not with all the earlier ones: in a valid block there are at most eight; if they exceed eight, it merge-sorts the data and counts where they change |
| `posicion`, `hay_raiz_cero`, `hay_slot_justificable`, `primer_bit_fuera_de_rango` | `get`, `any`, `find`: stop on a hit | stop on a hit |
| `sin`, `filtrado` | `remove` and `retain` in place | they build the map again, moving each vote list without copying it |

That the two shortcuts give the same as the long way round is proved, under
**The cost shortcuts do not change what is computed**.

**The state with its pending roots out of order** was what remained, and it is
the last two rows. Up to the previous version it cost 38 seconds per block
with 65,536 roots and almost eleven minutes near the cap of 262,144. The STF
never writes such a state, but a node that loads one which did not come out of
its own STF, such as a checkpoint-sync anchor, can bring it in. Now the
indices of the roots are sorted and the map is built with its keys in order,
so the square is not paid when writing it back either. What is proved about
that path, and what is not, is under **The vote map without the quadratic
case**. The quadratic path stayed in the code as a fallback, and it is proved
not to run on any state: **The merge sort sorts**.

**Justifying** used to cost twice what it does in your code, because `sin`
and `filtrado` built the new map by copying each vote list. They now take it
out of the old map and move it without copying (`tomar_votos`), and in the
measurements they take the same as your code. What is proved about `sin` and
`filtrado` is what was proved before, with the same statements, proved again
over the new code. `tomar_votos` relies on the model the hax library gives
for `mem::replace`, which is a definition and not an axiom: the axioms of the
results did not change.

**A block rejected for carrying too many distinct data** was what was left
of the review's list, and it is the row that says rejected block. The error
reports how many distinct data there are, so all of them have to be counted,
and counting them by comparing each one against the earlier ones was
8,386,560 comparisons with 4096 distinct attestations: 14.5 ms against 7.8
for your code. Now, as soon as the distinct ones exceed eight, the indices of
the data are merge-sorted, a check validates that order and the positions
where the datum changes are counted. It takes 8.0 ms. That through that path
the number is the same is proved, under **Counting the distinct data of a
rejected block**.

**What still costs more than in your code.**

- **A new root.** `poner_si_falta` scans the whole map when the root is not
  there. There are at most eight per block.

It is the price of the translatable subset: no `HashMap`, no closures, and
the vote map is a list.

**What the measurements do not say.** They are times of one function, on one
machine, with inputs chosen by us. They are not a bound: the theorems say the
function returns and which path it takes, not how long it takes, and nothing
is proved about the cost. Before taking this to production it would have to be measured in your
environment and with your own adversarial inputs. The detail of each
measurement, and how to run them, is in
[`../mini-stf-diferencial/README.md`](../mini-stf-diferencial/README.md).

**Less idiomatic code.** A `for` with indices where there was
`.iter().filter().count()` is uglier and easier to misread. That is a
maintenance cost, and it is the price of the exercise.

## Folding this into your tree

The crate works as delivered: clone it, run `bash regenerar.sh`, and the STF is
in Lean. Nothing in it is pending on our side.

Whether to fold it into `ethlambda` is a decision on yours, and there are two
packaging matters in the way. The third is code and is in the previous
section: the cost of the rewritten functions.

**The dependency closure has to be free of `dyn`.** `state_transition` depends
on `ethlambda-storage`, and a single `dyn Error` in that dependency aborts the
extraction: 413 errors, zero files written. Charon compiles the crate *and all
its dependencies*, but Aeneas emits definitions only for the local crate, so you
inherit a dependency's failures without inheriting its definitions.

**The types have to live in the crate being extracted.** That is the same
asymmetry seen from the other side, and it is why `src/tipos.rs` is a copy of
your definitions rather than a `use`. We checked whether the toolchain offers a
way around the copy, on a small crate that did nothing but touch `State` and
`Block` from `ethlambda-types`. hax's manual documents
`--charon-args="--start-from <function>"`, which extracts a function *"along
with all its dependencies"* — and that holds for the call graph, not for types.
The function came out translated, the type did not, and
`TypesExternal_Template.lean` came out empty, so the toolchain does not even ask
for the type as an external one. The dangling name surfaces at `lake build`, not
at extraction. `--start-from` changes which items Charon emits, not which crate
Aeneas defines, so the copy is not a shortcut we took: it is the only route the
toolchain leaves.

The cost of the copy is drift. If `State` changes, someone has to sync
`src/tipos.rs`. Both problems disappear together if the types and the STF end up
in one crate, which is also what would make the verified code *be* the
production code.

## Honest limits

**The theorems hold over the adapted copy, not over the production code.**
Between the two there are eight rewritten functions, five of the transition and
three of the window, `MapaVotos` in place of a `HashMap`, our `SszList` and
`SszBitlist`, a hash that is not SSZ, logging and metrics that do nothing, and
five hand-written models on the Lean side. What backs their behaving the same is
the tests, a function-by-function comparison done by reading, and the executed
comparison against your crate. A refinement proof — production, adapted copy,
translated definitions — does not exist. What exists is the link from Lean to an
abstract specification of the whole transition, which determines the result and
the state; it is under **The whole transition, specified with no data
structures**. The theorems do not depend on the hash, though: on the Lean side
it is not defined. The paragraph **The hash is not SSZ, and in Lean it is not
defined**, further down, tells it.

**The comparison against your crate is executed, not proved.** It is 16,009
transitions with no difference, not all possible ones. It is against one
version, `db13562` with the patch, which is not published. The generator reaches
states of 9 validators and a few dozen slots, except for one case that fills the
history. Pruning with roots repeated in the history is a single case, built by
hand. States with thousands of pending roots, which is where the cost of the
rewrites weighs, are only in the cost measurements: twenty-two hand-built
blocks. It compares with your hash on both sides, so the stand-in hash is not
exercised there. Of a panic it compares that it happens, not its message. And
the bridge that converts between the two sets of types is our code: every
comparison checks that converting there and back changes nothing, but it is
taken on trust.

**"Does not panic or hang" is about the translated program.** The final result
says that the translation of `state_transition` returns a value under its
hypotheses. It does not cover running out of memory, nor time — see **What it
costs you** —, nor the real logging and metrics, nor the real hash, nor a
mistake of the toolchain in translating. It does cover arithmetic overflow: in
the translation an overflowing sum is a failure, so proving that it returns is
proving that it does not overflow, and there a debug build and a release build
do the same.

**`process_slots` is the spec's loop unless the state's hash is zero.** It is
proved both ways: with a non-zero hash they agree, and with a zero hash and
more than one slot to advance they leave different states. With SHA-256 it is
not reached in practice. It is under **`process_slots` is the spec's loop**.

**The justifiability rule is cut off at `2^62`.** For distances to the
finalized slot of `2^62` slots or more, `slot_is_justifiable_after` stops
recognizing pronics, and there it departs from the spec. It is proved and set
out under **What three functions return, exactly**. It is not reached in
practice.

**The bridge is against a model of the spec that computes no hashes.** The
Lean model of leanSpec checks neither the parent root nor the state root, and
does not have the limit of the history. That is why for the whole transition
what is proved goes one way: what the code accepts, the model accepts, and it
leaves the corresponding state. Both directions are there only for
`process_attestations`. The model is a third party's and is pinned to a
commit; that it is faithful to the Python leanSpec is not proved here. Run on
26,144 cases, the two leave the same state except in 44, which carry a
repeated pending root in the input state: there the model does not do what the
Python does. It does not happen in a reachable state. It holds with a 64-bit
`usize` and with the block's targets at slots below `2^62`.

**The hash is not SSZ, and in Lean it is not defined.** In Rust,
`hash_tree_root` here is a hand-written polynomial hash: it mixes the fields
into a 64-bit accumulator. Two different states almost always give different
roots, and that is enough for the tests; it is not collision resistant and not
interoperable. That stand-in does not reach Lean. The five implementations are
extracted with `--opaque`, and in `supuestos/FunsExternal.lean` they are
declared with `opaque`: functions of which Lean knows the type and nothing
else. They cannot be unfolded or reduced, so no theorem in this package
depends on which hash it is, and not through care on our part but because
there is no definition to use. The only thing the theorems ask of the hash is
that it returns, and that goes as a hypothesis (`HashDevuelve`).

Two things this is not. It is not a statement "for every hash" inside Lean:
the functions of the STF do not take the hash as an argument, so there is
nothing to quantify over. And it says nothing about the real hash: that your
`hash_tree_root` returns, and what properties it has, is still outside. Nor is
an `opaque` an axiom: Lean requires the type to have some inhabitant and then
does not let anyone see which one it picked, so the trust base does not
change. Control: three attempts to look inside the hash — unfolding it,
reducing it and simplifying it — and Lean rejects all three.

**There are hypotheses the patch made unnecessary and that are still written.**
The proofs were redone so that they hold over the new code, not so that they
ask for the minimum. The ones we know are superfluous, or probably are: the
justified checkpoint in the history, in `ST-7`; that there is no tie, and
`AnclaBien`, in the bridge; one hash per slot, in the header not panicking; and
the source before the target, in `try_finalize` not panicking. The theorems
hold; they say less than they could.

**The trust base is not empty**, and what is in it is set out under **The trust
base** above: eight native axioms that come with the translation, twenty
declarations of ours that assert nothing, and five modeling claims we do make.

**`ST-7` is not proved on an arbitrary state.** It is on the states reachable
from genesis, from the first accepted block onwards, and on those that have the
justified checkpoint in the history. Before the patch it was false outside
there. Now we have neither a counterexample nor a proof.

**"Sorted" is according to our model of the comparison.** That the sort of the
roots sorts leans on the `Ord` of `[u8; 32]` being the lexicographic order,
which is a definition of ours and not something the toolchain translated.
Agreement between nodes is proved for what `serialize_justifications` writes,
between two lists of pairs with the same entries; it is not related to the
`HashMap` in your code. That the result of `process_attestations` does not
depend on the data structure is proved, over a specification that names none.

**The translated functions cannot be executed in Lean.** Lean marks them
`noncomputable`; among other things they depend on the `fmt` axioms that
`.expect()` uses. You can prove things about them, but you cannot run them with
`#eval` to try a concrete case: the evidence that they return what is expected
on a given input is the Rust tests.

**Absence of panic is conditional.** It is proved for the twelve functions of
`stf.rs` and the four of `justified_slots_ops`. Five of the twelve return with
no hypothesis at all. The other seven, `state_transition` among them, return
under the hypotheses of their section. One of those hypotheses cannot be
proved in this package: that the hash returns.

**The limit on the block's attestation list is still asked.** The final result
over reachable states asks that the block carries no more than 4096
attestations. It is the capacity of the type, which the Rust guarantees and the
translation to Lean does not keep. It is not a condition on what the block
says, but it is a written hypothesis and not a theorem.

**The window invariant assumes a 64-bit `usize`.** The results about where the
window ends carry that hypothesis explicitly. With the patch the conversions to
`usize` are checked, but on 32 bits they are not proved.
