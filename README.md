# agentica-lean

Translate pure [Agentica](https://github.com/agentica-lang/agentica) functions to Lean 4, and prove things about the translated code.

The docs site: https://www.agentica-lang.com/agentica-lean/

## What this repo does

The plan is in issue #3, and the design in [docs/translator.md](docs/translator.md). It has three parts:

- **A translator** (`translator/`, written in Agentica) from `.agc` to Lean, for pure functions: no I/O, tasks, channels or FFI. It reads the checked program and writes one Lean definition per function. A function outside the subset it knows is refused with a clear message. Its targets are the integer readers and writers of `std/binary` and the shape rules of ml's tensors, as `Agentica/Std/` and `Agentica/Ml/`.
- **A Lean prelude** (`Agentica/Prelude/`) that models the Agentica types and builtins the translated code calls. An `Int` is 64 bits, as in the VM, and a runtime error is its diagnostic code (`RUNTIME-...`), never its message. Each builtin comes with theorems about it.
- **Proofs** about the translated functions, beside them, checked by the Lean kernel. A **law** is a `Bool` function that a job lists: the translator writes the proposition that it is `.ok true` for every input, and the proof is written by hand.

## What is trusted

A proof here is about the Lean code. It says something about the real program only if these hold:

- **The translator** writes Lean that means the same as the `.agc` source. It is not proved. CI checks that the committed translation matches its source (a `--check` mode), and a differential test runs the same inputs through the real `agentica` binary and through the Lean code, comparing values and diagnostic codes. A **law** carries the same trust in two parts: the translator writes its proposition (`∀ a, f a = .ok true`, or with a precondition `r`: `∀ a, r a = .ok true → f a = .ok true` together with `∃ a, r a = .ok true`), so a wrong translation of `f` (or of `r`) makes the proposition say the wrong thing; the proof is written by hand in its own module, so it is as strong as its statement.
- **The prelude** models the VM: each builtin in Lean does what the C code does. This is not proved either. The prelude follows the VM code, the builtin catalog and the site page of agentica, and the differential tests check it on their inputs. A bug on an input that no test covers can still pass.
- **The hand models of StableHLO ops** (`Agentica/Model/Matmul.lean`: `dot_general` on matrices; `Agentica/Model/BatchMatmul.lean`: its shape rules when both sides have the same batch axes, `dotShape` and `DotOk`; `Agentica/Model/SlotWrites.lean`: `scatter` with a plain-set update and `dynamic_update_slice` with starts ≥ 0, on a cache by its row-major values, `scatter_writes` and `dus_writes`) are written from the spec. They are not proved. The differential test checks `dot` against ml's `Reference.matmul` (on axis 1 after `Reference.transpose`) on small integer matrices, which floats hold exactly; the other models are checked only by reading.
- **The V head reorder of llama.cpp's converter** (`Agentica/Model/VHeads.lean`, `convert`): it writes the `[k, v / k, d]` value heads of a qwen4exp linear-attention layer as `[v / k, k, d]`, so HF head `a · (v / k) + b` lands at GGUF head `b · k + a` (`convert_index`). This is taken from ml#576 and the converter's source, not proved.
- **The tiled `repeated` view** (`Agentica/Model/TiledHeads.lean`, `tiled_read`): ml's `Delta.repeated(x, times, tiled: true)` is a reshape, a broadcast and a reshape; the model reads a reshape as the same row-major offset and a broadcast by `source`. It is taken from `nn/src/delta.agc`, not translated, so not proved. ml's `test_tiled_repeat_matches_shape_rules_tiled_key_heads` (`nn/test/delta_test.agc`) checks the real view against `tiled_key_heads` on the reference backend and, when present, the ggml one, which with `tiled_key_heads_read` checks the model too.
- **The Lean kernel** checks every proof. The build fails on a `sorry` or any other warning (`--wfail`), and `Check/Axioms.lean` fails it when a proof uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or an escape such as `unsafe`, `@[implemented_by]` or `@[extern]`; `native_decide` and `bv_decide` are out, since they add an axiom that trusts compiled code. `scripts/recheck.sh` checks them again with two checkers of the pinned toolchain, so a proof does not rest on Lean's build alone: `leanchecker` replays every declaration through the same kernel from the built files, and `nanoda`, a type checker written apart from Lean's kernel, checks the exported environment. `leanexport` is trusted to export faithfully (nanoda sees only its output), and `leanchecker` shares the C++ kernel of the build.

The C code of the VM is not proved here, only tested through the binary, on one pinned `agentica` release. Proofs of the C code itself (for example with CBMC) belong in the agentica repo.

A counterexample says which claim it breaks. For a translated function it is an input on which a law is false: `scripts/lawtest.py` prints the law, the arguments and the VM result, and the input can be run again on the binary. For a hand model it is a claim about the model, not about any code: `Agentica/Model/ShortSearch/Trace.lean` returns, when the short-rule search model blocks, the edges from the start to the blocking edge (`findTrace`), and `checkTrace` replays such a trace against the model's transition rules alone. Lean proves that a trace passes `checkTrace` exactly when the model blocks, that `findTrace` returns only traces that pass, and that, for a well-formed problem (every node listed), it returns one whenever the model blocks. Whether cchecker's own search blocks on the same graph is for cchecker's tests.

## Use it

Install [elan](https://github.com/leanprover/elan); it reads the Lean version from `lean-toolchain`. Then `lake build --wfail` checks every proof. The checks, the translator and the tests are in [Getting started](https://www.agentica-lang.com/agentica-lean/usage/).

## Pinned versions

- **Lean**: `lean-toolchain`. The checkers of `scripts/recheck.sh` ship with it; no other tool is fetched.
- **agentica**: 0.44.0. CI installs that release and checks its SHA-256. To move to a new release, change the version and the `linux-x86_64` SHA-256 (from the release's `SHA256SUMS`) in `.github/workflows/ci.yml`, run the test, and read the release notes for changed builtins. A difference is a change of the VM: fix the prelude function, its doc comment and its theorems to match, or report it to agentica if it is a bug there.
- **ml**: the commit in `ml-commit` (`scripts/ml.sh` fetches it). A proof about `Agentica/Ml/` holds for that commit. To move it, change the commit, translate again, and fix what breaks.

## License

MIT, see [LICENSE](LICENSE).
