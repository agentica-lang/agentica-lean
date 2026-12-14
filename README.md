# agentica-lean

Translate pure [Agentica](https://github.com/agentica-lang/agentica) functions to Lean 4, and prove things about the translated code.

The docs site: https://www.agentica-lang.com/agentica-lean/

## What this repo does

The plan is in issue #3, and the design in [docs/translator.md](docs/translator.md). It has three parts:

- **A translator** from `.agc` to Lean, for pure functions: no I/O, tasks, channels or FFI. It reads the checked program and writes one Lean definition per function. A function outside the subset it knows is refused with a clear message.
- **A Lean prelude** that models the Agentica types and builtins the translated code calls. An `Int` is 64 bits, as in the VM, and a runtime error is its diagnostic code (`RUNTIME-...`), never its message. Each builtin in the prelude comes with theorems about it; the first one is `Int.shift_right_unsigned` (`Agentica/Prelude/Int/ShiftRightUnsigned.lean`).
- **Proofs** about the translated functions, beside them, checked by the Lean kernel. The first target is the little-endian readers of `std/binary`: the shifts and ORs equal `b0 + 256*b1 + ...`.

**Status (December 2026):** Done today: the prelude for `Int`, the sized integer types (`UInt8` ... `UInt64`, `Int8` ... `Int32`), `Bytes`, `Result` and `List` (`size`, `[i]`, `push`, `+`, `set`, `reverse`, `include?`), the translator (`translator/`), which writes every integer reader and writer of `std/binary` (8, 16, 32 and 64 bits, big- and little-endian), `read_frame_length` and `frame` to `Agentica/Std/Binary.lean` from the typed tree of `Analysis.bodies` ([agentica#1159](https://github.com/agentica-lang/agentica/issues/1159)), and proofs about them (`Agentica/Std/Binary/Proofs/`), with each writer read back by its reader; and ml's `ShapeRules` (`tensor/src/shape_rules.agc`, at the commit of `ml-commit`) to `Agentica/Ml/Tensor/ShapeRules.lean`. The translator also writes **laws**: a function that returns `Bool` can be listed in a job's `laws`, and the translator writes the proposition that it is `.ok true` for every input (`sum_empty_range_law` in `Agentica/Samples/Loops.lean`, proved by hand in `Agentica/Samples/Loops/Proofs/`). A law may carry a precondition in the job's `requires` map (another `Bool` function over the same parameters): the translator then writes the implication from the precondition being `.ok true`, and a separate witness that it can hold, so an impossible precondition cannot pass silently (`ten_div_mul_law` and `ten_div_mul_law_witness`, both proved by hand there). A function that calls itself on the tail of a list is written as Lean's structural recursion, so Lean checks that the Lean function ends (the VM's call depth limit is not modelled; `Agentica/Samples/Lists.lean`, with the law `member_agrees_law` proved in `Agentica/Samples/Lists/Proofs/`); any other recursion is refused. Structs and enums of the file become Lean structures and inductives, `Optional` is `Option`, and a `case` over an enum or an `Optional` is a `match` (`Agentica/Samples/Records.lean`, with the law `normalize_twice_law` proved in `Agentica/Samples/Records/Proofs/`). A job can name an expression the translator refuses as a **cutoff**: the translation writes `Agentica.cutoff`, an outcome no theorem passes, so a proof must show the path never reaches it (ml's `volume`, with the law `volume_matches` in `Agentica/Ml/Tensor/ShapeRules/Proofs/Volume.lean`). The differential test runs them and the prelude against agentica 0.43.0.

## What is trusted

A proof here is about the Lean code. It says something about the real program only if these hold:

- **The translator** writes Lean that means the same as the `.agc` source. It is not proved. CI checks that the committed translation matches its source (a `--check` mode), and a differential test runs the same inputs through the real `agentica` binary and through the Lean code, comparing values and diagnostic codes. A **law** carries the same trust in two parts: the translator writes its proposition (`∀ a, f a = .ok true`, or with a precondition `r`: `∀ a, r a = .ok true → f a = .ok true` together with `∃ a, r a = .ok true`), so a wrong translation of `f` (or of `r`) makes the proposition say the wrong thing; the proof is written by hand in its own module, so it is as strong as its statement.
- **The prelude** models the VM: each builtin in Lean does what the C code does. This is not proved either. The prelude follows the VM code, the builtin catalog and the site page of agentica, and the differential tests check it on their inputs. A bug on an input that no test covers can still pass.
- **The hand models of StableHLO ops** (`Agentica/Model/Matmul.lean`: `dot_general` on matrices; `Agentica/Model/BatchMatmul.lean`: its shape rules when both sides have the same batch axes, `dotShape` and `DotOk`; `Agentica/Model/SlotWrites.lean`: `scatter` with a plain-set update and `dynamic_update_slice` with starts ≥ 0, on a cache by its row-major values, `scatter_writes` and `dus_writes`) are written from the spec. They are not proved. The differential test checks `dot` against ml's `Reference.matmul` (on axis 1 after `Reference.transpose`) on small integer matrices, which floats hold exactly; the other models are checked only by reading.
- **The V head reorder of llama.cpp's converter** (`Agentica/Model/VHeads.lean`, `convert`): it writes the `[k, v / k, d]` value heads of a qwen4exp linear-attention layer as `[v / k, k, d]`, so HF head `a · (v / k) + b` lands at GGUF head `b · k + a` (`convert_index`). This is taken from ml#576 and the converter's source, not proved.
- **The tiled `repeated` view** (`Agentica/Model/TiledHeads.lean`, `tiled_read`): ml's `Delta.repeated(x, times, tiled: true)` is a reshape, a broadcast and a reshape; the model reads a reshape as the same row-major offset and a broadcast by `source`. It is taken from `nn/src/delta.agc`, not translated, so not proved. ml's `test_tiled_repeat_matches_shape_rules_tiled_key_heads` (`nn/test/delta_test.agc`) checks the real view against `tiled_key_heads` on the reference backend and, when present, the ggml one, which with `tiled_key_heads_read` checks the model too.
- **The Lean kernel** checks every proof (see below). `scripts/recheck.sh` checks them again with two checkers of the pinned toolchain, so a proof does not rest on Lean's build alone: `leanchecker` replays every declaration through the same kernel from the built files, and `nanoda`, a type checker written apart from Lean's kernel, checks the exported environment.

The ml code translated under `Agentica/Ml/` is the agentica-lang/ml commit in `ml-commit`. A proof about it holds for that commit; moving it is like moving the agentica pin: change the commit, translate again, and fix what breaks.

The C code of the VM is not proved here, only tested through the binary. The tests run one pinned `agentica` release; a new release is checked when CI moves to it. Proofs of the C code itself (for example with CBMC) belong in the agentica repo.

## Use it

Install [elan](https://github.com/leanprover/elan); it reads the Lean version from `lean-toolchain`. Then:

```sh
lake build --wfail
```

The build checks every proof. `--wfail` makes a `sorry` (or any other warning) fail it, and `Check/Axioms.lean` fails it when a proof uses an axiom other than the three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`). So every proof is checked by the Lean kernel. `sorry`, `native_decide` and `bv_decide` are out: the last two add an axiom that trusts compiled code (for `bv_decide`, its LRAT checker).

```sh
scripts/check.sh
```

The axiom check also fails on escapes that add no axiom: an `unsafe` constant, and `@[implemented_by]` or `@[extern]`. `scripts/check.sh` runs the checks that the build cannot do alone: every file under `Agentica/` is imported by `Agentica.lean` (so the axiom check sees it), no file turns off the kernel with `debug.skipKernelTC`, and the axiom check itself still fails on a `sorry`, a `native_decide`, a `bv_decide` and each escape (`tests/AxiomFixture.lean`). CI runs it.

```sh
scripts/recheck.sh
scripts/recheck.sh --self-test
```

`scripts/recheck.sh` runs, after the build, the independent checkers that ship with the pinned toolchain (Lean 4.35.0; no other tool is fetched). `leanchecker` replays every declaration of every `Agentica` module through Lean's kernel from the `.olean` files, which catches a declaration that reached the environment without the kernel check. `leanexport` (lean4export 3.1.0) writes the environment of `Agentica`, the Lean core included, and `nanoda` 0.4.19, a kernel written in Rust apart from Lean's, checks all of it (at least 60000 declarations, among them the Agentica proofs, or the script fails), with only the three standard axioms permitted. So a proof here rests on two kernels, not on one, and not on the build's own bookkeeping. `leanexport` is trusted to export faithfully: nanoda sees only its output, and `leanchecker` shares the C++ kernel of the build. `--self-test` builds `tests/RecheckFixture.lean`, a false theorem added with `debug.skipKernelTC`, which the build and the axiom check accept, and requires both checkers to reject it, and nanoda to pass a true theorem of the same file. CI runs both. `lean4lean` also ships with the toolchain, but it is built for a nightly of 4.35.0 and cannot read this toolchain's `.olean` files, so it is not used. The check needs about 3 minutes and 3.6 GB, the self-test about 20 seconds.

## The differential test

```sh
AGENTICA=/path/to/agentica python3 scripts/difftest.py
```

`lake exe diffcases` prints the cases with the results of the Lean prelude: the edges of every function and random cases from a fixed seed. `diff/run.agc` runs the same cases on the `agentica` binary, and the script compares the values and the diagnostic codes (and the kind and the message of a `Result` error, which are values). A failing case prints its arguments, the Lean result and the VM result. The script also fails when its own run cannot be trusted: no cases, a function without its cases, a case the harness cannot read, or a halt outside the builtin under test. `--self-test` plants each of these and checks that it fails; CI runs it. Without a binary the script skips.

`scripts/lawtest.py` runs every law of `translator/main.agc` on the binary, over the arguments of the difftest's cases of the law and of its precondition (the edges and the seeded random cases). A case passes only when the law gives `true`; a halt is a failure. Where the precondition is false or halts the case is skipped and counted, false and halting apart, and a law fails with fewer than 10 cases left; `small_divisor`, which holds at four Ints only, must hold at exactly those four. A failing case prints the law, its arguments and the VM result. The script also fails with no laws, a law with fewer than 40 inputs, a case it cannot read or a case without a result; `--self-test` plants these failures, false and halting laws and preconditions below their minimum, and CI runs both.

A counterexample says which claim it breaks. For a translated function it is an input on which a law is false: `scripts/lawtest.py` prints the law, the arguments and the VM result, and the input can be run again on the binary. For a hand model it is a claim about the model, not about any code: `Agentica/Model/ShortSearch/Trace.lean` returns, when the short-rule search model blocks, the edges from the start to the blocking edge (`findTrace`), and `checkTrace` replays such a trace against the model's transition rules alone. Lean proves that a trace passes `checkTrace` exactly when the model blocks, that `findTrace` returns only traces that pass, and that, for a well-formed problem (every node listed), it returns one whenever the model blocks. Whether cchecker's own search blocks on the same graph is for cchecker's tests.

The prelude is checked against **agentica 0.43.0**: CI installs that release and checks its SHA-256. To move to a new release, change the version and the `linux-x86_64` SHA-256 (from the release's `SHA256SUMS`) in `.github/workflows/ci.yml`, run the test, and read the release notes for changed builtins. A difference is a change of the VM: fix the prelude function, its doc comment and its theorems to match, or report it to agentica if it is a bug there.

## License

MIT, see [LICENSE](LICENSE).
