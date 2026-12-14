# agentica-lean

A translator of pure Agentica functions to Lean 4, a Lean prelude that models
the VM's types and builtins, and proofs of the translated code. The plan is
issue #3; `README.md` says what is trusted (the translator, the prelude's
model of the VM, the Lean kernel).

## Map

```text
lean-toolchain       the pinned Lean version
lakefile.toml        the Lake project: Agentica, Check, exe diffcases
Agentica.lean        the library root; imports every module under Agentica/
Agentica/
  Prelude/           the model of the VM: RuntimeError (one constructor per
                     diagnostic code), M := Except RuntimeError, AInt (an Int:
                     64 bits), the sized ints, Bytes, List, Result, Range,
                     Cutoff. One builtin per file or folder, named as the
                     builtin (`ls Agentica/Prelude`): Int/Arith.lean holds
                     + and -, List/Plus.lean `+`, List/Append.lean `push`,
                     List/Include.lean `include?`
  Std/Binary.lean    GENERATED from std/binary: do not edit
  Samples/<Name>.lean  GENERATED from samples/<name>.agc: do not edit
  Ml/Tensor/         GENERATED from vendor/ml: ShapeRules.lean,
                     ShapeRules/Laws.lean, Shapes.lean, Window.lean: do not edit
  */Proofs/          the theorems about the generated files, by hand
                     (Std/Binary/Proofs/, Samples/<Name>/Proofs/,
                     Ml/Tensor/ShapeRules/Proofs/)
  Model/             hand models, not translated: ml's shape math, the StableHLO
                     ops, and ShortSearch, a model of cchecker's short-rule
                     search (ShortSearch/Trace.lean returns and replays a
                     counterexample trace)
translator/          main.agc: the jobs (source, roots, laws, requires, imports,
                     cutoffs, the file each writes); lean.agc writes the Lean
                     from Analysis.bodies; lean_test.agc tests it
ml/shape_laws.agc    laws over ml's pinned functions, with their preconditions
samples/             small .agc programs the translator and the difftest use
diff/run.agc         runs the difftest's cases on agentica; Diff/Main.lean is
                     the cases with the Lean results (`lake exe diffcases`)
scripts/             check.sh (the checks around the build), recheck.sh, ml.sh,
                     difftest.py, lawtest.py, builtins_check.py
                     ml-drift.sh: fails when the parts of ml that the translator
                     reads differ from ml-commit at ml main (daily in
                     ml-drift.yml; GitHub pauses it after 60 idle days)
tests/               AxiomFixture.lean and RecheckFixture.lean: bad proofs the
                     checks must reject
Check/Axioms.lean    fails the build on an axiom other than propext,
                     Classical.choice and Quot.sound, or on an escape
ml-commit            the agentica-lang/ml commit that Agentica/Ml/ translates
docs/                the Hugo site (content/, themes/docs-theme, a submodule),
                     translator.md (the design of the translator); README.md
                     has what is trusted and the pins
.github/             CI: ci.yml (it skips a change of only docs/ or Markdown),
                     pages.yml (the site), ml-drift.yml
```

## Commands

- `lake build --wfail`: checks every proof and the axioms; a warning fails it.
- `scripts/check.sh`: the checks around the build, in numbered steps: the
  imports of `Agentica.lean`, the builtin registrations, the escapes, and
  self-tests that plant bad proofs and bad laws. Run it after the build.
- `scripts/recheck.sh` (and `--self-test`): the proofs again, through
  `leanchecker` and `nanoda` (about 3 minutes and 3.6 GB). A proof Lean accepts
  can still be one `nanoda` cannot finish: `matmul_shape_transpose` compares
  each side of an `rfl` to its value, since its def-eq search overflowed the
  stack. A new deep `rfl` may need the same.
- `scripts/ml.sh`: puts the commit of `ml-commit` in `vendor/ml` (not
  committed). Run it before the translator and the difftest.
- `agentica translator/main.agc`: writes the translations; `--check` fails on a
  stale one and names it. `agentica test translator`: the translator's tests.
  CI also runs `agentica fmt --check translator` and
  `agentica lint --strict translator`.
- `scripts/difftest.py` (`--self-test`): runs the cases of `lake exe diffcases`
  on `$AGENTICA`, or `agentica` on PATH, and compares values and diagnostic
  codes. It skips without a binary; `REQUIRE_AGENTICA=1` makes that a failure
  (CI sets it).
- `scripts/lawtest.py` (`--self-test`): runs every law of
  `translator/main.agc` on the binary, over the inputs of its cases and of its
  precondition's.
- The site: `hugo --source docs --panicOnWarning` (after the theme submodule
  and the highlighter's `npm ci`, see `pages.yml`); a warning fails it.

## Adding to the translation

- A builtin: its `Builtin` row in `translator/lean.agc`, its definition and
  theorems under `Agentica/Prelude/`, a `call_` function in `diff/run.agc`, its
  name in `FUNCTIONS` of `scripts/difftest.py`, and cases in `Diff/Main.lean`.
  `scripts/builtins_check.py` (run by `check.sh`) fails when these drift: the
  row must name a definition in its module, its `halts` must match an `M`
  return, and the Lean arity must match the `call_` arity (the table records
  none). It parses the sources and keeps no list of its own.
  `Range.exclusive` and `inclusive`, `Agentica.cutoff` and the sized `*.ofInt`
  are emitted outside the table and are not covered.
- A translated ml function: its argument kinds in `SHAPE_ARGS` of
  `diff/run.agc`, and an entry in `FEW_INPUTS` of `scripts/difftest.py` when it
  has fewer than 40 possible inputs.
- A cutoff (`cutoffs` in `translator/main.agc`): its function in
  `CUTOFF_FUNCTIONS` of `scripts/difftest.py`, with a case at the cutoff and 40
  others.
- A law: its cases and a `call_` function, so `scripts/lawtest.py` can run it.

## Rules

- Every proof is checked by the kernel. No `sorry`, `admit`, `native_decide`,
  `bv_decide` or new `axiom`: `bv_decide` adds an axiom that trusts its
  compiled LRAT checker. Use `bv_omega`, `omega`, `simp` with `BitVec`
  lemmas, or `decide +kernel`. CI fails on a warning, and `Check/Axioms.lean`
  fails on any axiom but `propext`, `Classical.choice` and `Quot.sound`.
- No escapes that add no axiom: `unsafe`, `@[implemented_by]`, `@[extern]`
  (`Check/Axioms.lean` fails on them) and `set_option debug.skipKernelTC`
  (`scripts/check.sh` fails on it).
- `Agentica.lean` imports every file under `Agentica/`; `scripts/check.sh`
  fails otherwise.
- No Mathlib unless a proof needs it; then the PR says why.
- A builtin in the prelude follows the real contract: read the VM code
  (`vm/`), the catalog row (`compiler/catalog/builtins_data.agc`) and the
  site page (`site/content/library/`) of agentica first.
- An Agentica `Int` is `AInt`, a structure around `bits : BitVec 64`
  (`bits.toInt` reads it as signed). It has no arithmetic or order instances:
  the operators of `BitVec` wrap and compare unsigned, the VM does not. The
  prelude and translated code reach an `Int` only through prelude functions,
  and the translator writes each prelude call by its full name
  (`Agentica.AInt.shift_right_unsigned a c`), types by their short names
  (`Agentica/Prelude/Bytes.lean` says why). Hand-written theorems and proofs
  may use short names.
- A builtin that can fail returns `M` (`Except RuntimeError`), one
  constructor per diagnostic code (`RUNTIME-...`), never its message.
- A builtin keeps its Agentica name: `Int.shift_right_unsigned` is
  `AInt.shift_right_unsigned`. Its definition follows the C code step by step,
  and its doc comment names the C function.
- Differential tests compare values and diagnostic codes, never message text
  (except a `Result` error message, which is a value). Every prelude function
  has cases in `Diff/Main.lean`, its edges and random ones.
- Translated files are generated: change the translator or the `.agc` source,
  never the output by hand.
- Check the translator with probe programs run on both sides (VM and `#eval`):
  argument evaluation order and which failure wins. Escape or refuse user
  names that collide with emitted names or temporaries (`pure`).
- Pin every tool and action: Lean in `lean-toolchain`, elan and actions by
  version and hash in CI.
- Each PR says `Part of #N` or `Closes #N`.
- Use simple words in the docs.
