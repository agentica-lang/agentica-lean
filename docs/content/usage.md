---
title: Getting started
description: Install elan, check the proofs, fetch the pinned ml, run the translator and the differential test.
weight: 10
---

# Getting started

## Install

Install [elan](https://github.com/leanprover/elan). It reads the Lean version from `lean-toolchain`.

## Check the proofs

```sh
lake build --wfail
scripts/check.sh
```

- `lake build --wfail` checks every proof. `--wfail` makes a warning fail the build, so a `sorry` fails it too.
- `scripts/check.sh` runs the checks that the build cannot do alone. It checks that every file under `Agentica/` is imported by `Agentica.lean` (so the axiom check sees it), that no file turns off the kernel check with `debug.skipKernelTC`, and that the axiom check rejects the bad proofs in `tests/AxiomFixture.lean`. Run it after the build.

## Recheck the proofs

```sh
scripts/recheck.sh
scripts/recheck.sh --self-test
```

- After the build, it runs the independent checkers that ship with the pinned toolchain. `leanchecker` replays every declaration of every `Agentica` module through Lean's kernel from the `.olean` files, which catches a declaration that reached the environment without the kernel check.
- `leanexport` (lean4export 3.1.0) writes the environment of `Agentica`, the Lean core included, and `nanoda` 0.4.19, a kernel written apart from Lean's, checks all of it, with only the three standard axioms permitted. The script fails if nanoda checks fewer than 60000 declarations.
- It needs about 3 minutes and 3.6 GB.
- `--self-test` builds `tests/RecheckFixture.lean`, a false theorem added with `debug.skipKernelTC`, and requires both checkers to reject it, and nanoda to pass a true theorem of the same file (about 20 seconds). CI runs both.
- `lean4lean` also ships with the toolchain, but it is built for a nightly of 4.35.0 and cannot read this toolchain's `.olean` files, so it is not used.

## Fetch the pinned ml

```sh
scripts/ml.sh
```

- It puts agentica-lang/ml at the commit in `ml-commit` into `vendor/ml`. The folder is not committed.
- That checkout is the source of the ml translations and of their differential test cases. Run it before the translator and the differential test.

## Run the translator

The translator runs on the `agentica` binary, which must be on your `PATH`. CI uses the release that the [README](https://github.com/agentica-lang/agentica-lean#pinned-versions) names.

```sh
agentica translator/main.agc
agentica translator/main.agc --check
agentica test translator
```

- `agentica translator/main.agc` writes the generated file of each job of `translator/main.agc`, such as `Agentica/Std/Binary.lean`, `Agentica/Samples/Loops.lean`, `Agentica/Samples/Lists.lean`, `Agentica/Samples/Records.lean` and `Agentica/Ml/Tensor/ShapeRules.lean`.
- `--check` translates again in memory and exits 1 with the list of files that differ. CI runs it, so a stale file fails the build.
- `agentica test translator` runs the translator's own tests.

Do not edit a generated file by hand. Change the translator or the `.agc` source, then write the files again.

## Run the differential test

```sh
AGENTICA=/path/to/agentica python3 scripts/difftest.py
python3 scripts/difftest.py --self-test
```

- `lake exe diffcases` prints the cases with the results of the Lean prelude: the edges of every function and random cases from a fixed seed. `diff/run.agc` runs the same cases on the `agentica` binary, and the script compares the values and the diagnostic codes (and the kind and message of a `Result` error, which are values). A failing case prints its arguments, the Lean result and the VM result.
- `AGENTICA` names the binary. Without it, the script uses `agentica` on your `PATH`. If neither is there, the test skips. `REQUIRE_AGENTICA=1` makes that a failure, and CI sets it.
- The script also fails when its own run cannot be trusted: no cases, a function without its cases, a case it cannot read, or a halt outside the builtin under test. `--self-test` plants each of these and checks that it fails.

## Run the law test

```sh
AGENTICA=/path/to/agentica python3 scripts/lawtest.py
python3 scripts/lawtest.py --self-test
```

- The test runs every law of `translator/main.agc` on the binary, over the arguments of the same cases for the law and for its precondition. A case passes only when the law gives `true`. A halt is a failure.
- Where the precondition is false or halts, the case is skipped and counted. A law fails when fewer than 10 cases are left; `small_divisor`, which holds at four Ints only, must hold at exactly those four (1, 2, 5 and 10). A failing case prints the law, its arguments and the VM result.
- The script also fails with no laws, a law with fewer than 40 inputs, or a case it cannot read or that has no result. `--self-test` plants these failures, false and halting laws, and preconditions below their minimum, and CI runs both.
