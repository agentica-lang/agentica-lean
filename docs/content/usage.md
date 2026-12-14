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
- `scripts/check.sh` runs the checks that the build cannot do alone. It checks that every file under `Agentica/` is imported by `Agentica.lean`, that no file turns off the kernel check, and that the axiom check rejects the bad proofs in `tests/AxiomFixture.lean`. Run it after the build.

## Fetch the pinned ml

```sh
scripts/ml.sh
```

- It puts agentica-lang/ml at the commit in `ml-commit` into `vendor/ml`. The folder is not committed.
- That checkout is the source of the ml translations and of their differential test cases. Run it before the translator and the differential test.

## Run the translator

The translator runs on the `agentica` binary, which must be on your `PATH`. CI uses agentica 0.43.0.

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

- The test runs the same cases on the `agentica` binary and on the Lean prelude (`lake exe diffcases`). It compares the values and the diagnostic codes.
- `AGENTICA` names the binary. Without it, the script uses `agentica` on your `PATH`. If neither is there, the test skips. `REQUIRE_AGENTICA=1` makes that a failure, and CI sets it.
- `--self-test` plants broken inputs and checks that each one fails.

## Run the law test

```sh
AGENTICA=/path/to/agentica python3 scripts/lawtest.py
python3 scripts/lawtest.py --self-test
```

- The test runs every law of `translator/main.agc` on the binary, over the arguments of the same cases for the law and for its precondition. A case passes only when the law gives `true`. A halt is a failure.
- Where the precondition is false or halts, the case is skipped and counted. A law fails when fewer than 10 cases are left. A precondition that holds at fewer inputs must hold at exactly all of them: `small_divisor` at 1, 2, 5 and 10.
- Each law needs at least 40 inputs. `--self-test` plants broken inputs and checks that each one fails.
