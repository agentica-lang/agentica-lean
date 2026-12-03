---
title: agentica-lean
description: agentica-lean translates pure Agentica functions to Lean 4 and proves things about them. The Lean kernel checks every proof.
---

# agentica-lean

agentica-lean translates pure [Agentica](https://github.com/agentica-lang/agentica) functions to Lean 4, and proves things about the translated code.

[Getting started](usage.md) · [What the translator accepts](translator.md) · [Examples](examples.md)

## What it does

- A translator reads a checked Agentica program. It writes Lean definitions for the pure functions that a job names, and for the functions of its file that those call.
- A Lean prelude models the Agentica types and builtins that the translated code calls. An `Int` is 64 bits, as in the VM.
- Proofs about the translated functions sit beside them. The Lean kernel checks them.
- Today the translator writes the readers and writers of `std/binary` (both byte orders, and `frame`) and the shape rules of ml's tensors.

## What is trusted

A proof here is about the Lean code. It says something about the real program only if these hold:

- **The translator** writes Lean that means the same as the `.agc` source. It is not proved. CI checks that the committed translation matches its source, and a differential test runs the same inputs through the real `agentica` binary and through the Lean code.
- **The prelude** models the VM: each builtin in Lean does what the C code does. It is not proved either. The differential tests check it on their inputs, and a bug on an input that no test covers can still pass.
- **The hand models of StableHLO ops** (`Agentica/Model/Matmul.lean`) are written from the spec. They are not proved, and not yet checked against ml's reference backend.
- **The Lean kernel** checks every proof. The build fails on a `sorry`, and on any axiom but `propext`, `Classical.choice` and `Quot.sound`. `native_decide` and `bv_decide` are not allowed either.

The C code of the VM is not proved here. The tests run it through one pinned `agentica` release, 0.41.0.
