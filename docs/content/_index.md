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
- Its targets are the readers and writers of `std/binary` (both byte orders, and `frame`) and the shape rules of ml's tensors.

## What is trusted

A proof here is about the Lean code. It says something about the real program only if the translator and the prelude are right, and the hand models match what they model; none of these is proved. The Lean kernel checks every proof. [The README](https://github.com/agentica-lang/agentica-lean#what-is-trusted) lists each one.
