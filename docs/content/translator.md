---
title: What the translator accepts
description: The subset of Agentica that the translator turns into Lean, what it refuses, and where the full design is.
weight: 20
---

# What the translator accepts

The translator takes pure functions. A pure function does no I/O, tasks, channels or FFI.

It reads the typed tree of each function through `Analysis.bodies`, from agentica's `std/analysis`. Agentica marks that API as experimental, so its shape may change between releases.

It writes a Lean definition for each function that a job names, and for each function of the same file that those call. A function it reaches that is outside the subset is refused with a clear message.

## What it accepts

- `Int`: literals, `+`, `-` and unary `-` (they halt on overflow), comparisons such as `<`, `>=` and `==`, and `shift_left`, `shift_right`, `bit_and` and `bit_or`.
- The sized types: `UInt8` to `UInt64`, and `Int8` to `Int32`.
- `Bytes`: `size`, `data[i]` (it halts outside the bytes), `+` and `Bytes.from_list`.
- `List[Int]`: list literals, `xs[i]` (it halts outside the list), `size`, `push`, `+`, `set`, `reverse` and `include?`.
- `Result`: `ok`, `error` with a message and a kind, `unwrap!`, and `try`.
- A string interpolation of `String` and `Int`.
- Local bindings, new values of locals and parameters, `if`, `return`, and calls of private functions of the same file.
- `for` over a `List` or a literal range, with `next` and `break`.

## What it refuses

- `while`.
- A `for` over `Bytes` or a `Set`.
- A `for` over a range that is held in a variable.
- Recursion over `Int` is almost never accepted, because Lean cannot prove that it ends.

## What the Lean looks like

- `Int` becomes `AInt`. A builtin that can halt returns `M`, which is `Except RuntimeError`, with one constructor for each diagnostic code.
- A call is written by its full name, such as `Agentica.AInt.add`, so a Lean name cannot take its place.
- Each step that can halt is a `←` in `do` notation, in the order that the VM runs them.

## Laws

A function that returns `Bool` can be a law: it says that a property holds for every input. A job lists the laws it wants, and the translator writes one more declaration for each, `NAME_law`:

```lean
def sum_empty_range_law : Prop :=
  ∀ (a : AInt), Agentica.Samples.Loops.sum_empty_range a = .ok true
```

- Every parameter is quantified, and the run must end with `.ok true`. A runtime error is not success, and neither is `.ok false`.
- Only a law that the job lists gets a proposition. The others keep their `M` type.
- The translator refuses a law that is not a `Bool` function, is not one of the job's functions, is listed twice, or whose `NAME_law` name is already a function.
- The proof is not generated: it is written by hand beside the generated file. `Agentica/Samples/Loops/Proofs/` proves the law of `samples/loops.agc`.
- The differential test runs a law as an ordinary `Bool` function on both sides.

## What is not modelled

- The stack depth (`RUNTIME-STACK-OVERFLOW`), the step limit (`RUNTIME-STEP-LIMIT`) and memory.
- A theorem can give a value where the VM runs out of one of them.

## The full design

The decisions and the options that were weighed are in [docs/translator.md](https://github.com/agentica-lang/agentica-lean/blob/main/docs/translator.md) on GitHub.
