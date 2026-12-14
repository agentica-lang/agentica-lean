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
- Local bindings, new values of locals and parameters, `if`, `return`, calls of private functions of the same file, and calls of functions of another file where the job names that file's translation in `imports`.
- `for` over a `List` or a literal range, with `next` and `break`.
- Structs and enums of the same file: building one with every field written, reading a field, `with`, and a variant with its payload. `Optional`: `some` and `none`. A `case` statement over an enum or an `Optional`, with `_`, a variant and its bindings (`samples/records.agc`).

## What it refuses

- `while`.
- Anything else outside the subset, unless the job names its place as a cutoff (below).
- A struct built without one of its fields (its default), a generic or private struct, a type that holds itself, and a type of another file.
- A `case` with a guard, a nested or literal pattern, an `ok` or `error` pattern, or a `case` as a value.
- A `for` over `Bytes` or a `Set`.
- A `for` over a range that is held in a variable.
- Recursion, except a function that calls itself on the tail of a `List` parameter: it starts with `return ... if xs.empty?` (or is `if xs.empty? ... else ... end`) and passes `xs.drop(1)`. Lean checks that the Lean function ends (`samples/lists.agc`); on the VM a self-call that is not the last step still halts with `RUNTIME-STACK-OVERFLOW` after about 10000 levels, which the model does not show. Mutual recursion and recursion inside a block are refused too.

## Cutoffs

A job can name the place of an expression the translator refuses, as a cutoff of one function (`cutoffs` in `translator/main.agc`). The translation writes `Agentica.cutoff` there: an outcome that is not `.ok` and not a VM error. So no theorem passes a path that reaches it, and a proof about the function must show its guards keep the inputs away from it. The VM still runs the real expression, and the differential test does not compare a case that reaches a cutoff in Lean.

`volume` of ml's `torch_shapes.agc` builds the message of a negative dimension from the shape, a `List` interpolation. That message is its cutoff, and the law `volume_matches` proves it is not reached when no dimension is negative.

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
- A law may carry a precondition: another `Bool` function over the same parameters, named in the job's `requires` map. Then the proposition is the implication from the precondition being `.ok true` (a runtime error there is not success), and the translator also writes `NAME_law_witness`, that the precondition holds for some input, so an impossible precondition cannot pass silently:

```lean
def ten_div_mul_law : Prop :=
  ∀ (n : AInt), Agentica.Samples.Loops.small_divisor n = .ok true → Agentica.Samples.Loops.ten_div_mul n = .ok true

def ten_div_mul_law_witness : Prop :=
  ∃ (n : AInt), Agentica.Samples.Loops.small_divisor n = .ok true
```

- The translator refuses a law that is not a `Bool` function, is not one of the job's functions, is listed twice, or whose `NAME_law` name is already a function; and likewise a precondition that is not a `Bool` function of the job's functions over the law's parameters, is the law itself, or whose `NAME_law_witness` name is already a function.
- The proofs are not generated: they are written by hand beside the generated file. `Agentica/Samples/Loops/Proofs/` proves the laws of `samples/loops.agc`, both halves of the preconditioned one included.
- One law is over ml's `ShapeRules`: `tiled_key_head_in_range`, under the precondition `tiled_key_head_valid` (`v_index >= 0 and k_heads >= 1`), proved in `Agentica/Ml/Tensor/ShapeRules/Proofs/TiledKeyHeadRange.lean`. It lives in `ml/shape_laws.agc`, which calls the pinned vendor function; its job names the vendor translation in `imports`, so the call is written by its full name and the function is not translated again.
- The differential test runs a law, and its precondition when it has one, as ordinary `Bool` functions on both sides.

## What is not modelled

- The stack depth (`RUNTIME-STACK-OVERFLOW`), the step limit (`RUNTIME-STEP-LIMIT`) and memory.
- A theorem can give a value where the VM runs out of one of them.

## The full design

The decisions and the options that were weighed are in [docs/translator.md](https://github.com/agentica-lang/agentica-lean/blob/main/docs/translator.md) on GitHub.
