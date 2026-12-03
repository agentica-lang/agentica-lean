---
title: Examples
description: Three small examples from the repo, a translated function, a theorem about translated code and the GQA fold of ml.
weight: 30
---

# Examples

Each example is real code from the repo, and each one names the file it comes from.

## A function and the Lean the translator writes

`samples/loops.agc` (lines 38 to 43) has this function:

```agentica
## `start + 1`, an error for a negative `start`.
def step(start: Int) -> Result[Int]
  return error("negative #{start}") if start < 0

  ok(start + 1)
end
```

The translator writes it to `Agentica/Samples/Loops.lean` (lines 53 to 57). Do not edit that file by hand:

```lean
def step (start : AInt) : M (Result AInt) := do
  if Agentica.AInt.lt start (Agentica.AInt.ofInt 0) then
    return .error { message := "negative " ++ Agentica.String.from_int start }
  let t1 ← Agentica.AInt.add start (Agentica.AInt.ofInt 1)
  return .ok t1
```

The `←` marks the `+`, which halts on overflow. The `<` test is a plain function, so it has no `←`.

## A theorem about translated code

`Agentica/Std/Binary/Proofs/RoundTrip.lean` proves that each writer gives bytes that its reader turns back into the same value.
This is the statement for `write_u16_le`, from line 83:

```lean
/-- `write_u16_le` never halts, and `read_u16_le` at offset 0 of its bytes
gives the value back. -/
theorem write_u16_le_round_trip (v : AUInt16) :
    ∃ b, write_u16_le v = pure b ∧ b.data.size = 2 ∧
      read_u16_le b (AInt.ofInt 0) = pure (.ok v) := by
```

Both `write_u16_le` and `read_u16_le` are in `Agentica/Std/Binary.lean`, which the translator writes from `std/binary`.
The proof is in the file, and the Lean kernel checks it.

## The GQA fold of ml

The fold of grouped-query attention moves no data: a query head and its position have one row-major offset in the folded shape.
The hand model is `offset_fold` in `Agentica/Model/Gqa.lean`:

```lean
/-- The fold is a reshape: query head `h`, position `i` and its folded row
have one row-major offset. -/
theorem offset_fold (b kv group s d bi h i di : Nat) :
    offset [b, kv * group, s, d] [bi, h, i, di] =
      offset [b, kv, group * s, d] ([bi] ++ folded_index h i group s ++ [di]) := by
```

`Agentica/Ml/Tensor/ShapeRules/Proofs/Gqa.lean` links the hand model to the translated code.
Its `offset_fold` says that the translated `ShapeRules.offset` gives the same offset, when no step halts.
Its two hypotheses say that the index is inside the box and that the volume fits in an `Int`:

```lean
theorem offset_fold (b kv group s d bi h i di : Nat)
    (hin : InBox [bi, h, i, di] [b, kv * group, s, d])
    (hv : volume [b, kv * group, s, d] < 2 ^ 63) :
    ShapeRules.offset (ints [b, kv * group, s, d]) (ints [bi, h, i, di]) =
        pure (AInt.ofInt (Model.offset [b, kv * group, s, d] [bi, h, i, di])) ∧
      ShapeRules.offset (ints [b, kv, group * s, d])
          (ints ([bi] ++ Model.folded_index h i group s ++ [di])) =
        pure (AInt.ofInt (Model.offset [b, kv * group, s, d] [bi, h, i, di])) := by
```

The proof of this theorem uses `Model.offset_fold`.
The ml code it is about is the commit in `ml-commit`, so the proof holds for that commit.
