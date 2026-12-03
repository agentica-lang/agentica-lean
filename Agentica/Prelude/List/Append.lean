import Agentica.Prelude.List

/-!
# `List.append` (`xs.push(x)`)

`xs.push(x)` is an alias: the checker resolves it to `List.append`
(`compiler/check/check_tables.agc`). The VM returns a new list with `x` after
the items of `xs` and leaves `xs` as it was (`vm/builtins.c`,
`builtin_list_append`, through `agc_list_append` in `vm/list.c`). It never
halts with a runtime error: the length is `agc_size_add(len, 1)`, which can
only fail with out of memory (see the size bound in
`Agentica/Prelude/List.lean`).
-/

namespace Agentica

/-- Agentica `List.append(xs, x)`, also `xs.push(x)` (`builtin_list_append`). -/
def List.append {α : Type} (xs : _root_.List α) (x : α) : _root_.List α := xs ++ [x]

namespace List

/-- The new list has one more item. -/
theorem length_append {α : Type} (xs : _root_.List α) (x : α) :
    (List.append xs x).length = xs.length + 1 := by
  simp only [List.append, _root_.List.length_append, _root_.List.length_singleton]

/-- The items of `xs` keep their places. -/
theorem getElem_append_lt {α : Type} (xs : _root_.List α) (x : α) (i : Nat) (h : i < xs.length) :
    (List.append xs x)[i]'(by rw [length_append]; omega) = xs[i] := by
  simp only [List.append]
  exact _root_.List.getElem_append_left h

/-- The new item is the last one. -/
theorem getElem_append_last {α : Type} (xs : _root_.List α) (x : α) :
    (List.append xs x)[xs.length]'(by rw [length_append]; omega) = x := by
  simp only [List.append, _root_.List.getElem_concat_length]

/-- Read back with `xs[size]`, the new list gives the new item. -/
theorem at_append_size {α : Type} (xs : _root_.List α) (x : α) (h : xs.length + 1 < 2 ^ 63) :
    List.at (List.append xs x) (List.size xs) = .ok x := by
  have e : List.size xs = AInt.ofInt xs.length := by
    simp only [List.size, AInt.ofInt, BitVec.ofInt_natCast]
  rw [e, at_ofInt _ _ (by rw [length_append]; omega) (by rw [length_append]; omega),
    getElem_append_last]

example : List.append [AInt.ofInt 1] (AInt.ofInt 2) = [AInt.ofInt 1, AInt.ofInt 2] := rfl

end List

end Agentica
