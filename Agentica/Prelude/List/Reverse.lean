import Agentica.Prelude.List.Append

/-!
# `List.reverse`

`xs.reverse` (`vm/builtins.c`, `builtin_list_reverse`, through
`agc_list_reverse` in `vm/list.c`) is a new list with the items of `xs` in the
other order; a list of fewer than two items is returned as it is. It never
halts.
-/

namespace Agentica

/-- Agentica `List.reverse(xs)` (`builtin_list_reverse`). -/
def List.reverse {α : Type} (xs : _root_.List α) : _root_.List α := _root_.List.reverse xs

namespace List

/-- The length does not change. -/
theorem length_reversed {α : Type} (xs : _root_.List α) :
    (List.reverse xs).length = xs.length := _root_.List.length_reverse

/-- Item `i` of the reversed list is item `length - 1 - i` of the list. -/
theorem getElem_reversed {α : Type} (xs : _root_.List α) (i : Nat) (h : i < xs.length) :
    (List.reverse xs)[i]'(by rw [length_reversed]; exact h) = xs[xs.length - 1 - i] :=
  _root_.List.getElem_reverse _

/-- Reversing twice gives the list back. -/
theorem reverse_twice {α : Type} (xs : _root_.List α) :
    List.reverse (List.reverse xs) = xs := _root_.List.reverse_reverse xs

/-- The reverse of `xs.push(x)` starts with `x`. -/
theorem reverse_push {α : Type} (xs : _root_.List α) (x : α) :
    List.reverse (List.append xs x) = x :: List.reverse xs := by
  simp only [List.reverse, List.append, _root_.List.reverse_append, _root_.List.reverse_singleton,
    _root_.List.singleton_append]

example : List.reverse [AInt.ofInt 1, AInt.ofInt 2, AInt.ofInt 3] =
    [AInt.ofInt 3, AInt.ofInt 2, AInt.ofInt 1] := rfl

end List

end Agentica
