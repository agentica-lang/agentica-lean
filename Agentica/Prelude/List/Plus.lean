import Agentica.Prelude.List.Append

/-!
# `List` `+`

`a + b` (`vm/builtins.c`, `builtin_list_concat`, through `agc_list_concat` in
`vm/list.c`) is a new list with the items of `a` then those of `b`. It never
halts with a runtime error: the only failure is out of memory on the length
(`agc_size_add`), as for `Agentica/Prelude/List/Append.lean`.
-/

namespace Agentica

/-- Agentica `a + b` on `List` (`builtin_list_concat`). -/
def List.plus {α : Type} (a b : _root_.List α) : _root_.List α := a ++ b

namespace List

/-- The lengths add. -/
theorem length_plus {α : Type} (a b : _root_.List α) :
    (List.plus a b).length = a.length + b.length := _root_.List.length_append

/-- Below the length of `a`, the items are those of `a`. -/
theorem getElem_plus_left {α : Type} (a b : _root_.List α) (i : Nat) (h : i < a.length) :
    (List.plus a b)[i]'(by rw [length_plus]; omega) = a[i] :=
  _root_.List.getElem_append_left h

/-- From the length of `a` on, the items are those of `b`. -/
theorem getElem_plus_right {α : Type} (a b : _root_.List α) (i : Nat) (h : i < b.length) :
    (List.plus a b)[a.length + i]'(by rw [length_plus]; omega) = b[i] := by
  simp only [List.plus, _root_.List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- `+` is associative. -/
theorem plus_assoc {α : Type} (a b c : _root_.List α) :
    List.plus (List.plus a b) c = List.plus a (List.plus b c) := _root_.List.append_assoc ..

/-- `a.push(x)` is `a + [x]`. -/
theorem plus_singleton {α : Type} (a : _root_.List α) (x : α) :
    List.plus a [x] = List.append a x := rfl

example : List.plus [AInt.ofInt 1] [AInt.ofInt 2, AInt.ofInt 3] =
    [AInt.ofInt 1, AInt.ofInt 2, AInt.ofInt 3] := rfl

end List

end Agentica
