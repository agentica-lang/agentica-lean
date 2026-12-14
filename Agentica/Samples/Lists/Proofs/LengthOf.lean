import Agentica.Samples.Lists
import Agentica.Prelude.Int.Arith

/-!
# `length_of` is `List.size`

Below the size bound of `Agentica/Prelude/List.lean`, the recursive
`length_of` of `samples/lists.agc` counts to the builtin size and never
overflows `Int`. The proof is an induction on the list, as the translation is
a structural recursion on it. It says nothing about the depth of the calls:
`1 + length_of(...)` is not a tail call, so on the VM a list of more than
about 10000 items halts with `RUNTIME-STACK-OVERFLOW` (`AGC_MAX_DEPTH`), which
the model does not show.
-/

namespace Agentica.Samples.Lists

theorem length_of_eq (items : List AInt) (h : items.length < 2 ^ 63) :
    length_of items = .ok (AInt.ofInt items.length) := by
  induction items with
  | nil => rfl
  | cons y ys ih =>
    have hs : ys.length < 2 ^ 63 := by simp at h; omega
    simp only [length_of, ih hs, bind, Except.bind]
    have := AInt.add_ofNat (m := 1) (n := ys.length) (by simp at h; omega)
    simp only [Int.natCast_one] at this
    rw [this, List.length_cons, Nat.add_comm]
    rfl

/-- The same as the builtin `List.size`. -/
theorem length_of_size (items : List AInt) (h : items.length < 2 ^ 63) :
    length_of items = .ok (Agentica.List.size items) := by
  rw [length_of_eq items h]
  simp [AInt.ofInt, Agentica.List.size, BitVec.ofInt_natCast]

end Agentica.Samples.Lists
