import Agentica.Prelude.List
import Agentica.Prelude.Int.Compare
import Agentica.Prelude.List.Append
import Agentica.Prelude.List.Reverse

/-!
# `List.include?` on `List[Int]`

`xs.include?(x)` is a prelude function written in Agentica: on a
`List[Int]` the checker calls `include_int` (`compiler/catalog/prelude_data.agc`,
`stdlib/prelude/list.agc`), a loop that returns `true` at the first item
`== x` and `false` after the last. It never halts. Only the `Int` body is
modelled: the generic one compares with `Value.equal`, and the `Float` one
never finds a NaN.
-/

namespace Agentica

/-- Agentica `List.include?(xs, x)` on `List[Int]` (`include_int`), step by
step: the first item that is `==` to `x` stops the loop. -/
def List.include? : _root_.List AInt → AInt → Bool
  | [], _ => false
  | y :: ys, x => if AInt.eq y x then true else List.include? ys x

namespace List

/-- `include?` is membership. -/
theorem include?_iff (xs : _root_.List AInt) (x : AInt) : List.include? xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [List.include?]
  | cons y ys ih =>
    simp only [List.include?, AInt.eq, _root_.List.mem_cons]
    by_cases h : y = x
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · exact Or.inr
      · rintro (e | m)
        · exact absurd e.symm h
        · exact m

/-- An appended item is a member. -/
theorem include?_push_self (xs : _root_.List AInt) (x : AInt) :
    List.include? (List.append xs x) x = true := by
  rw [include?_iff]; simp [List.append]

/-- A list and its reverse have the same members. -/
theorem include?_reverse (xs : _root_.List AInt) (x : AInt) :
    List.include? (List.reverse xs) x = List.include? xs x := by
  apply Bool.eq_iff_iff.mpr
  rw [include?_iff, include?_iff, List.reverse, _root_.List.mem_reverse]

example : List.include? [AInt.ofInt 1, AInt.ofInt (-2)] (AInt.ofInt (-2)) = true := rfl

example : List.include? [AInt.ofInt 1, AInt.ofInt (-2)] (AInt.ofInt 2) = false := rfl

example : List.include? [] (AInt.ofInt 0) = false := rfl

end List

end Agentica
