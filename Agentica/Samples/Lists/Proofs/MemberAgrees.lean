import Agentica.Samples.Lists

/-!
# The law `member_agrees`

`samples/lists.agc` states the law `member_agrees`: the recursive `member`
gives the same answer as the builtin `include?`, for every list and value.
The translator writes `member` by structural recursion on the list, so the
proof is an induction on it.
-/

namespace Agentica.Samples.Lists

/-- `member` never halts and is the builtin `include?`. -/
theorem member_eq (items : List AInt) (value : AInt) :
    member items value = .ok (Agentica.List.include? items value) := by
  induction items with
  | nil => rfl
  | cons y ys ih =>
    have h0 : Agentica.List.at (y :: ys) (AInt.ofInt 0) = .ok y := rfl
    simp only [member, h0, Agentica.List.include?, bind, Except.bind]
    by_cases h : AInt.eq y value = true
    · simp only [h, ↓reduceIte]; rfl
    · simp only [Bool.not_eq_true] at h
      simp only [h, ih]
      simp

/-- The law of `samples/lists.agc`, as the translator wrote it. -/
theorem member_agrees_law_holds : member_agrees_law := by
  intro items value
  cases h : Agentica.List.include? items value <;>
    simp [member_agrees, member_eq, h] <;> rfl

end Agentica.Samples.Lists
