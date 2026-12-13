import Agentica.Samples.Loops

/-!
# The law `ten_div_mul` under its precondition

`samples/loops.agc` states a second law, `ten_div_mul`: `(10 / n) * n == 10`.
Unconditionally it is false (at `n = 3` the product is `9`), and at `n = 0`
it halts with a division by zero, so it needs a precondition. The job in
`translator/main.agc` lists `small_divisor` as that precondition (`n` is one
of `1`, `2`, `5`, `10`), and the translator writes two propositions into
`Agentica/Samples/Loops.lean`: `ten_div_mul_law`, the implication from the
precondition, and `ten_div_mul_law_witness`, that the precondition holds for
some input.

Both proofs are by hand and in their own module, so a regenerated translation
never carries a proof with it, and a change that breaks either proposition
breaks this file. The implication is by cases on the four values the
precondition allows: at each one the division and the multiplication are
concrete computations, checked by `rfl`, and outside them the precondition
is `.ok false`, never `.ok true`, so the hypothesis cannot hold. A runtime
error in the precondition or in the law is not `.ok true`, so neither
satisfies the implication by accident.

The other half of the claim — that the translated `ten_div_mul` and
`small_divisor` are what the VM runs — is the differential test's
(`scripts/difftest.py`), which runs them at the signed extremes, at `0`, and
elsewhere.
-/

namespace Agentica.Samples.Loops

/-- The law of `samples/loops.agc` under its precondition, as the translator
wrote it: where `small_divisor` is `.ok true`, `ten_div_mul` is `.ok true`. -/
theorem ten_div_mul_law_holds : ten_div_mul_law := by
  intro n h
  by_cases h1 : n = AInt.ofInt 1
  · subst h1
    rfl
  · by_cases h2 : n = AInt.ofInt 2
    · subst h2
      rfl
    · by_cases h5 : n = AInt.ofInt 5
      · subst h5
        rfl
      · by_cases h10 : n = AInt.ofInt 10
        · subst h10
          rfl
        · simp [small_divisor, AInt.eq, h1, h2, h5, h10] at h
          cases h

/-- The witness of `samples/loops.agc`, as the translator wrote it:
`small_divisor` is `.ok true` for some input (`n = 1`), so the precondition
is not impossible and the implication above is not vacuous. -/
theorem ten_div_mul_law_witness_holds : ten_div_mul_law_witness := by
  refine ⟨AInt.ofInt 1, ?_⟩
  rfl

/-- The same implication without the `Prop` the translator wrote: it is what
the proof above gives, and it keeps the statement readable to a reader of
the law alone. -/
theorem ten_div_mul_true_of_small_divisor (n : AInt) (h : small_divisor n = .ok true) :
    ten_div_mul n = .ok true :=
  ten_div_mul_law_holds n h

/-- The same witness without the `Prop` the translator wrote. -/
theorem small_divisor_witness : ∃ n, small_divisor n = .ok true :=
  ten_div_mul_law_witness_holds

end Agentica.Samples.Loops
