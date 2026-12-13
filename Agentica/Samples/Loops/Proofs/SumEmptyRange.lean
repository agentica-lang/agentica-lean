import Agentica.Samples.Loops

/-!
# The law `sum_empty_range`

`samples/loops.agc` states one law, `sum_empty_range`, and the translator
writes its proposition into `Agentica/Samples/Loops.lean` as
`sum_empty_range_law`: for every `a`, `sum_empty_range a` is `.ok true`.

The proof is by hand and in its own module, so a regenerated translation
never carries a proof with it, and a change that breaks the law breaks this
file. It says what the law claims and nothing else: `a...a` is empty, so
`sum_range a a` is `0` at every `a`, and `0 == 0` is `true`.

The other half of the claim — that the translated `sum_empty_range` is what
the VM runs — is the differential test's (`scripts/difftest.py`), which runs
it at the signed extremes and elsewhere.
-/

namespace Agentica.Samples.Loops

/-- `a...a` has no value, so its sum is `0`, at every `a`, `Int.MIN` and
`Int.MAX` included. -/
theorem sum_range_self (a : AInt) : sum_range a a = .ok (AInt.ofInt 0) := by
  simp [sum_range, Agentica.Range.exclusive]
  rfl

/-- The law of `samples/loops.agc`, as the translator wrote it: `.ok true` at
every `a`. A runtime error is not `.ok true`, so a version that halted would
not satisfy it. -/
theorem sum_empty_range_law_holds : sum_empty_range_law := by
  intro a
  simp [sum_empty_range, sum_range, Agentica.Range.exclusive, Agentica.AInt.eq]
  rfl

/-- The same claim without the `Prop` the translator wrote: it is what the
proof above gives, and it keeps the statement readable to a reader of the law
alone. -/
theorem sum_empty_range_true (a : AInt) : sum_empty_range a = .ok true :=
  sum_empty_range_law_holds a

end Agentica.Samples.Loops
