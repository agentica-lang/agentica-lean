import Agentica.Samples.Records

/-!
# The law `normalize_twice`

`samples/records.agc` states the law `normalize_twice`: normalizing a span
twice gives the same ends as normalizing it once. `normalize` never halts,
and its result has its ends in order, so the second call returns it as it is.
-/

namespace Agentica.Samples.Records

/-- `normalize` never halts: it is the span, or the span with its ends
swapped. -/
theorem normalize_eq (span : Span) :
    normalize span = .ok (if span.low.bits.toInt ≤ span.high.bits.toInt then span
      else { span with low := span.high, high := span.low }) := by
  by_cases h : span.low.bits.toInt ≤ span.high.bits.toInt
  · simp [normalize, AInt.le, h]; rfl
  · simp [normalize, AInt.le, h]; rfl

/-- A normalized span is in order, so normalizing it again changes nothing. -/
theorem normalize_normalize (span : Span) (s : Span) (h : normalize span = .ok s) :
    normalize s = .ok s := by
  rw [normalize_eq] at h
  rw [normalize_eq]
  cases h
  by_cases hs : span.low.bits.toInt ≤ span.high.bits.toInt
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    have : span.high.bits.toInt ≤ span.low.bits.toInt := by omega
    simp [this]

/-- The law of `samples/records.agc`, as the translator wrote it. -/
theorem normalize_twice_law_holds : normalize_twice_law := by
  intro low high
  have h1 := normalize_eq { low := low, high := high }
  obtain ⟨s, hs⟩ : ∃ s, normalize { low := low, high := high } = .ok s := ⟨_, h1⟩
  have h2 := normalize_normalize _ s hs
  simp [normalize_twice, hs, h2, bind, Except.bind, AInt.eq]
  rfl

end Agentica.Samples.Records
