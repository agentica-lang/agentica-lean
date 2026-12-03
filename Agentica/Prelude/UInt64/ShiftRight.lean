import Agentica.Prelude.Sized

/-!
# `UInt64.shift_right`

The contract (`vm/numbers.c`, `builtin_uint64_shift_right` and `shift_count`):
a negative count fails with `RUNTIME-INVALID-COUNT`; a count of 64 or more
gives `0`; otherwise the bits move right, zeros coming in.
-/

namespace Agentica

/-- Agentica `UInt64.shift_right(a, count)`, step by step as
`builtin_uint64_shift_right`. -/
def AUInt64.shift_right (a : AUInt64) (count : AInt) : M AUInt64 :=
  if count.bits.toInt < 0 then .error .invalidCount
  else if count.bits.toNat ≥ 64 then .ok ⟨0⟩
  else .ok ⟨a.bits >>> count.bits.toNat⟩

namespace AUInt64

/-- A count `n` below 64 divides the value by `2^n`, rounding down. -/
theorem shift_right_lit (a : AUInt64) (n : Nat) (h : n < 64) :
    AUInt64.shift_right a (AInt.ofInt n) = .ok ⟨a.bits >>> n⟩ := by
  have hi : (AInt.ofInt n).bits.toInt = n := AInt.ofInt_toInt (by omega)
  have hn : (AInt.ofInt n).bits.toNat = n := by
    have := AInt.toInt_eq_toNat_of_nonneg (x := (AInt.ofInt n).bits) (by omega)
    omega
  have h1 : ¬ (AInt.ofInt n).bits.toInt < 0 := by omega
  have h2 : ¬ n ≥ 64 := by omega
  simp only [shift_right, h1, hn, h2, ↓reduceIte]

/-- A negative count is the error `RUNTIME-INVALID-COUNT`. -/
theorem shift_right_of_neg (a : AUInt64) (count : AInt) (h : count.bits.toInt < 0) :
    AUInt64.shift_right a count = .error .invalidCount := by
  simp only [shift_right, h, ↓reduceIte]

/-! Examples (agentica 0.41.0). -/

example : AUInt64.shift_right (AUInt64.ofInt (-1)) (AInt.ofInt 60) = .ok (AUInt64.ofInt 15) := rfl

example : AUInt64.shift_right (AUInt64.ofInt (-1)) (AInt.ofInt 64) = .ok (AUInt64.ofInt 0) := rfl

example : AUInt64.shift_right (AUInt64.ofInt 1) (AInt.ofInt (-1)) = .error .invalidCount := rfl

end AUInt64

end Agentica
