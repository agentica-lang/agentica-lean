import Agentica.Prelude.Int

/-!
# The values of a `for` over a range

`for i in a...b` and `for i in a..b` do not build a range: the VM reads the
two ends once, runs no pass when the range is empty, and counts a register
from `a` to the last value, testing for the last value before it adds one, so
the counter never overflows (agentica `compiler/lower/lower_stmt.agc`,
`lower_range_for`). The translator writes such a loop as a Lean `for` over
the list of those values.
-/

namespace Agentica

/-- The values `a`, `a + 1`, ..., `b - 1` of `a...b`, as the VM counts them;
empty when `b ≤ a`. -/
def Range.exclusive (a b : AInt) : List AInt :=
  (List.range (b.bits.toInt - a.bits.toInt).toNat).map fun (k : Nat) => AInt.ofInt (a.bits.toInt + k)

/-- The values `a`, `a + 1`, ..., `b` of `a..b`, as the VM counts them; empty
when `b < a`. -/
def Range.inclusive (a b : AInt) : List AInt :=
  (List.range (b.bits.toInt - a.bits.toInt + 1).toNat).map fun (k : Nat) => AInt.ofInt (a.bits.toInt + k)

namespace Range

theorem length_exclusive (a b : AInt) :
    (Range.exclusive a b).length = (b.bits.toInt - a.bits.toInt).toNat := by
  simp [Range.exclusive]

theorem length_inclusive (a b : AInt) :
    (Range.inclusive a b).length = (b.bits.toInt - a.bits.toInt + 1).toNat := by
  simp [Range.inclusive]

/-- Value `k` of a range from `a` keeps its value `a + k`: it lies between the
two ends, which are 64-bit values. -/
theorem toInt_value (a : AInt) (k : Nat) (hk : a.bits.toInt + k < 2 ^ 63) :
    (AInt.ofInt (a.bits.toInt + k)).bits.toInt = a.bits.toInt + k := by
  have := a.bits.le_toInt
  simp only [AInt.ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

/-- An `Int` read back from its value is itself. -/
theorem ofInt_self (x : AInt) : AInt.ofInt x.bits.toInt = x := by
  cases x
  simp [AInt.ofInt]

/-- `x` is a value of `a...b` exactly when `a ≤ x < b`. -/
theorem mem_exclusive (a b x : AInt) :
    x ∈ Range.exclusive a b ↔ a.bits.toInt ≤ x.bits.toInt ∧ x.bits.toInt < b.bits.toInt := by
  have hb := b.bits.toInt_lt
  have ha := a.bits.le_toInt
  simp only [Range.exclusive, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [toInt_value a k (by omega)]
    omega
  · intro ⟨h1, h2⟩
    refine ⟨(x.bits.toInt - a.bits.toInt).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show a.bits.toInt + (x.bits.toInt - a.bits.toInt) =
      x.bits.toInt by omega, ofInt_self]

/-- `x` is a value of `a..b` exactly when `a ≤ x ≤ b`. -/
theorem mem_inclusive (a b x : AInt) :
    x ∈ Range.inclusive a b ↔ a.bits.toInt ≤ x.bits.toInt ∧ x.bits.toInt ≤ b.bits.toInt := by
  have hb := b.bits.toInt_lt
  have ha := a.bits.le_toInt
  simp only [Range.inclusive, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [toInt_value a k (by omega)]
    omega
  · intro ⟨h1, h2⟩
    refine ⟨(x.bits.toInt - a.bits.toInt).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show a.bits.toInt + (x.bits.toInt - a.bits.toInt) =
      x.bits.toInt by omega, ofInt_self]

example : Range.exclusive (AInt.ofInt 1) (AInt.ofInt 4) =
    [AInt.ofInt 1, AInt.ofInt 2, AInt.ofInt 3] := by decide

example : Range.inclusive (AInt.ofInt (-1)) (AInt.ofInt 1) =
    [AInt.ofInt (-1), AInt.ofInt 0, AInt.ofInt 1] := by decide

example : Range.exclusive (AInt.ofInt 3) (AInt.ofInt 3) = [] := by decide

example : Range.inclusive (AInt.ofInt 3) (AInt.ofInt 2) = [] := by decide

/-- `0...n` as the values `0`, ..., `n - 1`. -/
theorem exclusive_zero (n : Nat) (hn : n < 2 ^ 63) :
    Range.exclusive (AInt.ofInt 0) (AInt.ofInt n) =
      (_root_.List.range n).map fun (j : Nat) => AInt.ofInt j := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  simp only [Range.exclusive, h0, AInt.ofInt_toInt hn, Int.sub_zero, Int.toNat_natCast,
    Int.zero_add]

end Range

end Agentica
