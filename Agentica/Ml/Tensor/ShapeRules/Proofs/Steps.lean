import Agentica.Prelude.Int
import Agentica.Prelude.Int.Arith
import Agentica.Prelude.Int.Mul
import Agentica.Prelude.Int.Div

/-!
# Steps of the `Int` operations, for the proofs of ml's shape code

An `Int` operation either gives the exact value or halts with an overflow.
`add_cases`, `sub_cases` and `mul_cases` say which, for any two operands, so a
proof about a function that chains them splits on each operation once and
reads the bounds with `omega`. The values of the literals the translation
writes are simp lemmas.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-- Every `Int` is in the range of 64 bits. -/
theorem iv_bounds (a : AInt) : -2 ^ 63 ≤ a.bits.toInt ∧ a.bits.toInt < 2 ^ 63 := by
  have h1 := BitVec.le_two_mul_toInt (x := a.bits)
  have h2 := BitVec.two_mul_toInt_lt (x := a.bits)
  constructor <;> omega

@[simp] theorem v0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
@[simp] theorem v1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
@[simp] theorem v2 : (AInt.ofInt 2).bits.toInt = 2 := by decide
@[simp] theorem vmax : (AInt.ofInt 9223372036854775807).bits.toInt = 9223372036854775807 := by decide

/-- `a + b` is the sum, or halts with an overflow when the sum is out of range. -/
theorem add_cases (a b : AInt) :
    (∃ c, AInt.add a b = .ok c ∧ c.bits.toInt = a.bits.toInt + b.bits.toInt ∧
      -2 ^ 63 ≤ a.bits.toInt + b.bits.toInt ∧ a.bits.toInt + b.bits.toInt < 2 ^ 63) ∨
    (AInt.add a b = .error .integerOverflow ∧
      (a.bits.toInt + b.bits.toInt < -2 ^ 63 ∨ 2 ^ 63 ≤ a.bits.toInt + b.bits.toInt)) := by
  by_cases h : -2 ^ 63 ≤ a.bits.toInt + b.bits.toInt ∧ a.bits.toInt + b.bits.toInt < 2 ^ 63
  · obtain ⟨c, hc, hv⟩ := AInt.add_ok a b h.1 h.2
    exact Or.inl ⟨c, hc, hv, h.1, h.2⟩
  · exact Or.inr ⟨AInt.add_overflow a b (by omega), by omega⟩

/-- `a - b` is the difference, or halts with an overflow when it is out of range. -/
theorem sub_cases (a b : AInt) :
    (∃ c, AInt.sub a b = .ok c ∧ c.bits.toInt = a.bits.toInt - b.bits.toInt ∧
      -2 ^ 63 ≤ a.bits.toInt - b.bits.toInt ∧ a.bits.toInt - b.bits.toInt < 2 ^ 63) ∨
    (AInt.sub a b = .error .integerOverflow ∧
      (a.bits.toInt - b.bits.toInt < -2 ^ 63 ∨ 2 ^ 63 ≤ a.bits.toInt - b.bits.toInt)) := by
  by_cases h : -2 ^ 63 ≤ a.bits.toInt - b.bits.toInt ∧ a.bits.toInt - b.bits.toInt < 2 ^ 63
  · obtain ⟨c, hc, hv⟩ := AInt.sub_ok a b h.1 h.2
    exact Or.inl ⟨c, hc, hv, h.1, h.2⟩
  · exact Or.inr ⟨AInt.sub_overflow a b (by omega), by omega⟩

/-- `a * b` is the product, or halts with an overflow when it is out of range. -/
theorem mul_cases (a b : AInt) :
    (∃ c, AInt.mul a b = .ok c ∧ c.bits.toInt = a.bits.toInt * b.bits.toInt ∧
      -2 ^ 63 ≤ a.bits.toInt * b.bits.toInt ∧ a.bits.toInt * b.bits.toInt < 2 ^ 63) ∨
    (AInt.mul a b = .error .integerOverflow ∧
      (a.bits.toInt * b.bits.toInt < -2 ^ 63 ∨ 2 ^ 63 ≤ a.bits.toInt * b.bits.toInt)) := by
  by_cases h : -2 ^ 63 ≤ a.bits.toInt * b.bits.toInt ∧ a.bits.toInt * b.bits.toInt < 2 ^ 63
  · obtain ⟨c, hc, hv⟩ := AInt.mul_ok a b h.1 h.2
    exact Or.inl ⟨c, hc, hv, h.1, h.2⟩
  · exact Or.inr ⟨AInt.mul_overflow a b (by omega), by omega⟩

/-- `a / b` with `b` positive is the quotient, which is the floor for `a` not negative. -/
theorem div_pos (a b : AInt) (hb : 1 ≤ b.bits.toInt) :
    ∃ c, AInt.div a b = .ok c ∧ c.bits.toInt = a.bits.toInt.tdiv b.bits.toInt := by
  obtain ⟨c, hc, hv⟩ := AInt.div_ok a b (by omega) (by omega)
  exact ⟨c, hc, hv⟩

end Agentica.Ml.Tensor.ShapeRules.Proofs
