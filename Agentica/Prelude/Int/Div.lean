import Agentica.Prelude.Int

/-!
# `Int` `/`

The VM divides with C's `/` (`vm/interp.c`, `agc_op_div_i`), which truncates
toward zero: `7 / -2` is `-3`. A divisor of 0 halts with
`RUNTIME-DIVISION-BY-ZERO`, and `Int.MIN / -1`, whose quotient `2^63` does not
fit, halts with `RUNTIME-INTEGER-OVERFLOW`. `BitVec.sdiv` truncates too, and
`Int.tdiv` is the same division on the values.
-/

namespace Agentica

/-- Agentica `a / b` on `Int` (`agc_op_div_i`), with its two checks in the
order of the C code. -/
def AInt.div (a b : AInt) : M AInt :=
  if b.bits.toInt = 0 then .error .divisionByZero
  else if a.bits.toInt = -2 ^ 63 ∧ b.bits.toInt = -1 then .error .integerOverflow
  else pure ⟨a.bits.sdiv b.bits⟩

namespace AInt

/-- Division by 0 halts. -/
theorem div_zero (a b : AInt) (h : b.bits.toInt = 0) : AInt.div a b = .error .divisionByZero := by
  simp only [AInt.div, h, ↓reduceIte]

/-- `Int.MIN / -1` halts with an overflow. -/
theorem div_overflow (a b : AInt) (ha : a.bits.toInt = -2 ^ 63) (hb : b.bits.toInt = -1) :
    AInt.div a b = .error .integerOverflow := by
  simp only [AInt.div, ha, hb, and_self, ↓reduceIte]; rfl

/-- Every other division gives the quotient truncated toward zero. -/
theorem div_ok (a b : AInt) (h0 : b.bits.toInt ≠ 0)
    (h1 : ¬ (a.bits.toInt = -2 ^ 63 ∧ b.bits.toInt = -1)) :
    ∃ c, AInt.div a b = pure c ∧ c.bits.toInt = a.bits.toInt.tdiv b.bits.toInt := by
  refine ⟨⟨a.bits.sdiv b.bits⟩, by simp only [AInt.div, h0, h1, ↓reduceIte], ?_⟩
  apply BitVec.toInt_sdiv_of_ne_or_ne
  by_cases ha : a.bits.toInt = -2 ^ 63
  · right
    intro e
    apply h1
    refine ⟨ha, ?_⟩
    rw [e]; rfl
  · left
    intro e
    apply ha
    rw [e]; rfl

/-- On `Int`s that are not negative, `/` is the division of naturals. -/
theorem div_ofNat {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (h : n ≠ 0) :
    AInt.div (ofInt m) (ofInt n) = pure (ofInt (m / n : Nat)) := by
  have em := ofInt_toInt hm
  have en := ofInt_toInt hn
  obtain ⟨c, hc, hv⟩ := div_ok (ofInt m) (ofInt n) (by rw [en]; omega) (by rw [em]; omega)
  have hq : m / n < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self m n) hm
  rw [hc, ext_toInt (a := c) (b := ofInt (m / n : Nat))
    (by rw [hv, em, en, ofInt_toInt hq, Int.tdiv_eq_ediv_of_nonneg (by omega)]; push_cast; rfl)]

/-! Edge cases, checked by the kernel (`rfl`). -/

example : AInt.div (ofInt 7) (ofInt (-2)) = pure (ofInt (-3)) := rfl

example : AInt.div (ofInt (-7)) (ofInt 2) = pure (ofInt (-3)) := rfl

example : AInt.div (ofInt 7) (ofInt 0) = .error .divisionByZero := rfl

example : AInt.div (ofInt (-9223372036854775808)) (ofInt (-1)) = .error .integerOverflow := rfl

example : AInt.div (ofInt (-9223372036854775808)) (ofInt 0) = .error .divisionByZero := rfl

example : AInt.div (ofInt (-9223372036854775808)) (ofInt 1) =
    pure (ofInt (-9223372036854775808)) := rfl

end AInt

end Agentica
