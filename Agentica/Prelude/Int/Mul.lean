import Agentica.Prelude.Int

/-!
# `Int` `*`

The VM multiplies with `__builtin_mul_overflow` (`vm/interp.c`,
`agc_op_mul_i`): when the exact product does not fit in 64 bits, the program
halts with `RUNTIME-INTEGER-OVERFLOW`. It never wraps. `BitVec.smulOverflow`
is that test.
-/

namespace Agentica

/-- Agentica `a * b` on `Int` (`agc_op_mul_i`): the exact product, or
`RUNTIME-INTEGER-OVERFLOW`. -/
def AInt.mul (a b : AInt) : M AInt :=
  if a.bits.smulOverflow b.bits then .error .integerOverflow else pure ⟨a.bits * b.bits⟩

namespace AInt

/-- When the exact product fits in 64 bits, `a * b` is that product. -/
theorem mul_ok (a b : AInt) (h : -2 ^ 63 ≤ a.bits.toInt * b.bits.toInt)
    (h' : a.bits.toInt * b.bits.toInt < 2 ^ 63) :
    ∃ c, AInt.mul a b = pure c ∧ c.bits.toInt = a.bits.toInt * b.bits.toInt := by
  have hno : ¬ a.bits.smulOverflow b.bits = true := by
    simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq]; omega
  exact ⟨_, by simp only [AInt.mul, hno, ↓reduceIte, Bool.false_eq_true],
    BitVec.toInt_mul_of_not_smulOverflow hno⟩

/-- When the exact product does not fit in 64 bits, `a * b` halts. -/
theorem mul_overflow (a b : AInt)
    (h : a.bits.toInt * b.bits.toInt < -2 ^ 63 ∨ 2 ^ 63 ≤ a.bits.toInt * b.bits.toInt) :
    AInt.mul a b = .error .integerOverflow := by
  have ho : a.bits.smulOverflow b.bits = true := by
    simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq]; omega
  simp only [AInt.mul, ho, ↓reduceIte]

/-- On `Int`s that are not negative, with a product below `2^63`, `*` is the
product of naturals. -/
theorem mul_ofNat {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (h : m * n < 2 ^ 63) :
    AInt.mul (ofInt m) (ofInt n) = pure (ofInt (m * n : Nat)) := by
  have em := ofInt_toInt hm
  have en := ofInt_toInt hn
  obtain ⟨c, hc, hv⟩ := mul_ok (ofInt m) (ofInt n) (by rw [em, en]; omega)
    (by rw [em, en]; exact_mod_cast h)
  rw [hc, ext_toInt (a := c) (b := ofInt (m * n : Nat)) (by rw [hv, em, en, ofInt_toInt h]; push_cast; rfl)]

/-! Edge cases, checked by the kernel (`rfl`). -/

example : AInt.mul (ofInt 4294967296) (ofInt 2147483648) = .error .integerOverflow := rfl

example : AInt.mul (ofInt (-4294967296)) (ofInt 2147483648) = pure (ofInt (-9223372036854775808)) :=
  rfl

example : AInt.mul (ofInt (-9223372036854775808)) (ofInt (-1)) = .error .integerOverflow := rfl

example : AInt.mul (ofInt (-3)) (ofInt 7) = pure (ofInt (-21)) := rfl

end AInt

end Agentica
