import Agentica.Prelude.Int.Div

/-!
# `Int` `%`

The VM takes the remainder with C's `%` (`vm/interp.c`, `agc_op_mod_i`), whose
sign is the sign of the dividend: `7 % -2` is `1`, `-7 % 2` is `-1`. A
divisor of 0 halts with `RUNTIME-DIVISION-BY-ZERO`. A divisor of -1 gives 0
without dividing, so `Int.MIN % -1` does not halt. `BitVec.srem` is the same
remainder, and `Int.tmod` is it on the values.
-/

namespace Agentica

/-- Agentica `a % b` on `Int` (`agc_op_mod_i`), step by step. -/
def AInt.mod (a b : AInt) : M AInt :=
  if b.bits.toInt = 0 then .error .divisionByZero
  else if b.bits.toInt = -1 then pure ⟨0⟩
  else pure ⟨a.bits.srem b.bits⟩

namespace AInt

/-- `%` by 0 halts. -/
theorem mod_zero (a b : AInt) (h : b.bits.toInt = 0) : AInt.mod a b = .error .divisionByZero := by
  simp only [AInt.mod, h, ↓reduceIte]

/-- Every other `%` gives the remainder with the sign of the dividend. -/
theorem mod_ok (a b : AInt) (h0 : b.bits.toInt ≠ 0) :
    ∃ c, AInt.mod a b = pure c ∧ c.bits.toInt = a.bits.toInt.tmod b.bits.toInt := by
  by_cases h1 : b.bits.toInt = -1
  · refine ⟨⟨0⟩, by simp only [AInt.mod, h1, ↓reduceIte]; rfl, ?_⟩
    rw [h1, Int.tmod_neg, Int.tmod_one]; rfl
  · exact ⟨⟨a.bits.srem b.bits⟩, by simp only [AInt.mod, h0, h1, ↓reduceIte],
      BitVec.toInt_srem _ _⟩

/-- When neither halts, `a = b * (a / b) + a % b`. -/
theorem div_add_mod (a b q r : AInt) (hq : AInt.div a b = pure q) (hr : AInt.mod a b = pure r) :
    a.bits.toInt = b.bits.toInt * q.bits.toInt + r.bits.toInt := by
  by_cases h0 : b.bits.toInt = 0
  · rw [div_zero a b h0] at hq; cases hq
  by_cases h1 : a.bits.toInt = -2 ^ 63 ∧ b.bits.toInt = -1
  · rw [div_overflow a b h1.1 h1.2] at hq; cases hq
  obtain ⟨q', hq', vq⟩ := div_ok a b h0 h1
  obtain ⟨r', hr', vr⟩ := mod_ok a b h0
  rw [hq'] at hq; rw [hr'] at hr
  cases hq; cases hr
  rw [vq, vr]
  have := Int.tmod_add_tdiv_mul a.bits.toInt b.bits.toInt
  rw [Int.mul_comm] at this
  omega

/-- On `Int`s that are not negative, `%` is the remainder of naturals. -/
theorem mod_ofNat {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (h : n ≠ 0) :
    AInt.mod (ofInt m) (ofInt n) = pure (ofInt (m % n : Nat)) := by
  have em := ofInt_toInt hm
  have en := ofInt_toInt hn
  obtain ⟨c, hc, hv⟩ := mod_ok (ofInt m) (ofInt n) (by rw [en]; omega)
  have hr : m % n < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mod_le m n) hm
  rw [hc, ext_toInt (a := c) (b := ofInt (m % n : Nat))
    (by rw [hv, em, en, ofInt_toInt hr, Int.tmod_eq_emod_of_nonneg (by omega)]; push_cast; rfl)]

/-- For a positive divisor and a dividend that is not negative, the remainder
is in `0...b`. -/
theorem mod_range (a b r : AInt) (ha : 0 ≤ a.bits.toInt) (hb : 0 < b.bits.toInt)
    (hr : AInt.mod a b = pure r) : 0 ≤ r.bits.toInt ∧ r.bits.toInt < b.bits.toInt := by
  obtain ⟨r', hr', vr⟩ := mod_ok a b (by omega)
  rw [hr'] at hr; cases hr
  rw [vr]
  exact ⟨Int.tmod_nonneg _ ha, Int.tmod_lt_of_pos _ hb⟩

/-! Edge cases, checked by the kernel (`rfl`). -/

example : AInt.mod (ofInt 7) (ofInt (-2)) = pure (ofInt 1) := rfl

example : AInt.mod (ofInt (-7)) (ofInt 2) = pure (ofInt (-1)) := rfl

example : AInt.mod (ofInt 7) (ofInt 0) = .error .divisionByZero := rfl

example : AInt.mod (ofInt (-9223372036854775808)) (ofInt (-1)) = pure (ofInt 0) := rfl

example : AInt.mod (ofInt 5) (ofInt (-1)) = pure (ofInt 0) := rfl

end AInt

end Agentica
