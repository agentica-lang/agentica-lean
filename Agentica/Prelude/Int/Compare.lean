import Agentica.Prelude.Int

/-!
# `Int` comparisons

The VM compares `Int`s as signed 64-bit numbers (`int64_t`), so a value with
bit 63 set is negative and below every value without it. `==` and `!=`
compare the 64 bits. Each comparison gives a `Bool` and never halts.
-/

namespace Agentica

/-- Agentica `a == b` on `Int` (`vm/interp.c`, `agc_op_eq` through
`equal_values`). -/
def AInt.eq (a b : AInt) : Bool := decide (a = b)

/-- Agentica `a != b` on `Int` (`vm/interp.c`, `agc_op_ne` through
`equal_values`). -/
def AInt.ne (a b : AInt) : Bool := !decide (a = b)

/-- Agentica `a < b` on `Int`, signed (`vm/interp.c`, `agc_op_lt_i`). -/
def AInt.lt (a b : AInt) : Bool := decide (a.bits.toInt < b.bits.toInt)

/-- Agentica `a <= b` on `Int`, signed (`vm/interp.c`, `agc_op_le_i`). -/
def AInt.le (a b : AInt) : Bool := decide (a.bits.toInt ≤ b.bits.toInt)

/-- Agentica `a > b` on `Int`, signed. The VM has no instruction for it: the
lowering writes `lt-i` with the operands swapped
(`compiler/lower/lower_tables.agc`, `INT_OPS`), so it is `agc_op_lt_i`. -/
def AInt.gt (a b : AInt) : Bool := decide (a.bits.toInt > b.bits.toInt)

/-- Agentica `a >= b` on `Int`, signed: `le-i` with the operands swapped
(`compiler/lower/lower_tables.agc`, `INT_OPS`), so `agc_op_le_i`. -/
def AInt.ge (a b : AInt) : Bool := decide (a.bits.toInt ≥ b.bits.toInt)

namespace AInt

@[simp] theorem eq_iff (a b : AInt) : AInt.eq a b = true ↔ a.bits.toInt = b.bits.toInt := by
  simp only [AInt.eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]
  · intro h; cases a; cases b; simp only [AInt.mk.injEq]; exact BitVec.toInt_inj.mp h

@[simp] theorem ne_iff (a b : AInt) : AInt.ne a b = true ↔ a.bits.toInt ≠ b.bits.toInt := by
  have h := eq_iff a b
  simp only [AInt.eq, decide_eq_true_eq] at h
  simp only [AInt.ne, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]
  exact not_congr h

@[simp] theorem lt_iff (a b : AInt) : AInt.lt a b = true ↔ a.bits.toInt < b.bits.toInt := by
  simp only [AInt.lt, decide_eq_true_eq]

@[simp] theorem le_iff (a b : AInt) : AInt.le a b = true ↔ a.bits.toInt ≤ b.bits.toInt := by
  simp only [AInt.le, decide_eq_true_eq]

@[simp] theorem gt_iff (a b : AInt) : AInt.gt a b = true ↔ a.bits.toInt > b.bits.toInt := by
  simp only [AInt.gt, decide_eq_true_eq]

@[simp] theorem ge_iff (a b : AInt) : AInt.ge a b = true ↔ a.bits.toInt ≥ b.bits.toInt := by
  simp only [AInt.ge, decide_eq_true_eq]

/-! Signed, not unsigned: `-1` (all bits set) is below `0`. -/

example : AInt.lt (ofInt (-1)) (ofInt 0) = true := rfl

example : AInt.gt (ofInt (-9223372036854775808)) (ofInt 9223372036854775807) = false := rfl

/-- On two values that fit in an `Int`, `!=` is `!=` of naturals. -/
theorem ne_ofInt_nat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    AInt.ne (AInt.ofInt a) (AInt.ofInt b) = (a != b) := by
  have ea := ofInt_toInt ha
  have eb := ofInt_toInt hb
  by_cases h : a = b
  · subst h; simp [AInt.ne]
  · have : AInt.ofInt a ≠ AInt.ofInt b := fun e => h (by
      have := congrArg (fun x : AInt => x.bits.toInt) e
      simp only [ea, eb] at this; exact_mod_cast this)
    simp [AInt.ne, this, h]

end AInt

end Agentica
