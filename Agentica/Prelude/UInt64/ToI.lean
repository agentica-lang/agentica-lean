import Agentica.Prelude.Sized

/-!
# `UInt64.to_i!`

The value as an `Int`, or `RUNTIME-INTEGER-OVERFLOW` when it is above
`Int.MAX` (`vm/numbers.c`, `builtin_uint64_to_int_bang` through
`uint64_to_int`).
-/

namespace Agentica

/-- Agentica `UInt64.to_i!(a)`, as `uint64_to_int` with `bang`. -/
def AUInt64.to_i! (a : AUInt64) : M AInt :=
  if a.bits.toNat ≤ 9223372036854775807 then .ok ⟨a.bits⟩ else .error .integerOverflow

namespace AUInt64

/-- Up to `Int.MAX`, `to_i!` keeps the value. -/
theorem to_i!_ok (a : AUInt64) (h : a.bits.toNat < 2 ^ 63) :
    ∃ c, AUInt64.to_i! a = .ok c ∧ c.bits.toInt = a.bits.toNat := by
  have h' : a.bits.toNat ≤ 9223372036854775807 := by omega
  refine ⟨⟨a.bits⟩, by simp only [to_i!, h', ↓reduceIte], ?_⟩
  show a.bits.toInt = a.bits.toNat
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- Above `Int.MAX`, `to_i!` halts. -/
theorem to_i!_overflow (a : AUInt64) (h : 2 ^ 63 ≤ a.bits.toNat) :
    AUInt64.to_i! a = .error .integerOverflow := by
  have h' : ¬ a.bits.toNat ≤ 9223372036854775807 := by omega
  simp only [to_i!, h', ↓reduceIte]

example : AUInt64.to_i! (AUInt64.ofInt (-1)) = .error .integerOverflow := rfl

example : AUInt64.to_i! (AUInt64.ofInt 255) = .ok (AInt.ofInt 255) := rfl

end AUInt64

end Agentica
