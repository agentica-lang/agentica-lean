import Agentica.Prelude.Sized

/-!
# `to_i` of the narrow types

`x.to_i` on `UInt8`, `UInt16`, `UInt32`, `Int8`, `Int16` and `Int32` is the
same value as an `Int` (`vm/numbers.c`, `builtin_int_from_narrow`: the VM
holds it as an `Int` already). It never halts. `UInt64.to_i` is not here: a
`UInt64` above `Int.MAX` does not fit (`Agentica/Prelude/UInt64/ToI.lean`).
-/

namespace Agentica

/-- Agentica `UInt8.to_i` (`builtin_int_from_narrow`). -/
def AUInt8.to_i (x : AUInt8) : AInt := ⟨x.bits.setWidth 64⟩
/-- Agentica `UInt16.to_i` (`builtin_int_from_narrow`). -/
def AUInt16.to_i (x : AUInt16) : AInt := ⟨x.bits.setWidth 64⟩
/-- Agentica `UInt32.to_i` (`builtin_int_from_narrow`). -/
def AUInt32.to_i (x : AUInt32) : AInt := ⟨x.bits.setWidth 64⟩
/-- Agentica `Int8.to_i` (`builtin_int_from_narrow`). -/
def AInt8.to_i (x : AInt8) : AInt := ⟨x.bits.signExtend 64⟩
/-- Agentica `Int16.to_i` (`builtin_int_from_narrow`). -/
def AInt16.to_i (x : AInt16) : AInt := ⟨x.bits.signExtend 64⟩
/-- Agentica `Int32.to_i` (`builtin_int_from_narrow`). -/
def AInt32.to_i (x : AInt32) : AInt := ⟨x.bits.signExtend 64⟩

/-- An unsigned value of fewer than 64 bits keeps its value as an `Int`. -/
theorem AUnsigned.toInt_setWidth {w : Nat} (x : BitVec w) (hw : w < 64) :
    (x.setWidth 64).toInt = x.toNat := by
  have hx := x.isLt
  have : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- A signed value of at most 64 bits keeps its value as an `Int`. -/
theorem ASigned.toInt_signExtend {w : Nat} (x : BitVec w) (hw : w ≤ 64) :
    (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le hw

theorem AUInt8.toInt_to_i (x : AUInt8) : x.to_i.bits.toInt = x.bits.toNat :=
  AUnsigned.toInt_setWidth _ (by omega)
theorem AUInt16.toInt_to_i (x : AUInt16) : x.to_i.bits.toInt = x.bits.toNat :=
  AUnsigned.toInt_setWidth _ (by omega)
theorem AUInt32.toInt_to_i (x : AUInt32) : x.to_i.bits.toInt = x.bits.toNat :=
  AUnsigned.toInt_setWidth _ (by omega)
theorem AInt8.toInt_to_i (x : AInt8) : x.to_i.bits.toInt = x.bits.toInt :=
  ASigned.toInt_signExtend _ (by omega)
theorem AInt16.toInt_to_i (x : AInt16) : x.to_i.bits.toInt = x.bits.toInt :=
  ASigned.toInt_signExtend _ (by omega)
theorem AInt32.toInt_to_i (x : AInt32) : x.to_i.bits.toInt = x.bits.toInt :=
  ASigned.toInt_signExtend _ (by omega)

/-! Examples, checked by the kernel; the values are those of agentica 0.41.0. -/

example : (AUInt8.to_i (AUInt8.ofInt 200)).bits.toInt = 200 := by decide

example : (AInt8.to_i (AInt8.ofInt (-1))).bits.toInt = -1 := by decide

end Agentica
