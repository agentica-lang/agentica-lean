import Agentica.Prelude.Sized

/-!
# `Int.wrap_uint8` ... `Int.wrap_uint64`, `Int.wrap_int8` ... `Int.wrap_int32`

`x.wrap_uint16` keeps the low 16 bits of `x` and reads them as the type: as
unsigned for `UInt*`, as two's complement for `Int*` (`vm/numbers.c`,
`builtin_int_wrap_*` of `NARROW_WRAP`, through `narrow_from_bits`, and
`builtin_int_wrap_uint64`). None of them halts.
-/

namespace Agentica

/-- Agentica `Int.wrap_uint8` (`builtin_int_wrap_uint8`). -/
def AInt.wrap_uint8 (x : AInt) : AUInt8 := ⟨x.bits.setWidth 8⟩
/-- Agentica `Int.wrap_uint16` (`builtin_int_wrap_uint16`). -/
def AInt.wrap_uint16 (x : AInt) : AUInt16 := ⟨x.bits.setWidth 16⟩
/-- Agentica `Int.wrap_uint32` (`builtin_int_wrap_uint32`). -/
def AInt.wrap_uint32 (x : AInt) : AUInt32 := ⟨x.bits.setWidth 32⟩
/-- Agentica `Int.wrap_uint64` (`builtin_int_wrap_uint64`): the same 64 bits. -/
def AInt.wrap_uint64 (x : AInt) : AUInt64 := ⟨x.bits⟩
/-- Agentica `Int.wrap_int8` (`builtin_int_wrap_int8`). -/
def AInt.wrap_int8 (x : AInt) : AInt8 := ⟨x.bits.setWidth 8⟩
/-- Agentica `Int.wrap_int16` (`builtin_int_wrap_int16`). -/
def AInt.wrap_int16 (x : AInt) : AInt16 := ⟨x.bits.setWidth 16⟩
/-- Agentica `Int.wrap_int32` (`builtin_int_wrap_int32`). -/
def AInt.wrap_int32 (x : AInt) : AInt32 := ⟨x.bits.setWidth 32⟩

namespace AInt

/-- A wrap keeps the low `w` bits: the unsigned value modulo `2^w`. -/
theorem setWidth_ofNat (n w : Nat) (hw : w ≤ 64) :
    (BitVec.ofNat 64 n).setWidth w = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  exact Nat.mod_mod_of_dvd n this

theorem wrap_uint8_ofNat (v : Nat) : wrap_uint8 ⟨BitVec.ofNat 64 v⟩ = ⟨BitVec.ofNat 8 v⟩ := by
  simp only [wrap_uint8, setWidth_ofNat v 8 (by omega)]
theorem wrap_uint16_ofNat (v : Nat) : wrap_uint16 ⟨BitVec.ofNat 64 v⟩ = ⟨BitVec.ofNat 16 v⟩ := by
  simp only [wrap_uint16, setWidth_ofNat v 16 (by omega)]
theorem wrap_uint32_ofNat (v : Nat) : wrap_uint32 ⟨BitVec.ofNat 64 v⟩ = ⟨BitVec.ofNat 32 v⟩ := by
  simp only [wrap_uint32, setWidth_ofNat v 32 (by omega)]
theorem wrap_int8_ofNat (v : Nat) : wrap_int8 ⟨BitVec.ofNat 64 v⟩ = ⟨BitVec.ofNat 8 v⟩ := by
  simp only [wrap_int8, setWidth_ofNat v 8 (by omega)]
theorem wrap_int16_ofNat (v : Nat) : wrap_int16 ⟨BitVec.ofNat 64 v⟩ = ⟨BitVec.ofNat 16 v⟩ := by
  simp only [wrap_int16, setWidth_ofNat v 16 (by omega)]
theorem wrap_int32_ofNat (v : Nat) : wrap_int32 ⟨BitVec.ofNat 64 v⟩ = ⟨BitVec.ofNat 32 v⟩ := by
  simp only [wrap_int32, setWidth_ofNat v 32 (by omega)]

/-- A natural number below `2^w` read as `w` unsigned bits. -/
theorem toNat_ofNat_width {w v : Nat} (h : v < 2 ^ w) : (BitVec.ofNat w v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A natural number below `2^w` read as `w` signed bits: itself below the
half, else `v - 2^w`. -/
theorem toInt_ofNat_width {w v : Nat} (h : v < 2 ^ w) :
    (BitVec.ofNat w v).toInt = if 2 * v < 2 ^ w then (v : Int) else v - 2 ^ w := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_ofNat_width h]
  split <;> simp_all

/-! Examples, checked by the kernel (`rfl`); the values are those of
agentica 0.41.0. -/

example : (AInt.wrap_uint8 (ofInt 300)).bits.toNat = 44 := rfl

example : (AInt.wrap_int8 (ofInt (-1))).bits.toInt = -1 := by decide

example : (AInt.wrap_uint64 (ofInt (-1))).bits.toNat = 18446744073709551615 := rfl

end AInt

end Agentica
