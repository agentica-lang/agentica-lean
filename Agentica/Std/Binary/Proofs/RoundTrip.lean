import Agentica.Std.Binary.Proofs.Write
import Agentica.Std.Binary.Proofs.Read8
import Agentica.Std.Binary.Proofs.ReadSignedBe
import Agentica.Std.Binary.Proofs.ReadU64Be
import Agentica.Std.Binary.Proofs.ReadFrameLength

/-!
# Round trips of `std/binary`

Each writer of `Agentica/Std/Binary.lean` gives bytes that its reader turns
back into the same value. A writer takes a sized value, so this holds for
every value of its type.
-/

namespace Agentica.Std.Binary

/-! ## Lemmas -/

/-- An unsigned value of at most 64 bits keeps its bits in `to_i`. -/
theorem unsigned_toNat {w : Nat} (x : BitVec w) (hw : w ≤ 64) :
    (x.setWidth 64).toNat = x.toNat := by
  have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

/-- The low `w` bits of a signed value of `w` bits, extended to 64 bits, are
its bits. -/
theorem signExtend_mod {w : Nat} (x : BitVec w) (hw : w ≤ 64) :
    (x.signExtend 64).toNat % 2 ^ w = x.toNat := by
  have : (x.signExtend 64).setWidth w = x := by
    ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega]
  rw [← BitVec.toNat_setWidth, this]

theorem unsigned_eq {w : Nat} (v : AUnsigned w) (n : Nat) (h : n = v.bits.toNat) :
    (⟨BitVec.ofNat w n⟩ : AUnsigned w) = v := by
  cases v; subst h; simp

theorem signed_eq {w : Nat} (v : ASigned w) (n : Nat) (h : n = v.bits.toNat) :
    (⟨BitVec.ofNat w n⟩ : ASigned w) = v := by
  cases v; subst h; simp

theorem aint_eq_ofNat (v : AInt) (n : Nat) (h : n = v.bits.toNat) :
    (⟨BitVec.ofNat 64 n⟩ : AInt) = v := by
  cases v; subst h; simp

/-! ## Theorems -/

/-- `write_u16_be` never halts, and `read_u16_be` at offset 0 of its bytes
gives the value back. -/
theorem write_u16_be_round_trip (v : AUInt16) :
    ∃ b, write_u16_be v = pure b ∧ b.data.size = 2 ∧
      read_u16_be b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AUInt16.to_i v).bits.toNat = v.bits.toNat := unsigned_toNat v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1⟩ := bytes2_be_eq (AUInt16.to_i v)
  refine ⟨b, by simp only [write_u16_be, hb], hs, ?_⟩
  rw [read_u16_be, load16_be_in_range b _ "u16" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint16_ofNat, z, Nat.zero_add, e0, e1]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i16_be` never halts, and `read_i16_be` at offset 0 of its bytes
gives the value back. -/
theorem write_i16_be_round_trip (v : AInt16) :
    ∃ b, write_i16_be v = pure b ∧ b.data.size = 2 ∧
      read_i16_be b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AInt16.to_i v).bits.toNat % 2 ^ 16 = v.bits.toNat := signExtend_mod v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1⟩ := bytes2_be_eq (AInt16.to_i v)
  refine ⟨b, by simp only [write_i16_be, hb], hs, ?_⟩
  rw [read_i16_be, load16_be_in_range b _ "i16" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_int16_ofNat, z, Nat.zero_add, e0, e1]
  congr 2
  apply signed_eq
  omega

/-- `write_u16_le` never halts, and `read_u16_le` at offset 0 of its bytes
gives the value back. -/
theorem write_u16_le_round_trip (v : AUInt16) :
    ∃ b, write_u16_le v = pure b ∧ b.data.size = 2 ∧
      read_u16_le b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AUInt16.to_i v).bits.toNat = v.bits.toNat := unsigned_toNat v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1⟩ := bytes2_le_eq (AUInt16.to_i v)
  refine ⟨b, by simp only [write_u16_le, hb], hs, ?_⟩
  rw [read_u16_le, load16_le_in_range b _ "u16" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint16_ofNat, z, Nat.zero_add, e0, e1]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i16_le` never halts, and `read_i16_le` at offset 0 of its bytes
gives the value back. -/
theorem write_i16_le_round_trip (v : AInt16) :
    ∃ b, write_i16_le v = pure b ∧ b.data.size = 2 ∧
      read_i16_le b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AInt16.to_i v).bits.toNat % 2 ^ 16 = v.bits.toNat := signExtend_mod v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1⟩ := bytes2_le_eq (AInt16.to_i v)
  refine ⟨b, by simp only [write_i16_le, hb], hs, ?_⟩
  rw [read_i16_le, load16_le_in_range b _ "i16" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_int16_ofNat, z, Nat.zero_add, e0, e1]
  congr 2
  apply signed_eq
  omega

/-- `write_u32_be` never halts, and `read_u32_be` at offset 0 of its bytes
gives the value back. -/
theorem write_u32_be_round_trip (v : AUInt32) :
    ∃ b, write_u32_be v = pure b ∧ b.data.size = 4 ∧
      read_u32_be b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AUInt32.to_i v).bits.toNat = v.bits.toNat := unsigned_toNat v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3⟩ := bytes4_be_eq (AUInt32.to_i v)
  refine ⟨b, by simp only [write_u32_be, hb], hs, ?_⟩
  rw [read_u32_be, load32_be_in_range b _ "u32" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint32_ofNat, z, be32, Nat.zero_add, e0, e1, e2, e3]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i32_be` never halts, and `read_i32_be` at offset 0 of its bytes
gives the value back. -/
theorem write_i32_be_round_trip (v : AInt32) :
    ∃ b, write_i32_be v = pure b ∧ b.data.size = 4 ∧
      read_i32_be b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AInt32.to_i v).bits.toNat % 2 ^ 32 = v.bits.toNat := signExtend_mod v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3⟩ := bytes4_be_eq (AInt32.to_i v)
  refine ⟨b, by simp only [write_i32_be, hb], hs, ?_⟩
  rw [read_i32_be, load32_be_in_range b _ "i32" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_int32_ofNat, z, be32, Nat.zero_add, e0, e1, e2, e3]
  congr 2
  apply signed_eq
  omega

/-- `write_u32_le` never halts, and `read_u32_le` at offset 0 of its bytes
gives the value back. -/
theorem write_u32_le_round_trip (v : AUInt32) :
    ∃ b, write_u32_le v = pure b ∧ b.data.size = 4 ∧
      read_u32_le b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AUInt32.to_i v).bits.toNat = v.bits.toNat := unsigned_toNat v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3⟩ := bytes4_le_eq (AUInt32.to_i v)
  refine ⟨b, by simp only [write_u32_le, hb], hs, ?_⟩
  rw [read_u32_le, load32_le_in_range b _ "u32" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint32_ofNat, z, Nat.zero_add, e0, e1, e2, e3]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i32_le` never halts, and `read_i32_le` at offset 0 of its bytes
gives the value back. -/
theorem write_i32_le_round_trip (v : AInt32) :
    ∃ b, write_i32_le v = pure b ∧ b.data.size = 4 ∧
      read_i32_le b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AInt32.to_i v).bits.toNat % 2 ^ 32 = v.bits.toNat := signExtend_mod v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3⟩ := bytes4_le_eq (AInt32.to_i v)
  refine ⟨b, by simp only [write_i32_le, hb], hs, ?_⟩
  rw [read_i32_le, load32_le_in_range b _ "i32" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_int32_ofNat, z, Nat.zero_add, e0, e1, e2, e3]
  congr 2
  apply signed_eq
  omega

/-- `write_u8` never halts, and `read_u8` at offset 0 of its bytes gives the
value back. -/
theorem write_u8_round_trip (v : AUInt8) :
    ∃ b, write_u8 v = pure b ∧ b.data.size = 1 ∧
      read_u8 b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AUInt8.to_i v).bits.toNat = v.bits.toNat := unsigned_toNat v.bits (by omega)
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0⟩ : ∃ b, pack [AUInt8.to_i v] = pure b ∧ b.data.size = 1 ∧
      b.byte 0 = (AUInt8.to_i v).bits.toNat % 256 :=
    ⟨_, pack_eq _ (by simp; omega) (by simp), rfl, by simp [Bytes.byte]⟩
  refine ⟨b, by simp only [write_u8, hb], hs, ?_⟩
  rw [read_u8, load8_in_range b _ "u8" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint8_ofNat, z, e0]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i8` never halts, and `read_i8` at offset 0 of its bytes gives the
value back. -/
theorem write_i8_round_trip (v : AInt8) :
    ∃ b, write_i8 v = pure b ∧ b.data.size = 1 ∧
      read_i8 b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hT : (AInt8.to_i v).bits.toNat % 2 ^ 8 = v.bits.toNat := signExtend_mod v.bits (by omega)
  have l := and_255 (AInt8.to_i v)
  obtain ⟨b, hb, hs, e0⟩ : ∃ b, pack [AInt.bit_and (AInt8.to_i v) (AInt.ofInt 255)] = pure b ∧
      b.data.size = 1 ∧ b.byte 0 = (AInt8.to_i v).bits.toNat % 256 :=
    ⟨_, pack_eq _ (by simp; omega) (by simp), rfl, by simp [Bytes.byte]; omega⟩
  refine ⟨b, by simp only [write_i8, hb], hs, ?_⟩
  rw [read_i8, load8_in_range b _ "i8" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_int8_ofNat, z, e0]
  congr 2
  apply signed_eq
  omega

/-- `write_u64_le` never halts, and `read_u64_le` at offset 0 of its bytes
gives the value back. -/
theorem write_u64_le_round_trip (v : AUInt64) :
    ∃ b, write_u64_le v = pure b ∧ b.data.size = 8 ∧
      read_u64_le b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3, e4, e5, e6, e7⟩ := bytes8_le_eq v
  refine ⟨b, by simp only [write_u64_le, hb], hs, ?_⟩
  rw [read_u64_le, load64_le_in_range b _ "u64" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint64, z, le64, Nat.zero_add, e0, e1, e2, e3, e4, e5, e6, e7]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i64_le` never halts, and `read_i64_le` at offset 0 of its bytes
gives the value back. -/
theorem write_i64_le_round_trip (v : AInt) :
    ∃ b, write_i64_le v = pure b ∧ b.data.size = 8 ∧
      read_i64_le b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3, e4, e5, e6, e7⟩ := bytes8_le_eq (AInt.wrap_uint64 v)
  refine ⟨b, by simp only [write_i64_le, hb], hs, ?_⟩
  rw [read_i64_le, load64_le_in_range b _ "i64" h0 (by rw [hs]; decide)]
  simp only [AInt.wrap_uint64, z, le64, Nat.zero_add, e0, e1, e2, e3, e4, e5, e6, e7] at *
  congr 2
  apply aint_eq_ofNat
  omega

/-- `write_u64_be` never halts, and `read_u64_be` at offset 0 of its bytes
gives the value back. -/
theorem write_u64_be_round_trip (v : AUInt64) :
    ∃ b, write_u64_be v = pure b ∧ b.data.size = 8 ∧
      read_u64_be b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3, e4, e5, e6, e7⟩ := bytes8_be_eq v
  refine ⟨b, by simp only [write_u64_be, hb], hs, ?_⟩
  rw [read_u64_be, load64_be_in_range b _ "u64" h0 (by rw [hs]; decide)]
  simp only [pure_bind, AInt.wrap_uint64, z, be64, Nat.zero_add, e0, e1, e2, e3, e4, e5, e6, e7]
  congr 2
  apply unsigned_eq
  omega

/-- `write_i64_be` never halts, and `read_i64_be` at offset 0 of its bytes
gives the value back. -/
theorem write_i64_be_round_trip (v : AInt) :
    ∃ b, write_i64_be v = pure b ∧ b.data.size = 8 ∧
      read_i64_be b (AInt.ofInt 0) = pure (.ok v) := by
  have z : (AInt.ofInt 0).bits.toNat = 0 := rfl
  have h0 : 0 ≤ (AInt.ofInt 0).bits.toInt := by decide
  have hv := v.bits.isLt
  obtain ⟨b, hb, hs, e0, e1, e2, e3, e4, e5, e6, e7⟩ := bytes8_be_eq (AInt.wrap_uint64 v)
  refine ⟨b, by simp only [write_i64_be, hb], hs, ?_⟩
  rw [read_i64_be, load64_be_in_range b _ "i64" h0 (by rw [hs]; decide)]
  simp only [AInt.wrap_uint64, z, be64, Nat.zero_add, e0, e1, e2, e3, e4, e5, e6, e7] at *
  congr 2
  apply aint_eq_ofNat
  omega

end Agentica.Std.Binary
