import Agentica.Std.Binary.Proofs.ReadU32Le

/-!
# The little-endian signed readers

Theorems about `read_i16_le` and `read_i32_le` of
`Agentica/Std/Binary.lean`. Each reads the unsigned value and wraps it to its
signed type.
-/

namespace Agentica.Std.Binary

/-- `v` below `2^w`, read as `w` signed bits: `v` below `2^(w-1)`, else
`v - 2^w`. -/
theorem signed_of_lt (w v : Nat) (hw : 0 < w) (h : v < 2 ^ w) :
    (BitVec.ofNat w v).toInt = if v < 2 ^ (w - 1) then (v : Int) else v - 2 ^ w := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [AInt.toInt_ofNat_width h]
  split <;> split <;> omega

/-- In range, `read_i16_le` never halts and is the two's complement value of
`v = b0 + 256 * b1`: `v` below `2^15`, else `v - 2^16`. -/
theorem read_i16_le_in_range (data : Bytes) (offset : AInt)
    (h0 : 0 ≤ offset.bits.toInt) (h2 : offset.bits.toInt + 2 ≤ data.data.size) :
    let v : Nat := data.byte offset.bits.toNat + 256 * data.byte (offset.bits.toNat + 1)
    ∃ c, read_i16_le data offset = pure (.ok c) ∧
      c.bits.toInt = if v < 2 ^ 15 then (v : Int) else v - 2 ^ 16 := by
  intro v
  have := Bytes.byte_lt data offset.bits.toNat
  have := Bytes.byte_lt data (offset.bits.toNat + 1)
  refine ⟨⟨BitVec.ofNat 16 v⟩, ?_, signed_of_lt 16 v (by omega) (by omega)⟩
  rw [read_i16_le, load16_le_in_range data offset "i16" h0 h2]
  simp only [pure_bind, AInt.wrap_int16_ofNat]
  rfl

/-- In range, `read_i32_le` never halts and is the two's complement value of
the 32-bit little-endian `v`: `v` below `2^31`, else `v - 2^32`. -/
theorem read_i32_le_in_range (data : Bytes) (offset : AInt)
    (h0 : 0 ≤ offset.bits.toInt) (h4 : offset.bits.toInt + 4 ≤ data.data.size) :
    let v : Nat := data.byte offset.bits.toNat + 2 ^ 8 * data.byte (offset.bits.toNat + 1) +
      2 ^ 16 * data.byte (offset.bits.toNat + 2) + 2 ^ 24 * data.byte (offset.bits.toNat + 3)
    ∃ c, read_i32_le data offset = pure (.ok c) ∧
      c.bits.toInt = if v < 2 ^ 31 then (v : Int) else v - 2 ^ 32 := by
  intro v
  have lt := Bytes.byte_lt data
  have := lt offset.bits.toNat
  have := lt (offset.bits.toNat + 1)
  have := lt (offset.bits.toNat + 2)
  have := lt (offset.bits.toNat + 3)
  refine ⟨⟨BitVec.ofNat 32 v⟩, ?_, signed_of_lt 32 v (by omega) (by omega)⟩
  rw [read_i32_le, load32_le_in_range data offset "i32" h0 h4]
  simp only [pure_bind, AInt.wrap_int32_ofNat]
  rfl

/-- Out of range, `read_i16_le` never halts and gives the documented error. -/
theorem read_i16_le_out_of_range (data : Bytes) (offset : AInt)
    (h : offset.bits.toInt < 0 ∨ data.data.size < offset.bits.toInt + 2) :
    read_i16_le data offset = pure (.error { kind := "argument", message := (
      "i16 at offset " ++ String.from_int offset ++
        " is outside bytes of length " ++ String.from_int (Bytes.length data)) }) := by
  have h2i : (AInt.ofInt 2).bits.toInt = 2 := AInt.ofInt_toInt (n := 2) (by omega)
  rw [read_i16_le, load16_le, window_out data offset _ "i16" (by omega) (by omega)
    (by omega)]
  rfl

/-- Out of range, `read_i32_le` never halts and gives the documented error. -/
theorem read_i32_le_out_of_range (data : Bytes) (offset : AInt)
    (h : offset.bits.toInt < 0 ∨ data.data.size < offset.bits.toInt + 4) :
    read_i32_le data offset = pure (.error { kind := "argument", message := (
      "i32 at offset " ++ String.from_int offset ++
        " is outside bytes of length " ++ String.from_int (Bytes.length data)) }) := by
  have h4i : (AInt.ofInt 4).bits.toInt = 4 := AInt.ofInt_toInt (n := 4) (by omega)
  rw [read_i32_le, load32_le, window_out data offset _ "i32" (by omega) (by omega)
    (by omega)]
  rfl

end Agentica.Std.Binary
