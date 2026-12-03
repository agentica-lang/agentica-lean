import Agentica.Std.Binary

/-!
# The writers of `std/binary`

Theorems about `pack` and the `bytesN_be` and `bytesN_le` helpers of
`Agentica/Std/Binary.lean`. A writer takes a sized value, so it has no range
error.
`RoundTrip.lean` reads the bytes of each writer back.
-/

namespace Agentica.Std.Binary

/-! ## Theorems -/

/-- `v.shift_right(s) & 255` for a count `s` up to 56 is byte `s / 8` of the
64 bits of `v`: the sign bits that the shift brings in stay above the low 8. -/
theorem shift_and (v : AInt) (s : Nat) (hs : s ≤ 56) :
    ∃ c, AInt.shift_right v (AInt.ofInt s) = .ok c ∧
      (AInt.bit_and c (AInt.ofInt 255)).bits.toNat = v.bits.toNat / 2 ^ s % 256 := by
  have hsi : (AInt.ofInt s).bits.toInt = s := AInt.ofInt_toInt (by omega)
  have hsn : (AInt.ofInt s).bits.toNat = s := by
    have := AInt.toInt_eq_toNat_of_nonneg (x := (AInt.ofInt s).bits) (by omega)
    omega
  have h1 : ¬ (AInt.ofInt s).bits.toInt < 0 := by omega
  have h2 : ¬ s ≥ 64 := by omega
  refine ⟨⟨v.bits.sshiftRight s⟩, ?_, ?_⟩
  · cases hm : v.bits.msb
    · simp only [AInt.shift_right, h1, hsn, h2, hm, ↓reduceIte, Bool.false_eq_true,
        BitVec.sshiftRight_eq_of_msb_false hm]
    · simp only [AInt.shift_right, h1, hsn, h2, hm, ↓reduceIte,
        BitVec.sshiftRight_eq_of_msb_true hm]
  · have e : (v.bits.sshiftRight s &&& (AInt.ofInt 255).bits) =
        (v.bits >>> s &&& (AInt.ofInt 255).bits) := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
      by_cases h : s + i < 64
      · simp only [h, ↓reduceDIte, BitVec.getLsbD_eq_getElem]
      · have h255 : (AInt.ofInt 255).bits = BitVec.ofNat 64 255 := rfl
        have hb : (BitVec.ofNat 64 255)[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [h255, hb, Bool.and_false]
    show (v.bits.sshiftRight s &&& (AInt.ofInt 255).bits).toNat = _
    rw [e, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : (AInt.ofInt 255).bits.toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `v & 255` is the low byte of the 64 bits of `v`. -/
theorem and_255 (v : AInt) :
    (AInt.bit_and v (AInt.ofInt 255)).bits.toNat = v.bits.toNat % 256 := by
  rw [AInt.toNat_bit_and]
  have : (AInt.ofInt 255).bits.toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `pack` of items below 256 never halts and is their bytes. -/
theorem pack_eq (items : List AInt) (h : ∀ x ∈ items, x.bits.toNat < 256)
    (hl : items.length < 2 ^ 63) :
    pack items =
      pure ⟨(items.map fun x => x.bits.toNat.toUInt8).toArray, by simpa using hl⟩ := by
  have hb : ∀ x ∈ items, 0 ≤ x.bits.toInt ∧ x.bits.toInt ≤ 255 := by
    intro x hx
    have := h x hx
    have := AInt.toInt_ofNat_of_lt (n := x.bits.toNat) (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    omega
  rw [pack, Bytes.from_list_ok items hb hl]
  rfl

/-- `bytes2_le` never halts and is the low 2 bytes of the 64 bits of `v`,
little-endian. -/
theorem bytes2_le_eq (v : AInt) :
    ∃ b, bytes2_le v = pure b ∧ b.data.size = 2 ∧
      b.byte 0 = v.bits.toNat % 256 ∧
      b.byte 1 = v.bits.toNat / 2 ^ 8 % 256 := by
  have l := and_255 v
  obtain ⟨c8, h8, l8⟩ := shift_and v 8 (by omega)
  replace h8 : AInt.shift_right v (AInt.ofInt 8) = .ok c8 := h8
  simp only [bytes2_le, h8, bind, Except.bind]
  rw [pack_eq _ (by simp; omega) (by simp)]
  refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> simp [Bytes.byte] <;> omega

/-- `bytes2_be` never halts and is the low 2 bytes of the 64 bits of `v`,
big-endian. -/
theorem bytes2_be_eq (v : AInt) :
    ∃ b, bytes2_be v = pure b ∧ b.data.size = 2 ∧
      b.byte 0 = v.bits.toNat / 2 ^ 8 % 256 ∧
      b.byte 1 = v.bits.toNat % 256 := by
  have l := and_255 v
  obtain ⟨c8, h8, l8⟩ := shift_and v 8 (by omega)
  replace h8 : AInt.shift_right v (AInt.ofInt 8) = .ok c8 := h8
  simp only [bytes2_be, h8, bind, Except.bind]
  rw [pack_eq _ (by simp; omega) (by simp)]
  refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> simp [Bytes.byte] <;> omega

/-- `bytes4_le` never halts and is the low 4 bytes of the 64 bits of `v`,
little-endian. -/
theorem bytes4_le_eq (v : AInt) :
    ∃ b, bytes4_le v = pure b ∧ b.data.size = 4 ∧
      b.byte 0 = v.bits.toNat % 256 ∧
      b.byte 1 = v.bits.toNat / 2 ^ 8 % 256 ∧
      b.byte 2 = v.bits.toNat / 2 ^ 16 % 256 ∧
      b.byte 3 = v.bits.toNat / 2 ^ 24 % 256 := by
  have l := and_255 v
  obtain ⟨c8, h8, l8⟩ := shift_and v 8 (by omega)
  replace h8 : AInt.shift_right v (AInt.ofInt 8) = .ok c8 := h8
  obtain ⟨c16, h16, l16⟩ := shift_and v 16 (by omega)
  replace h16 : AInt.shift_right v (AInt.ofInt 16) = .ok c16 := h16
  obtain ⟨c24, h24, l24⟩ := shift_and v 24 (by omega)
  replace h24 : AInt.shift_right v (AInt.ofInt 24) = .ok c24 := h24
  simp only [bytes4_le, h8, h16, h24, bind, Except.bind]
  rw [pack_eq _ (by simp; omega) (by simp)]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Bytes.byte] <;> omega

/-- `bytes4_be` never halts and is the low 4 bytes of the 64 bits of `v`,
big-endian. -/
theorem bytes4_be_eq (v : AInt) :
    ∃ b, bytes4_be v = pure b ∧ b.data.size = 4 ∧
      b.byte 0 = v.bits.toNat / 2 ^ 24 % 256 ∧
      b.byte 1 = v.bits.toNat / 2 ^ 16 % 256 ∧
      b.byte 2 = v.bits.toNat / 2 ^ 8 % 256 ∧
      b.byte 3 = v.bits.toNat % 256 := by
  have l := and_255 v
  obtain ⟨c8, h8, l8⟩ := shift_and v 8 (by omega)
  replace h8 : AInt.shift_right v (AInt.ofInt 8) = .ok c8 := h8
  obtain ⟨c16, h16, l16⟩ := shift_and v 16 (by omega)
  replace h16 : AInt.shift_right v (AInt.ofInt 16) = .ok c16 := h16
  obtain ⟨c24, h24, l24⟩ := shift_and v 24 (by omega)
  replace h24 : AInt.shift_right v (AInt.ofInt 24) = .ok c24 := h24
  simp only [bytes4_be, h8, h16, h24, bind, Except.bind]
  rw [pack_eq _ (by simp; omega) (by simp)]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Bytes.byte] <;> omega

/-- `to_i!` of a `UInt64` below 256 never halts and keeps the bits. -/
theorem to_i!_byte (a : AUInt64) (h : a.bits.toNat < 256) : AUInt64.to_i! a = .ok ⟨a.bits⟩ := by
  have : a.bits.toNat ≤ 9223372036854775807 := by omega
  simp only [AUInt64.to_i!, this, ↓reduceIte]

/-- `(v >> s) & 255` of a `UInt64` is byte `s / 8` of it. -/
theorem u64_byte (v : AUInt64) (s : Nat) :
    (AUInt64.bit_and ⟨v.bits >>> s⟩ (AUInt64.ofInt 255)).bits.toNat = v.bits.toNat / 2 ^ s % 256 := by
  rw [AUInt64.toNat_bit_and]
  show (v.bits >>> s).toNat &&& _ = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have : (AUInt64.ofInt 255).bits.toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `bytes8_le` never halts and is the 8 bytes of the `UInt64` `v`,
little-endian. -/
theorem bytes8_le_eq (v : AUInt64) :
    ∃ b, bytes8_le v = pure b ∧ b.data.size = 8 ∧
      b.byte 0 = v.bits.toNat % 256 ∧
      b.byte 1 = v.bits.toNat / 2 ^ 8 % 256 ∧
      b.byte 2 = v.bits.toNat / 2 ^ 16 % 256 ∧
      b.byte 3 = v.bits.toNat / 2 ^ 24 % 256 ∧
      b.byte 4 = v.bits.toNat / 2 ^ 32 % 256 ∧
      b.byte 5 = v.bits.toNat / 2 ^ 40 % 256 ∧
      b.byte 6 = v.bits.toNat / 2 ^ 48 % 256 ∧
      b.byte 7 = v.bits.toNat / 2 ^ 56 := by
  have l0 : (AUInt64.bit_and v (AUInt64.ofInt 255)).bits.toNat = v.bits.toNat % 256 := by
    rw [AUInt64.toNat_bit_and]
    have : (AUInt64.ofInt 255).bits.toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have t0 := to_i!_byte _ (by rw [l0]; omega)
  have s8 : AUInt64.shift_right v (AInt.ofInt 8) = .ok ⟨v.bits >>> 8⟩ :=
    AUInt64.shift_right_lit v 8 (by omega)
  have s16 : AUInt64.shift_right v (AInt.ofInt 16) = .ok ⟨v.bits >>> 16⟩ :=
    AUInt64.shift_right_lit v 16 (by omega)
  have s24 : AUInt64.shift_right v (AInt.ofInt 24) = .ok ⟨v.bits >>> 24⟩ :=
    AUInt64.shift_right_lit v 24 (by omega)
  have s32 : AUInt64.shift_right v (AInt.ofInt 32) = .ok ⟨v.bits >>> 32⟩ :=
    AUInt64.shift_right_lit v 32 (by omega)
  have s40 : AUInt64.shift_right v (AInt.ofInt 40) = .ok ⟨v.bits >>> 40⟩ :=
    AUInt64.shift_right_lit v 40 (by omega)
  have s48 : AUInt64.shift_right v (AInt.ofInt 48) = .ok ⟨v.bits >>> 48⟩ :=
    AUInt64.shift_right_lit v 48 (by omega)
  have s56 : AUInt64.shift_right v (AInt.ofInt 56) = .ok ⟨v.bits >>> 56⟩ :=
    AUInt64.shift_right_lit v 56 (by omega)
  have l8 := u64_byte v 8
  have t8 := to_i!_byte _ (by rw [l8]; omega)
  have l16 := u64_byte v 16
  have t16 := to_i!_byte _ (by rw [l16]; omega)
  have l24 := u64_byte v 24
  have t24 := to_i!_byte _ (by rw [l24]; omega)
  have l32 := u64_byte v 32
  have t32 := to_i!_byte _ (by rw [l32]; omega)
  have l40 := u64_byte v 40
  have t40 := to_i!_byte _ (by rw [l40]; omega)
  have l48 := u64_byte v 48
  have t48 := to_i!_byte _ (by rw [l48]; omega)
  have l56 : (v.bits >>> 56).toNat = v.bits.toNat / 2 ^ 56 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have t56 := to_i!_byte ⟨v.bits >>> 56⟩ (by
    have := v.bits.isLt
    show (v.bits >>> 56).toNat < 256
    rw [l56]; omega)
  simp only [bytes8_le, s8, s16, s24, s32, s40, s48, s56, t0, t8, t16, t24, t32, t40, t48, t56, bind, Except.bind]
  rw [pack_eq _ (by simp; omega) (by simp)]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Bytes.byte] <;> omega

/-- `bytes8_be` never halts and is the 8 bytes of the `UInt64` `v`,
big-endian. -/
theorem bytes8_be_eq (v : AUInt64) :
    ∃ b, bytes8_be v = pure b ∧ b.data.size = 8 ∧
      b.byte 0 = v.bits.toNat / 2 ^ 56 ∧
      b.byte 1 = v.bits.toNat / 2 ^ 48 % 256 ∧
      b.byte 2 = v.bits.toNat / 2 ^ 40 % 256 ∧
      b.byte 3 = v.bits.toNat / 2 ^ 32 % 256 ∧
      b.byte 4 = v.bits.toNat / 2 ^ 24 % 256 ∧
      b.byte 5 = v.bits.toNat / 2 ^ 16 % 256 ∧
      b.byte 6 = v.bits.toNat / 2 ^ 8 % 256 ∧
      b.byte 7 = v.bits.toNat % 256 := by
  have l0 : (AUInt64.bit_and v (AUInt64.ofInt 255)).bits.toNat = v.bits.toNat % 256 := by
    rw [AUInt64.toNat_bit_and]
    have : (AUInt64.ofInt 255).bits.toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have t0 := to_i!_byte _ (by rw [l0]; omega)
  have s8 : AUInt64.shift_right v (AInt.ofInt 8) = .ok ⟨v.bits >>> 8⟩ :=
    AUInt64.shift_right_lit v 8 (by omega)
  have s16 : AUInt64.shift_right v (AInt.ofInt 16) = .ok ⟨v.bits >>> 16⟩ :=
    AUInt64.shift_right_lit v 16 (by omega)
  have s24 : AUInt64.shift_right v (AInt.ofInt 24) = .ok ⟨v.bits >>> 24⟩ :=
    AUInt64.shift_right_lit v 24 (by omega)
  have s32 : AUInt64.shift_right v (AInt.ofInt 32) = .ok ⟨v.bits >>> 32⟩ :=
    AUInt64.shift_right_lit v 32 (by omega)
  have s40 : AUInt64.shift_right v (AInt.ofInt 40) = .ok ⟨v.bits >>> 40⟩ :=
    AUInt64.shift_right_lit v 40 (by omega)
  have s48 : AUInt64.shift_right v (AInt.ofInt 48) = .ok ⟨v.bits >>> 48⟩ :=
    AUInt64.shift_right_lit v 48 (by omega)
  have s56 : AUInt64.shift_right v (AInt.ofInt 56) = .ok ⟨v.bits >>> 56⟩ :=
    AUInt64.shift_right_lit v 56 (by omega)
  have l8 := u64_byte v 8
  have t8 := to_i!_byte _ (by rw [l8]; omega)
  have l16 := u64_byte v 16
  have t16 := to_i!_byte _ (by rw [l16]; omega)
  have l24 := u64_byte v 24
  have t24 := to_i!_byte _ (by rw [l24]; omega)
  have l32 := u64_byte v 32
  have t32 := to_i!_byte _ (by rw [l32]; omega)
  have l40 := u64_byte v 40
  have t40 := to_i!_byte _ (by rw [l40]; omega)
  have l48 := u64_byte v 48
  have t48 := to_i!_byte _ (by rw [l48]; omega)
  have l56 : (v.bits >>> 56).toNat = v.bits.toNat / 2 ^ 56 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have t56 := to_i!_byte ⟨v.bits >>> 56⟩ (by
    have := v.bits.isLt
    show (v.bits >>> 56).toNat < 256
    rw [l56]; omega)
  simp only [bytes8_be, s8, s16, s24, s32, s40, s48, s56, t0, t8, t16, t24, t32, t40, t48, t56, bind, Except.bind]
  rw [pack_eq _ (by simp; omega) (by simp)]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Bytes.byte] <;> omega

/-- Two `Int` values with the same signed value are equal. -/
theorem aint_eq (a b : AInt) (h : a.bits.toInt = b.bits.toInt) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toInt_eq h

/-- The signed value of 64 bits is the unsigned one, or that minus `2^64`. -/
theorem toInt_cases (v : AInt) :
    (v.bits.toInt = v.bits.toNat ∧ v.bits.toNat < 2 ^ 63) ∨
      (v.bits.toInt = v.bits.toNat - 2 ^ 64 ∧ 2 ^ 63 ≤ v.bits.toNat ∧
        v.bits.toNat < 2 ^ 64) := by
  have := v.bits.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- The eight bytes of a 64-bit number, added back, are the number. -/
theorem digits8 (n : Nat) (h : n < 2 ^ 64) :
    n % 256 + 2 ^ 8 * (n / 2 ^ 8 % 256) + 2 ^ 16 * (n / 2 ^ 16 % 256) +
      2 ^ 24 * (n / 2 ^ 24 % 256) + 2 ^ 32 * (n / 2 ^ 32 % 256) + 2 ^ 40 * (n / 2 ^ 40 % 256) +
      2 ^ 48 * (n / 2 ^ 48 % 256) + 2 ^ 56 * (n / 2 ^ 56 % 256) = n := by
  omega

end Agentica.Std.Binary
