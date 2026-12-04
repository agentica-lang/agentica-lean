import Agentica.Ml.Tensor.ShapeRules.Proofs.Splits
import Agentica.Model.TiledHeads

/-!
# The translated tiled key heads are the hand model

`tiled_key_head` and `tiled_key_heads` of ml's `ShapeRules`, as translated:

- `tiled_key_head_neg`, `tiled_key_heads_neg`: on any `Int`s, a negative
  value head or a head count below 1 gives `-1` or `[]`;
- `tiled_key_head_eq`, `tiled_key_heads_eq`: on values below `2 ^ 63` they
  are the models of `Agentica/Model/TiledHeads.lean` (`[]` for a bad config,
  so `v % k ≠ 0` gives `[]` too). They never overflow.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

theorem neg_one : AInt.neg (AInt.ofInt 1) = pure (AInt.ofInt (-1)) := rfl

theorem lt_zero_iff (a : AInt) : AInt.lt a (AInt.ofInt 0) = decide (a.bits.toInt < 0) := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [h0]

theorem lt_one_iff (a : AInt) : AInt.lt a (AInt.ofInt 1) = decide (a.bits.toInt < 1) := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [h1]

theorem tiled_key_head_neg (j k : AInt) (h : j.bits.toInt < 0 ∨ k.bits.toInt < 1) :
    ShapeRules.tiled_key_head j k = pure (AInt.ofInt (-1)) := by
  unfold ShapeRules.tiled_key_head
  rw [lt_zero_iff, lt_one_iff]
  have : (if decide (j.bits.toInt < 0) = true then true else decide (k.bits.toInt < 1)) = true := by
    rcases h with h | h <;> simp [h]
  simp only [this, ↓reduceIte, neg_one]

/-- The translated `tiled_key_head` is the model. -/
theorem tiled_key_head_eq (j k : Nat) (hj : j < 2 ^ 63) (hk : k < 2 ^ 63) (h1 : 1 ≤ k) :
    ShapeRules.tiled_key_head (AInt.ofInt j) (AInt.ofInt k) =
      pure (AInt.ofInt (Model.tiled_key_head k j : Nat)) := by
  unfold ShapeRules.tiled_key_head
  rw [lt_zero_ofNat hj, lt_one_ofNat hk]
  have : decide (k < 1) = false := by simp; omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  rw [AInt.mod_ofNat hj hk (by omega)]
  rfl

theorem tiled_key_heads_neg (k v : AInt) (h : k.bits.toInt < 1 ∨ v.bits.toInt < 1) :
    ShapeRules.tiled_key_heads k v = pure [] := by
  unfold ShapeRules.tiled_key_heads
  rw [lt_one_iff, lt_one_iff]
  have : (if decide (k.bits.toInt < 1) = true then true else decide (v.bits.toInt < 1)) = true := by
    rcases h with h | h <;> simp [h]
  simp only [this, ↓reduceIte]
  rfl

/-- The translated `tiled_key_heads` is the model. -/
theorem tiled_key_heads_eq (k v : Nat) (hk : k < 2 ^ 63) (hv : v < 2 ^ 63) :
    ShapeRules.tiled_key_heads (AInt.ofInt k) (AInt.ofInt v) =
      pure (ints (Model.tiled_key_heads k v)) := by
  unfold ShapeRules.tiled_key_heads
  rw [lt_one_ofNat hk, lt_one_ofNat hv]
  by_cases h01 : k < 1 ∨ v < 1
  · have hbad : ¬ Model.HeadsOk k v := fun ⟨a, b, _⟩ => by omega
    have : (if decide (k < 1) = true then true else decide (v < 1)) = true := by
      rcases h01 with h | h <;> simp [h]
    simp only [this, ↓reduceIte, Model.tiled_key_heads_bad hbad]
    rfl
  · have : (if decide (k < 1) = true then true else decide (v < 1)) = false := by
      simp only [not_or] at h01; simp [h01.1, h01.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hk0 : k ≠ 0 := by omega
    rw [AInt.mod_ofNat hv hk hk0]
    simp only [pure, Except.pure, bind, Except.bind]
    rw [ne_zero_ofNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv)]
    by_cases hd : v % k = 0
    · have hok : Model.HeadsOk k v := ⟨by omega, by omega, hd⟩
      simp only [hd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Range.exclusive_zero _ hv]
      rw [forIn_push _ _ _ (fun x => AInt.ofInt (Model.tiled_key_head k x.bits.toInt.toNat : Nat))]
      · simp [ints, Model.tiled_key_heads, hok, pure, Except.pure]
        intro a ha
        rw [AInt.ofInt_toInt (by omega)]
        simp
      · intro x hx acc
        simp only [_root_.List.mem_map, _root_.List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [tiled_key_head_eq j k (by omega) hk (by omega)]
        simp only [pure, Except.pure, AInt.ofInt_toInt (show j < 2 ^ 63 by omega),
          Int.toNat_natCast]
        rfl
    · have hbad : ¬ Model.HeadsOk k v := fun ⟨_, _, e⟩ => hd e
      simp only [hd, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        Model.tiled_key_heads_bad hbad]
      rfl

end Agentica.Ml.Tensor.ShapeRules.Proofs
