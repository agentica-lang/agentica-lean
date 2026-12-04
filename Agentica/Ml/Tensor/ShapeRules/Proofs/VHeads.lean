import Agentica.Ml.Tensor.ShapeRules.Proofs.Slots
import Agentica.Model.VHeads

/-!
# The translated V head order is the hand model

`v_head_order` and `v_head_inverse` of ml's `ShapeRules`, as translated:

- G1 `v_head_order_neg`, `v_head_inverse_neg`: a head count below 1, of any
  sign, gives `[]`;
- `v_head_order_eq`, `v_head_inverse_eq`: on counts below `2 ^ 63` they are
  the models of `Agentica/Model/VHeads.lean` (`[]` for a bad config, so G1
  covers `v % k ≠ 0` there).
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

theorem lt_one_ofNat {a : Nat} (ha : a < 2 ^ 63) :
    AInt.lt (AInt.ofInt a) (AInt.ofInt 1) = decide (a < 1) := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [AInt.ofInt_toInt ha, h1]
  omega

theorem ne_zero_ofNat {a : Nat} (ha : a < 2 ^ 63) :
    AInt.ne (AInt.ofInt a) (AInt.ofInt 0) = decide (a ≠ 0) := by
  rw [show AInt.ofInt 0 = AInt.ofInt ((0 : Nat) : Int) from rfl, AInt.ne_ofInt_nat ha (by decide)]
  cases a <;> simp

/-- G1: a head count below 1 gives `[]`. -/
theorem v_head_order_neg (k v : AInt) (h : k.bits.toInt < 1 ∨ v.bits.toInt < 1) :
    ShapeRules.v_head_order k v = pure [] := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  have : (if AInt.lt k (AInt.ofInt 1) = true then true else AInt.lt v (AInt.ofInt 1)) = true := by
    rcases h with h | h <;> simp [h1, h]
  unfold ShapeRules.v_head_order
  simp only [this, ↓reduceIte]
  rfl

theorem v_head_inverse_neg (k v : AInt) (h : k.bits.toInt < 1 ∨ v.bits.toInt < 1) :
    ShapeRules.v_head_inverse k v = pure [] := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  have : (if AInt.lt k (AInt.ofInt 1) = true then true else AInt.lt v (AInt.ofInt 1)) = true := by
    rcases h with h | h <;> simp [h1, h]
  unfold ShapeRules.v_head_inverse
  simp only [this, ↓reduceIte]
  rfl

/-- The translated `v_head_order` is the model. -/
theorem v_head_order_eq (k v : Nat) (hk : k < 2 ^ 63) (hv : v < 2 ^ 63) :
    ShapeRules.v_head_order (AInt.ofInt k) (AInt.ofInt v) =
      pure (ints (Model.v_head_order k v)) := by
  unfold ShapeRules.v_head_order
  rw [lt_one_ofNat hk, lt_one_ofNat hv]
  by_cases h01 : k < 1 ∨ v < 1
  · have hbad : ¬ Model.HeadsOk k v := fun ⟨a, b, _⟩ => by omega
    have : (if decide (k < 1) = true then true else decide (v < 1)) = true := by
      rcases h01 with h | h <;> simp [h]
    simp only [this, ↓reduceIte, Model.v_head_order_bad hbad]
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
      rw [AInt.div_ofNat hv hk hk0]
      simp only [pure, Except.pure]
      rw [Range.exclusive_zero _ hv]
      rw [forIn_push _ _ _ (fun x => AInt.ofInt (Model.order_at k v x.bits.toInt.toNat : Nat))]
      · simp [ints, Model.v_head_order, hok, pure, Except.pure]
        intro a ha
        rw [AInt.ofInt_toInt (by omega)]
        simp
      · intro x hx acc
        simp only [_root_.List.mem_map, _root_.List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        have hlt := Model.order_lt hok hj
        have hjv : j < 2 ^ 63 := by omega
        unfold Model.order_at at hlt
        have hs : j % k * (v / k) + j / k < 2 ^ 63 := Nat.lt_trans hlt hv
        have hp : j % k * (v / k) < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hs
        rw [AInt.mod_ofNat hjv hk hk0]
        simp only [pure, Except.pure]
        rw [AInt.mul_ofNat (by have := Nat.mod_lt j (Nat.pos_of_ne_zero hk0); omega)
          (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv) hp]
        simp only [pure, Except.pure]
        rw [AInt.div_ofNat hjv hk hk0]
        simp only [pure, Except.pure]
        rw [AInt.add_ofNat hs]
        simp only [pure, Except.pure, AInt.ofInt_toInt hjv, Int.toNat_natCast]
        rfl
    · have hbad : ¬ Model.HeadsOk k v := fun ⟨_, _, e⟩ => hd e
      simp only [hd, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Model.v_head_order_bad hbad]
      rfl

/-- The translated `v_head_inverse` is the model. -/
theorem v_head_inverse_eq (k v : Nat) (hk : k < 2 ^ 63) (hv : v < 2 ^ 63) :
    ShapeRules.v_head_inverse (AInt.ofInt k) (AInt.ofInt v) =
      pure (ints (Model.v_head_inverse k v)) := by
  unfold ShapeRules.v_head_inverse
  rw [lt_one_ofNat hk, lt_one_ofNat hv]
  by_cases h01 : k < 1 ∨ v < 1
  · have hbad : ¬ Model.HeadsOk k v := fun ⟨a, b, _⟩ => by omega
    have : (if decide (k < 1) = true then true else decide (v < 1)) = true := by
      rcases h01 with h | h <;> simp [h]
    simp only [this, ↓reduceIte, Model.v_head_inverse_bad hbad]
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
      rw [AInt.div_ofNat hv hk hk0]
      simp only [pure, Except.pure]
      rw [Range.exclusive_zero _ hv]
      rw [forIn_push _ _ _ (fun x => AInt.ofInt (Model.inverse_at k v x.bits.toInt.toNat : Nat))]
      · simp [ints, Model.v_head_inverse, hok, pure, Except.pure]
        intro a ha
        rw [AInt.ofInt_toInt (by omega)]
        simp
      · intro x hx acc
        simp only [_root_.List.mem_map, _root_.List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        have hlt := Model.inverse_lt hok hj
        have hjv : j < 2 ^ 63 := by omega
        unfold Model.inverse_at at hlt
        have hG : v / k ≠ 0 := fun e => by
          have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
          rw [e, Nat.zero_mul] at this; omega
        have hGv : v / k < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
        have hs : j % (v / k) * k + j / (v / k) < 2 ^ 63 := Nat.lt_trans hlt hv
        have hp : j % (v / k) * k < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hs
        rw [AInt.mod_ofNat hjv hGv hG]
        simp only [pure, Except.pure]
        rw [AInt.mul_ofNat (by have := Nat.mod_lt j (Nat.pos_of_ne_zero hG); omega) hk hp]
        simp only [pure, Except.pure]
        rw [AInt.div_ofNat hjv hGv hG]
        simp only [pure, Except.pure]
        rw [AInt.add_ofNat hs]
        simp only [pure, Except.pure, AInt.ofInt_toInt hjv, Int.toNat_natCast]
        rfl
    · have hbad : ¬ Model.HeadsOk k v := fun ⟨_, _, e⟩ => hd e
      simp only [hd, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        Model.v_head_inverse_bad hbad]
      rfl

end Agentica.Ml.Tensor.ShapeRules.Proofs
