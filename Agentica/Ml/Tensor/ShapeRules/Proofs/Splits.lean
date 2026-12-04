import Agentica.Ml.Tensor.ShapeRules.Proofs.VHeads
import Agentica.Model.Splits

/-!
# The translated `splits_cover?` is the hand model

- `splits_cover_eq`: on splits of naturals whose sizes sum to an `Int`, the
  translated `splits_cover?` is `Model.splits_cover`
  (`Agentica/Model/Splits.lean`);
- `attn_qkv_gate_splits_eq`, `ssm_qkv_splits_eq`, `ssm_beta_alpha_splits_eq`,
  `hc_down_inject_splits_eq`: on natural sizes whose parts fit in an `Int`,
  the translated splits are the models;
- G1 `*_splits_bad`: on any `AInt`, a rank other than 2 or a size argument
  below 1 (`streams` below 2) gives `[]`; a shape that does not match, or
  `v % k ≠ 0`, gives `[]` through the links; `splits_cover_nil_eq`: `[]` never
  covers. Not proved, only difftested: negative shape entries, any input whose
  parts overflow an `Int` (when the earlier checks pass, ml raises
  `RUNTIME-INTEGER-OVERFLOW` instead of returning `[]`);
- G4 `*_splits_cover`: a non-empty translated split covers `shape[0]` by the
  translated `splits_cover?`; with `splits_cover_eq` and
  `Model.cover_partition`, each row of `0...shape[0]` is in exactly one part.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

theorem lt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    AInt.lt (AInt.ofInt a) (AInt.ofInt b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp [AInt.ofInt_toInt ha, AInt.ofInt_toInt hb]

/-- The sum of the sizes of `[offset, size, ...]` splits. -/
def sizes : _root_.List Nat → Nat
  | _ :: z :: r => z + sizes r
  | _ => 0

/-- The loop of the translated `splits_cover?` from pair `j` on, with `a` rows
covered so far, followed by its last step `k`. -/
theorem cover_loop (xs : _root_.List Nat) (total : Nat)
    (f : AInt → Option Bool × AInt → M (ForInStep (Option Bool × AInt)))
    (hf : ∀ i (h : 2 * i + 1 < xs.length) a, a + xs[2 * i + 1] < 2 ^ 63 →
      f (AInt.ofInt i) (none, AInt.ofInt a) =
        pure (if xs[2 * i] ≠ a ∨ xs[2 * i + 1] < 1 then .done (some false, AInt.ofInt a)
          else .yield (none, AInt.ofInt (a + xs[2 * i + 1]))))
    (k : Option Bool × AInt → M Bool) (hk1 : ∀ v, k (some false, v) = pure false)
    (hk2 : ∀ a : Nat, a < 2 ^ 63 → k (none, AInt.ofInt a) = pure (decide (a = total))) :
    ∀ m j a, xs.length = 2 * (j + m) → a + sizes (xs.drop (2 * j)) < 2 ^ 63 →
      forIn ((_root_.List.range' j m).map fun (n : Nat) => AInt.ofInt n) (none, AInt.ofInt a) f
          >>= k =
        pure (Model.cover_from a total ((xs.drop (2 * j)).map (fun n : Nat => (n : Int)))) := by
  intro m
  induction m with
  | zero =>
    intro j a hl hs
    have : xs.drop (2 * j) = [] := by simp; omega
    rw [this] at hs ⊢
    simp only [_root_.List.range'_zero, _root_.List.map_nil, _root_.List.forIn_nil, pure,
      Except.pure, bind, Except.bind]
    rw [hk2 a (by simpa [sizes] using hs)]
    simp only [Model.cover_from, pure, Except.pure, Except.ok.injEq]
    by_cases h : a = total
    · simp [h]
    · simp [h]; omega
  | succ m ih =>
    intro j a hl hs
    have h1 : 2 * j + 1 < xs.length := by omega
    have hd : xs.drop (2 * j) = xs[2 * j] :: xs[2 * j + 1] :: xs.drop (2 * (j + 1)) := by
      rw [_root_.List.drop_eq_getElem_cons (by omega), _root_.List.drop_eq_getElem_cons h1]
      rfl
    rw [hd] at hs ⊢
    simp only [sizes] at hs
    rw [_root_.List.range'_succ, _root_.List.map_cons, _root_.List.forIn_cons,
      hf j h1 a (by omega)]
    simp only [_root_.List.map_cons, Model.cover_from]
    by_cases hb : xs[2 * j] ≠ a ∨ xs[2 * j + 1] < 1
    · have : ((xs[2 * j] : Int) ≠ a ∨ (xs[2 * j + 1] : Int) < 1) := by omega
      simp only [hb, this, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      exact hk1 _
    · have : ¬ ((xs[2 * j] : Int) ≠ a ∨ (xs[2 * j + 1] : Int) < 1) := by omega
      simp only [hb, this, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      have e := ih (j + 1) (a + xs[2 * j + 1]) (by omega) (by omega)
      simp only [bind, Except.bind, pure, Except.pure] at e
      simp only [Int.natCast_add] at e
      exact e

/-- The translated `splits_cover?` is the model. -/
theorem splits_cover_eq (xs : _root_.List Nat) (total : Nat) (hl : xs.length < 2 ^ 63)
    (he : ∀ x ∈ xs, x < 2 ^ 63) (hs : sizes xs < 2 ^ 63) (ht : total < 2 ^ 63) :
    ShapeRules.splits_cover? (ints xs) (AInt.ofInt total) =
      pure (Model.splits_cover (xs.map fun n : Nat => (n : Int)) total) := by
  unfold ShapeRules.splits_cover?
  rw [size_ints, lt_one_ofNat ht, show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl,
    lt_ofNat hl (by decide)]
  unfold Model.splits_cover
  simp only [_root_.List.length_map]
  by_cases hb : total < 1 ∨ xs.length < 2
  · have : (if decide (total < 1) = true then true else decide (xs.length < 2)) = true := by
      rcases hb with h | h <;> simp [h]
    have : ((total : Int) < 1 ∨ xs.length < 2 ∨ xs.length % 2 ≠ 0) := by omega
    simp only [*, ↓reduceIte]
    rfl
  · have : (if decide (total < 1) = true then true else decide (xs.length < 2)) = false := by
      simp only [not_or] at hb; simp [hb.1, hb.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rw [AInt.mod_ofNat hl (by decide) (by decide)]
    simp only [pure_bind]
    rw [ne_zero_ofNat (by omega)]
    by_cases hm : xs.length % 2 = 0
    · have : ¬ ((total : Int) < 1 ∨ xs.length < 2 ∨ xs.length % 2 ≠ 0) := by omega
      simp only [hm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [AInt.div_ofNat hl (by decide) (by decide)]
      simp only [pure_bind]
      rw [Range.exclusive_zero _ (by omega), _root_.List.range_eq_range',
        show AInt.ofInt 0 = AInt.ofInt ((0 : Nat) : Int) from rfl]
      rw [cover_loop xs total _ ?_ _ ?_ ?_ (xs.length / 2) 0 0 (by omega) (by simpa using hs)]
      · have h1 : ¬ ((total : Int) < 1) := by omega
        simp only [not_or] at hb
        simp [h1, hb.2]
      · intro i h a ha
        have hxl : (ints xs).length = xs.length := by simp [ints]
        have hi : 2 * i < 2 ^ 63 := by omega
        rw [AInt.mul_ofNat (by decide) (by omega) hi]
        simp only [pure_bind]
        rw [List.at_ofInt _ _ (by omega) (by omega)]
        rw [show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl, AInt.add_ofNat (by omega)]
        simp only [pure_bind]
        rw [List.at_ofInt _ _ (by omega) (by omega)]
        simp only [bind, Except.bind]
        have hx0 : xs[2 * i] < 2 ^ 63 := he _ (_root_.List.getElem_mem _)
        have hx1 : xs[2 * i + 1] < 2 ^ 63 := he _ (_root_.List.getElem_mem _)
        simp only [ints, _root_.List.getElem_map]
        rw [AInt.ne_ofInt_nat hx0 (by omega), lt_ofNat hx1 (by decide)]
        by_cases hb : xs[2 * i] ≠ a ∨ xs[2 * i + 1] < 1
        · have : (if (xs[2 * i] != a) = true then true
              else decide (xs[2 * i + 1] < (1 : Nat))) = true := by
            rcases hb with h | h <;> simp [h]
          simp only [this, hb, ↓reduceIte]
        · have : (if (xs[2 * i] != a) = true then true
              else decide (xs[2 * i + 1] < (1 : Nat))) = false := by
            simp only [not_or, Decidable.not_not] at hb; simp [hb.1, hb.2]
          simp only [this, hb, Bool.false_eq_true, ↓reduceIte]
          rw [AInt.add_ofNat ha]
          rfl
      · intro v; rfl
      · intro a ha
        simp only [AInt.eq, pure, Except.pure, Except.ok.injEq]
        by_cases h : a = total
        · simp [h]
        · have := ofInt_inj ha ht
          simp only [decide_eq_decide]
          exact ⟨fun e => absurd (this e) h, fun e => absurd e h⟩
    · have : ((total : Int) < 1 ∨ xs.length < 2 ∨ xs.length % 2 ≠ 0) := by omega
      simp only [hm, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, or_true]

theorem ite_true_or (a b : Bool) : (if a = true then true else b) = (a || b) := by
  cases a <;> rfl

/-- The translated `attn_qkv_gate_splits` is the model. -/
theorem attn_qkv_gate_splits_eq (shape : _root_.List Nat) (hidden k kd v vd : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63) (hh : hidden < 2 ^ 63)
    (hk : k < 2 ^ 63) (hkd : kd < 2 ^ 63) (hv : v < 2 ^ 63) (hvd : vd < 2 ^ 63)
    (hb : 2 * k * kd + v * vd + v * vd < 2 ^ 63) :
    ShapeRules.attn_qkv_gate_splits (ints shape) (AInt.ofInt hidden) (AInt.ofInt k) (AInt.ofInt kd)
      (AInt.ofInt v) (AInt.ofInt vd) =
      pure (ints (Model.attn_qkv_gate_splits shape hidden k kd v vd)) := by
  unfold ShapeRules.attn_qkv_gate_splits Model.attn_qkv_gate_splits
  rw [show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl, size_ints,
    AInt.ne_ofInt_nat hl (by decide), lt_one_ofNat hh, lt_one_ofNat hk, lt_one_ofNat hkd,
    lt_one_ofNat hv, lt_one_ofNat hvd]
  simp only [ite_true_or]
  by_cases hd : shape.length ≠ 2 ∨ hidden < 1 ∨ k < 1 ∨ kd < 1 ∨ v < 1 ∨ vd < 1
  · have hc : ¬ (shape = [2 * k * kd + v * vd + v * vd, hidden] ∧ 1 ≤ hidden ∧ 1 ≤ k ∧ 1 ≤ kd ∧
        1 ≤ v ∧ 1 ≤ vd ∧ v % k = 0) := by
      rintro ⟨rfl, _⟩; simp at hd; omega
    have : ((shape.length != 2 || decide (hidden < 1) || decide (k < 1) || decide (kd < 1) ||
        decide (v < 1) || decide (vd < 1)) = true) := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega
    simp only [this, hc, ↓reduceIte]
    rfl
  · have : ((shape.length != 2 || decide (hidden < 1) || decide (k < 1) || decide (kd < 1) ||
        decide (v < 1) || decide (vd < 1)) = false) := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rw [AInt.mod_ofNat hv hk (by omega)]
    simp only [pure_bind]
    rw [ne_zero_ofNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv)]
    by_cases hm : v % k = 0
    · simp only [hm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h2k : 2 * k ≤ 2 * k * kd := Nat.le_mul_of_pos_right _ (by omega)
      have hvv : v * vd ≤ 2 * k * kd + v * vd := Nat.le_add_left _ _
      rw [AInt.mul_ofNat (by decide) hk (by omega)]
      simp only [pure_bind]
      rw [AInt.mul_ofNat (by omega) hkd (by omega), AInt.mul_ofNat hv hvd (by omega)]
      simp only [pure_bind]
      rw [AInt.add_ofNat (by omega)]
      simp only [pure_bind]
      rw [AInt.add_ofNat hb]
      obtain ⟨r, c, rfl⟩ : ∃ r c, shape = [r, c] := by
        match shape, hd with
        | [r, c], _ => exact ⟨r, c, rfl⟩
        | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h
      have hr : r < 2 ^ 63 := hs r (by simp)
      have hc : c < 2 ^ 63 := hs c (by simp)
      rw [show AInt.ofInt 0 = AInt.ofInt ((0 : Nat) : Int) from rfl,
        show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl]
      rw [List.at_ofInt _ 0 (by simp [ints]) (by simp [ints])]
      simp only [bind, Except.bind, pure, Except.pure]
      simp only [ints, _root_.List.map_cons, _root_.List.map_nil, _root_.List.getElem_cons_zero]
      rw [AInt.ne_ofInt_nat hr hb]
      by_cases e1 : r = 2 * k * kd + v * vd + v * vd
      · subst e1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.at_ofInt _ 1 (by simp) (by simp)]
        have e : ([AInt.ofInt ((2 * k * kd + v * vd + v * vd : Nat) : Int), AInt.ofInt (c : Int)] :
          _root_.List AInt)[1] = AInt.ofInt c := rfl
        simp only [e, AInt.ne_ofInt_nat hc hh]
        by_cases e2 : c = hidden
        · subst e2
          have hg : 1 ≤ c ∧ 1 ≤ k ∧ 1 ≤ kd ∧ 1 ≤ v ∧ 1 ≤ vd := by omega
          simp [hg]
        · simp [e2]
      · simp [e1]
    · have hc : ¬ (shape = [2 * k * kd + v * vd + v * vd, hidden] ∧ 1 ≤ hidden ∧ 1 ≤ k ∧
          1 ≤ kd ∧ 1 ≤ v ∧ 1 ≤ vd ∧ v % k = 0) := fun h => hm h.2.2.2.2.2.2
      simp only [hm, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      simp only [and_false, ↓reduceIte]
      rfl

/-- The translated `ssm_beta_alpha_splits` is the model. -/
theorem ssm_beta_alpha_splits_eq (shape : _root_.List Nat) (hidden v : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63) (hh : hidden < 2 ^ 63)
    (hb : 2 * v < 2 ^ 63) :
    ShapeRules.ssm_beta_alpha_splits (ints shape) (AInt.ofInt hidden) (AInt.ofInt v) =
      pure (ints (Model.ssm_beta_alpha_splits shape hidden v)) := by
  have hv : v < 2 ^ 63 := by omega
  unfold ShapeRules.ssm_beta_alpha_splits Model.ssm_beta_alpha_splits
  rw [show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl, size_ints,
    AInt.ne_ofInt_nat hl (by decide), lt_one_ofNat hh, lt_one_ofNat hv]
  simp only [ite_true_or]
  by_cases hd : shape.length ≠ 2 ∨ hidden < 1 ∨ v < 1
  · have hc : ¬ (shape = [2 * v, hidden] ∧ 1 ≤ hidden ∧ 1 ≤ v) := by
      rintro ⟨rfl, _⟩; simp at hd; omega
    have : ((shape.length != 2 || decide (hidden < 1) || decide (v < 1)) = true) := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega
    simp only [this, hc, ↓reduceIte]
    rfl
  · have : ((shape.length != 2 || decide (hidden < 1) || decide (v < 1)) = false) := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, c, rfl⟩ : ∃ r c, shape = [r, c] := by
      match shape, hd with
      | [r, c], _ => exact ⟨r, c, rfl⟩
      | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h
    have hr : r < 2 ^ 63 := hs r (by simp)
    have hc : c < 2 ^ 63 := hs c (by simp)
    rw [show AInt.ofInt 0 = AInt.ofInt ((0 : Nat) : Int) from rfl,
      show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl]
    rw [List.at_ofInt _ 0 (by simp [ints]) (by simp [ints]), AInt.mul_ofNat (by decide) hv hb]
    simp only [bind, Except.bind, pure, Except.pure]
    simp only [ints, _root_.List.map_cons, _root_.List.map_nil, _root_.List.getElem_cons_zero]
    rw [AInt.ne_ofInt_nat hr hb]
    by_cases e1 : r = 2 * v
    · subst e1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.at_ofInt _ 1 (by simp) (by simp)]
      have e : ([AInt.ofInt ((2 * v : Nat) : Int), AInt.ofInt (c : Int)] :
        _root_.List AInt)[1] = AInt.ofInt c := rfl
      simp only [e, AInt.ne_ofInt_nat hc hh]
      by_cases e2 : c = hidden
      · subst e2
        have hg : 1 ≤ c ∧ 1 ≤ v := by omega
        simp [hg]
      · simp [e2]
    · simp [e1]

/-- The translated `hc_down_inject_splits` is the model. -/
theorem hc_down_inject_splits_eq (shape : _root_.List Nat) (hidden lowrank streams : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63) (hh : hidden < 2 ^ 63)
    (hb : lowrank + streams < 2 ^ 63) (hm : streams * hidden < 2 ^ 63) :
    ShapeRules.hc_down_inject_splits (ints shape) (AInt.ofInt hidden) (AInt.ofInt lowrank)
      (AInt.ofInt streams) =
      pure (ints (Model.hc_down_inject_splits shape hidden lowrank streams)) := by
  have hlr : lowrank < 2 ^ 63 := by omega
  have hst : streams < 2 ^ 63 := by omega
  unfold ShapeRules.hc_down_inject_splits Model.hc_down_inject_splits
  rw [show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl, size_ints,
    AInt.ne_ofInt_nat hl (by decide), lt_one_ofNat hh, lt_one_ofNat hlr, lt_ofNat hst (by decide)]
  simp only [ite_true_or]
  by_cases hd : shape.length ≠ 2 ∨ hidden < 1 ∨ lowrank < 1 ∨ streams < 2
  · have hc : ¬ (shape = [lowrank + streams, streams * hidden] ∧ 1 ≤ hidden ∧ 1 ≤ lowrank ∧
        2 ≤ streams) := by
      rintro ⟨rfl, _⟩; simp at hd; omega
    have : ((shape.length != 2 || decide (hidden < 1) || decide (lowrank < 1) ||
        decide (streams < 2)) = true) := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega
    simp only [this, hc, ↓reduceIte]
    rfl
  · have : ((shape.length != 2 || decide (hidden < 1) || decide (lowrank < 1) ||
        decide (streams < 2)) = false) := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, c, rfl⟩ : ∃ r c, shape = [r, c] := by
      match shape, hd with
      | [r, c], _ => exact ⟨r, c, rfl⟩
      | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h
    have hr : r < 2 ^ 63 := hs r (by simp)
    have hc : c < 2 ^ 63 := hs c (by simp)
    rw [show AInt.ofInt 0 = AInt.ofInt ((0 : Nat) : Int) from rfl,
      show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl]
    rw [List.at_ofInt _ 0 (by simp [ints]) (by simp [ints]), AInt.add_ofNat hb]
    simp only [bind, Except.bind, pure, Except.pure]
    simp only [ints, _root_.List.map_cons, _root_.List.map_nil, _root_.List.getElem_cons_zero]
    rw [AInt.ne_ofInt_nat hr hb]
    by_cases e1 : r = lowrank + streams
    · subst e1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.at_ofInt _ 1 (by simp) (by simp)]
      have e : ([AInt.ofInt ((lowrank + streams : Nat) : Int), AInt.ofInt (c : Int)] :
        _root_.List AInt)[1] = AInt.ofInt c := rfl
      simp only [e]
      rw [AInt.mul_ofNat hst hh hm]
      simp only [pure, Except.pure]
      rw [AInt.ne_ofInt_nat hc hm]
      by_cases e2 : c = streams * hidden
      · subst e2
        have hg : 1 ≤ hidden ∧ 1 ≤ lowrank ∧ 2 ≤ streams := by omega
        simp [hg]
      · simp [e2]
    · simp [e1]

/-- The translated `ssm_qkv_splits` is the model. -/
theorem ssm_qkv_splits_eq (shape : _root_.List Nat) (k kd v vd : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63)
    (hk : k < 2 ^ 63) (hkd : kd < 2 ^ 63) (hv : v < 2 ^ 63) (hvd : vd < 2 ^ 63)
    (hb : 2 * k * kd + v * vd < 2 ^ 63) :
    ShapeRules.ssm_qkv_splits (ints shape) (AInt.ofInt k) (AInt.ofInt kd) (AInt.ofInt v)
      (AInt.ofInt vd) = pure (ints (Model.ssm_qkv_splits shape k kd v vd)) := by
  unfold ShapeRules.ssm_qkv_splits Model.ssm_qkv_splits
  rw [show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl, size_ints,
    AInt.ne_ofInt_nat hl (by decide), lt_one_ofNat hk, lt_one_ofNat hkd,
    lt_one_ofNat hv, lt_one_ofNat hvd]
  by_cases hn : shape.length = 2
  · obtain ⟨r, c, rfl⟩ : ∃ r c, shape = [r, c] := by
      match shape, hn with
      | [r, c], _ => exact ⟨r, c, rfl⟩
    have hr : r < 2 ^ 63 := hs r (by simp)
    have hc : c < 2 ^ 63 := hs c (by simp)
    rw [show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl,
      List.at_ofInt _ 1 (by simp [ints]) (by simp [ints])]
    simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
      Except.pure]
    have e : (ints [r, c])[1]'(by simp [ints]) = AInt.ofInt c := rfl
    simp only [e, lt_ofNat (b := 1) hc (by decide), ite_true_or]
    have g0 : [r, c][0]! = r := rfl
    have g1 : [r, c][1]! = c := rfl
    simp only [g0, g1, true_and]
    by_cases hd : c < 1 ∨ k < 1 ∨ kd < 1 ∨ v < 1 ∨ vd < 1
    · have : ((decide (c < 1) || decide (k < 1) || decide (kd < 1) || decide (v < 1) ||
          decide (vd < 1)) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hcond : ¬ (r = 2 * k * kd + v * vd ∧ 1 ≤ c ∧ 1 ≤ k ∧ 1 ≤ kd ∧ 1 ≤ v ∧ 1 ≤ vd ∧
          v % k = 0) := by omega
      simp only [this, hcond, ↓reduceIte]
      rfl
    · have : ((decide (c < 1) || decide (k < 1) || decide (kd < 1) || decide (v < 1) ||
          decide (vd < 1)) = false) := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [AInt.mod_ofNat hv hk (by omega)]
      simp only [pure, Except.pure]
      rw [ne_zero_ofNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hv)]
      by_cases hm : v % k = 0
      · simp only [hm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h2k : 2 * k ≤ 2 * k * kd := Nat.le_mul_of_pos_right _ (by omega)
        rw [AInt.mul_ofNat (by decide) hk (by omega)]
        simp only [pure, Except.pure]
        rw [AInt.mul_ofNat (by omega) hkd (by omega)]
        simp only [pure, Except.pure]
        rw [AInt.mul_ofNat hv hvd (by omega)]
        simp only [pure, Except.pure]
        rw [show AInt.ofInt 0 = AInt.ofInt ((0 : Nat) : Int) from rfl,
          List.at_ofInt _ 0 (by simp [ints]) (by simp [ints])]
        rw [AInt.add_ofNat hb]
        simp only [pure, Except.pure]
        have e0 : (ints [r, c])[0]'(by simp [ints]) = AInt.ofInt r := rfl
        rw [e0, AInt.ne_ofInt_nat hr hb]
        by_cases e1 : r = 2 * k * kd + v * vd
        · subst e1
          have hg : 1 ≤ c ∧ 1 ≤ k ∧ 1 ≤ kd ∧ 1 ≤ v ∧ 1 ≤ vd := by omega
          simp [hg, ints]
        · simp [e1, ints]
      · simp only [hm, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, and_false]
        rfl
  · have hc : ¬ (shape.length = 2 ∧ shape[0]! = 2 * k * kd + v * vd ∧ 1 ≤ shape[1]! ∧ 1 ≤ k ∧
        1 ≤ kd ∧ 1 ≤ v ∧ 1 ≤ vd ∧ v % k = 0) := fun h => hn h.1
    have : (shape.length != 2) = true := by simp [hn]
    simp only [this, hc, ↓reduceIte, pure_bind, ite_true_or, Bool.true_or]
    rfl

theorem size_ne_two {α : Type} (xs : _root_.List α) (h : xs.length ≠ 2) (hl : xs.length < 2 ^ 63) :
    AInt.ne (List.size xs) (AInt.ofInt 2) = true := by
  have e : List.size xs = AInt.ofInt xs.length := by simp [List.size, AInt.ofInt]
  rw [e, show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl,
    AInt.ne_ofInt_nat hl (by decide)]
  simp [h]

/-- The rank is not 2, or a size is below 1. -/
def Bad {α : Type} (shape : _root_.List α) (sizes : _root_.List AInt) : Prop :=
  shape.length < 2 ^ 63 ∧ (shape.length ≠ 2 ∨ ∃ x ∈ sizes, x.bits.toInt < 1)

/-- G1 on the translated `attn_qkv_gate_splits`. -/
theorem attn_qkv_gate_splits_bad (shape : _root_.List AInt) (hidden k kd v vd : AInt)
    (h : Bad shape [hidden, k, kd, v, vd]) :
    ShapeRules.attn_qkv_gate_splits shape hidden k kd v vd = pure [] := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  unfold ShapeRules.attn_qkv_gate_splits
  simp only [ite_true_or]
  split
  · rfl
  · rename_i hc
    exfalso
    rcases h with ⟨hl, hn | ⟨x, hx, hx1⟩⟩
    · simp [size_ne_two shape hn hl] at hc
    · have hlt : AInt.lt x (AInt.ofInt 1) = true := by simp [h1, hx1]
      simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [hlt] at hc

/-- G1 on the translated `ssm_beta_alpha_splits`. -/
theorem ssm_beta_alpha_splits_bad (shape : _root_.List AInt) (hidden v : AInt)
    (h : Bad shape [hidden, v]) : ShapeRules.ssm_beta_alpha_splits shape hidden v = pure [] := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  unfold ShapeRules.ssm_beta_alpha_splits
  simp only [ite_true_or]
  split
  · rfl
  · rename_i hc
    exfalso
    rcases h with ⟨hl, hn | ⟨x, hx, hx1⟩⟩
    · simp [size_ne_two shape hn hl] at hc
    · have hlt : AInt.lt x (AInt.ofInt 1) = true := by simp [h1, hx1]
      simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hlt] at hc

/-- G1 on the translated `hc_down_inject_splits`: also fewer than 2 streams. -/
theorem hc_down_inject_splits_bad (shape : _root_.List AInt) (hidden lowrank streams : AInt)
    (h : Bad shape [hidden, lowrank] ∨ streams.bits.toInt < 2) :
    ShapeRules.hc_down_inject_splits shape hidden lowrank streams = pure [] := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  have h2 : (AInt.ofInt 2).bits.toInt = 2 := by decide
  unfold ShapeRules.hc_down_inject_splits
  simp only [ite_true_or]
  split
  · rfl
  · rename_i hc
    exfalso
    rcases h with ⟨hl, hn | ⟨x, hx, hx1⟩⟩ | hs
    · simp [size_ne_two shape hn hl] at hc
    · have hlt : AInt.lt x (AInt.ofInt 1) = true := by simp [h1, hx1]
      simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hlt] at hc
    · have hlt : AInt.lt streams (AInt.ofInt 2) = true := by simp [h2, hs]
      simp [hlt] at hc

/-- G1 on the translated `ssm_qkv_splits`. -/
theorem ssm_qkv_splits_bad (shape : _root_.List AInt) (k kd v vd : AInt)
    (h : Bad shape [k, kd, v, vd]) : ShapeRules.ssm_qkv_splits shape k kd v vd = pure [] := by
  have h1 : (AInt.ofInt 1).bits.toInt = 1 := by decide
  unfold ShapeRules.ssm_qkv_splits
  obtain ⟨hl, h⟩ := h
  by_cases hn : shape.length = 2
  · have e : List.size shape = AInt.ofInt ((2 : Nat) : Int) := by
      simp [List.size, AInt.ofInt, hn]
    have hne : AInt.ne (List.size shape) (AInt.ofInt 2) = false := by rw [e]; rfl
    rw [hne, show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl,
      List.at_ofInt _ 1 (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, ite_true_or]
    split
    · rfl
    · rename_i hc
      exfalso
      rcases h with hn' | ⟨x, hx, hx1⟩
      · exact hn' hn
      · simp only [_root_.List.mem_cons, _root_.List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h1] at hc <;> omega
  · simp only [size_ne_two shape hn hl, ↓reduceIte, pure_bind, ite_true_or, Bool.true_or]

/-- G1: `[]` never covers. -/
theorem splits_cover_nil_eq (total : AInt) : ShapeRules.splits_cover? [] total = pure false := by
  have h2 : (List.size ([] : _root_.List AInt)).lt (AInt.ofInt 2) = true := by decide
  unfold ShapeRules.splits_cover?
  simp only [ite_true_or, h2, Bool.or_true, ↓reduceIte]
  rfl

/-- Two parts of positive sizes cover their sum by the translated
`splits_cover?`. -/
theorem two_parts_cover {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p + q < 2 ^ 63) :
    ShapeRules.splits_cover? (ints [0, p, p, q]) (AInt.ofInt ((p + q : Nat) : Int)) =
      pure true := by
  rw [splits_cover_eq _ _ (by simp) (by simp; omega) (by simp [sizes]; omega) h]
  have := Model.two_parts_cover hp hq
  simp only [_root_.List.map_cons, _root_.List.map_nil, Int.natCast_add, Int.natCast_zero]
  rw [this]

private theorem ok_inj {a b : _root_.List AInt} (h : (pure a : M _) = pure b) : a = b := by
  cases h; rfl

/-- G4 on the translated `attn_qkv_gate_splits`. -/
theorem attn_qkv_gate_splits_cover (shape : _root_.List Nat) (hidden k kd v vd : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63) (hh : hidden < 2 ^ 63)
    (hk : k < 2 ^ 63) (hkd : kd < 2 ^ 63) (hv : v < 2 ^ 63) (hvd : vd < 2 ^ 63)
    (hb : 2 * k * kd + v * vd + v * vd < 2 ^ 63) (s : _root_.List AInt)
    (h : ShapeRules.attn_qkv_gate_splits (ints shape) (AInt.ofInt hidden) (AInt.ofInt k)
      (AInt.ofInt kd) (AInt.ofInt v) (AInt.ofInt vd) = pure s) (hne : s ≠ []) :
    ShapeRules.splits_cover? s (AInt.ofInt shape[0]!) = pure true := by
  rw [attn_qkv_gate_splits_eq shape hidden k kd v vd hs hl hh hk hkd hv hvd hb] at h
  unfold Model.attn_qkv_gate_splits at h
  split at h
  · rename_i hc
    obtain ⟨rfl, -, -, -, hv1, hvd1, -⟩ := hc
    rw [← ok_inj h]
    have hq : 1 ≤ v * vd := Nat.mul_pos hv1 hvd1
    have := two_parts_cover (p := 2 * k * kd + v * vd) (by omega) hq hb
    simpa using this
  · exact absurd (ok_inj h).symm hne

/-- G4 on the translated `ssm_qkv_splits`. -/
theorem ssm_qkv_splits_cover (shape : _root_.List Nat) (k kd v vd : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63)
    (hk : k < 2 ^ 63) (hkd : kd < 2 ^ 63) (hv : v < 2 ^ 63) (hvd : vd < 2 ^ 63)
    (hb : 2 * k * kd + v * vd < 2 ^ 63) (s : _root_.List AInt)
    (h : ShapeRules.ssm_qkv_splits (ints shape) (AInt.ofInt k) (AInt.ofInt kd) (AInt.ofInt v)
      (AInt.ofInt vd) = pure s) (hne : s ≠ []) :
    ShapeRules.splits_cover? s (AInt.ofInt shape[0]!) = pure true := by
  rw [ssm_qkv_splits_eq shape k kd v vd hs hl hk hkd hv hvd hb] at h
  unfold Model.ssm_qkv_splits at h
  split at h
  · rename_i hc
    obtain ⟨-, h0, -, hk1, hkd1, hv1, hvd1, -⟩ := hc
    rw [← ok_inj h, h0]
    exact two_parts_cover (Nat.mul_pos (by omega) hkd1) (Nat.mul_pos hv1 hvd1) hb
  · exact absurd (ok_inj h).symm hne

/-- G4 on the translated `ssm_beta_alpha_splits`. -/
theorem ssm_beta_alpha_splits_cover (shape : _root_.List Nat) (hidden v : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63) (hh : hidden < 2 ^ 63)
    (hb : 2 * v < 2 ^ 63) (s : _root_.List AInt)
    (h : ShapeRules.ssm_beta_alpha_splits (ints shape) (AInt.ofInt hidden) (AInt.ofInt v) = pure s)
    (hne : s ≠ []) : ShapeRules.splits_cover? s (AInt.ofInt shape[0]!) = pure true := by
  rw [ssm_beta_alpha_splits_eq shape hidden v hs hl hh hb] at h
  unfold Model.ssm_beta_alpha_splits at h
  split at h
  · rename_i hc
    obtain ⟨rfl, -, hv1⟩ := hc
    rw [← ok_inj h]
    have := two_parts_cover hv1 hv1 (by omega)
    simpa [Nat.two_mul] using this
  · exact absurd (ok_inj h).symm hne

/-- G4 on the translated `hc_down_inject_splits`. -/
theorem hc_down_inject_splits_cover (shape : _root_.List Nat) (hidden lowrank streams : Nat)
    (hs : ∀ x ∈ shape, x < 2 ^ 63) (hl : shape.length < 2 ^ 63) (hh : hidden < 2 ^ 63)
    (hb : lowrank + streams < 2 ^ 63) (hm : streams * hidden < 2 ^ 63) (s : _root_.List AInt)
    (h : ShapeRules.hc_down_inject_splits (ints shape) (AInt.ofInt hidden) (AInt.ofInt lowrank)
      (AInt.ofInt streams) = pure s) (hne : s ≠ []) :
    ShapeRules.splits_cover? s (AInt.ofInt shape[0]!) = pure true := by
  rw [hc_down_inject_splits_eq shape hidden lowrank streams hs hl hh hb hm] at h
  unfold Model.hc_down_inject_splits at h
  split at h
  · rename_i hc
    obtain ⟨rfl, -, hl1, hs2⟩ := hc
    rw [← ok_inj h]
    have := two_parts_cover hl1 (by omega : 1 ≤ streams) hb
    simpa using this
  · exact absurd (ok_inj h).symm hne

end Agentica.Ml.Tensor.ShapeRules.Proofs
