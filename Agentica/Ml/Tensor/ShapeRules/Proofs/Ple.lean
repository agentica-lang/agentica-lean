import Agentica.Ml.Tensor.ShapeRules.Proofs.TiledHeads
import Agentica.Model.Ple

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-- The values of a list of `Int`s. -/
def vals (xs : _root_.List AInt) : _root_.List Int := xs.map fun x => x.bits.toInt

/-- A result that has value `n` is `ofInt n`. -/
theorem pure_ofInt {x : M AInt} {c : AInt} {n : Int} (hx : x = pure c) (hv : c.bits.toInt = n) :
    x = pure (AInt.ofInt n) := by
  rw [hx, ← hv, Range.ofInt_self]

theorem ofInt_neg_one : (AInt.ofInt (-1)).bits.toInt = -1 := by decide

theorem gt_iff' (a b : AInt) : AInt.gt a b = decide (b.bits.toInt < a.bits.toInt) := by
  apply Bool.eq_iff_iff.mpr; simp

private theorem max_toInt : (AInt.ofInt 9223372036854775807).bits.toInt = 2 ^ 63 - 1 := by
  decide

private theorem max_sub_ok (a : AInt) (ha : 0 ≤ a.bits.toInt) :
    ∃ c, AInt.sub (AInt.ofInt 9223372036854775807) a = pure c ∧
      c.bits.toInt = 2 ^ 63 - 1 - a.bits.toInt := by
  have := BitVec.toInt_lt (x := a.bits)
  obtain ⟨c, hc, hv⟩ := AInt.sub_ok (AInt.ofInt 9223372036854775807) a
    (by rw [max_toInt]; omega) (by rw [max_toInt]; omega)
  exact ⟨c, hc, by rwa [max_toInt] at hv⟩

private theorem div_nonneg_ok (a b : AInt) (ha : 0 ≤ a.bits.toInt) (hb : 0 < b.bits.toInt) :
    ∃ c, AInt.div a b = pure c ∧ c.bits.toInt = a.bits.toInt / b.bits.toInt := by
  obtain ⟨c, hc, hv⟩ := AInt.div_ok a b (by omega) (by omega)
  exact ⟨c, hc, hv.trans (Int.tdiv_eq_ediv_of_nonneg ha)⟩

theorem ple_table_offset_total (base start : AInt) :
    ShapeRules.ple_table_offset base start =
      pure (AInt.ofInt (let result := Model.ple_table_offset base.bits.toInt start.bits.toInt
                       if result < 2 ^ 63 then result else -1)) := by
  unfold ShapeRules.ple_table_offset Model.ple_table_offset
  rw [lt_zero_iff, lt_zero_iff]
  by_cases hn : base.bits.toInt < 0 ∨ start.bits.toInt < 0
  · rcases hn with h | h <;> simp [h, neg_one, pure, Except.pure, bind, Except.bind]
  · have hb : ¬ base.bits.toInt < 0 := by omega
    have hs : ¬ start.bits.toInt < 0 := by omega
    obtain ⟨c, hc, hv⟩ := max_sub_ok start (by omega)
    simp only [hb, hs, decide_false, Bool.false_eq_true, ↓reduceIte, hc, pure, Except.pure,
      bind, Except.bind, gt_iff', hv, false_or]
    by_cases h : base.bits.toInt + start.bits.toInt < 2 ^ 63
    · have hguard : ¬ 2 ^ 63 - 1 - start.bits.toInt < base.bits.toInt := by omega
      simp only [h, hguard, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := AInt.add_ok base start (by omega) h
      exact pure_ofInt hr hrv
    · have hguard : 2 ^ 63 - 1 - start.bits.toInt < base.bits.toInt := by omega
      simp only [h, hguard, decide_true, ↓reduceIte, neg_one]
      rfl

theorem ne_zero_iff (a : AInt) : AInt.ne a (AInt.ofInt 0) = decide (a.bits.toInt ≠ 0) := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [h0]

theorem ple_row_bytes_total (width block_values block_bytes : AInt) :
    ShapeRules.ple_row_bytes width block_values block_bytes =
      pure (AInt.ofInt (let result := Model.ple_row_bytes width.bits.toInt block_values.bits.toInt
                         block_bytes.bits.toInt
                       if result < 2 ^ 63 then result else 0)) := by
  unfold ShapeRules.ple_row_bytes Model.ple_row_bytes
  rw [lt_one_iff, lt_one_iff, lt_one_iff]
  by_cases hw : width.bits.toInt < 1
  · simp [hw, Model.RowBytesOk, show ¬ 1 ≤ width.bits.toInt by omega]
  by_cases hv : block_values.bits.toInt < 1
  · simp [hw, hv, Model.RowBytesOk, show ¬ 1 ≤ block_values.bits.toInt by omega]
  by_cases hb : block_bytes.bits.toInt < 1
  · simp [hw, hv, hb, Model.RowBytesOk, show ¬ 1 ≤ block_bytes.bits.toInt by omega]
  obtain ⟨r, hr, hrv⟩ := AInt.mod_ok width block_values (by omega)
  rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hrv
  simp only [hw, hv, hb, decide_false, Bool.false_eq_true, ↓reduceIte, hr, pure,
    Except.pure, bind, Except.bind, ne_zero_iff, hrv]
  by_cases hd : width.bits.toInt % block_values.bits.toInt = 0
  · have hok : Model.RowBytesOk width.bits.toInt block_values.bits.toInt block_bytes.bits.toInt :=
      ⟨by omega, by omega, by omega, hd⟩
    obtain ⟨q, hq, hqv⟩ := div_nonneg_ok width block_values (by omega) (by omega)
    obtain ⟨c, hc, hcv⟩ := div_nonneg_ok (AInt.ofInt 9223372036854775807) block_bytes
      (by rw [max_toInt]; omega) (by omega)
    rw [max_toInt] at hcv
    simp only [hd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      hok, hq, hc, pure, Except.pure, gt_iff', hcv,
      Int.ediv_lt_iff_lt_mul (show 0 < block_bytes.bits.toInt by omega), hqv]
    by_cases h : width.bits.toInt / block_values.bits.toInt * block_bytes.bits.toInt < 2 ^ 63
    · have hn : ¬ 2 ^ 63 - 1 < width.bits.toInt / block_values.bits.toInt * block_bytes.bits.toInt := by omega
      have hq0 : 0 ≤ q.bits.toInt := by rw [hqv]; exact Int.ediv_nonneg (by omega) (by omega)
      have hm0 := Int.mul_nonneg hq0 (show 0 ≤ block_bytes.bits.toInt by omega)
      obtain ⟨v, hmul, hmulv⟩ := AInt.mul_ok q block_bytes (by omega) (by rwa [hqv])
      simp only [h, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact pure_ofInt hmul (hmulv.trans (by rw [hqv]))
    · have hg : 2 ^ 63 - 1 < width.bits.toInt / block_values.bits.toInt * block_bytes.bits.toInt := by omega
      simp only [h, hg, decide_true, ↓reduceIte]
  · have hbad : ¬ Model.RowBytesOk width.bits.toInt block_values.bits.toInt block_bytes.bits.toInt :=
      fun ⟨_, _, _, e⟩ => hd e
    simp [hd, hbad]

theorem ple_row_offset_total (table_offset row_bytes row_id : AInt) :
    ShapeRules.ple_row_offset table_offset row_bytes row_id =
      pure (AInt.ofInt (let result := Model.ple_row_offset table_offset.bits.toInt row_bytes.bits.toInt
                         row_id.bits.toInt
                       if result < 2 ^ 63 then result else -1)) := by
  unfold ShapeRules.ple_row_offset Model.ple_row_offset
  rw [lt_zero_iff, lt_one_iff, lt_zero_iff]
  by_cases ht : table_offset.bits.toInt < 0
  · simp [ht, neg_one]
  by_cases hb : row_bytes.bits.toInt < 1
  · simp [ht, hb, neg_one]
  by_cases hi : row_id.bits.toInt < 0
  · simp [ht, hb, hi, neg_one]
  obtain ⟨room, hroom, hroomv⟩ := max_sub_ok table_offset (by omega)
  have htMax := BitVec.toInt_lt (x := table_offset.bits)
  obtain ⟨q, hq, hqv⟩ := div_nonneg_ok room row_bytes (by omega) (by omega)
  simp only [ht, hb, hi, decide_false, Bool.false_eq_true, ↓reduceIte, false_or, hroom, hq,
    pure, Except.pure, bind, Except.bind, gt_iff', hqv,
    Int.ediv_lt_iff_lt_mul (show 0 < row_bytes.bits.toInt by omega), hroomv]
  by_cases h : table_offset.bits.toInt + row_id.bits.toInt * row_bytes.bits.toInt < 2 ^ 63
  · have hn : ¬ 2 ^ 63 - 1 - table_offset.bits.toInt < row_id.bits.toInt * row_bytes.bits.toInt := by omega
    have hm0 := Int.mul_nonneg (show 0 ≤ row_id.bits.toInt by omega) (show 0 ≤ row_bytes.bits.toInt by omega)
    obtain ⟨c, hc, hv⟩ := AInt.mul_ok row_id row_bytes (by omega) (by omega)
    obtain ⟨d, hd, hdv⟩ := AInt.add_ok table_offset c (by omega) (by omega)
    simp only [h, hn, decide_false, Bool.false_eq_true, ↓reduceIte, hc, pure, Except.pure]
    exact pure_ofInt hd (hdv.trans (by rw [hv]))
  · have hg : 2 ^ 63 - 1 - table_offset.bits.toInt < row_id.bits.toInt * row_bytes.bits.toInt := by omega
    simp only [h, hg, decide_true, ↓reduceIte, neg_one]
    rfl

theorem ple_row_id_total (mixed head_size head_offset : AInt) :
    ShapeRules.ple_row_id mixed head_size head_offset =
      pure (AInt.ofInt (let result := Model.ple_row_id mixed.bits.toInt head_size.bits.toInt
                         head_offset.bits.toInt
                       if result < 2 ^ 63 then result else -1)) := by
  unfold ShapeRules.ple_row_id Model.ple_row_id
  rw [lt_zero_iff, lt_one_iff, lt_zero_iff]
  by_cases hm : mixed.bits.toInt < 0
  · simp [hm, neg_one]
  by_cases hs : head_size.bits.toInt < 1
  · simp [hm, hs, neg_one]
  by_cases ho : head_offset.bits.toInt < 0
  · simp [hm, hs, ho, neg_one]
  obtain ⟨r, hr, hrv⟩ := AInt.mod_ok mixed head_size (by omega)
  rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hrv
  have hr0 := Int.emod_nonneg mixed.bits.toInt (show head_size.bits.toInt ≠ 0 by omega)
  obtain ⟨c, hc, hcv⟩ := max_sub_ok r (by omega)
  simp only [hm, hs, ho, decide_false, Bool.false_eq_true, ↓reduceIte, false_or, hr, hc,
    pure, Except.pure, bind, Except.bind, gt_iff', hcv, hrv]
  by_cases h : mixed.bits.toInt % head_size.bits.toInt + head_offset.bits.toInt < 2 ^ 63
  · have hn : ¬ 2 ^ 63 - 1 - mixed.bits.toInt % head_size.bits.toInt < head_offset.bits.toInt := by omega
    simp only [h, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d, hd, hdv⟩ := AInt.add_ok r head_offset (by omega) (by omega)
    exact pure_ofInt hd (hdv.trans (by rw [hrv]))
  · have hg : 2 ^ 63 - 1 - mixed.bits.toInt % head_size.bits.toInt < head_offset.bits.toInt := by omega
    simp only [h, hg, decide_true, ↓reduceIte, neg_one]
    rfl

/-- The loop of the translated `ple_row_ids_valid?`. -/
private theorem ids_loop (rows : AInt) (ids : _root_.List AInt)
    (f : AInt → Option Bool × Unit → M (ForInStep (Option Bool × Unit)))
    (hf : ∀ x, f x (none, ()) = pure (if (if AInt.lt x (AInt.ofInt 0) then true else
      AInt.ge x rows) then .done (some false, ()) else .yield (none, ()))) :
    forIn ids (none, ()) f =
      pure (if ids.all fun id => decide (0 ≤ id.bits.toInt ∧ id.bits.toInt < rows.bits.toInt)
        then (none, ()) else (some false, ())) := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    rw [_root_.List.forIn_cons, hf x, lt_zero_iff]
    by_cases hb : x.bits.toInt < 0 ∨ rows.bits.toInt ≤ x.bits.toInt
    · have : (if decide (x.bits.toInt < 0) = true then true else AInt.ge x rows) = true := by
        rcases hb with h | h <;> simp [h]
      have h2 : ¬ (0 ≤ x.bits.toInt ∧ x.bits.toInt < rows.bits.toInt) := by omega
      simp only [this, ↓reduceIte, _root_.List.all_cons, h2, decide_false, Bool.false_and,
        Bool.false_eq_true]
      rfl
    · have : (if decide (x.bits.toInt < 0) = true then true else AInt.ge x rows) = false := by
        have hge : AInt.ge x rows = false := Bool.eq_false_iff.mpr (by simp; omega)
        simp [hge]; omega
      have h2 : 0 ≤ x.bits.toInt ∧ x.bits.toInt < rows.bits.toInt := by omega
      simp only [this, Bool.false_eq_true, ↓reduceIte, _root_.List.all_cons, h2, and_self,
        decide_true, Bool.true_and, pure, Except.pure, bind, Except.bind]
      exact ih

theorem ple_row_ids_valid_eq (ids : _root_.List AInt) (rows : AInt) :
    ShapeRules.ple_row_ids_valid? ids rows =
      pure (Model.ple_row_ids_valid (vals ids) rows.bits.toInt) := by
  unfold ShapeRules.ple_row_ids_valid? Model.ple_row_ids_valid
  rw [lt_one_iff]
  by_cases hr : rows.bits.toInt < 1
  · have : ¬ (1 ≤ rows.bits.toInt) := by omega
    simp [hr, this]
  · have : 1 ≤ rows.bits.toInt := by omega
    simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, this, decide_true, Bool.true_and]
    rw [ids_loop rows ids _ (fun x => by split <;> split <;> rfl)]
    simp only [vals, _root_.List.all_map, Function.comp_def]
    split <;> rename_i hall
    · rw [hall]; rfl
    · rw [Bool.not_eq_true] at hall; rw [hall]; rfl

theorem size_ofInt {α : Type} (xs : _root_.List α) : List.size xs = AInt.ofInt xs.length := by
  simp [List.size, AInt.ofInt]

/-- P4 on the translated code: `ple_row_ids_valid?` answers `true` exactly when
every id lies in `0...rows`. -/
theorem ple_row_ids_valid_true (ids : _root_.List AInt) (rows : AInt) :
    ShapeRules.ple_row_ids_valid? ids rows = pure true ↔
      1 ≤ rows.bits.toInt ∧ ∀ id ∈ ids, 0 ≤ id.bits.toInt ∧ id.bits.toInt < rows.bits.toInt := by
  have e := Model.row_ids_valid_iff (vals ids) rows.bits.toInt
  simp only [vals, _root_.List.forall_mem_map] at e
  rw [ple_row_ids_valid_eq, ← e]
  exact ⟨fun h => Except.ok.inj h, fun h => by unfold vals; rw [h]⟩

private theorem size_toNat_le {α : Type} (xs : _root_.List α) :
    (List.size xs).bits.toInt.toNat ≤ xs.length := by
  have h := BitVec.toInt_eq_toNat_cond (List.size xs).bits
  have hn : (List.size xs).bits.toNat ≤ xs.length := Nat.mod_le _ _
  split at h <;> omega

private theorem at_ofInt_lt {α : Type} (xs : _root_.List α) (j : Nat) (hj : j < xs.length)
    (hfit : j < 2 ^ 63) : List.at xs (AInt.ofInt j) = .ok xs[j] := by
  have hv := AInt.ofInt_toInt hfit
  obtain ⟨_, h⟩ := List.at_ok xs (AInt.ofInt j) (by rw [hv]; omega) (by rw [hv]; omega)
  have hi : (AInt.ofInt j).bits.toNat = j := by
    have e := AInt.toInt_eq_toNat_of_nonneg (x := (AInt.ofInt j).bits) (by rw [hv]; omega)
    omega
  simpa only [hi] using h

theorem ple_bad_head_total (offsets sizes : _root_.List AInt) (rows : AInt) :
    ShapeRules.ple_bad_head offsets sizes rows =
      pure (AInt.ofInt (
        let count := (List.size offsets).bits.toInt
        if count = 0 ∨ count ≠ (List.size sizes).bits.toInt ∨ rows.bits.toInt < 1 then 0
        else match (_root_.List.range count.toNat).find?
            (Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt) with
          | some k => k
          | none => -1)) := by
  unfold ShapeRules.ple_bad_head
  let count := (List.size offsets).bits.toInt
  let sizeCount := (List.size sizes).bits.toInt
  let n := count.toNat
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  have eqs : AInt.eq (List.size offsets) (AInt.ofInt 0) = decide (count = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [count, h0]
  have nes : AInt.ne (List.size offsets) (List.size sizes) = decide (count ≠ sizeCount) := by
    apply Bool.eq_iff_iff.mpr
    simp [count, sizeCount]
  rw [eqs, nes, lt_one_iff]
  change _ = pure (AInt.ofInt (if count = 0 ∨ count ≠ sizeCount ∨ rows.bits.toInt < 1 then 0
    else match (_root_.List.range n).find? _ with | some k => k | none => -1))
  by_cases hn : count = 0
  · simp [hn]
  by_cases he : count = sizeCount
  · have hne : ¬ count ≠ sizeCount := by omega
    by_cases hr : rows.bits.toInt < 1
    · simp only [hn, hne, hr, decide_false, decide_true, Bool.false_eq_true, false_or, ↓reduceIte]
    simp only [hn, hne, hr, false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnfit : n < 2 ^ 63 := by
      have := BitVec.toInt_lt (x := (List.size offsets).bits)
      change count < 2 ^ (64 - 1) at this
      omega
    have hoff : n ≤ offsets.length := size_toNat_le offsets
    have hsize : n ≤ sizes.length := by
      change count.toNat ≤ sizes.length
      rw [he]
      exact size_toNat_le sizes
    have hrange : Range.exclusive (AInt.ofInt 0) (List.size offsets) =
        (_root_.List.range n).map fun (j : Nat) => AInt.ofInt j := by
      simp only [Range.exclusive, h0, Int.sub_zero, Int.zero_add]
      rfl
    rw [hrange]
    rw [forIn_find _ (fun x => Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt
      x.bits.toInt.toNat) id]
    · simp only [pure, Except.pure, bind, Except.bind]
      rw [find?_map_congr _ _ _ (Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt)
        (fun j hj => by
          simp only [_root_.List.mem_range] at hj
          rw [AInt.ofInt_toInt (by omega), Int.toNat_natCast])]
      cases (_root_.List.range n).find?
          (Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt) with
      | none => exact neg_one
      | some k => rfl
    · intro x hx
      simp only [_root_.List.mem_map, _root_.List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj₁ : j < offsets.length := by omega
      have hj₂ : j < sizes.length := by omega
      rw [at_ofInt_lt sizes j hj₂ (by omega), at_ofInt_lt offsets j hj₁ (by omega)]
      simp only [AInt.ofInt_toInt (show j < 2 ^ 63 by omega), Int.toNat_natCast, Model.head_bad,
        Model.HeadBad, vals, _root_.List.getElem?_map, _root_.List.getElem?_eq_getElem hj₁,
        _root_.List.getElem?_eq_getElem hj₂, Option.map_some, Option.getD_some, lt_one_iff,
        lt_zero_iff, id, bind, Except.bind, pure, Except.pure]
      by_cases h1 : sizes[j].bits.toInt < 1
      · simp [h1]
      · by_cases h2 : offsets[j].bits.toInt < 0
        · simp [h1, h2]
        · have hsMax := BitVec.toInt_lt (x := sizes[j].bits)
          have hrMax := BitVec.toInt_lt (x := rows.bits)
          obtain ⟨c, hc, hv⟩ := AInt.sub_ok rows sizes[j] (by omega) (by omega)
          have hbad : c.bits.toInt < offsets[j].bits.toInt ↔
              rows.bits.toInt < offsets[j].bits.toInt + sizes[j].bits.toInt := by rw [hv]; omega
          simp only [h1, h2, hc, gt_iff', decide_false, Bool.false_eq_true, ↓reduceIte, pure,
            Except.pure, decide_eq_true_eq, false_or, hbad]
          split <;> rfl
  · simp [hn, he]

theorem ple_bad_head_eq (offsets sizes : _root_.List AInt) (rows : AInt)
    (hl : offsets.length < 2 ^ 63) (hl' : sizes.length < 2 ^ 63) :
    ShapeRules.ple_bad_head offsets sizes rows =
      pure (AInt.ofInt (Model.ple_bad_head (vals offsets) (vals sizes) rows.bits.toInt)) := by
  rw [ple_bad_head_total, List.size_toInt offsets hl, List.size_toInt sizes hl']
  by_cases h : Model.HeadsShapeOk (vals offsets) (vals sizes) rows.bits.toInt
  · have ⟨hn, he, hr⟩ := h
    simp only [vals, _root_.List.length_map] at hn he
    have hg : ¬ ((offsets.length : Int) = 0 ∨ (offsets.length : Int) ≠ sizes.length ∨
        rows.bits.toInt < 1) := by omega
    simp only [Model.ple_bad_head, h, hg, ↓reduceIte, Int.toNat_natCast]
    rw [show (vals offsets).length = offsets.length by simp [vals]]
    rfl
  · have hg : (offsets.length : Int) = 0 ∨ (offsets.length : Int) ≠ sizes.length ∨
        rows.bits.toInt < 1 := by
      simp only [Model.HeadsShapeOk, vals, _root_.List.length_map] at h
      omega
    simp only [Model.ple_bad_head, h, hg, ↓reduceIte]

theorem ple_bad_head_accepts {offsets sizes : _root_.List AInt} {rows bad : AInt}
    (h : ShapeRules.ple_bad_head offsets sizes rows = pure bad) (hbad : bad.bits.toInt < 0) :
    bad = AInt.ofInt (-1) ∧ ∀ k, k < (List.size offsets).bits.toInt.toNat →
      ∃ (ho : k < offsets.length) (hs : k < sizes.length),
        ¬ Model.HeadBad rows.bits.toInt offsets[k].bits.toInt sizes[k].bits.toInt := by
  rw [ple_bad_head_total] at h
  dsimp only at h
  split at h
  · have e := Except.ok.inj h
    rw [← e] at hbad
    exact False.elim ((show ¬ (AInt.ofInt 0).bits.toInt < 0 by decide) hbad)
  · rename_i hshape
    let count := (List.size offsets).bits.toInt
    have he : count = (List.size sizes).bits.toInt := by omega
    have hnfit : count.toNat < 2 ^ 63 := by
      have := BitVec.toInt_lt (x := (List.size offsets).bits)
      omega
    split at h
    · rename_i j hj
      have hmem := _root_.List.mem_of_find?_eq_some hj
      simp only [_root_.List.mem_range] at hmem
      have e := Except.ok.inj h
      rw [← e, AInt.ofInt_toInt (by omega)] at hbad
      omega
    · rename_i hf
      refine ⟨(Except.ok.inj h).symm, fun k hk => ?_⟩
      have ho : k < offsets.length := Nat.lt_of_lt_of_le hk (size_toNat_le offsets)
      have hs : k < sizes.length := by
        change k < count.toNat at hk
        rw [he] at hk
        exact Nat.lt_of_lt_of_le hk (size_toNat_le sizes)
      have hgood := (_root_.List.find?_eq_none.mp hf) k (_root_.List.mem_range.mpr hk)
      exact ⟨ho, hs, by
        simpa [Model.head_bad, vals, _root_.List.getElem?_eq_getElem ho,
          _root_.List.getElem?_eq_getElem hs] using hgood⟩

theorem ple_bad_head_none {offsets sizes : _root_.List AInt} {rows : AInt}
    (h : ShapeRules.ple_bad_head offsets sizes rows = pure (AInt.ofInt (-1))) :
    ∀ k, k < (List.size offsets).bits.toInt.toNat →
      ∃ (ho : k < offsets.length) (hs : k < sizes.length),
        ¬ Model.HeadBad rows.bits.toInt offsets[k].bits.toInt sizes[k].bits.toInt :=
  (ple_bad_head_accepts h (by rw [ofInt_neg_one]; decide)).2

theorem ple_row_id_of_good_head {mixed size offset rows : AInt}
    (hm : 0 ≤ mixed.bits.toInt)
    (hgood : ¬ Model.HeadBad rows.bits.toInt offset.bits.toInt size.bits.toInt) :
    let id := Model.ple_row_id mixed.bits.toInt size.bits.toInt offset.bits.toInt
    0 ≤ id ∧ id < rows.bits.toInt ∧ id < 2 ^ 63 ∧
      ShapeRules.ple_row_id mixed size offset = pure (AInt.ofInt id) := by
  unfold Model.HeadBad at hgood
  dsimp only
  have hmem := Model.row_id_mem hm (show 1 ≤ size.bits.toInt by omega)
    (show 0 ≤ offset.bits.toInt by omega)
  have := BitVec.toInt_lt (x := rows.bits)
  have hfit : Model.ple_row_id mixed.bits.toInt size.bits.toInt offset.bits.toInt < 2 ^ 63 := by
    omega
  exact ⟨by omega, by omega, hfit, by simp only [ple_row_id_total, hfit, ↓reduceIte]⟩

private theorem accepted_value {value model invalid : Int} {result : AInt}
    (hr : pure (AInt.ofInt (if model < 2 ^ 63 then model else invalid)) = (pure result : M AInt))
    (hbad : (AInt.ofInt invalid).bits.toInt < value) (hgood : value ≤ result.bits.toInt) :
    model < 2 ^ 63 ∧ result = AInt.ofInt model := by
  split at hr
  · rename_i h
    exact ⟨h, (Except.ok.inj hr).symm⟩
  · have e := Except.ok.inj hr
    rw [← e] at hgood
    omega

theorem ple_row_offset_of_table_end {offset rowBytes rows need id : AInt}
    (ho : 0 ≤ offset.bits.toInt) (hb : 1 ≤ rowBytes.bits.toInt)
    (hn : ShapeRules.ple_row_offset offset rowBytes rows = pure need) (hn0 : 0 ≤ need.bits.toInt)
    (hi0 : 0 ≤ id.bits.toInt) (hir : id.bits.toInt < rows.bits.toInt) :
    let start := Model.ple_row_offset offset.bits.toInt rowBytes.bits.toInt id.bits.toInt
    offset.bits.toInt ≤ start ∧ start + rowBytes.bits.toInt ≤ need.bits.toInt ∧ start < 2 ^ 63 ∧
      ShapeRules.ple_row_offset offset rowBytes id = pure (AInt.ofInt start) := by
  rw [ple_row_offset_total] at hn
  have ⟨hfit, hneed⟩ := accepted_value hn (by rw [ofInt_neg_one]; decide) hn0
  have he : Model.ple_row_offset offset.bits.toInt rowBytes.bits.toInt rows.bits.toInt =
      offset.bits.toInt + rows.bits.toInt * rowBytes.bits.toInt := by
    simp [Model.ple_row_offset, show ¬ (offset.bits.toInt < 0 ∨ rowBytes.bits.toInt < 1 ∨
      rows.bits.toInt < 0) by omega]
  have hmodel0 : 0 ≤ Model.ple_row_offset offset.bits.toInt rowBytes.bits.toInt rows.bits.toInt := by
    rw [he]
    have := Int.mul_nonneg (show 0 ≤ rows.bits.toInt by omega) (show 0 ≤ rowBytes.bits.toInt by omega)
    omega
  have hneedv : need.bits.toInt = offset.bits.toInt + rows.bits.toInt * rowBytes.bits.toInt := by
    rw [hneed, ← Int.toNat_of_nonneg hmodel0, AInt.ofInt_toInt (by omega),
      Int.toNat_of_nonneg hmodel0, he]
  have ⟨hs, he⟩ := Model.row_offset_in_table ho hb hi0 hir
  have := BitVec.toInt_lt (x := need.bits)
  dsimp only
  have hsfit : Model.ple_row_offset offset.bits.toInt rowBytes.bits.toInt id.bits.toInt < 2 ^ 63 := by
    omega
  exact ⟨hs, by omega, hsfit, by simp only [ple_row_offset_total, hsfit, ↓reduceIte]⟩

theorem ple_loader_chain {offsets sizes : _root_.List AInt}
    {base entryStart width blockValues blockBytes offset rowBytes rows need fileBytes bad : AInt}
    (hheads : ShapeRules.ple_bad_head offsets sizes rows = pure bad) (hbad : bad.bits.toInt < 0)
    (htable : ShapeRules.ple_table_offset base entryStart = pure offset)
    (hbytes : ShapeRules.ple_row_bytes width blockValues blockBytes = pure rowBytes)
    (hend : ShapeRules.ple_row_offset offset rowBytes rows = pure need)
    (ho : 0 ≤ offset.bits.toInt) (hb : 1 ≤ rowBytes.bits.toInt)
    (hn : 0 ≤ need.bits.toInt) (hf : need.bits.toInt ≤ fileBytes.bits.toInt) :
    offset = AInt.ofInt (Model.ple_table_offset base.bits.toInt entryStart.bits.toInt) ∧
    rowBytes = AInt.ofInt (Model.ple_row_bytes width.bits.toInt blockValues.bits.toInt blockBytes.bits.toInt) ∧
    ∀ k, k < (List.size offsets).bits.toInt.toNat →
      ∃ (ho' : k < offsets.length) (hs' : k < sizes.length),
        ∀ mixed : AInt, 0 ≤ mixed.bits.toInt →
          let id := Model.ple_row_id mixed.bits.toInt sizes[k].bits.toInt offsets[k].bits.toInt
          let start := Model.ple_row_offset offset.bits.toInt rowBytes.bits.toInt id
          ShapeRules.ple_row_id mixed sizes[k] offsets[k] = pure (AInt.ofInt id) ∧
          ShapeRules.ple_row_ids_valid? [AInt.ofInt id] rows = pure true ∧
          ShapeRules.ple_row_offset offset rowBytes (AInt.ofInt id) = pure (AInt.ofInt start) ∧
          offset.bits.toInt ≤ start ∧ start + rowBytes.bits.toInt ≤ fileBytes.bits.toInt := by
  rw [ple_table_offset_total] at htable
  rw [ple_row_bytes_total] at hbytes
  have et := (accepted_value htable (by rw [ofInt_neg_one]; decide) ho).2
  have eb := (accepted_value hbytes (show (AInt.ofInt 0).bits.toInt < 1 by decide) hb).2
  refine ⟨et, eb, fun k hk => ?_⟩
  obtain ⟨ho', hs', hgood⟩ := (ple_bad_head_accepts hheads hbad).2 k hk
  refine ⟨ho', hs', fun mixed hm => ?_⟩
  obtain ⟨hi0, hir, hifit, hieq⟩ := ple_row_id_of_good_head hm hgood
  let id := Model.ple_row_id mixed.bits.toInt sizes[k].bits.toInt offsets[k].bits.toInt
  change 0 ≤ id at hi0
  have hiv : (AInt.ofInt id).bits.toInt = id := by
    conv => lhs; arg 1; arg 1; rw [← Int.toNat_of_nonneg hi0]
    rw [AInt.ofInt_toInt (by omega), Int.toNat_of_nonneg hi0]
  have ⟨hs, he, _, hread⟩ := ple_row_offset_of_table_end ho hb hend hn
    (id := AInt.ofInt id) (by rwa [hiv]) (by rwa [hiv])
  rw [hiv] at hs he hread
  refine ⟨hieq, ?_, hread, hs, Int.le_trans he hf⟩
  rw [ple_row_ids_valid_true]
  simp only [_root_.List.mem_singleton, forall_eq]
  change 1 ≤ rows.bits.toInt ∧ 0 ≤ (AInt.ofInt id).bits.toInt ∧ (AInt.ofInt id).bits.toInt < rows.bits.toInt
  rw [hiv]
  exact ⟨by omega, hi0, hir⟩

example : ShapeRules.ple_bad_head [AInt.ofInt 9223372036854775807] [AInt.ofInt 1]
    (AInt.ofInt 8) = pure (AInt.ofInt 0) := rfl

end Agentica.Ml.Tensor.ShapeRules.Proofs
