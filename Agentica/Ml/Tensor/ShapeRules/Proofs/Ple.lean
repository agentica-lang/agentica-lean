import Agentica.Ml.Tensor.ShapeRules.Proofs.TiledHeads
import Agentica.Model.Ple

/-!
# The translated PLE addressing is the hand model

The PLE functions of ml's `ShapeRules`, as translated, on any `Int`s (read by
their values, `vals`), give the models of `Agentica/Model/Ple.lean` when the
sum or product they return fits in an `Int`:

- `ple_table_offset_eq`, `ple_row_bytes_eq`, `ple_row_offset_eq`,
  `ple_row_id_eq`, `ple_bad_head_eq` (the sum `offsets[k] + sizes[k]` of
  every head with `offsets[k] ≥ 0` and `sizes[k] ≥ 1` fits, not only the
  heads up to the first bad one)
  and `ple_row_ids_valid_eq` (always); `ple_row_ids_valid_true`: it answers
  `true` exactly when every id lies in `0...rows`;
- `ple_table_offset_overflow`, `ple_row_offset_overflow`: when the result
  does not fit, ml raises `RUNTIME-INTEGER-OVERFLOW`, never a wrapped offset.
  The other overflows (`ple_row_bytes`, `ple_row_id`, `ple_bad_head`) raise
  too, by the same prelude `+` and `*`; they are only difftested. A head with
  offset `I64_MAX` and size 1 makes `ple_bad_head` raise instead of answering
  that head's index (ml#593).
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-- The values of a list of `Int`s. -/
def vals (xs : _root_.List AInt) : _root_.List Int := xs.map fun x => x.bits.toInt

/-- A result that has value `n` is `ofInt n`. -/
theorem pure_ofInt {x : M AInt} {c : AInt} {n : Int} (hx : x = pure c) (hv : c.bits.toInt = n) :
    x = pure (AInt.ofInt n) := by
  rw [hx, ← hv, Range.ofInt_self]

theorem ofInt_neg_one : (AInt.ofInt (-1)).bits.toInt = -1 := by decide

theorem ple_table_offset_eq (base start : AInt) (h : base.bits.toInt + start.bits.toInt < 2 ^ 63) :
    ShapeRules.ple_table_offset base start =
      pure (AInt.ofInt (Model.ple_table_offset base.bits.toInt start.bits.toInt)) := by
  unfold ShapeRules.ple_table_offset Model.ple_table_offset
  rw [lt_zero_iff, lt_zero_iff]
  by_cases hn : base.bits.toInt < 0 ∨ start.bits.toInt < 0
  · have : (if decide (base.bits.toInt < 0) = true then true else decide (start.bits.toInt < 0)) =
        true := by rcases hn with h | h <;> simp [h]
    simp only [this, ↓reduceIte, neg_one, hn]
  · have : (if decide (base.bits.toInt < 0) = true then true else decide (start.bits.toInt < 0)) =
        false := by simp only [not_or] at hn; simp [hn.1, hn.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte, hn]
    obtain ⟨c, hc, hv⟩ := AInt.add_ok base start (by omega) h
    exact pure_ofInt hc hv

theorem ple_table_offset_overflow (base start : AInt) (h0 : 0 ≤ base.bits.toInt)
    (h1 : 0 ≤ start.bits.toInt) (h : 2 ^ 63 ≤ base.bits.toInt + start.bits.toInt) :
    ShapeRules.ple_table_offset base start = .error .integerOverflow := by
  unfold ShapeRules.ple_table_offset
  rw [lt_zero_iff, lt_zero_iff]
  have : (if decide (base.bits.toInt < 0) = true then true else decide (start.bits.toInt < 0)) =
      false := by simp; omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  exact AInt.add_overflow base start (Or.inr h)

theorem ne_zero_iff (a : AInt) : AInt.ne a (AInt.ofInt 0) = decide (a.bits.toInt ≠ 0) := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  apply Bool.eq_iff_iff.mpr
  simp [h0]

theorem ple_row_bytes_eq (width block_values block_bytes : AInt)
    (h : Model.RowBytesOk width.bits.toInt block_values.bits.toInt block_bytes.bits.toInt →
      width.bits.toInt / block_values.bits.toInt * block_bytes.bits.toInt < 2 ^ 63) :
    ShapeRules.ple_row_bytes width block_values block_bytes =
      pure (AInt.ofInt (Model.ple_row_bytes width.bits.toInt block_values.bits.toInt
        block_bytes.bits.toInt)) := by
  unfold ShapeRules.ple_row_bytes Model.ple_row_bytes
  rw [lt_one_iff, lt_one_iff, lt_one_iff]
  by_cases hs : width.bits.toInt < 1 ∨ block_values.bits.toInt < 1 ∨ block_bytes.bits.toInt < 1
  · have : (if (if decide (width.bits.toInt < 1) = true then true
        else decide (block_values.bits.toInt < 1)) = true then true
        else decide (block_bytes.bits.toInt < 1)) = true := by
      rcases hs with h | h | h <;> simp [h]
    have hbad : ¬ Model.RowBytesOk width.bits.toInt block_values.bits.toInt block_bytes.bits.toInt :=
      fun ⟨a, b, c, _⟩ => by omega
    simp only [this, ↓reduceIte, hbad]
    rfl
  · have : (if (if decide (width.bits.toInt < 1) = true then true
        else decide (block_values.bits.toInt < 1)) = true then true
        else decide (block_bytes.bits.toInt < 1)) = false := by
      simp only [not_or] at hs; simp [hs.1, hs.2.1, hs.2.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c, hc, hv⟩ := AInt.mod_ok width block_values (by omega)
    rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hv
    simp only [hc, pure, Except.pure, bind, Except.bind, ne_zero_iff, hv]
    by_cases hd : width.bits.toInt % block_values.bits.toInt = 0
    · have hok : Model.RowBytesOk width.bits.toInt block_values.bits.toInt block_bytes.bits.toInt :=
        ⟨by omega, by omega, by omega, hd⟩
      simp only [hd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hok]
      obtain ⟨q, hq, hqv⟩ := AInt.div_ok width block_values (by omega) (by omega)
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hqv
      have hq0 : 0 ≤ q.bits.toInt := by rw [hqv]; exact Int.ediv_nonneg (by omega) (by omega)
      have hp := h hok
      rw [← hqv] at hp
      obtain ⟨r, hr, hrv⟩ := AInt.mul_ok q block_bytes
        (by have := Int.mul_nonneg hq0 (show 0 ≤ block_bytes.bits.toInt by omega); omega) hp
      rw [hq]
      exact pure_ofInt hr (by rw [hrv, hqv])
    · have hbad : ¬ Model.RowBytesOk width.bits.toInt block_values.bits.toInt
          block_bytes.bits.toInt := fun ⟨_, _, _, e⟩ => hd e
      simp only [hd, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, hbad]

theorem ple_row_offset_eq (table_offset row_bytes row_id : AInt)
    (h : 0 ≤ table_offset.bits.toInt → 1 ≤ row_bytes.bits.toInt → 0 ≤ row_id.bits.toInt →
      table_offset.bits.toInt + row_id.bits.toInt * row_bytes.bits.toInt < 2 ^ 63) :
    ShapeRules.ple_row_offset table_offset row_bytes row_id =
      pure (AInt.ofInt (Model.ple_row_offset table_offset.bits.toInt row_bytes.bits.toInt
        row_id.bits.toInt)) := by
  unfold ShapeRules.ple_row_offset Model.ple_row_offset
  rw [lt_zero_iff, lt_one_iff, lt_zero_iff]
  by_cases hs : table_offset.bits.toInt < 0 ∨ row_bytes.bits.toInt < 1 ∨ row_id.bits.toInt < 0
  · have : (if (if decide (table_offset.bits.toInt < 0) = true then true
        else decide (row_bytes.bits.toInt < 1)) = true then true
        else decide (row_id.bits.toInt < 0)) = true := by
      rcases hs with h | h | h <;> simp [h]
    simp only [this, ↓reduceIte, neg_one, hs]
  · have : (if (if decide (table_offset.bits.toInt < 0) = true then true
        else decide (row_bytes.bits.toInt < 1)) = true then true
        else decide (row_id.bits.toInt < 0)) = false := by
      simp only [not_or] at hs; simp [hs.1, hs.2.1, hs.2.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte, hs]
    have hp := h (by omega) (by omega) (by omega)
    have hm0 := Int.mul_nonneg (show 0 ≤ row_id.bits.toInt by omega)
      (show 0 ≤ row_bytes.bits.toInt by omega)
    obtain ⟨c, hc, hv⟩ := AInt.mul_ok row_id row_bytes (by omega) (by omega)
    obtain ⟨d, hd, hdv⟩ := AInt.add_ok table_offset c (by omega) (by omega)
    rw [hc]
    simp only [pure, Except.pure, bind, Except.bind]
    exact pure_ofInt hd (by rw [hdv, hv])

theorem ple_row_offset_overflow (table_offset row_bytes row_id : AInt)
    (h0 : 0 ≤ table_offset.bits.toInt) (h1 : 1 ≤ row_bytes.bits.toInt) (h2 : 0 ≤ row_id.bits.toInt)
    (h : 2 ^ 63 ≤ table_offset.bits.toInt + row_id.bits.toInt * row_bytes.bits.toInt) :
    ShapeRules.ple_row_offset table_offset row_bytes row_id = .error .integerOverflow := by
  unfold ShapeRules.ple_row_offset
  rw [lt_zero_iff, lt_one_iff, lt_zero_iff]
  have : (if (if decide (table_offset.bits.toInt < 0) = true then true
      else decide (row_bytes.bits.toInt < 1)) = true then true
      else decide (row_id.bits.toInt < 0)) = false := by simp; omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  have hm0 := Int.mul_nonneg h2 (show 0 ≤ row_bytes.bits.toInt by omega)
  by_cases hm : row_id.bits.toInt * row_bytes.bits.toInt < 2 ^ 63
  · obtain ⟨c, hc, hv⟩ := AInt.mul_ok row_id row_bytes (by omega) hm
    rw [hc]
    simp only [pure, Except.pure, bind, Except.bind]
    exact AInt.add_overflow table_offset c (Or.inr (by rw [hv]; exact h))
  · rw [AInt.mul_overflow row_id row_bytes (Or.inr (by omega))]
    rfl

theorem ple_row_id_eq (mixed head_size head_offset : AInt)
    (h : 0 ≤ mixed.bits.toInt → 1 ≤ head_size.bits.toInt → 0 ≤ head_offset.bits.toInt →
      mixed.bits.toInt % head_size.bits.toInt + head_offset.bits.toInt < 2 ^ 63) :
    ShapeRules.ple_row_id mixed head_size head_offset =
      pure (AInt.ofInt (Model.ple_row_id mixed.bits.toInt head_size.bits.toInt
        head_offset.bits.toInt)) := by
  unfold ShapeRules.ple_row_id Model.ple_row_id
  rw [lt_zero_iff, lt_one_iff, lt_zero_iff]
  by_cases hs : mixed.bits.toInt < 0 ∨ head_size.bits.toInt < 1 ∨ head_offset.bits.toInt < 0
  · have : (if (if decide (mixed.bits.toInt < 0) = true then true
        else decide (head_size.bits.toInt < 1)) = true then true
        else decide (head_offset.bits.toInt < 0)) = true := by
      rcases hs with h | h | h <;> simp [h]
    simp only [this, ↓reduceIte, neg_one, hs]
  · have : (if (if decide (mixed.bits.toInt < 0) = true then true
        else decide (head_size.bits.toInt < 1)) = true then true
        else decide (head_offset.bits.toInt < 0)) = false := by
      simp only [not_or] at hs; simp [hs.1, hs.2.1, hs.2.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte, hs]
    have hp := h (by omega) (by omega) (by omega)
    obtain ⟨c, hc, hv⟩ := AInt.mod_ok mixed head_size (by omega)
    rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hv
    have hr0 := Int.emod_nonneg mixed.bits.toInt (show head_size.bits.toInt ≠ 0 by omega)
    obtain ⟨d, hd, hdv⟩ := AInt.add_ok c head_offset (by omega) (by omega)
    rw [hc]
    simp only [pure, Except.pure, bind, Except.bind]
    exact pure_ofInt hd (by rw [hdv, hv])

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

theorem gt_iff' (a b : AInt) : AInt.gt a b = decide (b.bits.toInt < a.bits.toInt) := by
  apply Bool.eq_iff_iff.mpr; simp

/-- P4 on the translated code: `ple_row_ids_valid?` answers `true` exactly when
every id lies in `0...rows`. -/
theorem ple_row_ids_valid_true (ids : _root_.List AInt) (rows : AInt) :
    ShapeRules.ple_row_ids_valid? ids rows = pure true ↔
      1 ≤ rows.bits.toInt ∧ ∀ id ∈ ids, 0 ≤ id.bits.toInt ∧ id.bits.toInt < rows.bits.toInt := by
  have e := Model.row_ids_valid_iff (vals ids) rows.bits.toInt
  simp only [vals, _root_.List.forall_mem_map] at e
  rw [ple_row_ids_valid_eq, ← e]
  exact ⟨fun h => Except.ok.inj h, fun h => by unfold vals; rw [h]⟩

/-- The translated `ple_bad_head` is the model when the sum of every head with
`offset ≥ 0` and `size ≥ 1` fits. -/
theorem ple_bad_head_eq (offsets sizes : _root_.List AInt) (rows : AInt)
    (hl : offsets.length < 2 ^ 63) (hl' : sizes.length < 2 ^ 63)
    (hfit : ∀ k (h1 : k < offsets.length) (h2 : k < sizes.length), 0 ≤ offsets[k].bits.toInt →
      1 ≤ sizes[k].bits.toInt → offsets[k].bits.toInt + sizes[k].bits.toInt < 2 ^ 63) :
    ShapeRules.ple_bad_head offsets sizes rows =
      pure (AInt.ofInt (Model.ple_bad_head (vals offsets) (vals sizes) rows.bits.toInt)) := by
  unfold ShapeRules.ple_bad_head Model.ple_bad_head
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  have eqs : AInt.eq (List.size offsets) (AInt.ofInt 0) = decide (offsets.length = 0) := by
    apply Bool.eq_iff_iff.mpr; simp [List.size_toInt offsets hl, h0]
  have nes : AInt.ne (List.size offsets) (List.size sizes) =
      decide (offsets.length ≠ sizes.length) := by
    apply Bool.eq_iff_iff.mpr
    simp only [AInt.ne_iff, List.size_toInt offsets hl, List.size_toInt sizes hl', ne_eq,
      decide_eq_true_eq]
    omega
  rw [eqs, nes, lt_one_iff]
  have hlv : (vals offsets).length = offsets.length := by simp [vals]
  have hlv' : (vals sizes).length = sizes.length := by simp [vals]
  by_cases hs : Model.HeadsShapeOk (vals offsets) (vals sizes) rows.bits.toInt
  · have hs' := hs
    obtain ⟨hn, hls, hr⟩ := hs
    simp only [hlv, hlv'] at hn hls
    have a : decide (offsets.length = 0) = false := by simp [hn]
    have b : decide (offsets.length ≠ sizes.length) = false := by simp [hls]
    have c : decide (rows.bits.toInt < 1) = false := by simp; omega
    simp only [a, b, c, Bool.false_eq_true, ↓reduceIte]
    rw [size_ofInt, Range.exclusive_zero _ hl]
    rw [forIn_find _ (fun x => Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt
      x.bits.toInt.toNat) id]
    · simp only [pure, Except.pure, bind, Except.bind]
      rw [find?_map_congr _ _ _ (Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt)
        (fun j hj => by
          simp only [_root_.List.mem_range] at hj
          rw [AInt.ofInt_toInt (by omega), Int.toNat_natCast])]
      simp only [hs', ↓reduceIte, hlv]
      cases (_root_.List.range offsets.length).find?
          (Model.head_bad (vals offsets) (vals sizes) rows.bits.toInt) with
      | none => exact neg_one
      | some k => rfl
    · intro x hx
      simp only [_root_.List.mem_map, _root_.List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' : j < sizes.length := by omega
      rw [List.at_ofInt sizes j hj' hl', List.at_ofInt offsets j hj hl]
      simp only [AInt.ofInt_toInt (show j < 2 ^ 63 by omega), Int.toNat_natCast, Model.head_bad,
        Model.HeadBad, vals, _root_.List.getElem?_map, _root_.List.getElem?_eq_getElem hj,
        _root_.List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some, lt_one_iff,
        lt_zero_iff, id, bind, Except.bind, pure, Except.pure]
      by_cases h1 : sizes[j].bits.toInt < 1
      · simp [h1]
      · by_cases h2 : offsets[j].bits.toInt < 0
        · simp [h1, h2]
        · obtain ⟨c, hc, hv⟩ := AInt.add_ok offsets[j] sizes[j] (by omega)
            (hfit j hj hj' (by omega) (by omega))
          simp only [h1, h2, hc, gt_iff', decide_false, Bool.false_eq_true, ↓reduceIte, pure,
            Except.pure, decide_eq_true_eq]
          rw [hv]
          simp only [false_or]
          split <;> rfl
  · have : (if (if decide (offsets.length = 0) = true then true
        else decide (offsets.length ≠ sizes.length)) = true then true
        else decide (rows.bits.toInt < 1)) = true := by
      simp only [Model.HeadsShapeOk, hlv, hlv'] at hs
      by_cases a : offsets.length = 0
      · simp [a]
      · by_cases b : offsets.length = sizes.length
        · have : rows.bits.toInt < 1 := by omega
          simp [b, this]
        · simp [b]
    simp only [this, ↓reduceIte, hs]

end Agentica.Ml.Tensor.ShapeRules.Proofs
