/-!
# The addressing of the lazy PLE table (ml#576, ml#583)

A hand model of the PLE functions of ml's `ShapeRules`
(`tensor/src/shape_rules.agc`). The model is on integers, not naturals: the
functions answer `-1` or `0` for negative inputs, and `ple_bad_head` must find
a negative offset. A token hashes to one row of each head; head `k` owns the
rows `offsets[k] ...< offsets[k] + sizes[k]` of a table of `rows` rows of
`row_bytes` bytes, which starts at byte `ple_table_offset base start`.

- P1 `row_bytes_mul`, `row_bytes_bad`: a good row width gives
  `row_bytes * block_values = width * block_bytes`, at least 1; a bad one 0;
- P2 `bad_head_none`, `bad_head_some`: `ple_bad_head` is `-1` exactly when
  the lists are non-empty and of one size, `rows ≥ 1`, and every head is
  non-empty and inside `0...rows`; else, when the inputs pass those checks,
  it is the first head that is not;
- P3 `row_id_mem`, `row_id_in_table`: the row id of a hash lies in its head,
  so inside `0...rows` when `ple_bad_head` is `-1`;
- P4 `row_ids_valid_iff`, `row_ids_valid_of_heads`: `ple_row_ids_valid?` is
  the bound `0 ≤ id < rows` on every id, and the row ids of good heads pass it;
- P5 `row_offset_in_table`, `row_offset_disjoint`: a valid id reads its
  `row_bytes` bytes inside the table's `rows * row_bytes`, and two ids read
  bytes that do not overlap.

`Agentica/Ml/Tensor/ShapeRules/Proofs/Ple.lean` ties them to the translated
code.
-/

namespace Agentica.Model

def ple_table_offset (base start : Int) : Int := if base < 0 ∨ start < 0 then -1 else base + start

/-- A row width `ple_row_bytes` accepts. -/
def RowBytesOk (width block_values block_bytes : Int) : Prop :=
  1 ≤ width ∧ 1 ≤ block_values ∧ 1 ≤ block_bytes ∧ width % block_values = 0

instance (w v b : Int) : Decidable (RowBytesOk w v b) := by unfold RowBytesOk; infer_instance

def ple_row_bytes (width block_values block_bytes : Int) : Int :=
  if RowBytesOk width block_values block_bytes then width / block_values * block_bytes else 0

def ple_row_offset (table_offset row_bytes row_id : Int) : Int :=
  if table_offset < 0 ∨ row_bytes < 1 ∨ row_id < 0 then -1 else table_offset + row_id * row_bytes

/-- The head of rows `offset ...< offset + size` is empty or leaves `0...rows`. -/
def HeadBad (rows offset size : Int) : Prop := size < 1 ∨ offset < 0 ∨ rows < offset + size

instance (r o s : Int) : Decidable (HeadBad r o s) := by unfold HeadBad; infer_instance

/-- The inputs that `ple_bad_head` checks before its loop. -/
def HeadsShapeOk (offsets sizes : List Int) (rows : Int) : Prop :=
  offsets.length ≠ 0 ∧ offsets.length = sizes.length ∧ 1 ≤ rows

instance (o s : List Int) (r : Int) : Decidable (HeadsShapeOk o s r) := by
  unfold HeadsShapeOk; infer_instance

/-- Whether head `k` is bad. -/
def head_bad (offsets sizes : List Int) (rows : Int) (k : Nat) : Bool :=
  decide (HeadBad rows (offsets[k]?.getD 0) (sizes[k]?.getD 0))

def ple_bad_head (offsets sizes : List Int) (rows : Int) : Int :=
  if HeadsShapeOk offsets sizes rows then
    match (List.range offsets.length).find? (head_bad offsets sizes rows) with
    | some k => k
    | none => -1
  else 0

def ple_row_id (mixed head_size head_offset : Int) : Int :=
  if mixed < 0 ∨ head_size < 1 ∨ head_offset < 0 then -1 else mixed % head_size + head_offset

def ple_row_ids_valid (ids : List Int) (rows : Int) : Bool :=
  decide (1 ≤ rows) && ids.all fun id => decide (0 ≤ id ∧ id < rows)

/-- P1: a good width is a whole number of blocks of `block_bytes` bytes. -/
theorem row_bytes_mul {w v b : Int} (h : RowBytesOk w v b) :
    1 ≤ ple_row_bytes w v b ∧ ple_row_bytes w v b * v = w * b := by
  obtain ⟨hw, hv, hb, hd⟩ := h
  have e : w / v * v = w := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd)
  have hq : 1 ≤ w / v := by
    rcases Int.lt_or_le (w / v) 1 with hl | hl
    · have : w / v * v ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · exact hl
  simp only [ple_row_bytes, RowBytesOk, hw, hv, hb, hd, and_self, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have := Int.mul_le_mul hq hb (by decide) (by omega)
    omega
  · rw [Int.mul_assoc, Int.mul_comm b v, ← Int.mul_assoc, e]

theorem row_bytes_bad {w v b : Int} (h : ¬ RowBytesOk w v b) : ple_row_bytes w v b = 0 := by
  simp [ple_row_bytes, h]

/-- P2: `-1` means every head is non-empty and inside `0...rows`. -/
theorem bad_head_none (offsets sizes : List Int) (rows : Int) :
    ple_bad_head offsets sizes rows = -1 ↔
      HeadsShapeOk offsets sizes rows ∧
        ∀ k (h1 : k < offsets.length) (h2 : k < sizes.length),
          1 ≤ sizes[k] ∧ 0 ≤ offsets[k] ∧ offsets[k] + sizes[k] ≤ rows := by
  unfold ple_bad_head
  by_cases hs : HeadsShapeOk offsets sizes rows
  · simp only [hs, ↓reduceIte, true_and]
    cases hf : (List.range offsets.length).find? (head_bad offsets sizes rows) with
    | some k =>
      simp only [List.find?_range_eq_some, List.mem_range] at hf
      obtain ⟨hb, hk, _⟩ := hf
      have hk2 : k < sizes.length := by have := hs.2.1; omega
      simp only [head_bad, HeadBad, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2,
        Option.getD_some, decide_eq_true_eq] at hb
      constructor
      · intro e; dsimp only at e; omega
      · intro hall
        have := hall k hk hk2
        omega
    | none =>
      simp only [List.find?_eq_none, List.mem_range, true_iff] at hf ⊢
      intro k h1 h2
      have := hf k h1
      simp only [head_bad, HeadBad, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.getD_some, decide_eq_true_eq] at this
      omega
  · simp [hs]

/-- P2: past its checks, a result `k ≥ 0` is the first bad head. -/
theorem bad_head_some {offsets sizes : List Int} {rows : Int} {k : Nat}
    (hs : HeadsShapeOk offsets sizes rows) (h : ple_bad_head offsets sizes rows = k) :
    ∃ (h1 : k < offsets.length) (h2 : k < sizes.length),
      HeadBad rows offsets[k] sizes[k] ∧
        ∀ j (h1 : j < k), ¬ HeadBad rows (offsets[j]'(by omega)) (sizes[j]'(by have := hs.2.1; omega)) := by
  unfold ple_bad_head at h
  simp only [hs, ↓reduceIte] at h
  have hl := hs.2.1
  cases hf : (List.range offsets.length).find? (head_bad offsets sizes rows) with
  | none => rw [hf] at h; dsimp only at h; omega
  | some k' =>
    rw [hf] at h
    dsimp only at h
    simp only [Int.natCast_inj] at h
    subst h
    simp only [List.find?_range_eq_some, List.mem_range] at hf
    obtain ⟨hb, hk, hj⟩ := hf
    refine ⟨hk, by omega, ?_, fun j hjk => ?_⟩
    · simpa [head_bad, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k' < sizes.length by omega)] using hb
    · have := hj j (by simpa using hjk)
      simpa [head_bad, List.getElem?_eq_getElem (show j < offsets.length by omega),
        List.getElem?_eq_getElem (show j < sizes.length by omega)] using this

/-- P3: the row id of a hash lies in its head. -/
theorem row_id_mem {m s o : Int} (hm : 0 ≤ m) (hs : 1 ≤ s) (ho : 0 ≤ o) :
    o ≤ ple_row_id m s o ∧ ple_row_id m s o < o + s := by
  have h1 := Int.emod_nonneg m (show s ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos m (show 0 < s by omega)
  simp only [ple_row_id]
  split <;> omega

/-- P3: when `ple_bad_head` is `-1`, the row id of any hash in head `k` lies
inside the table. -/
theorem row_id_in_table {offsets sizes : List Int} {rows m : Int} {k : Nat}
    (h : ple_bad_head offsets sizes rows = -1) (hm : 0 ≤ m) (h1 : k < offsets.length)
    (h2 : k < sizes.length) :
    0 ≤ ple_row_id m sizes[k] offsets[k] ∧ ple_row_id m sizes[k] offsets[k] < rows := by
  obtain ⟨_, hall⟩ := (bad_head_none offsets sizes rows).mp h
  obtain ⟨hs, ho, hr⟩ := hall k h1 h2
  have := row_id_mem hm hs ho
  omega

/-- P4: `ple_row_ids_valid?` is the bound on every id. -/
theorem row_ids_valid_iff (ids : List Int) (rows : Int) :
    ple_row_ids_valid ids rows = true ↔ 1 ≤ rows ∧ ∀ id ∈ ids, 0 ≤ id ∧ id < rows := by
  simp [ple_row_ids_valid]

/-- P4: the row ids of hashes in good heads pass `ple_row_ids_valid?`. -/
theorem row_ids_valid_of_heads {offsets sizes : List Int} {rows : Int} (ids : List Int)
    (h : ple_bad_head offsets sizes rows = -1)
    (hids : ∀ id ∈ ids, ∃ m k, ∃ (h1 : k < offsets.length) (h2 : k < sizes.length),
      0 ≤ m ∧ id = ple_row_id m sizes[k] offsets[k]) :
    ple_row_ids_valid ids rows = true := by
  rw [row_ids_valid_iff]
  refine ⟨((bad_head_none offsets sizes rows).mp h).1.2.2, fun id hid => ?_⟩
  obtain ⟨m, k, h1, h2, hm, rfl⟩ := hids id hid
  exact row_id_in_table h hm h1 h2

/-- P5: the bytes of a valid row lie inside the table. -/
theorem row_offset_in_table {t rb id rows : Int} (ht : 0 ≤ t) (hrb : 1 ≤ rb) (h0 : 0 ≤ id)
    (hid : id < rows) :
    t ≤ ple_row_offset t rb id ∧ ple_row_offset t rb id + rb ≤ t + rows * rb := by
  simp only [ple_row_offset]
  split
  · omega
  · have a := Int.mul_nonneg h0 (show 0 ≤ rb by omega)
    have b := Int.mul_le_mul_of_nonneg_right (show id + 1 ≤ rows by omega) (show 0 ≤ rb by omega)
    rw [Int.add_mul, Int.one_mul] at b
    omega

/-- P5: two rows read bytes that do not overlap. -/
theorem row_offset_disjoint {t rb id id' : Int} (ht : 0 ≤ t) (hrb : 1 ≤ rb) (h0 : 0 ≤ id)
    (h0' : 0 ≤ id') (hne : id ≠ id') :
    ple_row_offset t rb id + rb ≤ ple_row_offset t rb id' ∨
      ple_row_offset t rb id' + rb ≤ ple_row_offset t rb id := by
  simp only [ple_row_offset]
  have e1 : ¬ (t < 0 ∨ rb < 1 ∨ id < 0) := by omega
  have e2 : ¬ (t < 0 ∨ rb < 1 ∨ id' < 0) := by omega
  simp only [e1, e2, ↓reduceIte]
  rcases Int.lt_or_gt_of_ne hne with h | h
  · left
    have := Int.mul_le_mul_of_nonneg_right (show id + 1 ≤ id' by omega) (show 0 ≤ rb by omega)
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · right
    have := Int.mul_le_mul_of_nonneg_right (show id' + 1 ≤ id by omega) (show 0 ≤ rb by omega)
    rw [Int.add_mul, Int.one_mul] at this
    omega

example : ple_bad_head [0, 4] [4, 4] 8 = -1 := by decide
example : ple_bad_head [0, 4] [4, 5] 8 = 1 := by decide
example : ple_bad_head [0, -1] [0, 4] 8 = 0 := by decide

end Agentica.Model
