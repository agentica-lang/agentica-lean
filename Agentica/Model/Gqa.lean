import Agentica.Model.Offset

/-!
# The GQA fold moves no data (ml#565)

The hand models of ml's `ShapeRules.folded_index`, `gqa_group`, `gqa_kv_head`
and `gqa_folded_query` (`tensor/src/shape_rules.agc`) on natural numbers.
With `heads = kv * group`, the query `[b, heads, seq, d]` read as
`[b, kv, group * seq, d]` puts query head `h`, position `i` at row
`(h % group) * seq + i` of key and value head `h / group`:

- `offset_fold`: both indices have one row-major offset, so the fold is a
  reshape and moves no data;
- `folded_inBox`, `unfolded_inBox`, `folded_unfolded` and `unfolded_folded`:
  the index map is a bijection between the two boxes, with `unfolded_index`
  its inverse (`folded_inj` is a corollary);
- `kv_head_folded`: the key and value head of the folded row is the one
  `Reference.attention` gives query head `h` (`gqa_kv_head`).

`Agentica/Ml/Tensor/ShapeRules/Proofs/Gqa.lean` ties them to the translated
code.
-/

namespace Agentica.Model

/-- The query heads that share one key and value head. -/
def gqa_group (heads kv_heads : Nat) : Nat := heads / kv_heads

/-- The key and value head that query head `head` reads. -/
def gqa_kv_head (head group : Nat) : Nat := head / group

/-- The folded query shape `[b, kv_heads, group * s, d]` of `q = [b, heads, s, d]`. -/
def gqa_folded_query (q : List Nat) (kv_heads : Nat) : List Nat :=
  [q[0]?.getD 0, kv_heads, gqa_group (q[1]?.getD 0) kv_heads * q[2]?.getD 0, q[3]?.getD 0]

/-- Where query head `head` at `position` lands: `[kv head, row]`. -/
def folded_index (head position group seq : Nat) : List Nat :=
  [head / group, (head % group) * seq + position]

/-- The query head and position of row `row` of key and value head `k`: the
inverse of `folded_index`. -/
def unfolded_index (k row group seq : Nat) : List Nat :=
  [k * group + row / seq, row % seq]

/-- With `heads = kv * group`, the folded query shape is `[b, kv, group * s, d]`. -/
theorem gqa_folded_query_of_mul (b kv group s d : Nat) (hkv : 0 < kv) :
    gqa_folded_query [b, kv * group, s, d] kv = [b, kv, group * s, d] := by
  simp [gqa_folded_query, gqa_group, Nat.mul_div_cancel_left _ hkv]

/-- The fold keeps the number of elements. -/
theorem volume_fold (b kv group s d : Nat) :
    volume [b, kv * group, s, d] = volume [b, kv, group * s, d] := by
  simp only [volume, List.prod_cons, List.prod_nil]
  grind

/-- The fold is a reshape: query head `h`, position `i` and its folded row
have one row-major offset. -/
theorem offset_fold (b kv group s d bi h i di : Nat) :
    offset [b, kv * group, s, d] [bi, h, i, di] =
      offset [b, kv, group * s, d] ([bi] ++ folded_index h i group s ++ [di]) := by
  have := Nat.div_add_mod h group
  simp only [folded_index, List.cons_append, List.nil_append, offset, List.zip_cons_cons,
    List.zip_nil_left, List.foldl_cons, List.foldl_nil]
  grind

/-- A query index inside `[b, kv * group, s, d]` folds into
`[b, kv, group * s, d]`. -/
theorem folded_inBox {b kv group s d bi h i di : Nat}
    (hin : InBox [bi, h, i, di] [b, kv * group, s, d]) :
    InBox ([bi] ++ folded_index h i group s ++ [di]) [b, kv, group * s, d] := by
  cases hin with
  | cons hb hin => cases hin with
  | cons hh hin => cases hin with
  | cons hi hin => cases hin with
  | cons hd hin =>
    have hg : 0 < group := Nat.pos_of_ne_zero fun e => by subst e; simp at hh
    refine InBox.cons hb (InBox.cons ?_ (InBox.cons ?_ (InBox.cons hd InBox.nil)))
    · exact (Nat.div_lt_iff_lt_mul hg).mpr hh
    · have := Nat.mod_lt h hg
      have : (h % group) * s + s ≤ group * s := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ this
      omega

/-- Two query indices with one folded index are the same index. -/
theorem folded_inj {group s h h' i i' : Nat} (hi : i < s) (hi' : i' < s)
    (e : folded_index h i group s = folded_index h' i' group s) : h = h' ∧ i = i' := by
  simp only [folded_index, List.cons.injEq, and_true] at e
  obtain ⟨e1, e2⟩ := e
  have m1 := Nat.div_add_mod h group
  have m2 := Nat.div_add_mod h' group
  have key : (h % group) * s + i = (h' % group) * s + i' := e2
  have ei : i = i' := by
    have := congrArg (· % s) key
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] using this
  subst ei
  have em : h % group * s = h' % group * s := by omega
  have hs : 0 < s := by omega
  have em' : h % group = h' % group := Nat.eq_of_mul_eq_mul_right hs em
  exact ⟨by rw [← m1, ← m2, e1, em'], rfl⟩

/-- `unfolded_index` as the head and position that `folded_unfolded` folds. -/
theorem unfolded_index_eq (k row group s : Nat) :
    unfolded_index k row group s = [k * group + row / s, row % s] := rfl

/-- A folded index inside `[b, kv, group * s, d]` unfolds into
`[b, kv * group, s, d]`. -/
theorem unfolded_inBox {b kv group s d bi k row di : Nat}
    (hin : InBox [bi, k, row, di] [b, kv, group * s, d]) :
    InBox ([bi] ++ unfolded_index k row group s ++ [di]) [b, kv * group, s, d] := by
  cases hin with
  | cons hb hin => cases hin with
  | cons hk hin => cases hin with
  | cons hrow hin => cases hin with
  | cons hd hin =>
    have hs : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; simp at hrow
    have hq : row / s < group := (Nat.div_lt_iff_lt_mul hs).mpr hrow
    refine InBox.cons hb (InBox.cons ?_ (InBox.cons (Nat.mod_lt _ hs) (InBox.cons hd InBox.nil)))
    have : (k + 1) * group ≤ kv * group := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at this
    omega

/-- Every row of the folded query is some query head and position: row `row`
of key and value head `k` is `unfolded_index k row group s`, that is head
`k * group + row / s` at position `row % s`. -/
theorem folded_unfolded {k row group s : Nat} (hrow : row < group * s) :
    folded_index (k * group + row / s) (row % s) group s = [k, row] := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; simp at hrow
  have hg : 0 < group := Nat.pos_of_ne_zero fun e => by subst e; simp at hrow
  have hq : row / s < group := (Nat.div_lt_iff_lt_mul hs).mpr hrow
  have e1 : (k * group + row / s) / group = k := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hq, Nat.zero_add]
  have e2 : (k * group + row / s) % group = row / s := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  simp only [folded_index, e1, e2, Nat.div_add_mod']

/-- Unfolding a folded index gives the query head and position back. -/
theorem unfolded_folded {h i group s : Nat} (hi : i < s) :
    unfolded_index (h / group) ((h % group) * s + i) group s = [h, i] := by
  have hs : 0 < s := by omega
  simp only [unfolded_index,
    Nat.mul_comm (h % group) s, Nat.mul_add_div hs, Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_comm (h / group) group, Nat.div_add_mod]

/-- The folded row of query head `h` belongs to key and value head
`gqa_kv_head h group`, the head `Reference.attention` gives it. -/
theorem kv_head_folded (h i group s : Nat) :
    (folded_index h i group s)[0]'(by simp [folded_index]) = gqa_kv_head h group := rfl

example : folded_index 5 2 4 3 = [1, 5] := rfl

example : offset [1, 8, 3, 2] [0, 5, 2, 1] = offset [1, 2, 12, 2] [0, 1, 5, 1] := rfl

end Agentica.Model
