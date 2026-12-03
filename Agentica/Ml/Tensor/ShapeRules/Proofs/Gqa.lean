import Agentica.Ml.Tensor.ShapeRules.Proofs.Offset
import Agentica.Model.Gqa

/-!
# The translated GQA functions are the hand models

`folded_index`, `gqa_group`, `gqa_kv_head` and `gqa_folded_query` of ml's
`ShapeRules`, as translated, give the hand models of
`Agentica/Model/Gqa.lean` when no step halts: no divisor is 0 (`kv`,
`group`), and no product or sum reaches `2^63`. With `offset_eq`, the fold
theorem holds for the translated `offset`: `offset_fold`.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

open Agentica.Model

theorem gqa_group_eq (heads kv : Nat) (hh : heads < 2 ^ 63) (hk : kv < 2 ^ 63) (h0 : kv ≠ 0) :
    ShapeRules.gqa_group (AInt.ofInt heads) (AInt.ofInt kv) =
      pure (AInt.ofInt (Model.gqa_group heads kv)) :=
  AInt.div_ofNat hh hk h0

theorem gqa_kv_head_eq (head group : Nat) (hh : head < 2 ^ 63) (hg : group < 2 ^ 63)
    (h0 : group ≠ 0) :
    ShapeRules.gqa_kv_head (AInt.ofInt head) (AInt.ofInt group) =
      pure (AInt.ofInt (Model.gqa_kv_head head group)) :=
  AInt.div_ofNat hh hg h0

/-- The translated `folded_index` is the model when the row fits in an `Int`. -/
theorem folded_index_eq (head position group seq : Nat) (hh : head < 2 ^ 63)
    (hg : group < 2 ^ 63) (hs : seq < 2 ^ 63) (h0 : group ≠ 0)
    (hrow : (head % group) * seq + position < 2 ^ 63) :
    ShapeRules.folded_index (AInt.ofInt head) (AInt.ofInt position) (AInt.ofInt group)
        (AInt.ofInt seq) =
      pure (ints (Model.folded_index head position group seq)) := by
  have hm : head % group < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hh
  have hms : head % group * seq ≤ head % group * seq + position := Nat.le_add_right _ _
  unfold ShapeRules.folded_index
  rw [AInt.div_ofNat hh hg h0, AInt.mod_ofNat hh hg h0]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [AInt.mul_ofNat hm hs (by omega)]
  simp only [pure, Except.pure]
  rw [AInt.add_ofNat hrow]
  rfl

/-- The translated `gqa_folded_query` of `[b, heads, s, d]` is the model when
the heads, the rows and `kv` fit in an `Int`. -/
theorem gqa_folded_query_eq (b heads s d kv : Nat) (hh : heads < 2 ^ 63)
    (hs : s < 2 ^ 63) (hk : kv < 2 ^ 63) (h0 : kv ≠ 0)
    (hrows : heads / kv * s < 2 ^ 63) :
    ShapeRules.gqa_folded_query (ints [b, heads, s, d]) (AInt.ofInt kv) =
      pure (ints (Model.gqa_folded_query [b, heads, s, d] kv)) := by
  have hq : heads / kv < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hh
  unfold ShapeRules.gqa_folded_query
  simp only [ints, List.map_cons, List.map_nil]
  have a0 : List.at [AInt.ofInt b, AInt.ofInt heads, AInt.ofInt s, AInt.ofInt d] (AInt.ofInt 0) =
      .ok (AInt.ofInt b) := rfl
  have a1 : List.at [AInt.ofInt b, AInt.ofInt heads, AInt.ofInt s, AInt.ofInt d] (AInt.ofInt 1) =
      .ok (AInt.ofInt heads) := rfl
  have a2 : List.at [AInt.ofInt b, AInt.ofInt heads, AInt.ofInt s, AInt.ofInt d] (AInt.ofInt 2) =
      .ok (AInt.ofInt s) := rfl
  have a3 : List.at [AInt.ofInt b, AInt.ofInt heads, AInt.ofInt s, AInt.ofInt d] (AInt.ofInt 3) =
      .ok (AInt.ofInt d) := rfl
  rw [a0, a1]
  simp only [Bind.bind, Except.bind]
  rw [gqa_group_eq heads kv hh hk h0]
  simp only [pure, Except.pure, a2, Model.gqa_group]
  rw [AInt.mul_ofNat hq hs hrows]
  simp only [pure, Except.pure, a3]
  rfl

/-- The fold moves no data, for the translated `offset`: query head `h`,
position `i` of `[b, kv * group, s, d]` and its folded row of
`[b, kv, group * s, d]` give one offset, and neither halts. -/
theorem offset_fold (b kv group s d bi h i di : Nat)
    (hin : InBox [bi, h, i, di] [b, kv * group, s, d])
    (hv : volume [b, kv * group, s, d] < 2 ^ 63) :
    ShapeRules.offset (ints [b, kv * group, s, d]) (ints [bi, h, i, di]) =
        pure (AInt.ofInt (Model.offset [b, kv * group, s, d] [bi, h, i, di])) ∧
      ShapeRules.offset (ints [b, kv, group * s, d])
          (ints ([bi] ++ Model.folded_index h i group s ++ [di])) =
        pure (AInt.ofInt (Model.offset [b, kv * group, s, d] [bi, h, i, di])) := by
  refine ⟨offset_eq _ _ hin hv (by simp), ?_⟩
  rw [offset_eq _ _ (folded_inBox hin) (by rw [← volume_fold]; exact hv) (by simp),
    Model.offset_fold]

end Agentica.Ml.Tensor.ShapeRules.Proofs
