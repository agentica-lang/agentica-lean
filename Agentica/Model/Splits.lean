/-!
# Axis-0 splits of a merged qwen4exp tensor (ml#582)

A hand model of `splits_cover?` of ml's `ShapeRules`: `[offset, size, ...]`
pairs that start at 0, follow each other with positive sizes and end at
`total`.

- G1 `splits_cover_nil`: `[]` never covers;
- G4 `cover_partition`: when the splits cover `total`, every row in `0...total`
  is in exactly one split and every other row in none: no gap, no overlap.

`Agentica/Ml/Tensor/ShapeRules/Proofs/Splits.lean` ties it to the translated
code.
-/

namespace Agentica.Model

/-- The `(offset, size)` pairs of a flat splits list. -/
def pairs : List Int → List (Int × Int)
  | o :: z :: r => (o, z) :: pairs r
  | _ => []

/-- The splits from row `start` on: each pair starts where the last one ended
and has a positive size, and the last one ends at `total`. -/
def cover_from (start total : Int) : List Int → Bool
  | [] => start == total
  | [_] => false
  | o :: z :: r => if o ≠ start ∨ z < 1 then false else cover_from (start + z) total r

def splits_cover (s : List Int) (total : Int) : Bool :=
  if total < 1 ∨ s.length < 2 ∨ s.length % 2 ≠ 0 then false else cover_from 0 total s

/-- The pair holds row `x`. -/
def holds (x : Int) (p : Int × Int) : Bool := decide (p.1 ≤ x ∧ x < p.1 + p.2)

theorem splits_cover_nil (total : Int) : splits_cover [] total = false := by
  simp [splits_cover]

theorem cover_from_le {start total : Int} {s : List Int} (h : cover_from start total s = true) :
    start ≤ total := by
  induction start, s using cover_from.induct with
  | case1 => simp only [cover_from, beq_iff_eq] at h; omega
  | case2 => simp [cover_from] at h
  | case3 start o z r hb => simp [cover_from, hb] at h
  | case4 start o z r hb ih =>
    simp only [cover_from, hb, ↓reduceIte] at h
    have := ih h
    omega

/-- How many splits hold row `x`: one inside `start...total`, none outside. -/
theorem cover_from_count {start total : Int} {s : List Int} (h : cover_from start total s = true)
    (x : Int) :
    (pairs s).countP (holds x) = if start ≤ x ∧ x < total then 1 else 0 := by
  induction start, s using cover_from.induct with
  | case1 start =>
    simp only [cover_from, beq_iff_eq] at h
    subst h
    simp [pairs]
  | case2 => simp [cover_from] at h
  | case3 start o z r hb => simp [cover_from, hb] at h
  | case4 start o z r hb ih =>
    simp only [cover_from, hb, ↓reduceIte] at h
    · have ho : o = start := by omega
      have hz : 1 ≤ z := by omega
      simp only [pairs, List.countP_cons, ih h, holds, ho]
      by_cases h1 : start ≤ x ∧ x < start + z
      · have := cover_from_le h
        have e1 : (if start + z ≤ x ∧ x < total then 1 else 0) = 0 := by
          rw [ite_eq_right_iff]; omega
        have e2 : (if start ≤ x ∧ x < total then 1 else 0) = 1 := by
          rw [ite_eq_left_iff]; omega
        rw [e1, e2]
        simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> omega

/-- G4: splits that cover `total` hold each row of `0...total` exactly once
and no other row. -/
theorem cover_partition {s : List Int} {total : Int} (h : splits_cover s total = true) (x : Int) :
    (pairs s).countP (holds x) = if 0 ≤ x ∧ x < total then 1 else 0 := by
  unfold splits_cover at h
  split at h
  · simp at h
  · exact cover_from_count h x

/-- Two parts of positive sizes `p` and `q` cover `p + q` rows. -/
theorem two_parts_cover {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    splits_cover [0, (p : Int), p, q] (p + q) = true := by
  simp only [splits_cover, cover_from, List.length_cons, List.length_nil]
  have : ¬ ((p : Int) + q < 1 ∨ 0 + 1 + 1 + 1 + 1 < 2 ∨ (0 + 1 + 1 + 1 + 1) % 2 ≠ 0) := by omega
  simp only [this, ↓reduceIte]
  simp; omega

/-! The merged tensors, on natural sizes: each gives `[]` for a bad config or
shape, and otherwise its two parts. -/

/-- `attn_qkv_gate`, `[qkv | gate]`, of shape `[rows, hidden]`. -/
def attn_qkv_gate_splits (shape : List Nat) (hidden k kd v vd : Nat) : List Nat :=
  if shape = [2 * k * kd + v * vd + v * vd, hidden] ∧ 1 ≤ hidden ∧ 1 ≤ k ∧ 1 ≤ kd ∧ 1 ≤ v ∧
      1 ≤ vd ∧ v % k = 0 then [0, 2 * k * kd + v * vd, 2 * k * kd + v * vd, v * vd]
  else []

/-- `attn_qkv` or `ssm_conv1d`, `[qk | v]`, of shape `[rows, cols]`. -/
def ssm_qkv_splits (shape : List Nat) (k kd v vd : Nat) : List Nat :=
  if shape.length = 2 ∧ shape[0]! = 2 * k * kd + v * vd ∧ 1 ≤ shape[1]! ∧ 1 ≤ k ∧ 1 ≤ kd ∧
      1 ≤ v ∧ 1 ≤ vd ∧ v % k = 0 then [0, 2 * k * kd, 2 * k * kd, v * vd]
  else []

/-- `ssm_beta_alpha`, `[beta | alpha]`, of shape `[rows, hidden]`. -/
def ssm_beta_alpha_splits (shape : List Nat) (hidden v : Nat) : List Nat :=
  if shape = [2 * v, hidden] ∧ 1 ≤ hidden ∧ 1 ≤ v then [0, v, v, v] else []

/-- `hc_*_down_inject`, `[down | inject]`, of shape `[rows, streams * hidden]`. -/
def hc_down_inject_splits (shape : List Nat) (hidden lowrank streams : Nat) : List Nat :=
  if shape = [lowrank + streams, streams * hidden] ∧ 1 ≤ hidden ∧ 1 ≤ lowrank ∧ 2 ≤ streams then
    [0, lowrank, lowrank, streams]
  else []

example : splits_cover [0, 4, 4, 2] 6 = true := by decide
example : splits_cover [0, 4, 3, 3] 6 = false := by decide

end Agentica.Model
