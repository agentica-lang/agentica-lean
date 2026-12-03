import Agentica.Model.Offset

/-!
# The broadcast rule

The hand models of ml's `ShapeRules.broadcast_dims` and
`ShapeRules.broadcast_mismatch` (`tensor/src/shape_rules.agc`) on natural
numbers, and of the index map of `Reference.broadcast_to`
(`tensor/src/reference.agc`). A broadcast of `from` to `to` aligns the trailing
axes: axis `i` of `from` lands on axis `lead + i` of `to`, with
`lead = to.length - from.length` (`broadcast_lead`).

- `mem_broadcast_dims`: the axes of `from` land on the last `from.length` axes
  of `to`, in order;
- `broadcast_mismatch_none`: when `from` has at most the rank of `to`, the
  broadcast is defined exactly when no axis mismatches (`Fits`: each axis
  stays or widens from 1), and
  `broadcast_mismatch_some` names the first axis that does not;
- `source_inBox`: when `Fits` holds, every output index inside `to` reads an
  input index inside `from`;
- `source_set` and `source_eq_of_agree`: the value repeats along the widened
  axes: two output indices that agree off them read the same input.

`Agentica/Ml/Tensor/ShapeRules/Proofs/Broadcast.lean` ties them to the
translated code.
-/

namespace Agentica.Model

/-- Where each axis of a tensor of rank `from_rank` lands in a broadcast to
rank `to_rank`: aligned at the end. -/
def broadcast_dims (from_rank to_rank : Nat) : List Nat :=
  (List.range from_rank).map fun i => to_rank - from_rank + i

/-- The axes of `to` before the first one `from` lands on. -/
def broadcast_lead (src dst : List Nat) : Nat := dst.length - src.length

/-- Axis `i` of `src` cannot widen to its axis of `dst`: neither the same size
nor 1. -/
def broadcast_bad (src dst : List Nat) (i : Nat) : Bool :=
  src[i]?.getD 0 != dst[broadcast_lead src dst + i]?.getD 0 && src[i]?.getD 0 != 1

/-- The first axis of `src` that cannot widen to `dst`, if any. -/
def broadcast_mismatch (src dst : List Nat) : Option Nat :=
  (List.range src.length).find? (broadcast_bad src dst)

/-- `src` broadcasts to `dst`: no more axes, and each axis stays or widens from 1. -/
def Fits (src dst : List Nat) : Prop :=
  src.length ≤ dst.length ∧
    ∀ i, i < src.length →
      src[i]?.getD 0 = dst[broadcast_lead src dst + i]?.getD 0 ∨ src[i]?.getD 0 = 1

/-- The input index that output index `out` reads: 0 on a widened axis of
size 1, else the output's index on the axis it lands on. -/
def source (src dst out : List Nat) : List Nat :=
  (List.range src.length).map fun i =>
    if src[i]?.getD 0 = 1 then 0 else out[broadcast_lead src dst + i]?.getD 0

theorem mem_broadcast_dims (f t j : Nat) (h : f ≤ t) :
    j ∈ broadcast_dims f t ↔ t - f ≤ j ∧ j < t := by
  simp only [broadcast_dims, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨j - (t - f), by omega, by omega⟩

theorem getElem_broadcast_dims (f t i : Nat) (h : i < (broadcast_dims f t).length) :
    (broadcast_dims f t)[i] = t - f + i := by
  simp [broadcast_dims]

theorem broadcast_bad_iff (src dst : List Nat) (i : Nat) :
    broadcast_bad src dst i = true ↔
      ¬ (src[i]?.getD 0 = dst[broadcast_lead src dst + i]?.getD 0 ∨ src[i]?.getD 0 = 1) := by
  simp [broadcast_bad]

/-- The broadcast is defined exactly when no axis mismatches. -/
theorem broadcast_mismatch_none (src dst : List Nat) (hl : src.length ≤ dst.length) :
    broadcast_mismatch src dst = none ↔ Fits src dst := by
  simp only [broadcast_mismatch, List.find?_eq_none, List.mem_range, Fits, hl, true_and]
  constructor
  · intro h i hi
    exact Decidable.byContradiction fun hn => h i hi ((broadcast_bad_iff src dst i).mpr hn)
  · intro h i hi e
    rw [broadcast_bad_iff src dst i] at e
    exact e (h i hi)

/-- A mismatch is the first axis that cannot widen. -/
theorem broadcast_mismatch_some (src dst : List Nat) (i : Nat)
    (h : broadcast_mismatch src dst = some i) :
    i < src.length ∧
      ¬ (src[i]?.getD 0 = dst[broadcast_lead src dst + i]?.getD 0 ∨ src[i]?.getD 0 = 1) ∧
      ∀ j, j < i →
        src[j]?.getD 0 = dst[broadcast_lead src dst + j]?.getD 0 ∨ src[j]?.getD 0 = 1 := by
  simp only [broadcast_mismatch, List.find?_eq_some_iff_getElem, List.length_range,
    List.getElem_range] at h
  obtain ⟨hb, k, hk, rfl, hprev⟩ := h
  refine ⟨hk, (broadcast_bad_iff src dst k).mp hb, fun j hj => ?_⟩
  have h2 : broadcast_bad src dst j = false := by simpa using hprev j hj
  exact Decidable.byContradiction fun hn => by
    rw [(broadcast_bad_iff src dst j).mpr hn] at h2
    contradiction

theorem inBox_of_getElem {index shape : List Nat} (hl : index.length = shape.length)
    (h : ∀ i (hi : i < index.length), index[i] < shape[i]'(by omega)) : InBox index shape := by
  induction index generalizing shape with
  | nil => cases shape with
    | nil => exact InBox.nil
    | cons _ _ => simp at hl
  | cons x xs ih => cases shape with
    | nil => simp at hl
    | cons s ss =>
      exact InBox.cons (h 0 (by simp))
        (ih (by simpa using hl) fun i hi => h (i + 1) (by simp; omega))

/-- Every output index inside `dst` reads an input index inside `src`. -/
theorem source_inBox {src dst out : List Nat} (hf : Fits src dst) (hout : InBox out dst) :
    InBox (source src dst out) src := by
  obtain ⟨hl, hfit⟩ := hf
  have hlen := hout.length
  apply inBox_of_getElem (by simp [source])
  intro i hi
  simp only [source, List.length_map, List.length_range] at hi
  have hd : broadcast_lead src dst + i < dst.length := by unfold broadcast_lead; omega
  have ho : broadcast_lead src dst + i < out.length := by omega
  simp only [source, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem?_eq_getElem ho]
  have hs := InBox.getElem hout _ hd ho
  have hfi := hfit i hi
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hd, Option.getD_some] at hfi
  split
  · rcases hfi with e | e <;> omega
  · rcases hfi with e | e
    · rw [e]; exact hs
    · contradiction

/-- An output axis that `src` does not reach, or reaches with size 1 in `src`,
is widened: changing the output index on it reads the same input. -/
theorem source_set (src dst out : List Nat) (j v : Nat)
    (hj : j < broadcast_lead src dst ∨
      ∃ i, i < src.length ∧ j = broadcast_lead src dst + i ∧ src[i]?.getD 0 = 1) :
    source src dst (out.set j v) = source src dst out := by
  apply List.ext_getElem (by simp [source])
  intro i h1 _
  simp only [source, List.getElem_map, List.getElem_range]
  split
  · rfl
  · rename_i hne
    rw [List.getElem?_set]
    split
    · rename_i e
      rcases hj with hj | ⟨k, _, rfl, hk⟩
      · omega
      · have : k = i := by omega
        subst this; exact absurd hk hne
    · rfl

/-- Two output indices that agree on every axis that `src` reaches with a size
other than 1 read the same input. -/
theorem source_eq_of_agree (src dst out out' : List Nat)
    (h : ∀ i, i < src.length → src[i]?.getD 0 ≠ 1 →
      out[broadcast_lead src dst + i]? = out'[broadcast_lead src dst + i]?) :
    source src dst out = source src dst out' := by
  apply List.ext_getElem (by simp [source])
  intro i h1 _
  simp only [source, List.getElem_map, List.getElem_range]
  split
  · rfl
  · rename_i hne
    rw [h i (by simpa [source] using h1) hne]

example : broadcast_dims 2 4 = [2, 3] := rfl

example : broadcast_mismatch [3, 1] [2, 3, 5] = none := rfl

example : broadcast_mismatch [4, 3] [2, 3] = some 0 := rfl

example : source [3, 1] [2, 3, 5] [1, 2, 4] = [2, 0] := rfl

end Agentica.Model
