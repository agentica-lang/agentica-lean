import Agentica.Model.Matmul

/-!
# `batch_matmul` is a `dot_general` with the leading axes as the batch

A hand model of the shape rules of StableHLO's `dot_general` when both sides
have the same batch axes, as ml's emitter always passes, and of ml's
`ShapeRules.batch_matmul_batch` and `ShapeRules.batch_matmul_contract`
(`tensor/src/shape_rules.agc`). The emitter multiplies `[B..., m, k]` by
`[B..., k, n]` with the axes before the last two as the batch, the last axis
of the left contracted with the one before the last of the right:

- `batch_matmul_dotOk`: those axes are valid for `dot_general` exactly when
  both sides have the same batch sizes and the same inner size, the checks of
  ml's `Reference.batch_matmul`;
- `batch_matmul_shape`: the result is `[B..., m, n]`, the shape that
  `Reference.batch_matmul` makes;
- `batch_matmul_shape_of_dotOk`: so whenever `dot_general` accepts them, the
  result is `[B..., m, n]`;
- `batch_matmul_rank2`: with no batch it is the `matmul` shape on axis 0.

The contracted axes are `[c[0]]` and `[c[1]]` of `c = batch_matmul_contract`,
as the emitter passes them.

`Agentica/Ml/Tensor/ShapeRules/Proofs/BatchMatmul.lean` ties the axes to the
translated code. `dotShape` and `DotOk` are written from the spec, so they are
trusted like the prelude (README.md).
-/

namespace Agentica.Model

/-- The result shape of `dot_general` with the same `batch` axes on both sides
(the spec also allows different ones, which ml never passes) and
contracted axes `lc` (left) and `rc` (right): the batch sizes, then the other
axes of the left, then the other axes of the right, each in order. -/
def dotShape (lhs rhs batch lc rc : List Nat) : List Nat :=
  batch.map (lhs.getD · 0) ++
    ((List.range lhs.length).filter fun a => decide (a ∉ batch ∧ a ∉ lc)).map
      (lhs.getD · 0) ++
    ((List.range rhs.length).filter fun a => decide (a ∉ batch ∧ a ∉ rc)).map (rhs.getD · 0)

/-- The constraints of `dot_general` on its axes: each is an axis of its side,
none is used twice on one side, and the batch and contracted sizes agree. -/
structure DotOk (lhs rhs batch lc rc : List Nat) : Prop where
  lhs_axes : ∀ a ∈ batch ++ lc, a < lhs.length
  rhs_axes : ∀ a ∈ batch ++ rc, a < rhs.length
  lhs_nodup : (batch ++ lc).Nodup
  rhs_nodup : (batch ++ rc).Nodup
  batch_sizes : batch.map (lhs.getD · 0) = batch.map (rhs.getD · 0)
  contract_sizes : lc.map (lhs.getD · 0) = rc.map (rhs.getD · 0)

/-- The batch axes of a `batch_matmul` of rank `rank`: all but the last two. -/
def batch_matmul_batch (rank : Nat) : List Nat := List.range (rank - 2)

/-- The contracted axes `[left, right]` of a `batch_matmul` of rank `rank`. -/
def batch_matmul_contract (rank : Nat) : List Nat := [rank - 1, rank - 2]

/-- Of rank `r + 2`: the left's last axis `r + 1` and the right's `r`. -/
theorem batch_matmul_contract_add_two (r : Nat) : batch_matmul_contract (r + 2) = [r + 1, r] := rfl

theorem map_getD_range (B tail : List Nat) :
    (List.range B.length).map ((B ++ tail).getD · 0) = B := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]

/-- The axes of a `batch_matmul` of `[B..., m, k]` by `[B'..., k', n]`, with
one rank, suit `dot_general` exactly when `B = B'` and `k = k'`. -/
theorem batch_matmul_dotOk (B B' : List Nat) (m k k' n : Nat) (h : B.length = B'.length) :
    DotOk (B ++ [m, k]) (B' ++ [k', n]) (batch_matmul_batch (B.length + 2))
        [(batch_matmul_contract (B.length + 2))[0]!]
        [(batch_matmul_contract (B.length + 2))[1]!] ↔
      B = B' ∧ k = k' := by
  show DotOk _ _ _ [B.length + 1] [B.length] ↔ _
  simp only [batch_matmul_batch, Nat.add_sub_cancel]
  constructor
  · intro ⟨_, _, _, _, hb, hc⟩
    rw [map_getD_range, h, map_getD_range] at hb
    refine ⟨hb, ?_⟩
    simpa [List.getElem?_append_right, h] using hc
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, by rw [map_getD_range, map_getD_range], ?_⟩
    · intro a ha; simp at ha; simp; omega
    · intro a ha; simp at ha; simp; omega
    · simp [List.nodup_append, List.nodup_range]; intros; omega
    · simp [List.nodup_append, List.nodup_range]; intros; omega
    · simp

/-- `[B..., m, k]` by `[B..., k, n]` gives `[B..., m, n]`. -/
theorem batch_matmul_shape (B : List Nat) (m k n : Nat) :
    dotShape (B ++ [m, k]) (B ++ [k, n]) (batch_matmul_batch (B.length + 2))
        [(batch_matmul_contract (B.length + 2))[0]!] [(batch_matmul_contract (B.length + 2))[1]!] =
      B ++ [m, n] := by
  show dotShape _ _ _ [B.length + 1] [B.length] = _
  simp only [dotShape, batch_matmul_batch, Nat.add_sub_cancel, map_getD_range,
    List.length_append]
  simp only [List.length_cons, List.length_nil, show B.length + (0 + 1 + 1) = B.length + 2 by omega,
    List.range_succ, List.filter_append, List.map_append, List.append_assoc]
  rw [List.filter_eq_nil_iff.mpr (by simp; intros; omega)]
  simp; intros; omega

/-- Whenever `dot_general` accepts the axes of a `batch_matmul` of
`[B..., m, k]` by `[B'..., k', n]` with one rank, the result is `[B..., m, n]`. -/
theorem batch_matmul_shape_of_dotOk (B B' : List Nat) (m k k' n : Nat)
    (h : B.length = B'.length)
    (hok : DotOk (B ++ [m, k]) (B' ++ [k', n]) (batch_matmul_batch (B.length + 2))
      [(batch_matmul_contract (B.length + 2))[0]!] [(batch_matmul_contract (B.length + 2))[1]!]) :
    dotShape (B ++ [m, k]) (B' ++ [k', n]) (batch_matmul_batch (B.length + 2))
        [(batch_matmul_contract (B.length + 2))[0]!] [(batch_matmul_contract (B.length + 2))[1]!] =
      B ++ [m, n] := by
  obtain ⟨rfl, rfl⟩ := (batch_matmul_dotOk B B' m k k' n h).mp hok
  exact batch_matmul_shape B m k n

/-- With no batch, it is the `matmul` shape of `[m, k]` by `[k, n]` on axis 0. -/
theorem batch_matmul_rank2 (m k n : Nat) :
    dotShape [m, k] [k, n] (batch_matmul_batch 2) [(batch_matmul_contract 2)[0]!]
        [(batch_matmul_contract 2)[1]!] =
      matmul_shape [m, k] [k, n] (matmul_rhs_contract false) := rfl

example : dotShape [2, 3, 4] [2, 4, 5] (batch_matmul_batch 3) [2] [1] = [2, 3, 5] := rfl

end Agentica.Model
