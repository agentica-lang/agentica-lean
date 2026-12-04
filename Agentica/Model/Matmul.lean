/-!
# `linear` contracts the weight on axis 1 (ml#562)

A hand model of StableHLO's `dot_general` on two matrices, generic over the
element type, and of ml's `ShapeRules.matmul_shape` and
`ShapeRules.matmul_rhs_contract` (`tensor/src/shape_rules.agc`). `linear`
multiplies `x : [m, in]` by a weight `w : [out, in]` contracted on axis 1, where
it used to transpose `w` and contract on axis 0:

- `dot_transpose`: both give the same matrix, each element the same fold of the
  same products in the same order, for any `+` and `*`. The spec leaves the
  order of the sum to the backend; the model fixes index order, so for floats
  the theorem holds only for a backend that sums both forms in that order;
- `contracts_transpose`: the two forms need the same inner size, so ml's one
  check of it covers both;
- `matmul_shape_transpose`: both give the shape `[m, out]`, and `shape_dot`
  says `matmul_shape` is the shape of `dot`.

`Agentica/Ml/Tensor/ShapeRules/Proofs/Matmul.lean` ties the shapes to the
translated code. The model is written from the spec, so it is trusted like the
prelude (README.md); the differential test checks `dot` against ml's
`Reference.matmul`, on axis 1 after `Reference.transpose` (`dot` cases in
`Diff/Main.lean`).
-/

namespace Agentica.Model

/-- A matrix of `rows` by `cols`, by its elements. -/
structure Mat (α : Type) where
  rows : Nat
  cols : Nat
  get : Nat → Nat → α

/-- The transpose: element `(i, j)` is element `(j, i)` of `w`. -/
def Mat.transpose {α : Type} (w : Mat α) : Mat α := ⟨w.cols, w.rows, fun i j => w.get j i⟩

/-- Element `(c, j)` of the right operand when it is contracted on `axis`: on
axis 0 `c` is the row, on axis 1 the column. -/
def rhsAt {α : Type} (w : Mat α) (axis c j : Nat) : α :=
  if axis = 0 then w.get c j else w.get j c

/-- `dot_general` of `x` contracted on axis 1 with `w` contracted on `axis`
(0 or 1; any other axis acts as 1): element `(i, j)` is the fold
`x[i, 0] * w[0, j] + x[i, 1] * w[1, j] + ...` over the contracted axis, in
index order. It is `dot_general` only when `contracts x w axis`. -/
def dot {α : Type} [Add α] [Mul α] [Zero α] (x w : Mat α) (axis : Nat) : Mat α where
  rows := x.rows
  cols := if axis = 0 then w.cols else w.rows
  get i j := (List.range x.cols).foldl (fun acc c => acc + x.get i c * rhsAt w axis c j) 0

/-- The contracted sizes agree, as `dot_general` requires. -/
def contracts {α : Type} (x w : Mat α) (axis : Nat) : Prop :=
  x.cols = if axis = 0 then w.rows else w.cols

/-- The weight on axis 1 and its transpose on axis 0 need the same inner size. -/
theorem contracts_transpose {α : Type} (x w : Mat α) :
    contracts x w 1 ↔ contracts x w.transpose 0 := by
  simp [contracts, Mat.transpose]

/-- The axis of a `matmul`'s right operand that it contracts. -/
def matmul_rhs_contract (transposed : Bool) : Nat := if transposed then 1 else 0

/-- The shape of `[m, k]` by `rhs` contracted on `rhs_axis`. -/
def matmul_shape (lhs rhs : List Nat) (rhs_axis : Nat) : List Nat :=
  [lhs[0]?.getD 0, rhs[1 - rhs_axis]?.getD 0]

/-- Contracting `w` on axis 1 is contracting its transpose on axis 0. -/
theorem dot_transpose {α : Type} [Add α] [Mul α] [Zero α] (x w : Mat α) :
    dot x w 1 = dot x w.transpose 0 := by
  simp [dot, rhsAt, Mat.transpose]

/-- The shape of a weight `[out, in]` on axis 1 is the shape of its transpose
`[in, out]` on axis 0: `[m, out]`. -/
theorem matmul_shape_transpose (m k out inn : Nat) :
    matmul_shape [m, k] [out, inn] (matmul_rhs_contract true) =
        matmul_shape [m, k] [inn, out] (matmul_rhs_contract false) ∧
      matmul_shape [m, k] [inn, out] (matmul_rhs_contract false) = [m, out] := by
  simp [matmul_shape, matmul_rhs_contract]

/-- `matmul_shape` is the shape of `dot` on either axis. -/
theorem shape_dot {α : Type} [Add α] [Mul α] [Zero α] (x w : Mat α) (axis : Nat)
    (h : axis ≤ 1) :
    [(dot x w axis).rows, (dot x w axis).cols] =
      matmul_shape [x.rows, x.cols] [w.rows, w.cols] axis := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e <;> subst e <;> simp [dot, matmul_shape]

/-- `[1, 2]` by row 2 of the weight, `[20, 21]`: `1 * 20 + 2 * 21`. -/
example :
    (dot ⟨1, 2, fun _ c => (c + 1 : Nat)⟩ ⟨3, 2, fun j c => (j * 10 + c : Nat)⟩ 1).get 0 2 = 62 :=
  rfl

end Agentica.Model
