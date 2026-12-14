import Agentica.Ml.Tensor.ShapeRules.Proofs.Offset
import Agentica.Model.Matmul

/-!
# The translated `matmul` shape rules are the hand models

`matmul_rhs_contract`, `matmul_lhs_contract` and `matmul_shape` of ml's
`ShapeRules`, as translated, give the hand models of
`Agentica/Model/Matmul.lean`. `matmul_shape` halts only on a short list or an
axis outside `0..1`, which the emitter never passes.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

theorem matmul_rhs_contract_eq (transposed : Bool) :
    ShapeRules.matmul_rhs_contract transposed =
      pure (AInt.ofInt (Model.matmul_rhs_contract transposed)) := by
  cases transposed <;> rfl

theorem matmul_lhs_contract_eq : ShapeRules.matmul_lhs_contract = pure (AInt.ofInt 1) := rfl

/-- The translated `matmul_shape` of `[m, k]` by a matrix, on axis 0 or 1, is
the model. -/
theorem matmul_shape_eq (m k p q axis : Nat) (h : axis ≤ 1) :
    ShapeRules.matmul_shape (ints [m, k]) (ints [p, q]) (AInt.ofInt axis) =
      pure (ints (Model.matmul_shape [m, k] [p, q] axis)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e <;> subst e <;> rfl

/-- `linear` reads a weight `[out, in]` on axis 1: for the translated code too,
the shape is that of its transpose `[in, out]` on axis 0, `[m, out]`. -/
theorem matmul_shape_transpose (m k out inn : Nat) :
    ShapeRules.matmul_shape (ints [m, k]) (ints [out, inn]) (AInt.ofInt 1) =
        ShapeRules.matmul_shape (ints [m, k]) (ints [inn, out]) (AInt.ofInt 0) ∧
      ShapeRules.matmul_shape (ints [m, k]) (ints [inn, out]) (AInt.ofInt 0) =
        pure (ints [m, out]) := by
  have h1 : ShapeRules.matmul_shape (ints [m, k]) (ints [out, inn]) (AInt.ofInt 1) =
      pure (ints [m, out]) := rfl
  have h0 : ShapeRules.matmul_shape (ints [m, k]) (ints [inn, out]) (AInt.ofInt 0) =
      pure (ints [m, out]) := rfl
  exact ⟨h1.trans h0.symm, h0⟩

/-- The same through the axis ml passes, `matmul_rhs_contract true`. -/
theorem matmul_shape_linear (m k out inn : Nat) :
    (ShapeRules.matmul_rhs_contract true >>=
        ShapeRules.matmul_shape (ints [m, k]) (ints [out, inn])) = pure (ints [m, out]) := rfl

end Agentica.Ml.Tensor.ShapeRules.Proofs
