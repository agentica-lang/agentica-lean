import Agentica.Ml.Tensor.ShapeRules.Proofs.Broadcast
import Agentica.Model.BatchMatmul

/-!
# The translated `batch_matmul` axes are the hand models

`batch_matmul_batch` and `batch_matmul_contract` of ml's `ShapeRules`, as
translated, give the hand models of `Agentica/Model/BatchMatmul.lean` for a
rank from 2 below `2 ^ 63`, the ranks that `Reference.batch_matmul` accepts.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

theorem batch_matmul_batch_eq (r : Nat) (h2 : 2 ≤ r) (hr : r < 2 ^ 63) :
    ShapeRules.batch_matmul_batch (AInt.ofInt r) = pure (ints (Model.batch_matmul_batch r)) := by
  unfold ShapeRules.batch_matmul_batch
  dsimp only
  rw [show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl, AInt.sub_ofNat hr h2]
  simp only [pure, Except.pure, bind, Except.bind]
  rw [Range.exclusive_zero _ (by omega), forIn_push _ _ _ id]
  · simp [ints, Model.batch_matmul_batch]; rfl
  · intros; rfl

theorem batch_matmul_contract_eq (r : Nat) (h2 : 2 ≤ r) (hr : r < 2 ^ 63) :
    ShapeRules.batch_matmul_contract (AInt.ofInt r) =
      pure (ints (Model.batch_matmul_contract r)) := by
  unfold ShapeRules.batch_matmul_contract
  rw [show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl,
    show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl,
    AInt.sub_ofNat hr (by omega), AInt.sub_ofNat hr h2]
  rfl

end Agentica.Ml.Tensor.ShapeRules.Proofs
