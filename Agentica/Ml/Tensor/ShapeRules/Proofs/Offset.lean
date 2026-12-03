import Agentica.Ml.Tensor.ShapeRules
import Agentica.Model.Offset

/-!
# `offset` is the hand model

The translated `offset` of ml's `ShapeRules` gives `Model.offset`, the hand
model of `Agentica/Model/Offset.lean`, for every index inside the box of a
shape whose volume and rank fit in an `Int`. So the theorems of the model (a bijection
between the box and `0...volume`) hold for the code that runs.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

open Agentica.Model
open Agentica.Ml.Tensor.ShapeRules (offset)

/-- A list of naturals as Agentica `Int`s. -/
def ints (xs : _root_.List Nat) : _root_.List AInt := xs.map fun (n : Nat) => AInt.ofInt n

/-- The loop of the translated `offset`, from axis `k` on. -/
private theorem offset_loop (shape index : _root_.List Nat) (h : InBox index shape) (hv : volume shape < 2 ^ 63)
    (hn : shape.length < 2 ^ 63) (m k : Nat) (hkm : k + m = shape.length) :
    forIn ((_root_.List.range' k m).map fun (j : Nat) => AInt.ofInt ((AInt.ofInt 0).bits.toInt + j))
        (AInt.ofInt (Model.offset (shape.take k) (index.take k)))
        (fun (j : AInt) (acc : AInt) => do
          let t1 ← Agentica.List.at (ints shape) j
          let t2 ← Agentica.AInt.mul acc t1
          let t3 ← Agentica.List.at (ints index) j
          let x ← Agentica.AInt.add t2 t3
          pure (ForInStep.yield x)) =
      (pure (AInt.ofInt (Model.offset shape index)) : M AInt) := by
  have hlen := h.length
  have hpos := InBox.pos h
  induction m generalizing k with
  | zero =>
    have e : k = shape.length := by omega
    subst e
    rw [List.take_length, ← hlen, List.take_length]
    rfl
  | succ m ih =>
    have hk : k < shape.length := by omega
    have hki : k < index.length := by omega
    have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
    have hik := h.getElem k hk hki
    have hsk := le_volume shape hpos k hk
    have hstep := offset_take_succ shape index k hk hki
    have hlt := offset_lt (h.take (k + 1))
    have hvol := volume_take_le shape hpos (k + 1)
    have hle : Model.offset (shape.take k) (index.take k) * shape[k] ≤
        Model.offset (shape.take (k + 1)) (index.take (k + 1)) := by omega
    have hP : Model.offset (shape.take k) (index.take k) ≤
        Model.offset (shape.take k) (index.take k) * shape[k] :=
      Nat.le_mul_of_pos_right _ (hpos _ (List.getElem_mem hk))
    have hs : (ints shape).length < 2 ^ 63 := by simp [ints]; omega
    have hi : (ints index).length < 2 ^ 63 := by simp [ints]; omega
    simp only [List.range'_succ, List.map_cons, List.forIn_cons, h0, Int.zero_add]
    rw [List.at_ofInt (ints shape) k (by simp [ints]; omega) hs,
      List.at_ofInt (ints index) k (by simp [ints]; omega) hi]
    simp only [ints, List.getElem_map, Bind.bind, Except.bind]
    rw [AInt.mul_ofNat (by omega) (by omega) (by omega)]
    simp only [pure, Except.pure]
    rw [AInt.add_ofNat (by omega), ← hstep]
    simp only [pure, Except.pure]
    have := ih (k + 1) (by omega)
    simp only [ints, h0, Int.zero_add, Bind.bind, Except.bind, pure, Except.pure] at this
    exact this

/-- The translated `offset` is the hand model inside the box of a shape whose
volume and rank fit in an `Int`. -/
theorem offset_eq (shape index : _root_.List Nat) (h : InBox index shape)
    (hv : volume shape < 2 ^ 63)
    (hn : shape.length < 2 ^ 63) :
    offset (ints shape) (ints index) = pure (AInt.ofInt (Model.offset shape index)) := by
  unfold offset
  have hs : (List.size (ints shape)).bits.toInt = shape.length := by
    rw [List.size_toInt _ (by simp [ints]; omega)]; simp [ints]
  simp only [Range.exclusive, hs, List.range_eq_range']
  have := offset_loop shape index h hv hn shape.length 0 (by omega)
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  have e0 : Model.offset [] [] = 0 := rfl
  simp only [List.take_zero, e0, Int.natCast_zero] at this
  rw [show ((shape.length : Int) - (AInt.ofInt 0).bits.toInt).toNat = shape.length by
    rw [h0]; simp, this]
  rfl

/-- So the translated `offset` tells apart the indices inside the box: two
with one offset are the same index. -/
theorem offset_inj (shape a b : _root_.List Nat) (ha : InBox a shape) (hb : InBox b shape)
    (hv : volume shape < 2 ^ 63) (hn : shape.length < 2 ^ 63)
    (h : offset (ints shape) (ints a) = offset (ints shape) (ints b)) : a = b := by
  rw [offset_eq shape a ha hv hn, offset_eq shape b hb hv hn] at h
  have e := congrArg (fun r : M AInt => match r with | .ok v => v.bits.toInt | .error _ => 0) h
  simp only [pure, Except.pure] at e
  rw [AInt.ofInt_toInt (Nat.lt_trans (offset_lt ha) hv),
    AInt.ofInt_toInt (Nat.lt_trans (offset_lt hb) hv)] at e
  exact Model.offset_inj ha hb (by exact_mod_cast e)

end Agentica.Ml.Tensor.ShapeRules.Proofs
