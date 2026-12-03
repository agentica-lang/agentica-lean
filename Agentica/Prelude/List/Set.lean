import Agentica.Prelude.List

/-!
# `List.set`

`xs.set(i, x)` (`vm/builtins.c`, `builtin_list_set`, through `agc_list_set`
in `vm/list.c`) returns a new list with `x` at `i` and leaves `xs` as it was.
It checks the index with `list_index`, as `xs[i]` does: `i < 0 ||
(uint64_t)i >= len` halts with `RUNTIME-INDEX-OUT-OF-RANGE`. It never grows
the list.
-/

namespace Agentica

/-- Agentica `List.set(xs, i, x)` (`builtin_list_set`). -/
def List.set {α : Type} (xs : _root_.List α) (i : AInt) (x : α) : M (_root_.List α) :=
  if i.bits.toInt < 0 ∨ xs.length ≤ i.bits.toNat then .error .indexOutOfRange
  else .ok (xs.set i.bits.toNat x)

namespace List

/-- `xs.set(i, x)` halts exactly when `xs[i]` does. -/
theorem set_error_iff {α : Type} (xs : _root_.List α) (i : AInt) (x : α) :
    List.set xs i x = .error .indexOutOfRange ↔ List.at xs i = .error .indexOutOfRange := by
  unfold List.set List.at
  by_cases h : i.bits.toInt < 0 ∨ xs.length ≤ i.bits.toNat <;> simp [h]

/-- At a natural index below the length (and the size bound), `set` puts `x`
at `i`. -/
theorem set_ofInt {α : Type} (xs : _root_.List α) (i : Nat) (x : α) (hi : i < xs.length)
    (h : xs.length < 2 ^ 63) : List.set xs (AInt.ofInt i) x = .ok (xs.set i x) := by
  have hn := ofInt_toNat hi h
  have h0 : 0 ≤ (AInt.ofInt i).bits.toInt := by
    simp only [AInt.ofInt, BitVec.ofInt_natCast]; rw [AInt.toInt_ofNat_of_lt (by omega)]; omega
  have hc : ¬ ((AInt.ofInt i).bits.toInt < 0 ∨ xs.length ≤ (AInt.ofInt i).bits.toNat) := by
    omega
  rw [hn] at hc
  simp only [List.set, hn, hc, ↓reduceIte]

/-- The size does not change. -/
theorem length_after_set {α : Type} (xs ys : _root_.List α) (i : AInt) (x : α)
    (h : List.set xs i x = .ok ys) : ys.length = xs.length := by
  unfold List.set at h
  split at h
  · cases h
  · cases h; exact _root_.List.length_set

/-- Reading back the index that was set gives `x`. -/
theorem at_set_self {α : Type} (xs ys : _root_.List α) (i : AInt) (x : α)
    (h : List.set xs i x = .ok ys) : List.at ys i = .ok x := by
  unfold List.set at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have hc' : ¬ (i.bits.toInt < 0 ∨ (xs.set i.bits.toNat x).length ≤ i.bits.toNat) := by
      rw [_root_.List.length_set]; exact hc
    simp only [List.at, hc', ↓reduceDIte, _root_.List.getElem_set_self]

/-- Every other index keeps its item. -/
theorem at_set_ne {α : Type} (xs ys : _root_.List α) (i j : AInt) (x : α)
    (h : List.set xs i x = .ok ys) (hne : i ≠ j) : List.at ys j = List.at xs j := by
  unfold List.set at h
  split at h
  · cases h
  · cases h
    have hlen := _root_.List.length_set (as := xs) (i := i.bits.toNat) (a := x)
    have hb : i.bits.toNat ≠ j.bits.toNat := fun e => hne (by
      cases i; cases j; simp only [AInt.mk.injEq]; exact BitVec.eq_of_toNat_eq e)
    by_cases hj : j.bits.toInt < 0 ∨ xs.length ≤ j.bits.toNat
    · have hj' : j.bits.toInt < 0 ∨ (xs.set i.bits.toNat x).length ≤ j.bits.toNat := by
        rw [hlen]; exact hj
      simp only [List.at, hj, hj', ↓reduceDIte]
    · have hj' : ¬ (j.bits.toInt < 0 ∨ (xs.set i.bits.toNat x).length ≤ j.bits.toNat) := by
        rw [hlen]; exact hj
      simp only [List.at, hj, hj', ↓reduceDIte, _root_.List.getElem_set_ne hb]

example : List.set [AInt.ofInt 1, AInt.ofInt 2] (AInt.ofInt 0) (AInt.ofInt 9) =
    .ok [AInt.ofInt 9, AInt.ofInt 2] := rfl

example : List.set [AInt.ofInt 1, AInt.ofInt 2] (AInt.ofInt 2) (AInt.ofInt 9) =
    .error .indexOutOfRange := rfl

end List

end Agentica
