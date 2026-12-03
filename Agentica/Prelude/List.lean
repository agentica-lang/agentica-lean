import Agentica.Prelude.Int

/-!
# `List`, `List.size` and `List.at`

An Agentica `List[T]` is Lean's `List α`: the VM's list (`agc_list` in
`vm/list.c`, a persistent trie) holds the same items in the same order, and
no builtin modelled here can see more than that. A list literal `[a, b]` is
the Lean literal of the items.

**The size bound.** `List.size` returns `(int64_t)len` (`vm/builtins.c`,
`builtin_list_size`), so the model needs `length < 2^63` for the size to be
the `Int` it should be. As for `Bytes` (`Agentica/Prelude/Bytes.lean`), the
VM has no explicit limit: no allocation that large succeeds, so the program
stops with out of memory first. The theorems take the bound as a hypothesis.

**Names.** The builtins live in the namespace `Agentica.List`, and
translated code calls them by their full names (`Agentica.List.at`). Lean has
its own `List.set` and `List.reverse`; inside `namespace Agentica` this file
writes Lean's own functions with `_root_`.
-/

namespace Agentica

/-- Agentica `List.size` (`builtin_list_size`): the number of items. It never
halts. -/
def List.size {α : Type} (xs : _root_.List α) : AInt := ⟨BitVec.ofNat 64 xs.length⟩

/-- Agentica `List.at(xs, i)` (`vm/builtins.c`, `builtin_list_at` and
`list_index`), also `xs[i]`, which lowers to the `list-get` opcode
(`vm/interp.c`, `agc_op_list_get`). Both follow the same check:
`i < 0 || (uint64_t)i >= len` is `RUNTIME-INDEX-OUT-OF-RANGE`, else the item at
`i`. A negative index does not count from the end. -/
def List.at {α : Type} (xs : _root_.List α) (i : AInt) : M α :=
  if h : i.bits.toInt < 0 ∨ xs.length ≤ i.bits.toNat then .error .indexOutOfRange
  else .ok (xs[i.bits.toNat]'(by omega))

namespace List

/-- Below the size bound, the size is the number of items, as a signed value. -/
theorem size_toInt {α : Type} (xs : _root_.List α) (h : xs.length < 2 ^ 63) :
    (List.size xs).bits.toInt = xs.length :=
  AInt.toInt_ofNat_of_lt h

/-- The index `i` of a list below the size bound, as an `Int`, is `i`. -/
theorem ofInt_toNat {n i : Nat} (hi : i < n) (h : n < 2 ^ 63) :
    (AInt.ofInt i).bits.toNat = i := by
  simp only [AInt.ofInt, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- In range, `xs[i]` is the item at `i`. -/
theorem at_ok {α : Type} (xs : _root_.List α) (i : AInt) (h0 : 0 ≤ i.bits.toInt)
    (h1 : i.bits.toInt < xs.length) :
    ∃ hi : i.bits.toNat < xs.length, List.at xs i = .ok xs[i.bits.toNat] := by
  have := AInt.toInt_eq_toNat_of_nonneg h0
  have hc : ¬ (i.bits.toInt < 0 ∨ xs.length ≤ i.bits.toNat) := by omega
  exact ⟨by omega, by simp only [List.at, hc, ↓reduceDIte]⟩

/-- The item at a natural index `i` below the length (and the size bound). -/
theorem at_ofInt {α : Type} (xs : _root_.List α) (i : Nat) (hi : i < xs.length)
    (h : xs.length < 2 ^ 63) : List.at xs (AInt.ofInt i) = .ok xs[i] := by
  have hn := ofInt_toNat hi h
  have hc : ¬ ((AInt.ofInt i).bits.toInt < 0 ∨ xs.length ≤ (AInt.ofInt i).bits.toNat) := by
    rw [AInt.toInt_eq_toNat_of_nonneg (by
      simp only [AInt.ofInt, BitVec.ofInt_natCast]; rw [AInt.toInt_ofNat_of_lt (by omega)]; omega)]
    omega
  rw [hn] at hc
  simp only [List.at, hn, hc, ↓reduceDIte]

/-- A negative index halts with `RUNTIME-INDEX-OUT-OF-RANGE`. -/
theorem at_neg {α : Type} (xs : _root_.List α) (i : AInt) (h : i.bits.toInt < 0) :
    List.at xs i = .error .indexOutOfRange := by
  simp only [List.at, h, true_or, ↓reduceDIte]

/-- An index at the size or above halts with `RUNTIME-INDEX-OUT-OF-RANGE`. -/
theorem at_ge_size {α : Type} (xs : _root_.List α) (i : AInt) (h : xs.length ≤ i.bits.toInt) :
    List.at xs i = .error .indexOutOfRange := by
  have := AInt.toInt_eq_toNat_of_nonneg (x := i.bits) (by omega)
  have hc : i.bits.toInt < 0 ∨ xs.length ≤ i.bits.toNat := by omega
  simp only [List.at, hc, ↓reduceDIte]

/-- `xs[i]` halts exactly when `i` is outside `0...size`. -/
theorem at_ok_iff {α : Type} (xs : _root_.List α) (i : AInt) :
    (∃ v, List.at xs i = .ok v) ↔ 0 ≤ i.bits.toInt ∧ i.bits.toInt < xs.length := by
  constructor
  · rintro ⟨v, hv⟩
    unfold List.at at hv
    split at hv
    · cases hv
    · have := AInt.toInt_eq_toNat_of_nonneg (x := i.bits)
      have := BitVec.toInt_eq_toNat_cond i.bits
      split at this <;> omega
  · rintro ⟨h0, h1⟩
    obtain ⟨_, h⟩ := at_ok xs i h0 h1
    exact ⟨_, h⟩

/-! The cases, checked by the kernel (`rfl`). -/

example : List.size [AInt.ofInt 1, AInt.ofInt 2] = AInt.ofInt 2 := rfl

example : List.size ([] : _root_.List AInt) = AInt.ofInt 0 := rfl

example : List.at [AInt.ofInt 7, AInt.ofInt 8] (AInt.ofInt 1) = .ok (AInt.ofInt 8) := rfl

example : List.at [AInt.ofInt 7, AInt.ofInt 8] (AInt.ofInt 2) = .error .indexOutOfRange := rfl

example : List.at [AInt.ofInt 7, AInt.ofInt 8] (AInt.ofInt (-1)) = .error .indexOutOfRange := rfl

end List

end Agentica
