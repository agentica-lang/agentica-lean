import Agentica.Ml.Tensor.ShapeRules.Proofs.Offset
import Agentica.Model.Broadcast

/-!
# The translated broadcast rules are the hand models

`broadcast_dims` and `broadcast_mismatch` of ml's `ShapeRules`, as translated,
give the hand models of `Agentica/Model/Broadcast.lean` when `from` has at
most the rank of `to` (ml checks it first) and the ranks and sizes fit in an
`Int`. So `check_broadcast` accepts exactly the shapes that `Fits`.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

/-- A loop that adds one value per pass gives the list of those values. -/
theorem forIn_push {α : Type} (l : _root_.List α) (init : _root_.List AInt)
    (f : α → _root_.List AInt → M (ForInStep (_root_.List AInt))) (g : α → AInt)
    (hf : ∀ x ∈ l, ∀ acc, f x acc = pure (.yield (acc ++ [g x]))) :
    forIn l init f = pure (init ++ l.map g) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons, hf x (by simp) init]
    simp only [pure, Except.pure, bind, Except.bind]
    rw [ih _ (fun y hy acc => hf y (by simp [hy]) acc)]
    simp; rfl

/-- A loop that stops at the first value that `p` holds for, with that value,
gives `find?`. -/
theorem forIn_find {α : Type} (l : _root_.List α) (p : α → Bool) (g : α → AInt)
    (f : α → Option AInt × Unit → M (ForInStep (Option AInt × Unit)))
    (hf : ∀ x ∈ l, f x (none, ()) =
      pure (if p x then .done (some (g x), ()) else .yield (none, ()))) :
    forIn l (none, ()) f = pure ((l.find? p).map g, ()) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, hf x (by simp)]
    by_cases hp : p x = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      rw [ih (fun y hy => hf y (by simp [hy]))]
      simp [hp]; rfl

theorem find?_map_congr {α β : Type} (l : _root_.List α) (f : α → β) (p : β → Bool)
    (q : α → Bool)
    (h : ∀ x ∈ l, p (f x) = q x) : (l.map f).find? p = (l.find? q).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, h x (by simp)]
    cases q x
    · exact ih fun y hy => h y (by simp [hy])
    · rfl

theorem ne_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    AInt.ne (AInt.ofInt a) (AInt.ofInt b) = (a != b) := by
  have ea := AInt.ofInt_toInt ha
  have eb := AInt.ofInt_toInt hb
  by_cases h : a = b
  · subst h; simp [AInt.ne]
  · have : AInt.ofInt a ≠ AInt.ofInt b := fun e => h (by
      have := congrArg (fun x : AInt => x.bits.toInt) e
      simp only [ea, eb] at this; exact_mod_cast this)
    simp [AInt.ne, this, h]

theorem range_zero (n : Nat) (hn : n < 2 ^ 63) :
    Range.exclusive (AInt.ofInt 0) (AInt.ofInt n) =
      (_root_.List.range n).map fun (j : Nat) => AInt.ofInt j := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  simp only [Range.exclusive, h0, AInt.ofInt_toInt hn, Int.sub_zero, Int.toNat_natCast,
    Int.zero_add]

/-- The translated `broadcast_dims` is the model when `from_rank ≤ to_rank`
and both fit in an `Int`. -/
theorem broadcast_dims_eq (f t : Nat) (hft : f ≤ t) (ht : t < 2 ^ 63) :
    ShapeRules.broadcast_dims (AInt.ofInt f) (AInt.ofInt t) =
      pure (ints (Model.broadcast_dims f t)) := by
  unfold ShapeRules.broadcast_dims
  rw [range_zero f (by omega)]
  dsimp only
  rw [forIn_push _ _ _ (fun x => AInt.ofInt ((t - f : Nat) + x.bits.toInt.toNat : Nat))]
  · simp [ints, Model.broadcast_dims, pure, Except.pure, bind, Except.bind]
    intro a ha
    rw [AInt.ofInt_toInt (show a < 2 ^ 63 by omega)]
    simp
  · intro x hx acc
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [AInt.sub_ofNat ht hft]
    simp only [pure, Except.pure, bind, Except.bind]
    rw [AInt.add_ofNat (by omega)]
    simp only [pure, Except.pure, AInt.ofInt_toInt (show j < 2 ^ 63 by omega), Int.toNat_natCast]
    rfl

theorem size_ints (l : _root_.List Nat) : List.size (ints l) = AInt.ofInt l.length := by
  simp [List.size, AInt.ofInt, ints]

/-- The translated `broadcast_mismatch` is the model, with -1 for no mismatch,
when `src` has at most the rank of `dst` and every size fits in an `Int`. -/
theorem broadcast_mismatch_eq (src dst : _root_.List Nat) (hl : src.length ≤ dst.length)
    (hn : dst.length < 2 ^ 63) (hs : ∀ x ∈ src, x < 2 ^ 63) (hd : ∀ x ∈ dst, x < 2 ^ 63) :
    ShapeRules.broadcast_mismatch (ints src) (ints dst) =
      pure ((Model.broadcast_mismatch src dst).elim (AInt.ofInt (-1)) fun i => AInt.ofInt i) := by
  unfold ShapeRules.broadcast_mismatch
  rw [size_ints, size_ints, AInt.sub_ofNat hn hl]
  simp only [pure, Except.pure, bind, Except.bind]
  rw [range_zero _ (by omega)]
  rw [forIn_find _ (fun x => Model.bad src dst x.bits.toInt.toNat) id]
  · simp only [pure, Except.pure]
    rw [find?_map_congr _ _ _ (Model.bad src dst) fun j hj => by
      simp only [List.mem_range] at hj
      rw [AInt.ofInt_toInt (show j < 2 ^ 63 by omega), Int.toNat_natCast]]
    cases hm : (_root_.List.range src.length).find? (Model.bad src dst) with
    | none => simp [Model.broadcast_mismatch, hm]; rfl
    | some i => simp [Model.broadcast_mismatch, hm]
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hsl : (ints src).length < 2 ^ 63 := by simp [ints]; omega
    have hdl : (ints dst).length < 2 ^ 63 := by simp [ints]; omega
    have hk : dst.length - src.length + j < dst.length := by omega
    have hsj : src[j] < 2 ^ 63 := hs _ (List.getElem_mem hj)
    have hdk : dst[dst.length - src.length + j] < 2 ^ 63 := hd _ (List.getElem_mem hk)
    rw [List.at_ofInt (ints src) j (by simp [ints]; omega) hsl, AInt.add_ofNat (by omega)]
    simp only [pure, Except.pure, ints, List.getElem_map]
    rw [List.at_ofInt _ _ (by simp; omega) (by simpa [ints] using hdl)]
    simp only [List.getElem_map, ne_ofNat hsj hdk, AInt.ofInt_toInt (show j < 2 ^ 63 by omega),
      Int.toNat_natCast, id, Model.bad, Model.lead, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hk, Option.getD_some]
    have e1 : AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) := rfl
    rw [e1, ne_ofNat hsj (by decide)]
    by_cases h1 : src[j] = dst[dst.length - src.length + j] <;> by_cases h2 : src[j] = 1 <;>
      simp [h1, h2]

/-- So the translated `broadcast_mismatch` gives -1, which `check_broadcast`
accepts, exactly when `src` broadcasts to `dst`. -/
theorem broadcast_mismatch_fits (src dst : _root_.List Nat) (hl : src.length ≤ dst.length)
    (hn : dst.length < 2 ^ 63) (hs : ∀ x ∈ src, x < 2 ^ 63) (hd : ∀ x ∈ dst, x < 2 ^ 63) :
    ShapeRules.broadcast_mismatch (ints src) (ints dst) = pure (AInt.ofInt (-1)) ↔
      Model.Fits src dst := by
  rw [broadcast_mismatch_eq src dst hl hn hs hd, ← Model.broadcast_mismatch_none src dst hl]
  cases hm : Model.broadcast_mismatch src dst with
  | none => simp
  | some i =>
    have hi := (Model.broadcast_mismatch_some src dst i hm).1
    have e := AInt.ofInt_toInt (show i < 2 ^ 63 by omega)
    simp only [Option.elim_some, reduceCtorEq, iff_false]
    intro h
    have := congrArg (fun r : M AInt => match r with | .ok v => v.bits.toInt | .error _ => 0) h
    simp only [pure, Except.pure, e] at this
    have : (AInt.ofInt (-1)).bits.toInt = -1 := by decide
    omega

end Agentica.Ml.Tensor.ShapeRules.Proofs
