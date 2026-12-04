import Agentica.Ml.Tensor.ShapeRules.Proofs.Broadcast
import Agentica.Model.Slots

/-!
# The translated slot rules are the hand models

The slot rules of ml's `ShapeRules`, as translated, give the hand models of
`Agentica/Model/Slots.lean` when the values fit: slots, positions and sizes
below `2 ^ 63`, a capacity below `2 ^ 62` (`slot_width` doubles below it), and
a cache whose volume fits in an `Int`.
-/

namespace Agentica.Ml.Tensor.ShapeRules.Proofs

theorem ofInt_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : AInt.ofInt a = AInt.ofInt b) : a = b := by
  have := congrArg (·.bits.toInt) h
  simp only [AInt.ofInt_toInt ha, AInt.ofInt_toInt hb] at this
  omega

theorem include?_ints (l : _root_.List Nat) (x : Nat) (hl : ∀ y ∈ l, y < 2 ^ 63)
    (hx : x < 2 ^ 63) :
    List.include? (ints l) (AInt.ofInt x) = decide (x ∈ l) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.include?_iff]
  simp only [ints, _root_.List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← ofInt_inj (hl y hy) hx e]
  · intro h; exact ⟨x, h, rfl⟩

theorem ge_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    AInt.ge (AInt.ofInt a) (AInt.ofInt b) = decide (b ≤ a) := by
  apply Bool.eq_iff_iff.mpr
  simp [AInt.ofInt_toInt ha, AInt.ofInt_toInt hb]

theorem gt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    AInt.gt (AInt.ofInt a) (AInt.ofInt b) = decide (b < a) := by
  apply Bool.eq_iff_iff.mpr
  simp [AInt.ofInt_toInt ha, AInt.ofInt_toInt hb]

theorem lt_zero_ofNat {a : Nat} (ha : a < 2 ^ 63) :
    AInt.lt (AInt.ofInt a) (AInt.ofInt 0) = false := by
  have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
  apply Bool.eq_false_iff.mpr
  simp [AInt.ofInt_toInt ha, h0]

/-- P1 on the translated code: `free_slot` is the model, with -1 for none. -/
theorem free_slot_eq (used : _root_.List Nat) (capacity : Nat) (hu : ∀ s ∈ used, s < 2 ^ 63)
    (hc : capacity < 2 ^ 63) :
    ShapeRules.free_slot (ints used) (AInt.ofInt capacity) =
      pure ((Model.free_slot used capacity).elim (AInt.ofInt (-1)) fun s => AInt.ofInt s) := by
  unfold ShapeRules.free_slot
  rw [Range.exclusive_zero _ hc]
  rw [forIn_find _ (fun x => !List.include? (ints used) x) id]
  · simp only [pure, Except.pure, bind, Except.bind]
    rw [find?_map_congr _ _ _ (fun s => !decide (s ∈ used)) fun j hj => by
      simp only [_root_.List.mem_range] at hj
      rw [include?_ints used j hu (by omega)]]
    unfold Model.free_slot
    cases (_root_.List.range capacity).find? (fun s => !decide (s ∈ used)) with
    | none => rfl
    | some i => rfl
  · intro x _
    split <;> rfl

/-- The loop of the translated `slot_width`, pass by pass. -/
theorem width_forIn {α : Type} (highest capacity : Nat) (hh : highest + 1 < 2 ^ 63)
    (hc : capacity < 2 ^ 62) (l : _root_.List α)
    (f : α → Option AInt × AInt → M (ForInStep (Option AInt × AInt)))
    (hf : ∀ x ∈ l, ∀ w : Nat, w < 2 ^ 63 → f x (none, AInt.ofInt w) =
      pure (if highest + 1 ≤ w ∨ capacity ≤ w then
          .done (some (AInt.ofInt ((min w capacity : Nat) : Int)), AInt.ofInt w)
        else .yield (none, AInt.ofInt ((2 * w : Nat) : Int)))) :
    ∀ w : Nat, w < 2 ^ 63 → ∃ v, forIn l (none, AInt.ofInt w) f =
      pure ((Model.width_loop highest capacity l.length w).map fun (r : Nat) => AInt.ofInt r,
        v) := by
  induction l with
  | nil => intro w _; exact ⟨_, rfl⟩
  | cons x xs ih =>
    intro w hw
    rw [List.forIn_cons, hf x (by simp) w hw]
    by_cases hs : highest + 1 ≤ w ∨ capacity ≤ w
    · simp only [hs, ↓reduceIte, pure, Except.pure, bind, Except.bind, Model.width_loop,
        _root_.List.length_cons]
      exact ⟨_, rfl⟩
    · simp only [hs, ↓reduceIte, pure, Except.pure, bind, Except.bind, Model.width_loop,
        _root_.List.length_cons]
      exact ih (fun y hy => hf y (by simp [hy])) _ (by omega)

/-- The same, followed by a step `k` that reads only the result. -/
theorem width_bind {α β : Type} (highest capacity : Nat) (hh : highest + 1 < 2 ^ 63)
    (hc : capacity < 2 ^ 62) (l : _root_.List α)
    (f : α → Option AInt × AInt → M (ForInStep (Option AInt × AInt)))
    (k : Option AInt × AInt → M β) (hk : ∀ o v v', k (o, v) = k (o, v'))
    (hf : ∀ x ∈ l, ∀ w : Nat, w < 2 ^ 63 → f x (none, AInt.ofInt w) =
      pure (if highest + 1 ≤ w ∨ capacity ≤ w then
          .done (some (AInt.ofInt ((min w capacity : Nat) : Int)), AInt.ofInt w)
        else .yield (none, AInt.ofInt ((2 * w : Nat) : Int)))) :
    forIn l (none, AInt.ofInt ((1 : Nat) : Int)) f >>= k =
      k ((Model.width_loop highest capacity l.length 1).map fun (r : Nat) => AInt.ofInt r,
        AInt.ofInt 0) := by
  obtain ⟨v, hv⟩ := width_forIn highest capacity hh hc l f hf 1 (by decide)
  rw [hv]
  exact hk _ _ _

/-- P2 on the translated code: `slot_width` is the model. -/
theorem slot_width_eq (highest capacity : Nat) (hh : highest + 1 < 2 ^ 63)
    (hc : capacity < 2 ^ 62) :
    ShapeRules.slot_width (AInt.ofInt highest) (AInt.ofInt capacity) =
      pure (AInt.ofInt (Model.slot_width highest capacity)) := by
  unfold ShapeRules.slot_width
  dsimp only
  rw [Range.exclusive_zero _ (by omega), show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl]
  rw [width_bind highest capacity hh hc _ _ _ (fun _ _ _ => rfl)]
  · simp only [_root_.List.length_map, _root_.List.length_range, Model.slot_width]
    cases Model.width_loop highest capacity capacity 1 <;> rfl
  · intro x _ w hw
    rw [AInt.add_ofNat hh]
    simp only [pure, Except.pure, bind, Except.bind]
    rw [ge_ofNat hw hh, ge_ofNat hw (by omega)]
    by_cases hs : highest + 1 ≤ w ∨ capacity ≤ w
    · have hd : (if decide (highest + 1 ≤ w) = true then true
          else decide (capacity ≤ w)) = true := by
        rcases hs with h | h <;> simp [h]
      simp only [hd, ↓reduceIte, hs, gt_ofNat hw (show capacity < 2 ^ 63 by omega)]
      by_cases hg : capacity < w
      · simp [hg, Nat.min_eq_right (Nat.le_of_lt hg)]
      · simp [hg, Nat.min_eq_left (Nat.le_of_not_lt hg)]
    · have hd : (if decide (highest + 1 ≤ w) = true then true
          else decide (capacity ≤ w)) = false := by
        simp only [not_or] at hs; simp [hs.1, hs.2]
      simp only [hd, Bool.false_eq_true, ↓reduceIte, hs]
      rw [show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl,
        AInt.mul_ofNat hw (by decide) (by omega)]
      simp only [pure, Except.pure, Nat.mul_comm]

theorem slot_of_row_eq (r : AInt) : ShapeRules.slot_of_row r = pure r := rfl

theorem slot_write_index_eq (r p : Nat) :
    ShapeRules.slot_write_index (AInt.ofInt r) (AInt.ofInt p) =
      pure (ints (Model.slot_write_index r p)) := rfl

theorem slot_write_axes_eq : ShapeRules.slot_write_axes = pure (ints Model.slot_write_axes) := rfl

theorem slot_prefill_start_eq (s : Nat) :
    ShapeRules.slot_prefill_start (AInt.ofInt s) = pure (ints (Model.slot_prefill_start s)) := rfl

/-- P3 on the translated code: `slot_range` is the model for a slot of the
cache, when every size is positive and the cache fits in an `Int`. -/
theorem slot_range_eq (S kv room d s : Nat) (hs : s < S) (hkv : 0 < kv) (hroom : 0 < room)
    (hd : 0 < d) (hv : S * (kv * room * d) < 2 ^ 63) :
    ShapeRules.slot_range (ints [S, kv, room, d]) (AInt.ofInt s) =
      pure (ints (Model.slot_range [S, kv, room, d] s)) := by
  have h1 : (s + 1) * (kv * room * d) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) hv
  have hV : 1 ≤ kv * room * d := Nat.mul_pos (Nat.mul_pos hkv hroom) hd
  have hVlt : kv * room * d < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le s) hs)) hv
  have hs1 : s + 1 < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hV) h1
  have hsV : s * (kv * room * d) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ s)) h1
  have hkr : kv * room < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hd) hVlt
  have hk : kv < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hroom) hkr
  have hr : room < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hkv) hkr
  have hdd : d < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos hkv hroom)) hVlt
  have hlen : (ints [S, kv, room, d]).length < 2 ^ 63 := by simp [ints]
  unfold ShapeRules.slot_range
  rw [show AInt.ofInt 1 = AInt.ofInt ((1 : Nat) : Int) from rfl,
    show AInt.ofInt 2 = AInt.ofInt ((2 : Nat) : Int) from rfl,
    show AInt.ofInt 3 = AInt.ofInt ((3 : Nat) : Int) from rfl,
    List.at_ofInt _ 1 (by simp [ints]) hlen, List.at_ofInt _ 2 (by simp [ints]) hlen,
    List.at_ofInt _ 3 (by simp [ints]) hlen]
  simp only [ints, _root_.List.getElem_map, _root_.List.getElem_cons_succ,
    _root_.List.getElem_cons_zero, pure, Except.pure, bind, Except.bind]
  rw [AInt.mul_ofNat hk hr hkr]
  simp only [pure, Except.pure]
  rw [AInt.mul_ofNat hkr hdd hVlt]
  simp only [pure, Except.pure]
  rw [AInt.mul_ofNat (by omega) hVlt hsV]
  simp only [pure, Except.pure]
  rw [AInt.add_ofNat hs1]
  simp only [pure, Except.pure]
  rw [AInt.mul_ofNat hs1 hVlt h1]
  rfl

/-- The slots after `seen` are distinct, below `capacity` and not in `seen`. -/
def GoodAfter (capacity : Nat) (seen l : _root_.List Nat) : Prop :=
  l.Nodup ∧ ∀ s ∈ l, s < capacity ∧ s ∉ seen

instance (capacity : Nat) (seen l : _root_.List Nat) : Decidable (GoodAfter capacity seen l) := by
  unfold GoodAfter; infer_instance

/-- The loop of the translated `slots_valid`, followed by a step `k` that reads
only the result. -/
theorem valid_bind {β : Type} (capacity : Nat) (l : _root_.List Nat) (hl : ∀ x ∈ l, x < 2 ^ 63)
    (f : AInt → Option Bool × _root_.List AInt →
      M (ForInStep (Option Bool × _root_.List AInt)))
    (k : Option Bool × _root_.List AInt → M β) (hk : ∀ o v v', k (o, v) = k (o, v'))
    (hf : ∀ x ∈ l, ∀ seen : _root_.List Nat, (∀ y ∈ seen, y < 2 ^ 63) →
      f (AInt.ofInt x) (none, ints seen) =
        pure (if capacity ≤ x ∨ x ∈ seen then .done (some false, ints seen)
          else .yield (none, ints (seen ++ [x])))) :
    ∀ seen : _root_.List Nat, (∀ y ∈ seen, y < 2 ^ 63) →
      forIn (ints l) (none, ints seen) f >>= k =
        k ((if GoodAfter capacity seen l then none else some false), []) := by
  induction l with
  | nil =>
    intro seen _
    have : GoodAfter capacity seen [] := by simp [GoodAfter]
    simp [this, ints, pure, Except.pure, bind, Except.bind]
    exact hk _ _ _
  | cons x xs ih =>
    intro seen hseen
    rw [show ints (x :: xs) = AInt.ofInt x :: ints xs from rfl, List.forIn_cons,
      hf x (by simp) seen hseen]
    by_cases hb : capacity ≤ x ∨ x ∈ seen
    · simp only [hb, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      have : ¬ GoodAfter capacity seen (x :: xs) := by
        intro ⟨_, h⟩
        have := h x (by simp)
        rcases hb with hb | hb
        · omega
        · exact this.2 hb
      simp only [this, ↓reduceIte]
      exact hk _ _ _
    · simp only [hb, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      have e := ih (fun y hy => hl y (by simp [hy])) (fun y hy => hf y (by simp [hy]))
        (seen ++ [x]) (by
          intro y hy
          simp only [_root_.List.mem_append, _root_.List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hseen y hy
          · exact hl y (by simp))
      simp only [bind, Except.bind] at e
      rw [e]
      congr 3
      apply propext
      simp only [GoodAfter, _root_.List.nodup_cons, _root_.List.mem_cons, forall_eq_or_imp,
        _root_.List.mem_append]
      grind

/-- P5's premise on the translated code: `slots_valid` says the slots are
distinct and inside the capacity. -/
theorem slots_valid_eq (slots : _root_.List Nat) (capacity : Nat) (hs : ∀ s ∈ slots, s < 2 ^ 63)
    (hc : capacity < 2 ^ 63) :
    ShapeRules.slots_valid (ints slots) (AInt.ofInt capacity) =
      pure (decide (Model.slots_valid slots capacity)) := by
  unfold ShapeRules.slots_valid
  dsimp only
  rw [show ([] : _root_.List AInt) = ints [] from rfl]
  rw [valid_bind capacity slots hs _ _ (fun _ _ _ => rfl) ?_ [] (by simp)]
  · have : GoodAfter capacity [] slots ↔ Model.slots_valid slots capacity := by
      simp [GoodAfter, Model.slots_valid]
    by_cases h : Model.slots_valid slots capacity
    · simp only [this.mpr h, ↓reduceIte, decide_eq_true h]
    · simp only [mt this.mp h, ↓reduceIte, decide_eq_false h]
  · intro x hx seen hseen
    rw [lt_zero_ofNat (hs x hx), ge_ofNat (hs x hx) hc, include?_ints seen x hseen (hs x hx)]
    by_cases h1 : capacity ≤ x
    · simp [h1]
    · by_cases h2 : x ∈ seen
      · simp [h1, h2]
      · simp [h1, h2, ints, List.append]

/-- A `slots_valid` loop that answers `true` saw only slots that passed its
check. -/
theorem valid_true (P : AInt → Prop)
    (f : AInt → Option Bool × _root_.List AInt →
      M (ForInStep (Option Bool × _root_.List AInt)))
    (k : Option Bool × _root_.List AInt → M Bool)
    (hk : ∀ v, k (some false, v) = pure false)
    (hf : ∀ s seen, f s (none, seen) = pure (.done (some false, seen)) ∨
      (P s ∧ ∃ seen', f s (none, seen) = pure (.yield (none, seen')))) :
    ∀ (xs seen : _root_.List AInt), forIn xs (none, seen) f >>= k = pure true →
      ∀ s ∈ xs, P s := by
  intro xs
  induction xs with
  | nil => intro _ _ s hs; simp at hs
  | cons x xs ih =>
    intro seen h s hs
    rw [List.forIn_cons] at h
    rcases hf x seen with e | ⟨hp, seen', e⟩
    · rw [e] at h
      simp only [pure, Except.pure, bind, Except.bind] at h
      rw [hk] at h
      simp [pure, Except.pure] at h
    · rw [e] at h
      simp only [pure, Except.pure, bind, Except.bind] at h
      simp only [_root_.List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact hp
      · exact ih seen' (by simpa only [bind, Except.bind, pure, Except.pure] using h) s hs

/-- So a list of `Int`s that the translated `slots_valid` accepts is a list of
slots that the model accepts: the premise of P5 for any input. -/
theorem slots_valid_true (xs : _root_.List AInt) (capacity : Nat) (hc : capacity < 2 ^ 63)
    (h : ShapeRules.slots_valid xs (AInt.ofInt capacity) = pure true) :
    ∃ slots, xs = ints slots ∧ Model.slots_valid slots capacity := by
  have hnn : ∀ s ∈ xs, 0 ≤ s.bits.toInt := by
    unfold ShapeRules.slots_valid at h
    dsimp only at h
    refine valid_true (fun s => 0 ≤ s.bits.toInt) _ _ (fun _ => rfl) ?_ xs [] h
    intro s seen
    have h0 : (AInt.ofInt 0).bits.toInt = 0 := by decide
    cases hlt : AInt.lt s (AInt.ofInt 0) <;> cases AInt.ge s (AInt.ofInt capacity) <;>
      cases List.include? seen s <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first
        | exact .inl rfl
        | exact .inl trivial
        | refine .inr ⟨?_, _, rfl⟩
          simp only [Bool.eq_false_iff, ne_eq, AInt.lt_iff, h0] at hlt
          omega
  have e : ∀ l : _root_.List AInt, (∀ s ∈ l, 0 ≤ s.bits.toInt) →
      l = ints (l.map fun s => s.bits.toInt.toNat) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [ints, _root_.List.map_cons, _root_.List.map_map] at ih ⊢
      rw [← (AInt.eq_ofInt_toNat a (hl a (by simp))).2]
      congr 1
      exact ih (fun s hs => hl s (by simp [hs]))
  have hb : ∀ s ∈ xs.map (fun s => s.bits.toInt.toNat), s < 2 ^ 63 := by
    intro s hs
    simp only [_root_.List.mem_map] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    exact (AInt.eq_ofInt_toNat a (hnn a ha)).1
  have hx := e xs hnn
  refine ⟨_, hx, ?_⟩
  rw [hx, slots_valid_eq _ _ hb hc] at h
  simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at h
  exact h

/-- P4 and P7 on the translated code: in a cache `[S, kv, room, d]` with
positive sizes that fits in an `Int`, the element that row `r < S` writes
(`write_element`, `[r, h, p, c]`) or reads, at a position `p < room`, has its
offset inside the translated `slot_range` of slot `r`. -/
theorem access_in_slot_range (S kv room d r h p c : Nat) (hr : r < S) (hh : h < kv)
    (hp : p < room) (hc : c < d) (hv : S * (kv * room * d) < 2 ^ 63) :
    ShapeRules.slot_write_index (AInt.ofInt r) (AInt.ofInt p) = pure (ints [r, p]) ∧
      ∃ o first last : Nat,
        offset (ints [S, kv, room, d]) (ints (Model.write_element r p h c)) =
          pure (AInt.ofInt o) ∧
        ShapeRules.slot_range (ints [S, kv, room, d]) (AInt.ofInt r) = pure (ints [first, last]) ∧
        first ≤ o ∧ o < last := by
  refine ⟨rfl, Model.offset [S, kv, room, d] [r, h, p, c], r * (kv * room * d),
    (r + 1) * (kv * room * d), ?_, ?_, ?_⟩
  · apply offset_eq
    · exact .cons hr (.cons hh (.cons hp (.cons hc .nil)))
    · simpa [Model.volume, Nat.mul_assoc] using hv
    · simp
  · exact slot_range_eq S kv room d r hr (by omega) (by omega) (by omega) hv
  · exact Model.inSlot_offset S kv room d r h p c hh hp hc

end Agentica.Ml.Tensor.ShapeRules.Proofs
