import Agentica.Model.Offset

/-!
# The slot cache of a batch (ml#557)

A hand model, on natural numbers, of the slot rules of ml's `ShapeRules`
(`tensor/src/shape_rules.agc`). A cache is `[S, kv, room, d]`; row `r` of a
batch step is slot `r`, and slot `s` holds the offsets
`[s * kv * room * d, (s + 1) * kv * room * d)`.

- P1 `free_slot_some`, `free_slot_none`, `free_slot_of_length`: the free slot
  is the lowest slot not in use, there is one when fewer than `capacity`
  entries are in use, and there is none exactly when every slot is in use;
- P2 `slot_width_bounds`: a step that holds slot `highest` has a width from
  `highest + 1` to `capacity`;
- P3 `slot_range_cache`, `inSlot_iff_range`, `InSlot.unique`,
  `InSlot.lt_volume`: the slots are disjoint ranges inside the cache;
- P4 `write_inSlot`: a step's write of row `r` (`write_element`, which puts
  `slot_write_index` on `slot_write_axes`) at a position below `room` stays in
  slot `r`;
- P7 `read_inSlot`: so does every read of row `r`.

`Agentica/Ml/Tensor/ShapeRules/Proofs/Slots.lean` ties them to the translated
code.
-/

namespace Agentica.Model

/-- The lowest slot of `0...capacity` that is not in `used`. -/
def free_slot (used : List Nat) (capacity : Nat) : Option Nat :=
  (List.range capacity).find? fun s => !decide (s ∈ used)

theorem free_slot_some {used : List Nat} {capacity s : Nat} (h : free_slot used capacity = some s) :
    s < capacity ∧ s ∉ used ∧ ∀ t < s, t ∈ used := by
  simp only [free_slot, List.find?_range_eq_some, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, by simpa using h1, fun t ht => ?_⟩
  simpa using h3 t ht

theorem free_slot_none (used : List Nat) (capacity : Nat) :
    free_slot used capacity = none ↔ ∀ s < capacity, s ∈ used := by
  simp [free_slot]

/-- With fewer than `capacity` entries in use, some slot is free. -/
theorem free_slot_of_length {used : List Nat} {capacity : Nat} (h : used.length < capacity) :
    ∃ s, free_slot used capacity = some s := by
  cases e : free_slot used capacity with
  | some s => exact ⟨s, rfl⟩
  | none =>
    have hall := (free_slot_none used capacity).mp e
    have := (List.nodup_range (n := capacity)).length_le_of_subset
      (fun s hs => hall s (List.mem_range.mp hs))
    simp at this
    omega

/-- The loop of `slot_width`: `fuel` more passes from `width`, `none` when
they run out. -/
def width_loop (highest capacity : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, width =>
    if highest + 1 ≤ width ∨ capacity ≤ width then some (min width capacity)
    else width_loop highest capacity fuel (2 * width)

/-- The width of a step whose highest slot is `highest`: the smallest power of
2 that holds `highest + 1` slots, at most `capacity`. -/
def slot_width (highest capacity : Nat) : Nat :=
  (width_loop highest capacity capacity 1).getD capacity

/-- A step that holds slot `highest` of `capacity` has room for it, and no more
than `capacity` slots. -/
theorem slot_width_bounds (highest capacity : Nat) (h : highest < capacity) :
    highest + 1 ≤ slot_width highest capacity ∧ slot_width highest capacity ≤ capacity := by
  suffices ∀ fuel width w, width_loop highest capacity fuel width = some w →
      highest + 1 ≤ w ∧ w ≤ capacity by
    unfold slot_width
    cases e : width_loop highest capacity capacity 1 with
    | none => simp; omega
    | some w => exact this _ _ _ e
  intro fuel
  induction fuel with
  | zero => intro _ _ e; simp [width_loop] at e
  | succ f ih =>
    intro width w e
    simp only [width_loop] at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; constructor <;> omega
    · exact ih _ _ e

def slot_of_row (row : Nat) : Nat := row

/-- Where a step writes row `row` at `position`, on the axes `slot_write_axes`. -/
def slot_write_index (row position : Nat) : List Nat := [slot_of_row row, position]

def slot_write_axes : List Nat := [0, 2]

def slot_prefill_start (slot : Nat) : List Nat := [slot, 0, 0, 0]

/-- The offsets `[first, last + 1)` of slot `slot` in a cache of `shape`. -/
def slot_range (shape : List Nat) (slot : Nat) : List Nat :=
  let size := shape.getD 1 0 * shape.getD 2 0 * shape.getD 3 0
  [slot * size, (slot + 1) * size]

/-- Distinct slots, each below `capacity`. -/
def slots_valid (slots : List Nat) (capacity : Nat) : Prop :=
  slots.Nodup ∧ ∀ s ∈ slots, s < capacity

instance (slots : List Nat) (capacity : Nat) : Decidable (slots_valid slots capacity) := by
  unfold slots_valid; infer_instance

/-- Offset `o` is in slot `s` of slots of `size` offsets. -/
def InSlot (size s o : Nat) : Prop := s * size ≤ o ∧ o < (s + 1) * size

theorem slot_range_cache (S kv room d s : Nat) :
    slot_range [S, kv, room, d] s = [s * (kv * room * d), (s + 1) * (kv * room * d)] := rfl

/-- `InSlot` is being between the two ends of `slot_range`. -/
theorem inSlot_iff_range (S kv room d s o : Nat) :
    InSlot (kv * room * d) s o ↔
      (slot_range [S, kv, room, d] s)[0]! ≤ o ∧ o < (slot_range [S, kv, room, d] s)[1]! :=
  Iff.rfl

/-- An offset is in one slot only: the slots are disjoint. -/
theorem InSlot.unique {size s t o : Nat} (hs : InSlot size s o) (ht : InSlot size t o) : s = t := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := ht
  rcases Nat.lt_trichotomy s t with e | e | e
  · have : (s + 1) * size ≤ t * size := Nat.mul_le_mul_right _ e
    omega
  · exact e
  · have : (t + 1) * size ≤ s * size := Nat.mul_le_mul_right _ e
    omega

/-- A slot below `S` is inside the cache. -/
theorem InSlot.lt_volume {S kv room d s o : Nat} (h : InSlot (kv * room * d) s o) (hs : s < S) :
    o < volume [S, kv, room, d] := by
  have : (s + 1) * (kv * room * d) ≤ S * (kv * room * d) := Nat.mul_le_mul_right _ hs
  have e : volume [S, kv, room, d] = S * (kv * room * d) := by
    simp [volume, Nat.mul_assoc]
  rw [e]; exact Nat.lt_of_lt_of_le h.2 this

/-- Element `[s, h, p, c]` of the cache, for `h`, `p` and `c` inside it, is in
slot `s`. -/
theorem inSlot_offset (S kv room d s h p c : Nat) (hh : h < kv) (hp : p < room) (hc : c < d) :
    InSlot (kv * room * d) s (offset [S, kv, room, d] [s, h, p, c]) := by
  have box : InBox [h, p, c] [kv, room, d] := .cons hh (.cons hp (.cons hc .nil))
  have hlt := offset_lt box
  have e : volume [kv, room, d] = kv * room * d := by simp [volume, Nat.mul_assoc]
  rw [offset_cons _ _ _ _ (by simp), e]
  rw [e] at hlt
  constructor
  · omega
  · rw [Nat.succ_mul]; omega

/-- `base` with `vals` put on `axes`, one by one. -/
def at_axes (axes vals base : List Nat) : List Nat :=
  (axes.zip vals).foldl (fun acc p => acc.set p.1 p.2) base

/-- The cache element a step writes for row `r` at `position`, head `h` and
channel `c`: `slot_write_index` on the axes `slot_write_axes`. -/
def write_element (r position h c : Nat) : List Nat :=
  at_axes slot_write_axes (slot_write_index r position) [0, h, 0, c]

theorem write_element_eq (r p h c : Nat) : write_element r p h c = [r, h, p, c] := rfl

/-- P4: at a position below `room`, the element a step writes for row `r`
is in slot `slot_of_row r`. -/
theorem write_inSlot (S kv room d r p h c : Nat) (hh : h < kv) (hp : p < room) (hc : c < d) :
    InSlot (kv * room * d) (slot_of_row r) (offset [S, kv, room, d] (write_element r p h c)) :=
  inSlot_offset S kv room d r h p c hh hp hc

/-- P7: every read of row `r`, at a position below `room`, is in slot
`slot_of_row r`. -/
theorem read_inSlot (S kv room d r h j c : Nat) (hh : h < kv) (hj : j < room) (hc : c < d) :
    InSlot (kv * room * d) (slot_of_row r) (offset [S, kv, room, d] [slot_of_row r, h, j, c]) :=
  inSlot_offset S kv room d r h j c hh hj hc

example : free_slot [0, 2, 1] 4 = some 3 := by decide
example : slot_width 2 8 = 4 := rfl
example : slot_width 5 6 = 6 := rfl

end Agentica.Model
