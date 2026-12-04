import Agentica.Model.Slots

/-!
# The writes of the slot cache change only their own slot (ml#557)

Hand models of the two StableHLO ops that write the slot cache, on a cache
given by its row-major values `Nat → α`:

- `scatter_writes`: `scatter` with one value per index, as a decode step
  writes the new key or value of each row;
- `dus_writes`: `dynamic_update_slice`, as a prefill writes a prompt into a
  slot, with the spec's clamping of the start (for starts ≥ 0: the model takes
  `Nat` starts, so the clamp at 0 never applies).

Both write some offsets and keep the rest (`apply_writes`). They are written
from the spec, so they are trusted like the prelude (README.md).

- P5 `step_offset_inj`, `step_sets`, `step_keeps`, `step_keeps_other_slots`:
  with valid slots and positions below `room`, a step's writes land on
  distinct offsets, each gets its row's value, and every other offset keeps
  its value;
- P6 `prefill_hit_iff`, `prefill_sets`, `prefill_keeps_other_slots`: a prefill
  `[1, kv, L, d]` at `slot_prefill_start s` with `L ≤ room` changes exactly the
  offsets `[s, h, i < L, c]`, all in slot `s`;
- P8 `own_read`: after a sequence's prefill of `L` positions, and any ops
  that either leave its slot alone (`prefill_other_none`, `step_other_none`)
  or are valid steps where its row writes a new position, every position of
  its slot it wrote holds what it wrote there. In ml positions grow by one, so
  these are the positions the mask lets the row read, and a reused slot never
  shows another sequence's data.
-/

namespace Agentica.Model

private theorem getD_lt (l : List Nat) {i : Nat} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The cache after writes: `f o` is the new value at `o`, `none` keeps it. -/
def apply_writes {α : Type} (f : Nat → Option α) (cache : Nat → α) : Nat → α :=
  fun o => (f o).getD (cache o)

/-- `idx` is inside the box of `shape`. -/
def in_box (idx shape : List Nat) : Bool :=
  idx.length == shape.length && (idx.zip shape).all fun p => p.1 < p.2

theorem in_box_of {idx shape : List Nat} (h : InBox idx shape) : in_box idx shape = true := by
  induction h with
  | nil => rfl
  | cons hi _ ih =>
    simp only [in_box, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ih ⊢
    simp only [List.length_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
      decide_eq_true_eq]
    exact ⟨by omega, hi, fun x hx => by simpa using ih.2 x hx⟩

/-- `scatter` of `(index, value)` pairs into a cache of `shape`, with an update
computation that returns the new value (a plain set). As in the spec, an index
outside the shape writes nothing. The spec leaves the result of two writes to
one offset to the backend; this model takes the first, and P5 shows a step
never has two. -/
def scatter_writes {α : Type} (shape : List Nat) (writes : List (List Nat × α)) :
    Nat → Option α :=
  fun o => (writes.find? fun w => in_box w.1 shape && offset shape w.1 == o).map (·.2)

/-- The writes of a decode step into a cache `[S, kv, room, d]`: the `i`-th
row writes `upd i h c` into slot `rows[i]` at position `ps i`, at its
`write_element` (in ml row `r` is slot `r`, so `rows = [0, ..., W)`). -/
def step_writes {α : Type} (kv d : Nat) (rows : List Nat) (ps : Nat → Nat)
    (upd : Nat → Nat → Nat → α) : List (List Nat × α) :=
  (List.range rows.length).flatMap fun i => (List.range kv).flatMap fun h =>
    (List.range d).map fun c => (write_element (rows.getD i 0) (ps i) h c, upd i h c)

theorem mem_step_writes {α : Type} {kv d : Nat} {rows : List Nat} {ps : Nat → Nat}
    {upd : Nat → Nat → Nat → α} {w : List Nat × α} :
    w ∈ step_writes kv d rows ps upd ↔ ∃ i < rows.length, ∃ h < kv, ∃ c < d,
      w = (write_element (rows.getD i 0) (ps i) h c, upd i h c) := by
  simp only [step_writes, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, h, hh, c, hc, rfl⟩; exact ⟨i, hi, h, hh, c, hc, rfl⟩
  · rintro ⟨i, hi, h, hh, c, hc, rfl⟩; exact ⟨i, hi, h, hh, c, hc, rfl⟩

/-- P5: with distinct rows and positions below `room`, two writes of a step on
one offset are the same write. -/
theorem step_offset_inj {S kv room d : Nat} {rows : List Nat} {ps : Nat → Nat}
    (hv : slots_valid rows S) (hp : ∀ i < rows.length, ps i < room)
    {i i' h h' c c' : Nat} (hi : i < rows.length) (hi' : i' < rows.length)
    (hh : h < kv) (hh' : h' < kv) (hc : c < d) (hc' : c' < d)
    (e : offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c) =
      offset [S, kv, room, d] (write_element (rows.getD i' 0) (ps i') h' c')) :
    i = i' ∧ h = h' ∧ c = c' := by
  have hS : ∀ j < rows.length, rows.getD j 0 < S := fun j hj => by
    rw [getD_lt _ hj]; exact hv.2 _ (List.getElem_mem hj)
  rw [write_element_eq, write_element_eq] at e
  have box : ∀ j < rows.length, ∀ g < kv, ∀ b < d,
      InBox [rows.getD j 0, g, ps j, b] [S, kv, room, d] := fun j hj g hg b hb =>
    .cons (hS j hj) (.cons hg (.cons (hp j hj) (.cons hb .nil)))
  have := offset_inj (box i hi h hh c hc) (box i' hi' h' hh' c' hc') e
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨er, rfl, -, rfl⟩ := this
  refine ⟨?_, rfl, rfl⟩
  rw [getD_lt _ hi, getD_lt _ hi'] at er
  exact (List.Nodup.getElem_inj hv.1).mp er

theorem step_hit {α : Type} {S kv room d : Nat} {rows : List Nat} {ps : Nat → Nat}
    (upd : Nat → Nat → Nat → α) (hv : slots_valid rows S)
    (hp : ∀ i < rows.length, ps i < room)
    {i h c : Nat} (hi : i < rows.length) (hh : h < kv) (hc : c < d) :
    scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd)
      (offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) =
        some (upd i h c) := by
  have hr : rows.getD i 0 < S := by rw [getD_lt _ hi]; exact hv.2 _ (List.getElem_mem hi)
  have box : InBox (write_element (rows.getD i 0) (ps i) h c) [S, kv, room, d] := by
    rw [write_element_eq]; exact .cons hr (.cons hh (.cons (hp i hi) (.cons hc .nil)))
  unfold scatter_writes
  cases e : (step_writes kv d rows ps upd).find?
      (fun w => in_box w.1 [S, kv, room, d] && offset [S, kv, room, d] w.1 ==
        offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) with
  | none =>
    rw [List.find?_eq_none] at e
    have ht : (in_box (write_element (rows.getD i 0) (ps i) h c) [S, kv, room, d] &&
        offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c) ==
          offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) = true := by
      rw [in_box_of box]; simp
    exact absurd ht (e _ (mem_step_writes.mpr ⟨i, hi, h, hh, c, hc, rfl⟩))
  | some w =>
    have hw := List.mem_of_find?_eq_some e
    have hp' := List.find?_some e
    obtain ⟨i', hi', h', hh', c', hc', rfl⟩ := mem_step_writes.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := step_offset_inj hv hp hi' hi hh' hh hc' hc hp'.2
    rfl

/-- P5: each write of a step lands with its row's value. -/
theorem step_sets {α : Type} {S kv room d : Nat} {rows : List Nat} {ps : Nat → Nat}
    (upd : Nat → Nat → Nat → α) (cache : Nat → α)
    (hv : slots_valid rows S) (hp : ∀ i < rows.length, ps i < room)
    {i h c : Nat} (hi : i < rows.length) (hh : h < kv) (hc : c < d) :
    apply_writes (scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd)) cache
      (offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) = upd i h c := by
  unfold apply_writes
  rw [step_hit upd hv hp hi hh hc]
  rfl

/-- P5: every offset that no write of the step names keeps its value. -/
theorem step_keeps {α : Type} {S kv room d : Nat} {rows : List Nat} {ps : Nat → Nat}
    (upd : Nat → Nat → Nat → α) (cache : Nat → α) (o : Nat)
    (ho : ∀ i < rows.length, ∀ h < kv, ∀ c < d,
      o ≠ offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) :
    apply_writes (scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd)) cache o =
      cache o := by
  unfold apply_writes scatter_writes
  rw [(List.find?_eq_none).mpr]
  · rfl
  · intro w hw
    obtain ⟨i, hi, h, hh, c, hc, rfl⟩ := mem_step_writes.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro _ e
    exact ho i hi h hh c hc e.symm

/-- P5: so the slots of other rows, and every offset outside the step's slots,
keep their values. -/
theorem step_keeps_other_slots {α : Type} {S kv room d : Nat} {rows : List Nat}
    {ps : Nat → Nat} (upd : Nat → Nat → Nat → α) (cache : Nat → α)
    (hp : ∀ i < rows.length, ps i < room) (o : Nat)
    (ho : ∀ r ∈ rows, ¬ InSlot (kv * room * d) r o) :
    apply_writes (scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd)) cache o =
      cache o := by
  apply step_keeps
  intro i hi h hh c hc e
  apply ho (rows.getD i 0) (by rw [getD_lt _ hi]; exact List.getElem_mem hi)
  rw [e]
  exact write_inSlot S kv room d _ _ h c hh (hp i hi) hc

/-- The start of `dynamic_update_slice` after the spec's clamping, so that an
update of `size` fits in `shape`. Starts are `Nat`, so only the upper clamp
applies. -/
def clamp_start (shape start size : List Nat) : List Nat :=
  (List.range shape.length).map fun k => min (start.getD k 0) (shape.getD k 0 - size.getD k 0)

/-- `idx` is in the window of `size` from `start`. -/
def in_window (idx start size : List Nat) : Bool :=
  (List.range idx.length).all fun k =>
    start.getD k 0 ≤ idx.getD k 0 && idx.getD k 0 < start.getD k 0 + size.getD k 0

/-- `dynamic_update_slice` of the update `u` (by its index) of `size` at
`start` into a cache of `shape`. -/
def dus_writes {α : Type} (shape start size : List Nat) (u : List Nat → α) :
    Nat → Option α :=
  fun o =>
    let idx := unoffset shape o
    let first := clamp_start shape start size
    if o < volume shape ∧ in_window idx first size = true then
      some (u (List.zipWith (· - ·) idx first))
    else none

/-- The prefill of a prompt `[1, kv, L, d]` into slot `s`. -/
def prefill_writes {α : Type} (S kv room d L s : Nat) (u : List Nat → α) : Nat → Option α :=
  dus_writes [S, kv, room, d] (slot_prefill_start s) [1, kv, L, d] u

theorem clamp_prefill (S kv room d L s : Nat) (hs : s < S) :
    clamp_start [S, kv, room, d] (slot_prefill_start s) [1, kv, L, d] = [s, 0, 0, 0] := by
  show [min s (S - 1), min 0 (kv - kv), min 0 (room - L), min 0 (d - d)] = _
  simp only [Nat.zero_min, List.cons.injEq, and_true]
  omega

theorem in_window_4 (a b c e s kv L d : Nat) :
    in_window [a, b, c, e] [s, 0, 0, 0] [1, kv, L, d] = true ↔
      s ≤ a ∧ a < s + 1 ∧ b < kv ∧ c < L ∧ e < d := by
  unfold in_window
  rw [show List.range [a, b, c, e].length = [0, 1, 2, 3] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.zero_le, true_and, Nat.zero_add]
  omega

/-- P6: a prefill writes exactly the offsets `[s, h, i, c]` with `i < L`. -/
theorem prefill_hit_iff {α : Type} (S kv room d L s : Nat) (u : List Nat → α) (hs : s < S)
    (hL : L ≤ room) (o : Nat) :
    (prefill_writes S kv room d L s u o).isSome ↔
      ∃ h < kv, ∃ i < L, ∃ c < d, o = offset [S, kv, room, d] [s, h, i, c] := by
  unfold prefill_writes dus_writes
  rw [clamp_prefill S kv room d L s hs]
  dsimp only
  constructor
  · intro hsome
    split at hsome
    · rename_i hw
      obtain ⟨ho, hwin⟩ := hw
      have box := unoffset_inBox _ _ ho
      have e := offset_unoffset _ _ ho
      generalize unoffset [S, kv, room, d] o = idx at box e hwin
      rcases box with _ | ⟨ha, box⟩
      rcases box with _ | ⟨hb, box⟩
      rcases box with _ | ⟨hc', box⟩
      rcases box with _ | ⟨he, box⟩
      cases box
      obtain ⟨h0, h0', -, h2, -⟩ := (in_window_4 ..).mp hwin
      refine ⟨_, hb, _, h2, _, he, ?_⟩
      rw [← e]
      congr 2
      omega
    · simp at hsome
  · rintro ⟨h, hh, i, hi, c, hc, rfl⟩
    have box : InBox [s, h, i, c] [S, kv, room, d] :=
      .cons hs (.cons hh (.cons (by omega) (.cons hc .nil)))
    have hw := (in_window_4 ..).mpr ⟨Nat.le_refl s, by omega, hh, hi, hc⟩
    rw [unoffset_offset box, ite_eq_left_of_eq_true _ _ (eq_true ⟨offset_lt box, hw⟩)]
    rfl

theorem prefill_hit {α : Type} (S kv room d L s : Nat) (u : List Nat → α) (hs : s < S)
    (hL : L ≤ room) {h i c : Nat} (hh : h < kv) (hi : i < L) (hc : c < d) :
    prefill_writes S kv room d L s u (offset [S, kv, room, d] [s, h, i, c]) =
      some (u [0, h, i, c]) := by
  have box : InBox [s, h, i, c] [S, kv, room, d] :=
    .cons hs (.cons hh (.cons (by omega) (.cons hc .nil)))
  unfold prefill_writes dus_writes
  dsimp only
  rw [clamp_prefill S kv room d L s hs, unoffset_offset box,
    ite_eq_left_of_eq_true _ _
      (eq_true ⟨offset_lt box, (in_window_4 ..).mpr ⟨Nat.le_refl s, by omega, hh, hi, hc⟩⟩)]
  simp

/-- P6: each written offset gets its element of the prompt. -/
theorem prefill_sets {α : Type} (S kv room d L s : Nat) (u : List Nat → α) (cache : Nat → α)
    (hs : s < S) (hL : L ≤ room) {h i c : Nat} (hh : h < kv) (hi : i < L) (hc : c < d) :
    apply_writes (prefill_writes S kv room d L s u) cache (offset [S, kv, room, d] [s, h, i, c]) =
      u [0, h, i, c] := by
  have box : InBox [s, h, i, c] [S, kv, room, d] :=
    .cons hs (.cons hh (.cons (by omega) (.cons hc .nil)))
  unfold apply_writes prefill_writes dus_writes
  dsimp only
  rw [clamp_prefill S kv room d L s hs, unoffset_offset box,
    ite_eq_left_of_eq_true _ _
      (eq_true ⟨offset_lt box, (in_window_4 ..).mpr ⟨Nat.le_refl s, by omega, hh, hi, hc⟩⟩)]
  simp

/-- P6: every offset outside slot `s` keeps its value. -/
theorem prefill_keeps_other_slots {α : Type} (S kv room d L s : Nat) (u : List Nat → α)
    (cache : Nat → α) (hs : s < S) (hL : L ≤ room) (o : Nat)
    (ho : ¬ InSlot (kv * room * d) s o) :
    apply_writes (prefill_writes S kv room d L s u) cache o = cache o := by
  unfold apply_writes
  cases e : prefill_writes S kv room d L s u o with
  | none => rfl
  | some v =>
    obtain ⟨h, hh, i, hi, c, hc, ho'⟩ :=
      (prefill_hit_iff S kv room d L s u hs hL _).mp (by rw [e]; rfl)
    rw [ho'] at ho
    exact absurd (inSlot_offset S kv room d s h i c hh (by omega) hc) ho

/-- The cache after a list of writes, in order. -/
def run_writes {α : Type} (ops : List (Nat → Option α)) (cache : Nat → α) : Nat → α :=
  ops.foldl (fun c f => apply_writes f c) cache

/-- Writes that miss an offset keep its value. -/
theorem run_miss {α : Type} (fs : List (Nat → Option α)) (o : Nat)
    (h : ∀ g ∈ fs, g o = none)
    (c : Nat → α) : fs.foldl (fun c f => apply_writes f c) c o = c o := by
  induction fs generalizing c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun g' hg' => h g' (by simp [hg']))]
    unfold apply_writes
    rw [h g (by simp)]
    rfl

/-- A step writes nothing at position `j` of slot `s` when none of its rows
of slot `s` writes position `j`. -/
theorem step_miss {α : Type} {S kv room d : Nat} {rows : List Nat} {ps : Nat → Nat}
    (upd : Nat → Nat → Nat → α) (hv : slots_valid rows S)
    (hp : ∀ i < rows.length, ps i < room)
    {s h j c : Nat} (hs : s < S) (hh : h < kv) (hj : j < room) (hc : c < d)
    (hown : ∀ i < rows.length, rows.getD i 0 = s → ps i ≠ j) :
    scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd)
      (offset [S, kv, room, d] [s, h, j, c]) = none := by
  unfold scatter_writes
  rw [(List.find?_eq_none).mpr]
  · rfl
  · intro w hw
    obtain ⟨i, hi, h', hh', c', hc', rfl⟩ := mem_step_writes.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq, write_element_eq, not_and]
    intro _ e
    have hr : rows.getD i 0 < S := by rw [getD_lt _ hi]; exact hv.2 _ (List.getElem_mem hi)
    have := offset_inj (.cons hr (.cons hh' (.cons (hp i hi) (.cons hc' .nil))))
      (.cons hs (.cons hh (.cons hj (.cons hc .nil)))) e
    simp only [List.cons.injEq, and_true] at this
    exact hown i hi this.1 this.2.2.1

/-- The last write that names an offset gives its value. -/
theorem run_last {α : Type} (ops : List (Nat → Option α)) (o m : Nat) (hm : m < ops.length)
    {v : α} (hv : ops[m] o = some v)
    (hafter : ∀ m' (h' : m' < ops.length), m < m' → ops[m'] o = none)
    (c : Nat → α) : run_writes ops c o = v := by
  unfold run_writes
  rw [← List.take_append_drop m ops, List.drop_eq_getElem_cons hm, List.foldl_append,
    List.foldl_cons, run_miss]
  · unfold apply_writes; rw [hv]; rfl
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [List.getElem_drop]
    exact hafter _ _ (by omega)

/-- A prefill of another slot writes nothing in slot `s`: it meets `own_read`'s
`hother`. -/
theorem prefill_other_none {α : Type} (S kv room d L t s : Nat) (u : List Nat → α) (ht : t < S)
    (hL : L ≤ room) (hts : t ≠ s) (o : Nat) (ho : InSlot (kv * room * d) s o) :
    prefill_writes S kv room d L t u o = none := by
  cases e : prefill_writes S kv room d L t u o with
  | none => rfl
  | some v =>
    obtain ⟨h, hh, i, hi, c, hc, ho'⟩ :=
      (prefill_hit_iff S kv room d L t u ht hL _).mp (by rw [e]; rfl)
    rw [ho'] at ho
    exact absurd (InSlot.unique (inSlot_offset S kv room d t h i c hh (by omega) hc) ho) hts

/-- A step none of whose rows is slot `s` writes nothing in slot `s`. -/
theorem step_other_none {α : Type} {S kv room d s : Nat} {rows : List Nat} {ps : Nat → Nat}
    (upd : Nat → Nat → Nat → α) (hp : ∀ i < rows.length, ps i < room) (hs : s ∉ rows)
    (o : Nat) (ho : InSlot (kv * room * d) s o) :
    scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd) o = none := by
  unfold scatter_writes
  rw [(List.find?_eq_none).mpr]
  · rfl
  · intro w hw
    obtain ⟨i, hi, h, hh, c, hc, rfl⟩ := mem_step_writes.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro _ e
    rw [← e] at ho
    have := InSlot.unique (write_inSlot S kv room d _ _ h c hh (hp i hi) hc) ho
    rw [slot_of_row, getD_lt _ hi] at this
    exact hs (this ▸ List.getElem_mem hi)

/-- P8: a sequence takes slot `s` and writes a prompt of `L` positions
(`ops[0]`). Then any ops run: each one either writes nothing in slot `s` (for
example a prefill of another slot), or is a valid step (`isStep m`) where the
sequence's row `own m`, of slot `s`, writes position `pos m ≥ L`, each position
once. Then the value at position `j` of the slot, for `j < L` or the position
of one of its steps (in ml positions grow by one, `L, L + 1, ...`, so these
are the positions `0..p` the mask shows at position `p`), is what this
sequence wrote there: its prompt, or its own update of that step. A reused slot
never shows another sequence's data. -/
theorem own_read {α : Type} (S kv room d L s : Nat) (u : List Nat → α) (hs : s < S)
    (hL : L ≤ room) (ops : List (Nat → Option α)) (h0 : 0 < ops.length)
    (hpre : ops[0] = prefill_writes S kv room d L s u)
    (isStep : Nat → Prop) (rows : Nat → List Nat) (ps : Nat → Nat → Nat)
    (upd : Nat → Nat → Nat → Nat → α) (own pos : Nat → Nat)
    (hother : ∀ m (hm : m < ops.length), 0 < m → ¬ isStep m →
      ∀ o, InSlot (kv * room * d) s o → ops[m] o = none)
    (hstep : ∀ m (hm : m < ops.length), 0 < m → isStep m →
      ops[m] = scatter_writes [S, kv, room, d] (step_writes kv d (rows m) (ps m) (upd m)) ∧
      slots_valid (rows m) S ∧ (∀ i < (rows m).length, ps m i < room) ∧
      own m < (rows m).length ∧ (rows m).getD (own m) 0 = s ∧ ps m (own m) = pos m ∧
      L ≤ pos m)
    (hpos : ∀ m m', isStep m → isStep m' → pos m = pos m' → m = m')
    {h j c : Nat} (hh : h < kv) (hj : j < room) (hc : c < d) (c0 : Nat → α) :
    (j < L → run_writes ops c0 (offset [S, kv, room, d] [s, h, j, c]) = u [0, h, j, c]) ∧
      ∀ m (_ : m < ops.length), 0 < m → isStep m → pos m = j →
        run_writes ops c0 (offset [S, kv, room, d] [s, h, j, c]) = upd m (own m) h c := by
  have inS : InSlot (kv * room * d) s (offset [S, kv, room, d] [s, h, j, c]) :=
    inSlot_offset S kv room d s h j c hh hj hc
  -- An op after the prefill misses position `j` unless it is the step that writes `j`.
  have miss : ∀ m (hm : m < ops.length), 0 < m → ¬ (isStep m ∧ pos m = j) →
      ops[m] (offset [S, kv, room, d] [s, h, j, c]) = none := by
    intro m hm hpos0 hn
    by_cases hst : isStep m
    · obtain ⟨e, hv, hp, ho, hrs, hpm, -⟩ := hstep m hm hpos0 hst
      rw [e]
      apply step_miss _ hv hp hs hh hj hc
      intro i hi hri
      rw [getD_lt _ hi] at hri
      rw [getD_lt _ ho] at hrs
      have : i = own m := (List.Nodup.getElem_inj hv.1).mp (hri.trans hrs.symm)
      subst this
      exact fun e' => hn ⟨hst, hpm ▸ e'⟩
    · exact hother m hm hpos0 hst _ inS
  constructor
  · intro hjL
    refine run_last _ _ 0 h0 ?_ ?_ c0
    · rw [hpre]; exact prefill_hit S kv room d L s u hs hL hh hjL hc
    · intro m' hm' hlt
      apply miss m' hm' hlt
      rintro ⟨hst, hp⟩
      have := (hstep m' hm' hlt hst).2.2.2.2.2.2
      omega
  · intro m hm hm0 hst hpj
    obtain ⟨e, hv, hp, ho, hrs, hpm, -⟩ := hstep m hm hm0 hst
    have hit := step_hit (S := S) (room := room) (upd m) hv hp ho hh hc
    rw [write_element_eq, hrs, hpm, hpj] at hit
    refine run_last _ _ m hm (by rw [e]; exact hit) ?_ c0
    intro m' hm' hlt
    apply miss m' hm' (by omega)
    rintro ⟨hst', hp'⟩
    have := hpos m' m hst' hst (hp'.trans hpj.symm)
    omega

end Agentica.Model
