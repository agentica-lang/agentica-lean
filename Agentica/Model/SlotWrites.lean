import Agentica.Model.Slots

/-!
# The writes of the slot cache change only their own slot (ml#557)

Hand models of the two StableHLO ops that write the slot cache, on a cache
given by its row-major values `Nat → α`:

- `scatter_writes`: `scatter` with one value per index, as a decode step
  writes the new key or value of each row;
- `dus_writes`: `dynamic_update_slice`, as a prefill writes a prompt into a
  slot, with the spec's clamping of the start.

Both write some offsets and keep the rest (`apply_writes`). They are written
from the spec, so they are trusted like the prelude (README.md).

- P5 `step_offset_inj`, `step_sets`, `step_keeps`, `step_keeps_other_slots`:
  with valid slots and positions below `room`, a step's writes land on
  distinct offsets, each gets its row's value, and every other offset keeps
  its value;
- P6 `prefill_hit_iff`, `prefill_sets`, `prefill_keeps_other_slots`: a prefill
  `[1, kv, L, d]` at `slot_prefill_start s` with `L ≤ room` changes exactly the
  offsets `[s, h, i < L, c]`, all in slot `s`;
- P8 `no_stale_read`: after a prefill of `L` positions and `n` steps that each
  write the sequence's next position, the positions `j < L + n` of its slot
  (the ones the mask lets the row read) do not depend on the cache before the
  prefill, so a reused slot never shows stale data.
-/

namespace Agentica.Model

theorem getD_lt (l : List Nat) {i : Nat} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The cache after writes: `f o` is the new value at `o`, `none` keeps it. -/
def apply_writes {α : Type} (f : Nat → Option α) (cache : Nat → α) : Nat → α :=
  fun o => (f o).getD (cache o)

/-- `scatter` of `(index, value)` pairs into a cache of `shape`. The spec leaves
the result of two writes to one offset to the backend; this model takes the
first, and P5 shows a step never has two. -/
def scatter_writes {α : Type} (shape : List Nat) (writes : List (List Nat × α)) :
    Nat → Option α :=
  fun o => (writes.find? fun w => offset shape w.1 == o).map (·.2)

/-- The writes of a decode step into a cache `[S, kv, room, d]`: row `rows[i]`
writes `upd i h c` at its `write_element`, position `ps i`. -/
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

/-- P5: each write of a step lands with its row's value. -/
theorem step_sets {α : Type} {S kv room d : Nat} {rows : List Nat} {ps : Nat → Nat}
    (upd : Nat → Nat → Nat → α) (cache : Nat → α)
    (hv : slots_valid rows S) (hp : ∀ i < rows.length, ps i < room)
    {i h c : Nat} (hi : i < rows.length) (hh : h < kv) (hc : c < d) :
    apply_writes (scatter_writes [S, kv, room, d] (step_writes kv d rows ps upd)) cache
      (offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) = upd i h c := by
  unfold apply_writes scatter_writes
  cases e : (step_writes kv d rows ps upd).find?
      (fun w => offset [S, kv, room, d] w.1 ==
        offset [S, kv, room, d] (write_element (rows.getD i 0) (ps i) h c)) with
  | none =>
    rw [List.find?_eq_none] at e
    exact absurd (by simp) (e _ (mem_step_writes.mpr ⟨i, hi, h, hh, c, hc, rfl⟩))
  | some w =>
    have hw := List.mem_of_find?_eq_some e
    have hp' := List.find?_some e
    obtain ⟨i', hi', h', hh', c', hc', rfl⟩ := mem_step_writes.mp hw
    simp only [beq_iff_eq] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := step_offset_inj hv hp hi' hi hh' hh hc' hc hp'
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
    simp only [beq_iff_eq]
    intro e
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
update of `size` fits in `shape`. -/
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

/-- An offset that some write names does not depend on the cache before. -/
theorem run_indep {α : Type} (ops : List (Nat → Option α)) (o : Nat)
    (hit : ∃ f ∈ ops, (f o).isSome) (c0 c1 : Nat → α) :
    run_writes ops c0 o = run_writes ops c1 o := by
  unfold run_writes
  induction ops generalizing c0 c1 with
  | nil => simp at hit
  | cons f fs ih =>
    simp only [List.foldl_cons]
    by_cases hf : ∃ g ∈ fs, (g o).isSome
    · exact ih hf _ _
    · have hfo : (f o).isSome := by
        obtain ⟨g, hg, hgo⟩ := hit
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hgo
        · exact absurd ⟨g, hg, hgo⟩ hf
      have miss : ∀ g ∈ fs, g o = none := by
        intro g hg
        cases e : g o with
        | none => rfl
        | some _ => exact absurd ⟨g, hg, by simp [e]⟩ hf
      rw [run_miss fs o miss, run_miss fs o miss]
      unfold apply_writes
      cases e : f o with
      | none => simp [e] at hfo
      | some _ => rfl

/-- P8: a sequence takes slot `s`, writes a prompt of `L` positions, then
`n` steps; step `k` writes the sequence's row (some `i` with `rows[i] = s`) at
position `L + k`. Every position `j < L + n` of the slot, the positions the
mask lets the row read, then holds a value that does not depend on the cache
before the prefill. -/
theorem no_stale_read {α : Type} (S kv room d L s n : Nat) (u : List Nat → α) (hs : s < S)
    (hL : L ≤ room) (steps : List (List Nat × (Nat → Nat) × (Nat → Nat → Nat → α)))
    (hn : steps.length = n)
    (hrow : ∀ k (hk : k < steps.length), ∃ i < steps[k].1.length,
      steps[k].1.getD i 0 = s ∧ steps[k].2.1 i = L + k)
    {h j c : Nat} (hh : h < kv) (hj : j < L + n) (hc : c < d) (c0 c1 : Nat → α) :
    run_writes (prefill_writes S kv room d L s u ::
        steps.map fun st => scatter_writes [S, kv, room, d] (step_writes kv d st.1 st.2.1 st.2.2))
        c0 (offset [S, kv, room, d] [s, h, j, c]) =
      run_writes (prefill_writes S kv room d L s u ::
        steps.map fun st => scatter_writes [S, kv, room, d] (step_writes kv d st.1 st.2.1 st.2.2))
        c1 (offset [S, kv, room, d] [s, h, j, c]) := by
  apply run_indep
  by_cases hjL : j < L
  · refine ⟨_, List.mem_cons_self, ?_⟩
    exact (prefill_hit_iff S kv room d L s u hs hL _).mpr ⟨h, hh, j, hjL, c, hc, rfl⟩
  · have hk : j - L < steps.length := by omega
    obtain ⟨i, hi, hrs, hpos⟩ := hrow (j - L) hk
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩), ?_⟩
    unfold scatter_writes
    rw [Option.isSome_map, List.find?_isSome]
    refine ⟨_, mem_step_writes.mpr ⟨i, hi, h, hh, c, hc, rfl⟩, ?_⟩
    simp only [beq_iff_eq]
    rw [write_element_eq, hrs, hpos, show L + (j - L) = j by omega]

end Agentica.Model
