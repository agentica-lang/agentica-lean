import Agentica.Model.ShortSearch

/-!
# Counterexamples of the short-rule search model

When the model of `Agentica/Model/ShortSearch.lean` says a problem blocks,
`findTrace` returns why, as a trace that can be replayed: the edges walked
from the start mode, each allowed by `edgeStep`, then the edge that blocks.
`checkTrace` replays a trace against the transition rules alone (edge
membership, the caller of each edge, `edgeStep`), without the search, so a
trace is checked by a different path than the one that found it.

What is proven:

- `checkTrace_iff`: some trace passes `checkTrace` exactly when the
  declarative `ReachBlocking` holds, so a passing trace is a real
  counterexample to "the problem does not block", and one exists whenever
  it is false.
- `findTrace_sound`: a trace `findTrace` returns passes `checkTrace`.
- `findTrace_isSome_eq_blocks`: `findTrace` returns a trace exactly when
  `blocks` says true, for every problem.
- `findTrace_eq_none_iff`: for a well-formed problem, `findTrace` returns
  none exactly when nothing blocks, so it returns a counterexample whenever
  there is one.

These are claims about the model, the intended definition of cchecker's
search, not about cchecker's code: the model is not translated from it. A
trace says "the model blocks here, and this is why"; whether cchecker's
`search` blocks on the same graph is for cchecker's own tests. A
counterexample of a translated function is something else: an input on
which a law of `translator/main.agc` is false, which `scripts/lawtest.py`
finds by running the law on agentica and prints as the input to replay.
-/

namespace Agentica.Model.ShortSearch

/-- A counterexample to "the problem does not block": the edges walked from
the start mode, then the edge that blocks. -/
structure Trace where
  path : List Edge
  last : Edge
deriving DecidableEq, Repr

/-- The mode edge `e` leads to from mode `m`, by the transition rules, when
it leads anywhere. -/
def stepMode (shorts : List Nat) (prob : Problem) (m : Mode) (e : Edge) : Option Mode :=
  if e ∈ prob.edges ∧ e.caller = m.1 then
    match edgeStep shorts prob.defined m.2 e with
    | .go m' => some m'
    | _ => none
  else none

/-- Walk `path` from mode `m`: the mode it ends in, when every step is
allowed. -/
def replay (shorts : List Nat) (prob : Problem) : Mode → List Edge → Option Mode
  | m, [] => some m
  | m, e :: es =>
    match stepMode shorts prob m e with
    | some m' => replay shorts prob m' es
    | none => none

/-- Whether edge `e` blocks when offered to mode `m`. -/
def blocksAt (shorts : List Nat) (prob : Problem) (m : Mode) (e : Edge) : Bool :=
  decide (e.caller = m.1) &&
    match edgeStep shorts prob.defined m.2 e with
    | .block => true
    | _ => false

/-- Replay a trace against the transition rules: its path walks from the
start mode, and its last edge is an edge of the problem that blocks there. -/
def checkTrace (shorts : List Nat) (prob : Problem) (t : Trace) : Bool :=
  match replay shorts prob (prob.start, false) t.path with
  | some m => decide (t.last ∈ prob.edges) && blocksAt shorts prob m t.last
  | none => false

/-! ### The search with traces

The closure of `ShortSearch.lean`, carrying with each mode the path that
first reached it. Its modes are those of `iterateClose`
(`map_fst_tIterate`), so it stops at the same bound. -/

/-- A mode with the path that reached it. -/
abbrev Entry := Mode × List Edge

def tSuccessors (shorts : List Nat) (prob : Problem) (x : Entry) : List Entry :=
  prob.edges.filterMap fun e =>
    if e.caller = x.1.1 then
      match edgeStep shorts prob.defined x.1.2 e with
      | .go m' => some (m', x.2 ++ [e])
      | _ => none
    else none

def tDedupAdd (S : List Entry) : List Entry → List Entry
  | [] => S
  | x :: rest => tDedupAdd (if x.1 ∈ S.map Prod.fst then S else S ++ [x]) rest

def tIterate (shorts : List Nat) (prob : Problem) : Nat → List Entry
  | 0 => [((prob.start, false), [])]
  | n + 1 =>
    let S := tIterate shorts prob n
    tDedupAdd S (S.flatMap (tSuccessors shorts prob))

/-- A counterexample when the model blocks: the first reached mode with a
blocking edge, its path and that edge. -/
def findTrace (shorts : List Nat) (prob : Problem) : Option Trace :=
  (tIterate shorts prob (2 * prob.nodes.length + 1)).findSome? fun x =>
    (prob.edges.find? (blocksAt shorts prob x.1)).map fun e => ⟨x.2, e⟩

/-! ### Replay -/

theorem replay_append {shorts : List Nat} {prob : Problem} (m : Mode) (p : List Edge)
    (e : Edge) :
    replay shorts prob m (p ++ [e]) =
      (replay shorts prob m p).bind (stepMode shorts prob · e) := by
  induction p generalizing m with
  | nil =>
    simp only [List.nil_append, replay, Option.bind_some]
    cases stepMode shorts prob m e <;> rfl
  | cons e' es ih =>
    simp only [List.cons_append, replay]
    cases stepMode shorts prob m e' with
    | none => rfl
    | some m' => exact ih m'

theorem stepMode_eq_some {shorts : List Nat} {prob : Problem} {m m' : Mode} {e : Edge} :
    stepMode shorts prob m e = some m' ↔
      e ∈ prob.edges ∧ e.caller = m.1 ∧ edgeStep shorts prob.defined m.2 e = .go m' := by
  unfold stepMode
  by_cases h : e ∈ prob.edges ∧ e.caller = m.1
  · simp only [h, and_self, ↓reduceIte]
    cases hs : edgeStep shorts prob.defined m.2 e <;> simp
  · simp only [h, ↓reduceIte]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨he, hc, _⟩ => h ⟨he, hc⟩

theorem reach_of_replay {shorts : List Nat} {prob : Problem} (p : List Edge) :
    ∀ {m m' : Mode}, Reach shorts prob m → replay shorts prob m p = some m' →
      Reach shorts prob m' := by
  induction p with
  | nil =>
    intro m m' hm h
    simp only [replay, Option.some.injEq] at h
    exact h ▸ hm
  | cons e es ih =>
    intro m m' hm h
    simp only [replay] at h
    cases hs : stepMode shorts prob m e with
    | none => rw [hs] at h; cases h
    | some m'' =>
      rw [hs] at h
      obtain ⟨he, hc, hstep⟩ := stepMode_eq_some.mp hs
      exact ih (Reach.step hm he hc hstep) h

theorem replay_of_reach {shorts : List Nat} {prob : Problem} {m : Mode}
    (h : Reach shorts prob m) : ∃ p, replay shorts prob (prob.start, false) p = some m := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | step hm he hfrom hstep ih =>
    rename_i mm m' e
    obtain ⟨p, hp⟩ := ih
    refine ⟨p ++ [e], ?_⟩
    rw [replay_append, hp, Option.bind_some]
    exact stepMode_eq_some.mpr ⟨he, hfrom, hstep⟩

theorem blocksAt_eq_true {shorts : List Nat} {prob : Problem} {m : Mode} {e : Edge} :
    blocksAt shorts prob m e = true ↔
      e.caller = m.1 ∧ edgeStep shorts prob.defined m.2 e = .block := by
  unfold blocksAt
  cases edgeStep shorts prob.defined m.2 e <;> simp

/-- A trace passes `checkTrace` exactly when a blocking edge is reachable:
a passing trace is a counterexample, and there is one whenever the model
blocks. -/
theorem checkTrace_iff {shorts : List Nat} {prob : Problem} :
    (∃ t, checkTrace shorts prob t = true) ↔ ReachBlocking shorts prob := by
  constructor
  · rintro ⟨t, ht⟩
    unfold checkTrace at ht
    cases hr : replay shorts prob (prob.start, false) t.path with
    | none => rw [hr] at ht; cases ht
    | some m =>
      rw [hr] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨he, hb⟩ := ht
      obtain ⟨hc, hstep⟩ := blocksAt_eq_true.mp hb
      exact ⟨m, t.last, reach_of_replay t.path Reach.start hr, he, hc, hstep⟩
  · rintro ⟨m, e, hm, he, hc, hstep⟩
    obtain ⟨p, hp⟩ := replay_of_reach hm
    refine ⟨⟨p, e⟩, ?_⟩
    simp only [checkTrace, hp, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨he, blocksAt_eq_true.mpr ⟨hc, hstep⟩⟩

/-! ### The traced closure has the modes of `iterateClose` -/

theorem map_fst_tSuccessors {shorts : List Nat} {prob : Problem} (x : Entry) :
    (tSuccessors shorts prob x).map Prod.fst = successors shorts prob x.1 := by
  unfold tSuccessors successors
  induction prob.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filterMap_cons]
    by_cases hc : e.caller = x.1.1
    · simp only [hc, ↓reduceIte]
      cases edgeStep shorts prob.defined x.1.2 e <;> simp [ih]
    · simp only [hc, ↓reduceIte, ih]

theorem map_fst_flatMap_tSuccessors {shorts : List Nat} {prob : Problem} (S : List Entry) :
    (S.flatMap (tSuccessors shorts prob)).map Prod.fst =
      (S.map Prod.fst).flatMap (successors shorts prob) := by
  induction S with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, ih, map_fst_tSuccessors]

theorem map_fst_tDedupAdd (S l : List Entry) :
    (tDedupAdd S l).map Prod.fst = dedupAdd (S.map Prod.fst) (l.map Prod.fst) := by
  induction l generalizing S with
  | nil => rfl
  | cons x rest ih =>
    simp only [tDedupAdd, List.map_cons, dedupAdd]
    rw [ih]
    by_cases h : x.1 ∈ S.map Prod.fst
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]

theorem map_fst_tIterate (shorts : List Nat) (prob : Problem) (n : Nat) :
    (tIterate shorts prob n).map Prod.fst = iterateClose shorts prob n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tIterate, iterateClose, closeStep]
    rw [map_fst_tDedupAdd, map_fst_flatMap_tSuccessors, ih]

/-! ### Every traced path replays to its mode -/

theorem mem_tDedupAdd {S l : List Entry} {x : Entry} (h : x ∈ tDedupAdd S l) :
    x ∈ S ∨ x ∈ l := by
  induction l generalizing S with
  | nil => exact Or.inl h
  | cons y rest ih =>
    simp only [tDedupAdd] at h
    rcases ih h with h' | h'
    · by_cases hy : y.1 ∈ S.map Prod.fst
      · simp only [hy, ↓reduceIte] at h'
        exact Or.inl h'
      · simp only [hy, ↓reduceIte, List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h' ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem replay_of_mem_tSuccessors {shorts : List Nat} {prob : Problem} {x y : Entry}
    (hx : replay shorts prob (prob.start, false) x.2 = some x.1)
    (hy : y ∈ tSuccessors shorts prob x) :
    replay shorts prob (prob.start, false) y.2 = some y.1 := by
  unfold tSuccessors at hy
  rw [List.mem_filterMap] at hy
  obtain ⟨e, he, hfe⟩ := hy
  by_cases hc : e.caller = x.1.1
  · simp only [hc, ↓reduceIte] at hfe
    cases hs : edgeStep shorts prob.defined x.1.2 e with
    | go m' =>
      rw [hs] at hfe
      cases hfe
      rw [replay_append, hx, Option.bind_some]
      exact stepMode_eq_some.mpr ⟨he, hc, hs⟩
    | block => rw [hs] at hfe; cases hfe
    | dead => rw [hs] at hfe; cases hfe
  · simp only [hc, ↓reduceIte] at hfe
    cases hfe

theorem replay_of_mem_tIterate {shorts : List Nat} {prob : Problem} (n : Nat) :
    ∀ x ∈ tIterate shorts prob n, replay shorts prob (prob.start, false) x.2 = some x.1 := by
  induction n with
  | zero =>
    intro x hx
    simp only [tIterate, List.mem_singleton] at hx
    subst hx
    rfl
  | succ n ih =>
    intro x hx
    simp only [tIterate] at hx
    rcases mem_tDedupAdd hx with h | h
    · exact ih x h
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp h
      exact replay_of_mem_tSuccessors (ih y hy) hxy

/-! ### `findTrace` -/

/-- A trace `findTrace` returns replays against the transition rules. -/
theorem findTrace_sound {shorts : List Nat} {prob : Problem} {t : Trace}
    (h : findTrace shorts prob = some t) : checkTrace shorts prob t = true := by
  unfold findTrace at h
  obtain ⟨x, hx, hxt⟩ := List.exists_of_findSome?_eq_some h
  cases hf : prob.edges.find? (blocksAt shorts prob x.1) with
  | none => rw [hf] at hxt; cases hxt
  | some e =>
    rw [hf] at hxt
    cases hxt
    have he := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    simp only [checkTrace, replay_of_mem_tIterate _ x hx, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨he, hb⟩

/-- `findTrace` returns a trace exactly when `blocks` says the model blocks,
for every problem: it closes the same modes to the same bound, and asks
each the same question of each edge. -/
theorem findTrace_isSome_eq_blocks (shorts : List Nat) (prob : Problem) :
    (findTrace shorts prob).isSome = blocks shorts prob := by
  rw [Bool.eq_iff_iff]
  unfold blocks
  rw [← map_fst_tIterate, List.any_map, List.any_eq_true]
  constructor
  · intro h
    cases ht : findTrace shorts prob with
    | none => rw [ht] at h; cases h
    | some t =>
      unfold findTrace at ht
      obtain ⟨x, hx, hxt⟩ := List.exists_of_findSome?_eq_some ht
      cases hf : prob.edges.find? (blocksAt shorts prob x.1) with
      | none => rw [hf] at hxt; cases hxt
      | some e =>
        have hb : blocksAt shorts prob x.1 e = true := List.find?_some hf
        exact ⟨x, hx, List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hf, hb⟩⟩
  · rintro ⟨x, hx, hb⟩
    obtain ⟨e, he, heb⟩ := List.any_eq_true.mp hb
    have hfind : (prob.edges.find? (blocksAt shorts prob x.1)).isSome := by
      rw [List.find?_isSome]
      exact ⟨e, he, heb⟩
    cases ht : findTrace shorts prob with
    | some t => rfl
    | none =>
      unfold findTrace at ht
      rw [List.findSome?_eq_none_iff] at ht
      have := ht x hx
      rw [Option.map_eq_none_iff] at this
      rw [this] at hfind
      cases hfind

/-- `findTrace` finds a counterexample exactly when the model blocks: for a
well-formed problem it returns none only when nothing blocks. (Without
`WellFormed` the bound of the closure can stop short of a blocking mode:
see the last pin.) -/
theorem findTrace_eq_none_iff {shorts : List Nat} {prob : Problem} (hwf : WellFormed prob) :
    findTrace shorts prob = none ↔ ¬ ReachBlocking shorts prob := by
  rw [← blocks_eq_true_iff hwf, ← findTrace_isSome_eq_blocks, Option.isSome_iff_ne_none,
    Classical.not_not]

/-! ### Pins

The counterexamples of the blocking pins of `ShortSearch.lean`, and traces
that the transition rules reject. Each rejected trace fails its `decide`
when one check of the replay is dropped:

- the path that skips an edge, when `stepMode` drops the caller check
  (`scripts/check.sh` makes this mutation);
- the last edge that is not in the problem, when `checkTrace` drops its
  membership check;
- the last edge that does not start where the path ends, when `blocksAt`
  drops its caller check;
- the path edge that is not in the problem, when `stepMode` drops its
  membership check. -/

/-- The multi-caller graph: H (3) is reached short through 1 and on a big
edge through 2, and its own take on the untellable class blocks when it is
entered unsuppressed. -/
def multiCaller : Problem :=
  ⟨0, [0, 1, 2, 3, 4], [0, 1, 2, 3],
    [⟨0, 1, [], false, false⟩, ⟨1, 3, [1], false, false⟩, ⟨0, 2, [], false, false⟩,
     ⟨2, 3, [2], false, false⟩, ⟨3, 4, [0], true, true⟩]⟩

-- The counterexample goes through the big edge, not the short one.
example : findTrace [1] multiCaller =
    some ⟨[⟨0, 2, [], false, false⟩, ⟨2, 3, [2], false, false⟩], ⟨3, 4, [0], true, true⟩⟩ := by
  decide
example : checkTrace [1] multiCaller
    ⟨[⟨0, 2, [], false, false⟩, ⟨2, 3, [2], false, false⟩], ⟨3, 4, [0], true, true⟩⟩ = true := by
  decide
-- The same last edge through the short route is no counterexample: H is
-- entered suppressed there, and its own take does not block.
example : checkTrace [1] multiCaller
    ⟨[⟨0, 1, [], false, false⟩, ⟨1, 3, [1], false, false⟩], ⟨3, 4, [0], true, true⟩⟩ = false := by
  decide
-- A path that skips an edge does not replay.
example : checkTrace [1] multiCaller
    ⟨[⟨2, 3, [2], false, false⟩], ⟨3, 4, [0], true, true⟩⟩ = false := by
  decide
-- An edge that is not in the problem does not replay, even when the rules
-- would block on it.
example : checkTrace [1] multiCaller ⟨[], ⟨0, 4, [2], false, false⟩⟩ = false := by
  decide
-- The last edge must start where the path ends: H's take does not block
-- at the start mode.
example : checkTrace [1] multiCaller ⟨[], ⟨3, 4, [0], true, true⟩⟩ = false := by
  decide
-- An edge of the path must be an edge of the problem: there is no edge
-- from 0 to 3.
example : checkTrace [1] multiCaller
    ⟨[⟨0, 3, [2], false, false⟩], ⟨3, 4, [0], true, true⟩⟩ = false := by
  decide

/-- The short route alone: clean, so no counterexample. -/
example : findTrace [1] ⟨0, [0, 1, 3, 4], [0, 1, 3],
    [⟨0, 1, [], false, false⟩, ⟨1, 3, [1], false, false⟩, ⟨3, 4, [0], true, true⟩]⟩ = none := by
  decide

/-- The forwarding chain on a big lock: the trace walks the chain to the
known lock. -/
example : findTrace [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [2], false, false⟩, ⟨1, 2, [0], true, true⟩, ⟨2, 3, [0], true, true⟩]⟩ =
    some ⟨[⟨0, 1, [2], false, false⟩, ⟨1, 2, [0], true, true⟩], ⟨2, 3, [0], true, true⟩⟩ := by
  decide

/-- The self-loop: the counterexample goes round the plain loop once, to
leave the suppressed mode. -/
example : findTrace [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 1, [], false, false⟩, ⟨1, 2, [0], true, true⟩]⟩ =
    some ⟨[⟨0, 1, [1], false, false⟩, ⟨1, 1, [], false, false⟩], ⟨1, 2, [0], true, true⟩⟩ := by
  decide

/-- `WellFormed` matters: no node is listed, so the closure stops after one
step, before the blocking edge from 2, and `findTrace` returns none. The
model blocks there all the same, as the trace that `checkTrace` passes
shows. -/
def unlisted : Problem :=
  ⟨0, [], [0, 1, 2],
    [⟨0, 1, [], false, false⟩, ⟨1, 2, [], false, false⟩, ⟨2, 3, [2], false, false⟩]⟩

example : findTrace [1] unlisted = none := by decide
example : checkTrace [1] unlisted
    ⟨[⟨0, 1, [], false, false⟩, ⟨1, 2, [], false, false⟩], ⟨2, 3, [2], false, false⟩⟩ = true := by
  decide

end Agentica.Model.ShortSearch
