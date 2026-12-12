/-!
# The short-rule search: a model of its intended semantics (cchecker#165)

This file pins, as an executable Lean model, what the short-rule search of
cchecker is meant to do. It is a model of the *definition*, not a proof about
cchecker's Agentica code: the translator cannot take `effects.agc` today, so
nothing here is tied to that code. The model exists so that the fix in
cchecker PR #165 (pass 5) has a statement to implement, and its concrete
examples are regression pins for the edges that kept coming back in review.

The code being modelled is `search` (the `Effect.Blocks` walk) in
`src/effects.agc`, with the edge records of `src/unit.agc` (`with_call`,
`annotated_lock_classes`, `implements_take?`) as built into the graph by
`effects.graph_of`. The abstraction, in the model's terms:

- a node is a Nat function id (the examples use small ids with comments);
- an edge is the aggregated record of one caller/callee pair: the lock
  classes the call takes, concatenated over the calls of the pair, and
  `ownTake`, true only when every recorded take call of the pair is where
  the caller itself takes a lock its plain `CC_ACQUIRES` names, and
  `allForwarded`, true only when, for an annotated callee, every plain
  `CC_ACQUIRES` lock of the callee is implemented by the caller
  (per-lock instantiated-path test against the caller's plain locks;
  legs may implement different locks; an annotated callee with no
  plain locks gives `allForwarded = false`), and for a `Known.TAKES`
  call,
  every lock taken on the edge implements a caller lock
  (`implements_take?` on the argument); both AND-aggregated over the
  calls of the pair in `graph_of`. Both are builder-set records (see
  the list below of what cchecker must change to produce them; today
  the builder sets `ownTake` only on known-take calls). Builder
  invariant: a plain call records no locks (`classes = []`), and such
  an edge has `ownTake = false`, so the suppressed-own-take branch
  never fires on a plain edge. Class `0`
  is the untellable class `""`; other numbers are class codes. A class is
  short when it is not `0` and is in the given short list (`short_class?`:
  a named or inferred class, never `""`).
- `defined` lists the nodes the project defines. An undefined callee is
  judged by its recorded edge classes alone; a defined one is read.
- a mode is `(node, suppressed)`. The start mode is unsuppressed. A defined
  callee reached on a short edge (classes nonempty and all short) is
  entered suppressed: its own annotated take was already judged at that
  edge, so it is not counted again. For a *non-short* own-take edge that
  needs `allForwarded` as well: a non-short edge that takes a lock the
  caller implements *and* another lock it does not (the callee's other
  annotated lock) was not judged whole at the entry edge, so it is not
  suppressed and the callee is entered unsuppressed instead. An
  own-take edge whose classes are all short at this edge needs no
  `allForwarded`: the short-edge justification enters its callee
  suppressed independently, as `short_takes?` precedents. Suppression
  is a property of the
  *entry*, not of the node: the same helper entered on a non-short edge is
  also reached unsuppressed, and then its own take counts. That is what
  makes the verdict independent of the order edges are visited in (the
  breadth-first walk in `search` marks a node suppressed on its first
  visit only, which is the order bug this model rules out by construction).
- An own-take edge offered to a suppressed entry, with `allForwarded`
  (or short at this edge), does not block and does not stop the walk:
  a defined callee is still entered, suppressed, so what its body does
  after the take still counts. The take is the same lock all the way down
  a forwarding chain (`gate(m) { lock_it(m); }`), and the inner edges
  usually carry the untellable class `0` — the lock is the caller's
  parameter, which the rules cannot class from inside — so the class has
  to be judged at the outer edge and the suppression carried along.
- A non-short take on an undefined callee blocks (the call itself is the
  blocking take). A non-short take on a defined callee enters it
  unsuppressed; the take is then counted where the callee's own body makes
  it. A plain call (no classes; by the builder invariant above such an
  edge has `ownTake = false`, so the suppressed-own-take branch cannot
  fire on it) enters a defined callee unsuppressed and does nothing by
  its lock classes at an undefined one. A short take on
  an undefined callee
  is skipped.
- `ownTake` is decided by full argument path (`implements_take?`):
  `implementsTake annotated arg` matches the roots by parameter position
  (root names are replaced, as there) and compares everything else: the
  root subscript suffix and the whole tail. So `q->mu` is not `q->big`,
  `*m` is the bare parameter `m` (the deref is erased on both sides), and
  `m[0]` is a different path from `m`. Path components are Nat codes in
  the examples; a root component packs name and suffix as
  `name * 10 + suffix`, and reading the suffix back (`% 10`) assumes
  suffix codes are `< 10` (see `implementsTake`). `implementsTake` is
  unspecified for root suffixes `>= 10`; the examples and model words
  stay within suffix `< 10`.

Deliberately out of scope (inputs the search checks elsewhere, not part of
the lock-edge question): stopped/trusted marks (`cut?`), cold and noreturn,
returns-at-once, pointer slots, wrapper takes of `short_locks`, and
callees that block themselves by mark or by belonging to a blocking
library family (`has?` in `search`), which count whatever their lock
classes. The model covers the lock-take edges.

What cchecker must change to match this model (the edge records above are
the intended ones; the current builder does not produce all of them):

- `with_call` (`src/unit.agc`) must record `ownTake` for annotated
  forwarding calls, not only for `Known.TAKES` calls, and must record
  `allForwarded`: for an annotated callee, every plain `CC_ACQUIRES`
  lock of the callee implemented by the caller (per-lock
  instantiated-path test against the caller's plain locks; legs may
  implement different locks — the instantiated callee lock path, root
  renamed by argument position and tail kept, compared against the
  caller's lock paths, not `implements_take?` on the argument alone,
  which misses a lock past the parameter: a callee lock `*p->big`
  reached with argument `g`, where the caller implements `g->big`; an
  annotated callee with no plain locks gives `allForwarded = false`,
  matching `forwards_all?` in cchecker), and for a `Known.TAKES` call,
  every lock taken on the edge implements a caller lock
  (`implements_take?` on the argument); both AND-aggregated over the
  calls of the pair in `graph_of`, as `own_takes` does. Today only
  `Known.TAKES` calls record `ownTake`, so the forwarding pins below
  assume records the current builder does not produce.
- `implements_take?` must keep a root subscript suffix when it renames
  the root by parameter position (today it replaces the whole root
  component by the parameter name, so a root `m[0]` loses its suffix).
- The `Blocks` walk must suppress a *non-short* own-take edge only
  when both `ownTake` and `allForwarded` hold for it; suppressing on
  `ownTake` alone would also suppress the callee's other locks. (A
  short own-take edge is entered suppressed by the short-edge
  justification regardless of `allForwarded`.)
- The walk must *enter* a defined callee reached on a suppressed
  own-take edge, suppressed — enqueue it as suppressed rather than
  skipping it (`next`); only an undefined callee is skipped. The body
  after the take counts: in the forwarding-chain pin below, node 4's
  blocking call made by `lock_it` after its take is reached exactly
  this way.

What is proven here (for well-formed problems: the start and every edge
endpoints are listed nodes):

- `blocks_eq_true_iff`: the fixpoint algorithm (`blocks` — iterate the
  successor step to a closed set of modes, then ask whether any reached
  mode has a blocking edge) agrees with the declarative predicate
  (`ReachBlocking`: some mode reachable from the start by edge steps has a
  blocking edge).
- `blocks_perm_edges`: the verdict does not change when the edge list is
  permuted, so neither edge order nor the caller order it induces matters.

What is only checked on examples: the `example`s at the end are
`decide`-checked regression pins for the recurring edge cases (they fail
if the visitation or suppression rules in `edgeStep`/`shortEdge`/
`implementsTake` are mutated). They pin this model's definition; they make
no claim about cchecker's code.
-/

namespace Agentica.Model.ShortSearch

/-- A node together with how it was entered: `true` is a suppressed entry
(the take that reached it was short, so its own annotated take is not
counted again), `false` an unsuppressed one. -/
abbrev Mode := Nat × Bool

/-- One aggregated call edge: the locks the call takes, as class codes
(`0` is the untellable class), whether it is the caller helper's own
annotated take (`implements_take?` on the argument path: some lock the
caller itself takes), and whether every lock taken on this edge is
implemented by the caller (`allForwarded`, builder-set: every plain
`CC_ACQUIRES` lock of the callee implemented by the caller, checked
per lock — the locks its legs implement may be different caller locks;
an annotated callee with no plain locks gives `allForwarded = false`;
for a known take, every lock taken on the edge implements a caller
lock). See the header list of what cchecker must change. -/
structure Edge where
  caller : Nat
  callee : Nat
  classes : List Nat
  ownTake : Bool
  allForwarded : Bool
deriving DecidableEq, Repr

/-- A problem instance: the start node, the listed nodes, the defined
nodes, and the aggregated edges. -/
structure Problem where
  start : Nat
  nodes : List Nat
  defined : List Nat
  edges : List Edge
deriving DecidableEq, Repr

/-- The outcome of offering an edge to a mode. -/
inductive Outcome where
  | block
  | dead
  | go (m : Mode)
deriving DecidableEq, Repr

/-- A lock class is short when the rules can tell it (`c ≠ 0`, never the
untellable class) and it is in the short list. -/
def shortClass (shorts : List Nat) (c : Nat) : Bool :=
  decide (c ≠ 0 ∧ c ∈ shorts)

/-- An edge takes short locks when it records at least one class and every
class is short. One untellable class makes the whole edge not short,
however short its told locks are. -/
def shortEdge (shorts : List Nat) (e : Edge) : Bool :=
  decide (e.classes ≠ []) && e.classes.all (shortClass shorts)

/-- Offer edge `e` to a caller entered with flag `sup`: suppress the take
when it is a non-short own take of a suppressed entry and every lock on
the edge is implemented by the caller (`allForwarded`) (the callee is
still entered, suppressed, if defined, so its body after the take
counts); enter a defined callee reached on a short edge suppressed (a
short own-take edge needs no `allForwarded`) and skip an undefined one
after a short edge; enter
a defined callee on any other edge (a take or a plain call) unsuppressed;
count a non-short take on an undefined callee as blocking; a plain call on
an undefined callee does nothing by its lock classes. -/
def edgeStep (shorts defined : List Nat) (sup : Bool) (e : Edge) : Outcome :=
  if sup && e.ownTake && e.allForwarded then
    if e.callee ∈ defined then .go (e.callee, true) else .dead
  else if shortEdge shorts e then
    if e.callee ∈ defined then .go (e.callee, true) else .dead
  else if e.classes.isEmpty then
    if e.callee ∈ defined then .go (e.callee, false) else .dead
  else if e.callee ∈ defined then .go (e.callee, false) else .block

/-- Whether the known take at argument path `arg` is where the caller
itself takes the annotated lock `annotated`: the roots are the same
parameter by position (the argument root's *name* is replaced by the
annotation's parameter name, as `implements_take?` does), so the root
names themselves are not compared — but a subscript suffix on the root
component is part of the path and must match, and the whole tail must
match (`q->mu` is not `q->big`). In the examples a root component packs
name and suffix as `name * 10 + suffix` (plain suffix `0`, `[0]` suffix
`1`), which is sound only under the assumption that suffix codes are
`< 10` (the examples use only `0` and `1`); a pair encoding would avoid
the assumption at the cost of reworking every example path;
tail components are compared whole, subscript already merged into their
code. The deref spelling `*m` and the bare parameter `m` are the same
path (the `*` is erased in a lock text and `bare` drops it in an
argument), so both are the one-component path. (The current
`implements_take?` replaces the whole root component by the parameter
name, losing a root subscript; this model keeps the suffix, as the
full-path identity requires.) -/
def implementsTake (annotated arg : List Nat) : Bool :=
  match annotated, arg with
  | b :: bs, a :: as => decide (b % 10 = a % 10 ∧ bs = as)
  | _, _ => false

/-- The modes reached from `m` by one edge. -/
def successors (shorts : List Nat) (prob : Problem) (m : Mode) : List Mode :=
  prob.edges.filterMap fun e =>
    if e.caller = m.1 then
      match edgeStep shorts prob.defined m.2 e with
      | .go m' => some m'
      | _ => none
    else none

/-- Append the modes of `l` to `S`, skipping ones already there. -/
def dedupAdd (S : List Mode) : List Mode → List Mode
  | [] => S
  | m :: rest => dedupAdd (if m ∈ S then S else S ++ [m]) rest

/-- One step of the closure: the modes of `S` plus every successor. -/
def closeStep (shorts : List Nat) (prob : Problem) (S : List Mode) : List Mode :=
  dedupAdd S (S.flatMap (successors shorts prob))

/-- The closure iteration from the start mode: `iterateClose ... (n+1)` is
one `closeStep` past `n`. -/
def iterateClose (shorts : List Nat) (prob : Problem) : Nat → List Mode
  | 0 => [(prob.start, false)]
  | n + 1 => closeStep shorts prob (iterateClose shorts prob n)

/-- A set of modes is closed when every successor of every member is a
member. -/
def closedSet (shorts : List Nat) (prob : Problem) (S : List Mode) : Bool :=
  S.all fun m => (successors shorts prob m).all fun m' => decide (m' ∈ S)

/-- Every mode over the listed nodes (both entries of each). -/
def modesOf (nodes : List Nat) : List Mode :=
  nodes.flatMap fun n => [(n, false), (n, true)]

/-- Whether some edge offered to mode `m` blocks. -/
def blocksFrom (shorts : List Nat) (prob : Problem) (m : Mode) : Bool :=
  prob.edges.any fun e =>
    decide (e.caller = m.1) &&
      match edgeStep shorts prob.defined m.2 e with
      | .block => true
      | _ => false

/-- A problem is well formed when the start and both endpoints of every
edge are listed nodes, so the mode universe bounds every closure. -/
def WellFormed (prob : Problem) : Prop :=
  prob.start ∈ prob.nodes ∧
  ∀ e ∈ prob.edges, e.caller ∈ prob.nodes ∧ e.callee ∈ prob.nodes

/-- The fixpoint algorithm: close the start mode under successors (the
bound `2 * nodes + 1` steps is past every possible stabilization point,
`closed_iterate_bound`), then ask whether any reached mode blocks. -/
def blocks (shorts : List Nat) (prob : Problem) : Bool :=
  (iterateClose shorts prob (2 * prob.nodes.length + 1)).any
    (blocksFrom shorts prob)

/-- The declarative reachability: modes reachable from the start mode by
offering edges. -/
inductive Reach (shorts : List Nat) (prob : Problem) : Mode → Prop where
  | start : Reach shorts prob (prob.start, false)
  | step {m m' : Mode} {e : Edge} (hm : Reach shorts prob m) (he : e ∈ prob.edges)
      (hfrom : e.caller = m.1)
      (hstep : edgeStep shorts prob.defined m.2 e = .go m') :
      Reach shorts prob m'

/-- The declarative predicate: some reachable mode has a blocking edge. -/
def ReachBlocking (shorts : List Nat) (prob : Problem) : Prop :=
  ∃ m e, Reach shorts prob m ∧ e ∈ prob.edges ∧ e.caller = m.1 ∧
    edgeStep shorts prob.defined m.2 e = .block

/-! ### Small list helpers -/

theorem mem_dedupAdd {S : List Mode} {l : List Mode} {m : Mode} :
    m ∈ dedupAdd S l ↔ m ∈ S ∨ m ∈ l := by
  induction l generalizing S with
  | nil => simp [dedupAdd]
  | cons a rest ih =>
    by_cases ha : a ∈ S
    · simp only [dedupAdd, ite_eq_left ha]
      rw [ih]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ha
          · exact Or.inr h
    · simp only [dedupAdd, ite_eq_right ha]
      rw [ih]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

theorem nodup_dedupAdd {S : List Mode} (hS : S.Nodup) (l : List Mode) :
    (dedupAdd S l).Nodup := by
  induction l generalizing S with
  | nil => simpa [dedupAdd] using hS
  | cons a rest ih =>
    by_cases ha : a ∈ S
    · simp only [dedupAdd, ite_eq_left ha]
      exact ih hS
    · simp only [dedupAdd, ite_eq_right ha]
      apply ih
      rw [List.nodup_append]
      refine ⟨hS, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy
      exact ha (hxy ▸ hx)

theorem dedupAdd_eq_self {S : List Mode} {l : List Mode} (h : ∀ m ∈ l, m ∈ S) :
    dedupAdd S l = S := by
  induction l generalizing S with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ∈ S := h a (by simp)
    simp only [dedupAdd, ite_eq_left ha]
    exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem exists_prefix_dedupAdd (S : List Mode) (l : List Mode) :
    ∃ t, dedupAdd S l = S ++ t := by
  induction l generalizing S with
  | nil => exact ⟨[], by simp [dedupAdd]⟩
  | cons a rest ih =>
    by_cases ha : a ∈ S
    · simp only [dedupAdd, ite_eq_left ha]
      obtain ⟨t, ht⟩ := ih (S := S)
      exact ⟨t, ht⟩
    · simp only [dedupAdd, ite_eq_right ha]
      obtain ⟨t, ht⟩ := ih (S := S ++ [a])
      refine ⟨[a] ++ t, ?_⟩
      rw [ht, List.append_assoc]

theorem exists_mem_of_all_false {α : Type} {l : List α} {p : α → Bool}
    (h : l.all p = false) : ∃ a ∈ l, p a = false := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ⟨a, by simp, by simpa using h⟩
    · obtain ⟨b, hb, hpb⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩

theorem modesOf_length (l : List Nat) : (modesOf l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    show (([(a, false), (a, true)] ++ modesOf rest).length = _)
    simp only [List.length_append, ih, List.length_cons, List.length_nil]
    omega

theorem mem_modesOf {l : List Nat} {v : Nat} {b : Bool} (hv : v ∈ l) :
    (v, b) ∈ modesOf l := by
  rw [modesOf, List.mem_flatMap]
  exact ⟨v, hv, by cases b <;> simp⟩

theorem mem_successors {shorts : List Nat} {prob : Problem} {s m' : Mode} :
    m' ∈ successors shorts prob s ↔
      ∃ e ∈ prob.edges, e.caller = s.1 ∧
        edgeStep shorts prob.defined s.2 e = .go m' := by
  constructor
  · intro hm
    rw [successors, List.mem_filterMap] at hm
    obtain ⟨e, he, hf⟩ := hm
    by_cases hfrom : e.caller = s.1
    · have hf' : (match edgeStep shorts prob.defined s.2 e with
          | .go m'' => some m''
          | _ => none) = some m' := by simpa [hfrom] using hf
      cases hs : edgeStep shorts prob.defined s.2 e with
      | block => simp [hs] at hf'
      | dead => simp [hs] at hf'
      | go m'' =>
        simp only [hs] at hf'
        have : m'' = m' := by injection hf'
        exact ⟨e, he, hfrom, by rw [hs, this]⟩
    · simp [hfrom] at hf
  · rintro ⟨e, he, hfrom, hstep⟩
    rw [successors, List.mem_filterMap]
    refine ⟨e, he, ?_⟩
    simp [hfrom, hstep]

theorem go_fst {shorts defined : List Nat} {sup : Bool} {e : Edge} {m' : Mode}
    (h : edgeStep shorts defined sup e = .go m') : m'.1 = e.callee := by
  unfold edgeStep at h
  split at h <;> try split at h <;> try split at h <;> try split at h <;> simp_all
  all_goals grind

theorem mem_closeStep {shorts : List Nat} {prob : Problem} {S : List Mode} {m : Mode} :
    m ∈ closeStep shorts prob S ↔
      m ∈ S ∨ ∃ s ∈ S, m ∈ successors shorts prob s := by
  rw [closeStep, mem_dedupAdd, List.mem_flatMap]

theorem blocksFrom_eq_true_iff {shorts : List Nat} {prob : Problem} {m : Mode} :
    blocksFrom shorts prob m = true ↔
      ∃ e ∈ prob.edges, e.caller = m.1 ∧
        edgeStep shorts prob.defined m.2 e = .block := by
  constructor
  · intro h
    rw [blocksFrom, List.any_eq_true] at h
    obtain ⟨e, he, hbe⟩ := h
    rw [Bool.and_eq_true] at hbe
    obtain ⟨hfrom, hm⟩ := hbe
    have hfrom' : e.caller = m.1 := by simpa using hfrom
    have hstep : edgeStep shorts prob.defined m.2 e = .block := by
      cases hs : edgeStep shorts prob.defined m.2 e with
      | block => rfl
      | dead => simp [hs] at hm
      | go m' => simp [hs] at hm
    exact ⟨e, he, hfrom', hstep⟩
  · rintro ⟨e, he, hfrom, hstep⟩
    rw [blocksFrom, List.any_eq_true]
    exact ⟨e, he, by simp [hfrom, hstep]⟩

/-! ### The closure iteration -/

theorem nodup_iterateClose (shorts : List Nat) (prob : Problem) (n : Nat) :
    (iterateClose shorts prob n).Nodup := by
  induction n with
  | zero => simp [iterateClose]
  | succ k ih =>
    show (closeStep shorts prob (iterateClose shorts prob k)).Nodup
    exact nodup_dedupAdd ih _

theorem subset_modesOf_iterateClose {shorts : List Nat} {prob : Problem}
    (hwf : WellFormed prob) (n : Nat) :
    ∀ m ∈ iterateClose shorts prob n, m ∈ modesOf prob.nodes := by
  induction n with
  | zero =>
    intro m hm
    simp only [iterateClose, List.mem_singleton] at hm
    subst hm
    exact mem_modesOf hwf.1
  | succ k ih =>
    intro m hm
    have hm' : m ∈ closeStep shorts prob (iterateClose shorts prob k) := hm
    rw [mem_closeStep] at hm'
    rcases hm' with hm' | ⟨s, hs, hsucc⟩
    · exact ih m hm'
    · rw [mem_successors] at hsucc
      obtain ⟨e, he, -, hstep⟩ := hsucc
      have hto : e.callee ∈ prob.nodes := (hwf.2 e he).2
      have hfst : m.1 = e.callee := go_fst hstep
      obtain ⟨v, b⟩ := m
      simp only [] at hfst
      subst hfst
      exact mem_modesOf hto

theorem length_iterate_le {shorts : List Nat} {prob : Problem}
    (hwf : WellFormed prob) (n : Nat) :
    (iterateClose shorts prob n).length ≤ 2 * prob.nodes.length := by
  have h := List.Nodup.length_le_of_subset (nodup_iterateClose shorts prob n)
    (l₂ := modesOf prob.nodes) (fun m hm => subset_modesOf_iterateClose hwf n m hm)
  rwa [modesOf_length] at h

theorem mem_closeStep_of_mem {shorts : List Nat} {prob : Problem} {S : List Mode}
    {m : Mode} (hm : m ∈ S) : m ∈ closeStep shorts prob S :=
  mem_closeStep.mpr (Or.inl hm)

theorem mem_iterateClose_succ {shorts : List Nat} {prob : Problem} {n : Nat} {m : Mode}
    (hm : m ∈ iterateClose shorts prob n) : m ∈ iterateClose shorts prob (n + 1) :=
  mem_closeStep_of_mem hm

theorem start_mem_iterateClose (shorts : List Nat) (prob : Problem) (n : Nat) :
    (prob.start, false) ∈ iterateClose shorts prob n := by
  induction n with
  | zero => simp [iterateClose]
  | succ k ih => exact mem_closeStep_of_mem ih

theorem mem_iterateClose_mono {shorts : List Nat} {prob : Problem} {a b : Nat}
    (hab : a ≤ b) {m : Mode} (hm : m ∈ iterateClose shorts prob a) :
    m ∈ iterateClose shorts prob b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact hm
  | succ k ih =>
    rcases (by omega : a = k + 1 ∨ a ≤ k) with rfl | hle
    · exact hm
    · exact mem_closeStep_of_mem (ih hle)

theorem mem_of_closedSet {shorts : List Nat} {prob : Problem} {S : List Mode}
    (hclosed : closedSet shorts prob S = true) {s m' : Mode}
    (hs : s ∈ S) (hm : m' ∈ successors shorts prob s) : m' ∈ S := by
  have hall := (List.all_eq_true.mp hclosed) s hs
  have := (List.all_eq_true.mp hall) m' hm
  simpa using this

theorem closeStep_eq_self_of_closed {shorts : List Nat} {prob : Problem} {S : List Mode}
    (hclosed : closedSet shorts prob S = true) :
    closeStep shorts prob S = S := by
  unfold closeStep
  apply dedupAdd_eq_self
  intro m hm
  rw [List.mem_flatMap] at hm
  obtain ⟨s, hs, hsucc⟩ := hm
  exact mem_of_closedSet hclosed hs hsucc

theorem iterateClose_add_of_closed {shorts : List Nat} {prob : Problem} {n : Nat}
    (hclosed : closedSet shorts prob (iterateClose shorts prob n) = true) (k : Nat) :
    iterateClose shorts prob (n + k) = iterateClose shorts prob n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [e1]
    show closeStep shorts prob (iterateClose shorts prob (n + k)) = _
    rw [ih]
    exact closeStep_eq_self_of_closed hclosed

theorem exists_witness_of_not_closed {shorts : List Nat} {prob : Problem} {S : List Mode}
    (h : closedSet shorts prob S = false) :
    ∃ s ∈ S, ∃ m' ∈ successors shorts prob s, m' ∉ S := by
  unfold closedSet at h
  obtain ⟨s, hs, hfalse⟩ := exists_mem_of_all_false h
  obtain ⟨m', hm', hdec⟩ := exists_mem_of_all_false hfalse
  refine ⟨s, hs, m', hm', ?_⟩
  intro hmem
  simp [hmem] at hdec

theorem length_closeStep_gt_of_not_closed {shorts : List Nat} {prob : Problem}
    {S : List Mode} (h : closedSet shorts prob S = false) :
    S.length < (closeStep shorts prob S).length := by
  obtain ⟨s, hs, m', hsucc, hm'⟩ := exists_witness_of_not_closed h
  have hmem : m' ∈ closeStep shorts prob S :=
    mem_closeStep.mpr (Or.inr ⟨s, hs, hsucc⟩)
  obtain ⟨t, ht⟩ := exists_prefix_dedupAdd S (S.flatMap (successors shorts prob))
  have ht' : closeStep shorts prob S = S ++ t := ht
  rw [ht'] at hmem ⊢
  rw [List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · exact absurd hmem hm'
  · rcases t with _ | ⟨y, ys⟩
    · simp at hmem
    · rw [List.length_append]
      simp only [List.length_cons]
      omega

/-- The closure stabilizes within the mode bound: some iterate at or before
`2 * nodes` steps is closed. (Otherwise every step adds a mode, and the
closed iterates would exceed the number of modes.) -/
theorem exists_closed_iterate_le {shorts : List Nat} {prob : Problem}
    (hwf : WellFormed prob) :
    ∃ n, n ≤ 2 * prob.nodes.length ∧
      closedSet shorts prob (iterateClose shorts prob n) = true := by
  apply Classical.byContradiction
  intro hcon
  have hfalse : ∀ n, n ≤ 2 * prob.nodes.length →
      closedSet shorts prob (iterateClose shorts prob n) = false := by
    intro n hn
    cases hc : closedSet shorts prob (iterateClose shorts prob n) with
    | false => rfl
    | true => exact absurd ⟨n, hn, hc⟩ hcon
  have hgrow : ∀ k, k ≤ 2 * prob.nodes.length + 1 →
      k ≤ (iterateClose shorts prob k).length := by
    intro k
    induction k with
    | zero => intro; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hjU : j ≤ 2 * prob.nodes.length := by omega
      have hlt : (iterateClose shorts prob j).length <
          (closeStep shorts prob (iterateClose shorts prob j)).length :=
        length_closeStep_gt_of_not_closed (hfalse j hjU)
      have hstep : iterateClose shorts prob (j + 1) =
          closeStep shorts prob (iterateClose shorts prob j) := rfl
      rw [hstep]
      have := ih (by omega)
      omega
  have hle := hgrow (2 * prob.nodes.length + 1) (Nat.le_refl _)
  have hbound := length_iterate_le (shorts := shorts) hwf (2 * prob.nodes.length + 1)
  omega

theorem closed_iterate_bound {shorts : List Nat} {prob : Problem}
    (hwf : WellFormed prob) :
    closedSet shorts prob
      (iterateClose shorts prob (2 * prob.nodes.length + 1)) = true := by
  obtain ⟨n, hn, hclosed⟩ := exists_closed_iterate_le hwf (shorts := shorts)
  have hstab := iterateClose_add_of_closed hclosed (2 * prob.nodes.length + 1 - n)
  rw [Nat.add_sub_cancel' (by omega : n ≤ 2 * prob.nodes.length + 1)] at hstab
  rw [hstab]
  exact hclosed

/-! ### Algorithm = declarative predicate -/

theorem reach_of_mem_iterateClose {shorts : List Nat} {prob : Problem} :
    ∀ (n : Nat) (m : Mode), m ∈ iterateClose shorts prob n →
      Reach shorts prob m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp only [iterateClose, List.mem_singleton] at hm
    subst hm
    exact Reach.start
  | succ k ih =>
    intro m hm
    have hm' : m ∈ closeStep shorts prob (iterateClose shorts prob k) := hm
    rw [mem_closeStep] at hm'
    rcases hm' with hm' | ⟨s, hs, hsucc⟩
    · exact ih m hm'
    · rw [mem_successors] at hsucc
      obtain ⟨e, he, hfrom, hstep⟩ := hsucc
      exact Reach.step (ih s hs) he hfrom hstep

theorem mem_iterateClose_bound_of_reach {shorts : List Nat} {prob : Problem}
    (hwf : WellFormed prob) {m : Mode} (hm : Reach shorts prob m) :
    m ∈ iterateClose shorts prob (2 * prob.nodes.length + 1) := by
  induction hm with
  | start => exact start_mem_iterateClose shorts prob _
  | step hm he hfrom hstep ih =>
    rename_i m m' e
    have hsucc : m' ∈ successors shorts prob m :=
      mem_successors.mpr ⟨e, he, hfrom, hstep⟩
    exact mem_of_closedSet (closed_iterate_bound hwf) ih hsucc

/-- The fixpoint algorithm agrees with the declarative predicate: it says
true exactly when a blocking edge is reachable. -/
theorem blocks_eq_true_iff {shorts : List Nat} {prob : Problem}
    (hwf : WellFormed prob) :
    blocks shorts prob = true ↔ ReachBlocking shorts prob := by
  constructor
  · intro h
    rw [blocks, List.any_eq_true] at h
    obtain ⟨m, hm, hb⟩ := h
    obtain ⟨e, he, hfrom, hstep⟩ := blocksFrom_eq_true_iff.mp hb
    exact ⟨m, e, reach_of_mem_iterateClose _ m hm, he, hfrom, hstep⟩
  · rintro ⟨m, e, hm, he, hfrom, hstep⟩
    rw [blocks, List.any_eq_true]
    refine ⟨m, mem_iterateClose_bound_of_reach hwf hm, ?_⟩
    exact blocksFrom_eq_true_iff.mpr ⟨e, he, hfrom, hstep⟩

/-! ### Order independence -/

theorem reach_perm_edges {shorts : List Nat} {prob : Problem} {edges' : List Edge}
    (hperm : prob.edges.Perm edges') {m : Mode} :
    Reach shorts prob m ↔ Reach shorts { prob with edges := edges' } m := by
  constructor
  · intro h
    induction h with
    | start => exact Reach.start
    | step hm he hfrom hstep ih =>
      rename_i mm m' e
      exact Reach.step ih (hperm.mem_iff.mp he) hfrom hstep
  · intro h
    induction h with
    | start => exact Reach.start
    | step hm he hfrom hstep ih =>
      rename_i mm m' e
      exact Reach.step ih (hperm.mem_iff.mpr he) hfrom hstep

theorem reachBlocking_perm_edges {shorts : List Nat} {prob : Problem}
    {edges' : List Edge} (hperm : prob.edges.Perm edges') :
    ReachBlocking shorts prob ↔
      ReachBlocking shorts { prob with edges := edges' } := by
  constructor
  · rintro ⟨m, e, hm, he, hfrom, hstep⟩
    exact ⟨m, e, (reach_perm_edges hperm).mp hm, hperm.mem_iff.mp he, hfrom, hstep⟩
  · rintro ⟨m, e, hm, he, hfrom, hstep⟩
    exact ⟨m, e, (reach_perm_edges hperm).mpr hm, hperm.mem_iff.mpr he, hfrom, hstep⟩

/-- The algorithm's verdict is independent of edge order (and so of the
caller order a breadth-first walk derives from it): permuting the edge
list does not change `blocks`. -/
theorem blocks_perm_edges {shorts : List Nat} {prob : Problem} {edges' : List Edge}
    (hwf : WellFormed prob) (hperm : prob.edges.Perm edges') :
    blocks shorts { prob with edges := edges' } = blocks shorts prob := by
  have hwf' : WellFormed { prob with edges := edges' } :=
    ⟨hwf.1, fun e he => hwf.2 e (hperm.mem_iff.mpr he)⟩
  have h1 := blocks_eq_true_iff (shorts := shorts) (prob := { prob with edges := edges' }) hwf'
  have h2 := blocks_eq_true_iff (shorts := shorts) hwf
  have hrb := reachBlocking_perm_edges (shorts := shorts) hperm
  cases hb' : blocks shorts { prob with edges := edges' } <;>
    cases hb : blocks shorts prob <;> simp_all

/-! ### Regression pins

The examples are the recurring edge cases of cchecker PR #165, as
`decide`-checked statements about this model. Node ids and class codes are
arbitrary Nats, named in comments: class `1` is the short class in every
graph (the short list is `[1]`), class `2` a told non-short class, class
`0` the untellable one. Path components are codes too: `1`/`2` for the
fields `mu`/`big`; a root component packs name and subscript suffix as
`name * 10 + suffix`, so plain `m` is `30`, `m[0]` is `31`, roots `q`/`p`
are `70`/`100`, and `90` is an annotation's parameter name for `q`'s
position. Each pin was checked to fail when
the rule it pins is mutated in `edgeStep`, `shortEdge` or
`implementsTake` (see the pull request).
-/

-- Own-take identity is the full argument path, root renamed by position.
example : implementsTake [90, 1] [70, 1] = true := by decide
-- `q->mu` is not `q->big`: same root, different field.
example : implementsTake [90, 1] [70, 2] = false := by decide
-- `*m` is the bare parameter: the deref spelling is the path `[m]`.
example : implementsTake [30] [30] = true := by decide
-- A subscript spelling is its own path: `m[0]` is not `m`, either way.
example : implementsTake [30] [31] = false := by decide
example : implementsTake [31] [30] = false := by decide
example : implementsTake [31] [31] = true := by decide
-- `&p->m[0]`: the subscript rides on the last component.
example : implementsTake [90, 31] [100, 31] = true := by decide
example : implementsTake [90, 31] [100, 30] = false := by decide
-- No argument, no own take.
example : implementsTake [30] [] = false := by decide

-- A short edge records short locks; one untellable lock spoils it, and a
-- plain call is not a short take.
example : shortEdge [1] ⟨0, 1, [1], false, false⟩ = true := by decide
example : shortEdge [1] ⟨0, 1, [1, 0], false, false⟩ = false := by decide
example : shortEdge [1] ⟨0, 1, [0], false, false⟩ = false := by decide
example : shortEdge [1] ⟨0, 1, [], false, false⟩ = false := by decide
example : shortEdge [1] ⟨0, 1, [1, 2], false, false⟩ = false := by decide
-- Class `0` is never short, even when the short list names it.
example : shortEdge [0, 1] ⟨0, 1, [0], false, false⟩ = false := by decide

/- Multi-caller order dependence. Nodes: 0 start, 1 and 2 intermediates,
3 the shared helper H, 4 the lock leaf (undefined). A reaches H on a short
edge, B on a big one; H's own take (class 0, untellable from inside) blocks
exactly when H is also reached unsuppressed, whichever edge comes first. -/
example : blocks [1] ⟨0, [0, 1, 2, 3, 4], [0, 1, 2, 3],
    [⟨0, 1, [], false, false⟩, ⟨1, 3, [1], false, false⟩, ⟨0, 2, [], false, false⟩,
     ⟨2, 3, [2], false, false⟩, ⟨3, 4, [0], true, true⟩]⟩ = true := by decide
example : blocks [1] ⟨0, [0, 1, 2, 3, 4], [0, 1, 2, 3],
    [⟨3, 4, [0], true, true⟩, ⟨2, 3, [2], false, false⟩, ⟨0, 2, [], false, false⟩,
     ⟨1, 3, [1], false, false⟩, ⟨0, 1, [], false, false⟩]⟩ = true := by decide
-- The short route alone suppresses H's own take: clean.
example : blocks [1] ⟨0, [0, 1, 3, 4], [0, 1, 3],
    [⟨0, 1, [], false, false⟩, ⟨1, 3, [1], false, false⟩, ⟨3, 4, [0], true, true⟩]⟩ = false := by decide

/- Forwarding wrapper. Nodes: 0 start, 1 gate, 2 lock_it, 3 the known lock
(defined list is 0,1,2; 3 is undefined). On a short lock the wrapper is
clean: gate's edge to lock_it is gate's own take (ownTake and
allForwarded both hold on the chain edges), judged at the outer edge.
On a big lock the same chain blocks at the known lock. -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], implementsTake [30] [30], true⟩,
     ⟨2, 3, [0], implementsTake [30] [30], true⟩]⟩ = false := by decide
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [2], false, false⟩, ⟨1, 2, [0], implementsTake [30] [30], true⟩,
     ⟨2, 3, [0], implementsTake [30] [30], true⟩]⟩ = true := by decide

/- The body after the take counts, also through a forwarding chain. Node 4
is an undefined blocking call lock_it makes after taking. -/
example : blocks [1] ⟨0, [0, 1, 2, 3, 4], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], implementsTake [30] [30], true⟩,
     ⟨2, 3, [0], implementsTake [30] [30], true⟩, ⟨2, 4, [2], false, false⟩]⟩ = true := by decide

/- A defined helper on a short edge is entered (not skipped whole): its own
take is suppressed, what it does after still blocks. Nodes: 0 start, 1 H,
2 the lock, 3 a blocking call after the take. -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], true, true⟩, ⟨1, 3, [2], false, false⟩]⟩ = true := by decide

/- A plain call from a suppressed helper enters its callee unsuppressed:
that helper's own untellable take is a different lock, not judged at the
outer edge. Nodes: 0 start, 1 H, 2 P, 3 the lock. -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [], false, false⟩, ⟨2, 3, [0], true, true⟩]⟩ = true := by decide

/- Multi-lock helper with one untellable lock is not judged short by its
told lock. Nodes: 0 start, 1 H, 2 the lock. -/
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1, 0], false, false⟩, ⟨1, 2, [0], implementsTake [30] [30], true⟩]⟩ = true := by decide
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], implementsTake [30] [30], true⟩]⟩ = false := by decide

/- Same root, different field: H's annotated lock is `q->mu` (path tail 1);
the take inside H spells `q->big` (tail 2), so it is not H's own take and
is not suppressed by the short entry. Nodes: 0 start, 1 H, 2 the lock. -/
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], implementsTake [90, 1] [70, 2], false⟩]⟩ = true := by decide
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], implementsTake [90, 1] [70, 1], true⟩]⟩ = false := by decide

/- Subscript spelling in the graph: the annotated lock is the bare `m`,
the argument is `m[0]`, so the inner take is not the own take. -/
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], implementsTake [30] [31], false⟩]⟩ = true := by decide

/- A declared-only (undefined) helper is judged by its recorded classes:
non-short counts as the blocking take, all-short is skipped, and a plain
call to it does nothing. Nodes: 0 start, 1 the undefined helper. -/
example : blocks [1] ⟨0, [0, 1], [0], [⟨0, 1, [2], false, false⟩]⟩ = true := by decide
example : blocks [1] ⟨0, [0, 1], [0], [⟨0, 1, [1], false, false⟩]⟩ = false := by decide
example : blocks [1] ⟨0, [0, 1], [0], [⟨0, 1, [], false, false⟩]⟩ = false := by decide
example : blocks [1] ⟨0, [0, 1], [0], [⟨0, 1, [0], false, false⟩]⟩ = true := by decide

/- Suppression must not ignore the edge's other locks. Nodes: 0 start,
1 gate, 2 lock_multi, 3 the known lock (undefined). Gate forwards its
short lock to lock_multi, but lock_multi's edge to the known lock also
takes a second lock (class 2) that gate's annotation does not implement:
the 1->2 edge is gate's own take, yet `allForwarded` is false, so it is
not suppressed and node 2 is entered unsuppressed. Its own takes then
count. -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0, 2], true, false⟩,
     ⟨2, 3, [0, 0], true, true⟩]⟩ = true := by decide

/- Pass-through variant: the 1->2 classes look exactly like the clean
forwarding pin (`[0]`), but `allForwarded` is false — lock_multi's
second lock is ultimately the root's big lock, passed through gate
without being implemented by gate's annotation. The classes alone
cannot tell the two edges apart; the builder-set field can, and the
edge must not be suppressed. -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0], true, false⟩,
     ⟨2, 3, [0, 0], true, true⟩]⟩ = true := by decide

/- Plain second route: H is short-entered via node 1 and plain-entered
via node 2, so it is also reached unsuppressed and its own take must
count, whichever route a walk happens to take first. Nodes: 0 start,
1 and 2 intermediates, 3 H, 4 the lock (undefined). -/
example : blocks [1] ⟨0, [0, 1, 2, 3, 4], [0, 1, 2, 3],
    [⟨0, 1, [], false, false⟩, ⟨1, 3, [1], false, false⟩,
     ⟨0, 2, [], false, false⟩, ⟨2, 3, [], false, false⟩,
     ⟨3, 4, [0], true, true⟩]⟩ = true := by decide

/- Self-loop, plain edge: H (node 1) calls itself with no locks. Entered
suppressed on the short edge from the start, the plain self-loop
re-enters H unsuppressed, so its own take (class 0 to the undefined
node 2) counts. The cycle terminates because there are only two modes
per node. -/
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 1, [], false, false⟩,
     ⟨1, 2, [0], true, true⟩]⟩ = true := by decide

/- Self-loop, own take: H's only way back to itself is its own take
(node 2 is the lock it takes), suppressed on the short entry, so the
loop stays in the suppressed mode forever and nothing blocks. -/
example : blocks [1] ⟨0, [0, 1, 2], [0, 1],
    [⟨0, 1, [1], false, false⟩, ⟨1, 1, [0], true, true⟩,
     ⟨1, 2, [0], true, true⟩]⟩ = false := by decide

/- Builder-definition pin for `allForwarded`: gate forwards `*a` and
`*b` to lock_multi (legs `a -> x`, `b -> y` implement *different* gate
locks), so every plain lock of lock_multi is implemented by gate and
`allForwarded` is true — the same-lock reading of the field would say
false here and wrongly block. Nodes: 0 start, 1 gate, 2 lock_multi,
3 the known lock (undefined). -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [0, 0], true, true⟩,
     ⟨2, 3, [0], true, true⟩]⟩ = false := by decide

/- Short-at-this-edge pin: the 1->2 own-take edge is short (`[1]`) but
`allForwarded` is false. It is still entered suppressed, by the
short-edge justification alone (`short_takes?` precedent), independently
of `allForwarded`; `allForwarded` governs only the non-short own-take
case. Node 2's own takes are therefore suppressed and nothing blocks. -/
example : blocks [1] ⟨0, [0, 1, 2, 3], [0, 1, 2],
    [⟨0, 1, [1], false, false⟩, ⟨1, 2, [1], true, false⟩,
     ⟨2, 3, [0, 0], true, true⟩]⟩ = false := by decide

end Agentica.Model.ShortSearch
