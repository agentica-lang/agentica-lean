import Agentica.Prelude.RuntimeError

/-!
# Cutoffs

A job of the translator can name an expression it cannot write (a call of a
builtin the prelude does not model, an interpolation of a `List`, ...) as a
cutoff (`cutoffs` in `translator/main.agc`). The translation writes
`Agentica.cutoff` there: the outcome `.error .cutoff`, which is no VM code.

So a cutoff is never trusted. A law is `.ok true`, and every other theorem
names its outcome, so a proof about a function with a cutoff must show that
the path to it is not taken for the inputs it speaks of. The VM still runs
the real expression: the differential test does not compare a case whose
Lean result is a cutoff (`scripts/difftest.py`).

Two forms do pass a cutoff, so a hand theorem about a function that reaches
one must not use them on a path that can reach it: a negation of `.ok`
(`r ≠ .ok v`, `¬ r = .ok v`), and a hypothesis `r = .ok v`, which a cutoff
makes vacuous. Both hold at a cutoff while the VM may give exactly `v`:
`volume s ≠ .ok (.error m)` is provable at a negative dimension, where the
VM returns that error. A halt is stated as `Halts r`, below.
-/

namespace Agentica

/-- The value of an expression the translation leaves out. -/
def cutoff {α : Type} : M α := .error .cutoff

/-- A cutoff is never `.ok`. -/
theorem cutoff_ne_ok {α : Type} (a : α) : (cutoff : M α) ≠ .ok a := by
  simp [cutoff]

/-- A cutoff is no VM halt. -/
theorem cutoff_ne_halt {α : Type} (e : RuntimeError) (h : e ≠ .cutoff) :
    (cutoff : M α) ≠ .error e := by
  simp [cutoff]
  exact fun h' => h h'.symm

/-- `r` halts as the VM does: with an error that is not a cutoff. State that
a function halts as `Halts r`, not as `∃ e, r = .error e`, which a cutoff
also satisfies. -/
def Halts {α : Type} (r : M α) : Prop := ∃ e, e ≠ .cutoff ∧ r = .error e

/-- A cutoff is no halt. -/
theorem cutoff_not_halts {α : Type} : ¬ Halts (cutoff : M α) := by
  rintro ⟨e, he, h⟩
  simp [cutoff] at h
  exact he h.symm

end Agentica
