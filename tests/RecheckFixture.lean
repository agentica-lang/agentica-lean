import Lean

/-!
A bad declaration for `scripts/recheck.sh --self-test`, which copies it into
a temporary copy of `Agentica/`: a proof of `1 = 2` by `rfl` at `1`, added
with the kernel check off. Lean's build accepts it, and it uses no axiom, so
the axiom check would too; the independent checks must reject it. It needs
`import Lean` for `addDecl`; leanchecker replays only this module's own
declarations, so that costs little.
-/

open Lean in
set_option debug.skipKernelTC true in
run_meta addDecl (.thmDecl {
  name := `recheckFixtureFalse
  levelParams := []
  type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2)
  value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
})

theorem recheckFixtureUses : (1 : Nat) = 2 := recheckFixtureFalse

/-- A true theorem, which nanoda must pass through the same export. -/
theorem recheckFixtureTrue : (1 : Nat) + 1 = 2 := rfl

/-- info: 'recheckFixtureUses' does not depend on any axioms -/
#guard_msgs in
#print axioms recheckFixtureUses
