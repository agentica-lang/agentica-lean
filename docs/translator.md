# The translator: design

The plan of #3: translate pure Agentica functions to Lean and prove things
about them. This page records the decisions and the Lean each construct
becomes. The subset it accepts, for readers, is in the site page "What the
translator accepts" (`docs/content/translator.md`).

## What agentica gives

`std/analysis` (agentica 0.44.0) answers `check`, `outline`, `type_at`,
`symbol`, `refs` and `native_modules`, with the same queries in the CLI. It
also has `bodies` (agentica#1159): the functions of a file with their bodies
as a typed tree, the resolved call targets and whether each is pure. It is
experimental, its shape may change between releases, and it has no CLI form.
`translator/` reads it. The checker keeps no typed tree: `bodies`
(`compiler/analysis/bodies.agc`) builds it from the AST and the checker's side
tables.

## Options

1. **Written in Agentica, on `std/analysis`.** It reads the checker's own
   answer: the resolved types, call targets and purity come from the same code
   the VM runs. The same shape serves `agentica-lang/verify`.
2. **A tool that reads a JSON dump** of the checked program, written in Lean
   as a `lake exe`. `bodies_json` already gives a versioned JSON form, so this
   adds only a CLI command in agentica.
3. **Its own front end** (parser and type rules of the subset). It is a second
   copy of the checker: method resolution, literal types, `try`, default
   arguments and the prelude builtins. A difference from the checker is a
   wrong translation that a proof cannot catch, and the differential tests
   catch only the inputs they try.

**Decided: option 1.** One language for `verify` and this tool, so they share
the reading of the tree, and no tree decoder to write in Lean.

## The Lean shape

`window`, `load16_le` and `read_u16_le` of `Agentica/Std/Binary.lean` show
all of it.

- **Types.** `Int` is `AInt` (a structure around `BitVec 64`, with no
  operators), the sized types are `AUInt8` ... `AUInt64` and `AInt8` ...
  `AInt32` (their bits, read as unsigned or signed), `Bool` is `Bool`,
  `String` is `String`, `Bytes` is a structure around `Array UInt8` with a
  size below `2^63`, `Void` is `Unit`,
  `Optional[T]` is `Option`, and `Result[T]` is the prelude's `Result`: `ok`,
  or `error` with an `Error` (its kind and message).
- **Structs and enums.** A struct or enum of the file that a translated
  function uses becomes a Lean `structure` or `inductive` before the
  functions, after the types it holds. `Analysis.bodies` has no declarations,
  so the fields, the payloads and their types come from `Analysis.outline`
  (the types as written, such as `Optional[Int]`). A field read is `p.x`,
  `Point(x: a, y: b)` is `({ x := a, y := b } : Point)` with the values in the
  order written, `p.with(x: a)` is `{ p with x := a }`, and
  `Shape.Box(w, h)` is `Shape.Box w h`. `some(x)` is `some x` and `none` is
  `(none : Option T)`. Refused: a construction that leaves a field to its
  default (the typed tree has no default value), a generic struct or enum, a
  struct with private fields (the outline does not list them), a type that
  holds itself, a type of another file, a named payload, a type named like
  a short name the translation writes (`AInt`, `M`, `Option`, ...), and a
  field named `mk` (the Lean constructor).
- **Runtime errors.** A runtime error halts the program, so it is not a
  `Result`: every translated function returns `M T`, with
  `M := Except RuntimeError`, one constructor per diagnostic code
  (`RUNTIME-INTEGER-OVERFLOW`, `RUNTIME-INDEX-OUT-OF-RANGE`, ...). A builtin
  that can halt (`+`, `data[i]`, `shift_left`) returns `M`; one that cannot
  (`<`, `bit_or`) is a plain function. Each is a prelude function, called by
  its full name (`Agentica.Bytes.at`): Lean has its own `String.length` and
  others, so a short name could reach one when the prelude lacks the
  builtin. Types keep their short names (`AInt`, `Bytes`, `Result`, `M`).
- **Order.** Each step that can halt is a `←` in `do` notation, in the order
  the VM evaluates it (left to right). `a or b` is
  `if a then true else b`, so `b` runs only when it does in the VM.
- **`case`, `Result`, `try`.** A `case` statement over an enum or an
  `Optional` is a `match`, one arm per arm; the checker makes it cover every
  variant. A pattern is `_`, `none`, `some(x)` or a variant with its slots
  (a binding or `_`); a binding the arm does not read is `_`. Refused for now:
  guards, nested patterns, literal patterns, `ok`/`error` patterns and a
  `case` as a value.
  `try e` is `match ← e with | .error e => return .error e | .ok v => ...`.
  `return` is `return`.
- **Literals.** `AInt.ofInt 2`, or `AUInt64.ofInt 255` for a literal the
  checker typed `UInt64`; an interpolation is `++`, with
  `String.from_int` for an `Int` part (the VM's `TO_TEXT` writes the same
  text as `n.to_s`).
- **Names.** A call takes the name the checker resolved, not the one written:
  `data.size` is `Bytes.length` (an alias, `compiler/check/check_tables.agc`).
  A call of a function of the file is written by its full name
  (`Agentica.Std.Binary.window`), so a local or a Lean name (`pure`) cannot
  hide it; the code the translator adds is qualified too (`Pure.pure`), and its
  fresh names (`t1`, ...) avoid every name of the file.
- **Arguments.** They run in the order of the source, which is the order
  `Analysis.bodies` gives them in. A named argument is a `named` node with the
  parameter name, so the translator binds it first and passes it in the place
  of its parameter.
- **Recursion.** Only structural recursion on a `List` parameter `xs` is
  translated. The body starts with `return ... if xs.empty?` (or
  `xs.size == 0`), or is one `if xs.empty? ... else ... end`; the empty
  branch returns and does not call the function; `xs` gets no new value; and
  each call of the function to itself passes `xs.drop(1)` for `xs` and is not
  inside a block. The function becomes a `match xs with | [] => ... |
  _ :: tail => ...` that passes `tail` in place of `xs.drop(1)` (on a list
  that is not empty that is its tail, and it never halts), ended by
  `termination_by structural xs`, so Lean checks that the Lean function ends
  with no measure and no proof from us (`samples/lists.agc`). `List.drop`
  halts only on a negative count (`builtin_list_drop`, `vm/builtins.c`), so
  `xs.drop(1)` of a list that is not empty is its tail. The model does not
  see the VM's call depth: a self-call that is not the last step halts with
  `RUNTIME-STACK-OVERFLOW` after about 10000 levels (`AGC_MAX_DEPTH`), so a
  theorem about such a function holds for the lists the VM can reach.
  Any other recursion, recursion through a block and mutual recursion are
  refused with the function's name.
  `partial` is not used: it gives nothing to prove.
- **Loops.** A `for` over a `List` or a range is a Lean `for ... in ... do`,
  with no fuel: each loop has an end. `a...b` and `a..b` are
  `Agentica.Range.exclusive` and `Agentica.Range.inclusive`
  (`Agentica/Prelude/Range.lean`): the VM reads the bounds once and the
  range is empty unless `a < b` (or `a <= b`), as in `lower_range_for`
  (`compiler/lower/lower_stmt.agc`). The Lean range lists every value, so a
  difftest case keeps its ranges small. `next` is `continue`, `break` is
  `break`, and `return` in a loop is `return`. A local that gets a new value
  is a `let mut`, and the new value is `x := v` (or `x ← v` when it can halt).
  A parameter that gets a new value starts with `let mut p := p`. `while`, a
  `for` over `Bytes` or a `Set`, and a `for` over a `Range` held in a
  variable are refused.
- **Cutoffs.** A job may name, per function, the places (`LINE:COLUMN`) of
  expressions the translator cannot write (`cutoffs` in
  `translator/main.agc`). A place is where an expression starts, as
  `std/analysis` gives it: line and column count from 1, and the column
  counts characters, not bytes. Where several expressions start at one place,
  the cutoff is the outermost one the translator meets. Each becomes
  `Agentica.cutoff`
  (`Agentica/Prelude/Cutoff.lean`), the outcome `.error .cutoff`: not a VM
  code (its code is `CUTOFF`), not `sorry` and not an axiom. A law is
  `.ok true` and every other theorem names its outcome, so none passes a path
  that reaches a cutoff: a proof about the function shows its guards keep the
  inputs it speaks of away from it. A theorem that a function halts states
  `Agentica.Halts r` (an error that is not `.cutoff`), since
  `∃ e, r = .error e` also holds at a cutoff. A cutoff on an expression the
  translator can write where it stands (with no cutoff inside it), or one
  that matches no expression, is refused. So is a law whose precondition
  reaches a cutoff, through its calls and the imports of every job
  (`cut_reach`): there the precondition is not `.ok true`, and the law would
  hold whatever the VM says. A law over a function with a cutoff stays
  allowed, since `.ok true` already rules the cutoff out. Nothing about the
  cut expression is trusted: the VM still runs it, and `scripts/difftest.py`
  does not compare a case whose Lean result is a cutoff (only in the
  functions of `CUTOFF_FUNCTIONS`; one anywhere else is a harness error).
  `volume` of ml's `shapes.agc` has two, in the messages of a negative
  dimension and of a product past `Int.MAX`, which interpolate a `List`. They
  are reachable, and they are the VM's `error`, never a halt:
  `volume_not_halts` and `volume_spec` of
  `Agentica/Ml/Tensor/ShapeRules/Proofs/Volume.lean` say so, and difftest
  checks each cutoff case against a Python oracle of the two messages (the
  `volume_error` of `scripts/difftest.py`). The law `volume_exact` of
  `ml/shape_laws.agc` keeps its precondition `volume_fits` away from both.
  `scripts/check.sh` lets a negative dimension through that precondition: the
  law is then proved false, since `volume` gives `.error .cutoff` (the hand
  proof also fails, but only because it states the guard's text). A hand
  theorem about a
  function that reaches a cutoff must not state `r ≠ .ok v` or
  `¬ r = .ok v`, and must not take `r = .ok v` as a hypothesis on a path
  that can reach the cutoff: those hold at a cutoff while the VM may give
  exactly `v` (`volume s ≠ .ok (.error m)` is provable at a negative
  dimension, where the VM returns that error). A cutoff in statement
  position is refused.

## Laws

A **law** is a `Bool` function that holds of every input; the shape of its
proposition, its precondition and its witness are on the site page. What the
design fixes:

- **Opt-in.** Only a name in a job's `laws` gets a proposition; every other
  function keeps its `M` type. A name in `requires` gets the implication and
  the witness instead.
- **The shape.** Every parameter is quantified, in the order of the source, and
  the body is `= .ok true`: a run that halts is not `.ok true`, and `.ok
  false` is not either. With a precondition, a runtime error in it makes the
  antecedent false, and a runtime error in the law cannot satisfy the
  consequent.
- **The witness.** An implication whose precondition never holds is vacuous,
  so a preconditioned law also gets `NAME_law_witness`. Both propositions are
  generated, and both are proved by hand; `scripts/check.sh` negates each half
  in a temporary project and requires the matching proof to fail.
- **No hardcoded example.** The translator reads the parameters and their
  types from `Analysis.bodies`, so the proposition follows the function. A
  precondition is called by position with the law's own parameters, so its
  parameter names need not agree.
- **Refused.** `translator/lean_test.agc` has a test for each refusal listed
  on the site page.
- **The proof.** The propositions are generated, so the proofs are not: they
  are written by hand in their own modules beside the generated file. A
  regenerated translation never carries a proof with it, and a law that stops
  holding breaks that module.
- **Laws over ml.** `ml/shape_laws.agc` states laws over the pinned vendor
  functions, such as `tiled_key_head_in_range` (with the precondition
  `tiled_key_head_valid`), `offset_in_range` (with `offset_valid`) and
  `split_landing_keeps_device` (with `split_landing_valid`). A law cannot live
  in the vendor file, which is pinned, so the job names that file's
  translation in `imports`, and the call is written by its full name.
  `offset_in_range` restates the contract that `Agentica/Model/Offset.lean`
  proves (`offset_lt`) over the translated code: the model stays as proof
  scaffolding, and the law is the statement a reader meets.
- **The differential test.** A law, and its precondition, run as ordinary
  `Bool` functions on both sides (`ten_div_mul` halts at `0` with a division
  by zero, where `small_divisor` is false). `scripts/lawtest.py` runs each law
  on the VM over those inputs.

## Layout and the `--check` mode

- `translator/`: `main.agc` lists the jobs (a `std/` module or a file of this
  repository or of `vendor/ml`, the functions to translate, the Lean file);
  `lean.agc` writes Lean from `Analysis.bodies`; `lean_test.agc` is its tests.
- A generated file says in its header that it is generated. The source of
  `Agentica/Std/Binary.lean` comes from the binary itself (`std/binary`
  without a buffer), so pinning the binary pins the source; the ml files are
  read from `vendor/ml` at `ml-commit`.
- A job reads one file. It may name another file's translation in its
  `imports` (the file it imports to its Lean namespace, which is also its
  module): a call to a function of that file is written by its full name and
  the function is not written again, and a named argument to such a call is
  refused, since the job's file carries no parameter names for it.
- `Agentica/Ml/Tensor/Shapes.lean` is from ml's `tensor/src/shapes.agc` and
  `Agentica/Ml/Tensor/Window.lean` from `tensor/src/tensor.agc`, both at
  `ml-commit`. `check_window` and `check_window_fits` are private to
  `tensor.agc`, so a law file cannot call them: `ml/shape_laws.agc` writes
  `window_valid`, a stricter copy of the guards (it adds `kernel >= 0` and
  `length + 2 * padding - kernel < Int.MAX`), and `window_valid_iff_guards`
  links it to the translated functions. A change of the `LINE:COLUMN` of a cutoff in
  `shapes.agc` moves the job. `scripts/ml-drift.sh` watches `shape_rules.agc`
  and `shapes.agc` whole, and from `tensor.agc` only the text of
  `check_window` and `check_window_fits`.
- `--check` translates again in memory and exits 1 naming each stale file. CI
  runs it with the pinned release.
