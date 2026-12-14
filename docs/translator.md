# The translator: design

The plan of #3: translate pure Agentica functions to Lean and prove things
about them. This page records the decisions. The first target is the
integer readers of `stdlib/binary.agc`: `Agentica/Std/Binary.lean` is their
translation, and `Agentica/Std/Binary/Proofs/` holds the theorems.

## What agentica gives today

Checked against agentica 0.43.0 (`stdlib/analysis.agc`,
`site/content/library/analysis.md`, the query commands of the CLI).

- `std/analysis` answers `check`, `outline` (declarations and signatures),
  `type_at`, `symbol`, `refs` and `native_modules`. The CLI has the same
  queries: `outline`, `type-at`, `symbol`, `refs`.
- It also has `bodies` (and `bodies_json`, agentica#1159): the functions of a
  file with their bodies as a typed tree, the resolved call targets and
  whether each is pure. It is experimental, its shape may change between
  releases, and it has no CLI form. `translator/` reads it.
- Inside the compiler, the checker keeps no typed tree either. `Checked`
  (`compiler/check/checker.agc`) is a set of side tables over the untyped
  AST: the type of each node by id, what each method call or field resolved
  to, and the prelude function each call of a prelude builtin runs.
  `bodies` (`compiler/analysis/bodies.agc`) builds its typed tree from the
  AST and these tables.
- agentica#1159 asked for `Analysis.bodies(session, path)` and its JSON form:
  the functions of a file with resolved types, the body as a typed tree with
  resolved call targets, whether each function is pure (with the reason when
  not), struct and enum types, and spans. It was written for an SMT tool,
  `agentica-lang/verify`, also written in Agentica.

## What the readers need

The readers, the writers and their helpers (`window`, `load*`, `bytes*`,
`pack`) use:

- `Int`: literals, `+`, `-` and unary `-` (they halt on overflow), `<` and
  `>`, `or`, and `shift_left`, `shift_right`, `bit_or`, `bit_and`;
- the sized types (agentica 0.43.0): a reader wraps its value to its type
  (`value.wrap_uint16`), a writer takes one and reads it back as an `Int`
  (`value.to_i`); `UInt64` has its own `shift_right`, `bit_and` and `to_i!`;
- `Bytes`: `data.size` (an alias of `Bytes.length`), `data[i]` (it halts
  outside the bytes), `+` and `Bytes.from_list`;
- `List[Int]`: list literals, `xs[i]` (it halts outside the list), `size`,
  `push`, `+`, `set`, `reverse` and `include?`;
- `Result`: `ok`, `error` with a message and a kind, `unwrap!`, and `try` as
  a statement and as an expression;
- a string interpolation of `String` and `Int`;
- local bindings and new values of locals and parameters, `if`, `return`,
  `for` over a `List` or a literal range with `next` and `break`, calls
  of private functions of the same file, and calls of functions of another
  file where the job names that file's translation in `imports`.

The float readers and writers need `Float.from_bits` and `Float.to_bits`:
a later step.

## Options

1. **Written in Agentica, on `std/analysis`** with #1159. It reads the
   checker's own answer: the resolved types, call targets and purity come
   from the same code the VM runs. The same shape serves `verify`. It is
   blocked until a release has #1159.
2. **A tool that reads a JSON dump** of the checked program, written in Lean
   as a `lake exe`. #1159 already gives a versioned JSON form, so this adds
   only a CLI command in agentica.
3. **Its own front end** (parser and type rules of the subset). It is not
   blocked. But it is a second copy of the checker: method resolution,
   literal types, `try`, default arguments and the prelude builtins. A
   difference from the checker is a wrong translation that a proof cannot
   catch, and the differential tests catch only the inputs they try.

**Recommendation: option 1.** One language for `verify` and this tool, so
they share the reading of the tree, and no tree decoder to write in Lean.
Until #1159 ships, this repo grows the prelude
(below), writes more hand translations as goldens, and builds the
differential harness, so the translator is the last piece.

What #1159 must give for step 1:

- every function of a file, private ones too (the readers call private
  helpers), with its linked name, and its generic parameters and the type
  arguments of each generic call;
- the typed tree of the step 1 subset: literals, locals and rebinding, calls
  with the resolved target (user function, or builtin such as `Int.shift_left`
  and `Bytes.at` for `data[i]`), operators with their operand type, `and`,
  `or`, `not`, `if`/`elsif`/`else`, `case` with patterns, `return`, `try`,
  `ok`/`error`, `Optional`, and the parts of a string interpolation with
  their types;
- purity, through every call, with the reason when a function is impure. A
  builtin that can halt (`+`, `b[i]`, `unwrap!`) still counts as pure: the
  halt is a value of the model;
- the body of a prelude builtin that is written in Agentica (`Checked.bodies`),
  or its name, so the prelude can model it;
- a span on every node, and a version field in the JSON;
- a release that this repo can pin.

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
  `volume` of ml's `torch_shapes.agc` has one, in the message of a negative
  dimension, which interpolates a `List`; `volume_matches` of
  `ml/shape_laws.agc` proves it unreached under its precondition
  (`Agentica/Ml/Tensor/ShapeRules/Proofs/Volume.lean`). `scripts/check.sh`
  lets a negative dimension through the precondition: the law is then proved
  false, since `volume` gives `.error .cutoff` (the hand proof also fails,
  but only because it states the guard's text). A hand theorem about a
  function that reaches a cutoff must not state `r ≠ .ok v` or
  `¬ r = .ok v`, and must not take `r = .ok v` as a hypothesis on a path
  that can reach the cutoff: those hold at a cutoff while the VM may give
  exactly `v` (`volume s ≠ .ok (.error m)` is provable at a negative
  dimension, where the VM returns that error). A cutoff in statement
  position is refused.
- **Not modelled.** The stack depth (`RUNTIME-STACK-OVERFLOW`), the step
  limit (`RUNTIME-STEP-LIMIT`, `--max-steps`) and memory. A theorem may give
  a value where the VM runs out of them.

## Laws

A **law** is a function `NAME` that returns `Bool`: it says that a property
holds of every input. A job may list it in `laws`, and then the translator
writes one more declaration after the functions, `NAME_law`:

```lean
def sum_empty_range_law : Prop :=
  ∀ (a : AInt), Agentica.Samples.Loops.sum_empty_range a = .ok true
```

A law may carry a **precondition**: another `Bool` function over the same
parameters, named in the job's `requires` map (`requires: {"ten_div_mul":
"small_divisor"}`). Then `NAME_law` is the implication from the precondition,
and the translator writes one more declaration, `NAME_law_witness`, that the
precondition holds for some input:

```lean
def ten_div_mul_law : Prop :=
  ∀ (n : AInt), Agentica.Samples.Loops.small_divisor n = .ok true → Agentica.Samples.Loops.ten_div_mul n = .ok true

def ten_div_mul_law_witness : Prop :=
  ∃ (n : AInt), Agentica.Samples.Loops.small_divisor n = .ok true
```

- **Opt-in.** Only a name in a job's `laws` gets a proposition; every other
  function keeps its `M` type. A name in `requires` gets the implication and
  the witness instead. `samples/loops.agc` lists two laws today, `ten_div_mul`
  with the precondition `small_divisor`.
- **The shape.** Every parameter is quantified, in the order of the source
  (`∀ (a b : AInt)`), and the body is `= .ok true`. A translated function
  returns `M Bool`, so `.ok b` is a run that ended with `b`; a `halt` (a
  runtime error) is not `.ok true`, and `.ok false` is not either. So the law
  says the property holds and the run finishes. With a precondition the body
  is that implication for every input: a runtime error in the precondition is
  not `.ok true`, so the antecedent is false there, and a runtime error in
  the law cannot satisfy the consequent.
- **The witness.** An implication whose precondition never holds is vacuous,
  so a preconditioned law also gets `NAME_law_witness`: some input makes the
  precondition `.ok true`. Both propositions are generated, and both are
  proved by hand; `scripts/check.sh` negates each half in a temporary project
  and requires the matching proof to fail.
- **No hardcoded example.** The translator reads the parameters and their
  types from `Analysis.bodies`, so the proposition follows the function: its
  arity, its types and its name. A precondition is called by position with
  the law's own parameters, so its parameter names need not agree. Nothing in
  the translator names a parameter or a value.
- **Refused, with the reason.** A law that is not one of the job's roots, is
  not a `Bool` function, is not a function of the file, is listed twice, or
  whose `NAME_law` name is already a function of the file. The same for a
  precondition: it must be a `Bool` function of the job's roots over the
  law's parameters (the same arity and parameter types, in order), it must
  not be the law itself, a `requires` entry must name a law in `laws`, and
  `NAME_law_witness` must not already be a function of the file.
  `translator/lean_test.agc` has a test for each.
- **The proof.** The propositions are generated, so the proofs are not: they
  are written by hand in their own modules beside the generated file
  (`Agentica/Samples/Loops/Proofs/SumEmptyRange.lean` for the unconditional
  law, `Agentica/Samples/Loops/Proofs/TenDivMul.lean` for both halves of the
  preconditioned one, by cases on the four values its precondition allows).
  A regenerated translation never carries a proof with it, and a law that
  stops holding breaks that module.
- **A law over ml.** `ml/shape_laws.agc` states `tiled_key_head_in_range` over
  ml's `tiled_key_head`, with the precondition `tiled_key_head_valid`
  (`v_index >= 0 and k_heads >= 1`, the guards of the function): where it
  holds, the head it returns lies in `0...k_heads`. The law cannot live in the
  vendor file, which is pinned, so its job names that file's translation in
  `imports` and the call is written by its full name there. The proof is
  `Agentica/Ml/Tensor/ShapeRules/Proofs/TiledKeyHeadRange.lean`, by the
  prelude's range for a remainder.
- **A hand model restated as a law.** `ml/shape_laws.agc` also states
  `offset_in_range` over ml's `offset`, with the precondition `offset_valid`
  (the index inside the box of the shape, lengths and volume fitting in an
  `Int`): where it holds, the offset lies in `0...offset_volume(shape)`. This
  is the contract `Agentica/Model/Offset.lean` already proves (`offset_lt`),
  restated over the translated code, so the model stays as proof scaffolding
  and the law is the statement a reader meets. The proof is
  `Agentica/Ml/Tensor/ShapeRules/Proofs/OffsetRange.lean`, reading the
  precondition backwards to the bridge of `Proofs/Offset.lean`.
- **The differential test.** `Diff/Main.lean` and `diff/run.agc` run a law,
  and its precondition when it has one, as ordinary `Bool` functions on both
  sides, at the edges of `Int` and at random values (`ten_div_mul` halts at
  `0` with a division by zero, where `small_divisor` is false). A law the
  translator wrote but the VM refuses shows there. `scripts/lawtest.py`
  runs each law on the VM over those inputs and fails where the precondition
  holds and the law is not `true`.

## Layout and the `--check` mode

- `translator/`: the Agentica program. `main.agc` lists the jobs (a `std/`
  module or a file of this repository or of `vendor/ml`, the functions to
  translate, the Lean file); `lean.agc` writes Lean
  from `Analysis.bodies`; `lean_test.agc` is its tests (`agentica test
  translator`).
- `Agentica/Std/Binary.lean`: generated from `std/binary`, with the integer
  readers and writers, `read_frame_length`, `frame` and the helpers they
  call. Its header says that it is generated. The source comes from the
  binary itself (`std/binary` without a buffer), so pinning the binary pins
  the source.
- `Agentica/Std/Binary/Proofs/`: the theorems about the generated code,
  written by hand, one file per group of readers, then `Write.lean` (the
  writers), `RoundTrip.lean` (each writer read back) and `Frame.lean`.
- `Agentica/Samples/Loops.lean`: generated from `samples/loops.agc`, with the
  loops, the law `sum_empty_range`, and the preconditioned law `ten_div_mul`
  with its witness. `Agentica/Samples/Loops/Proofs/` proves them by hand.
- `Agentica/Ml/Tensor/ShapeRules.lean`: generated from ml's
  `tensor/src/shape_rules.agc`, read from `vendor/ml`. `scripts/ml.sh` puts
  the commit of `ml-commit` there, so that file pins the source as the
  binary pins `std/`. The file has no imports; a job reads one file. A job
  may name another file's translation in its `imports` (the file it imports
  to its Lean namespace, which is also its module): a call to a function of
  that file is written by its full name there and the function is not written
  again, and a named argument to such a call is refused, since the job's file
  carries no parameter names for it. `ml/shape_laws.agc` uses this to state
  its law over `tiled_key_head` without touching the pinned vendor file; its
  translation is `Agentica/Ml/Tensor/ShapeRules/Laws.lean`.
- `Agentica/Ml/Tensor/TorchShapes.lean`: generated from ml's
  `tensor/src/torch_shapes.agc` at `ml-commit`. At ml main that file is gone:
  `volume` moved to `tensor/src/shapes.agc`, with an overflow check and a
  second `List` interpolation. The next `ml-commit` bump must move this job
  and the `LINE:COLUMN` of its cutoff. `scripts/ml-drift.sh` watches only
  `shape_rules.agc`.
- `agentica translator/main.agc` writes the files; `--check` translates
  again in memory and exits 1 naming each stale file. CI runs it with the
  pinned release.
- The differential test: a `lake exe` and an `.agc` program print the results
  of the same inputs, and a script compares the values and the diagnostic
  codes.

## The prelude needs first

Each with its VM contract, in its own PR (all in `Agentica/Prelude/` now):

- `AInt.add`, `AInt.sub`: `RUNTIME-INTEGER-OVERFLOW` on signed overflow
  (`vm/interp.c`, `agc_op_add_i`, `agc_op_sub_i`).
- `AInt.lt`, `AInt.le`, `AInt.gt`, `AInt.ge`, `AInt.eq`: signed comparisons.
- `AInt.shift_left`, `AInt.shift_right` (`vm/numbers.c`): a negative count
  is `RUNTIME-INVALID-COUNT`, and a count of 64 or more gives 0 (or -1 for
  `shift_right` of a negative value). `AInt.bit_or`, `AInt.bit_and`.
- `String.from_int` (`n.to_s`): the decimal digits, for interpolation
  (`vm/builtins.c`, `builtin_from_int`).
- `Bytes`, `Bytes.length` (`vm/bytes.c`, `builtin_length`), and `Bytes.at`
  (`b[i]`, `builtin_at`): a byte from 0 to 255, or
  `RUNTIME-INDEX-OUT-OF-RANGE`.
- `Result`, and `RuntimeError` with the codes above.
