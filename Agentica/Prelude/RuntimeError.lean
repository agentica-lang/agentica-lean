/-!
# Runtime errors

A runtime error halts an Agentica program with a diagnostic code. In Lean it
is a value of `RuntimeError`, and code that can halt runs in
`M := Except RuntimeError`. It is not an Agentica `Result`: a `Result` is a
value the program handles, a runtime error ends it.

There is one constructor per diagnostic code of the VM, and one more,
`cutoff`, which is not a VM code: it marks an expression the translator was
told to leave out (`Agentica/Prelude/Cutoff.lean`). The VM never gives it.
-/

namespace Agentica

/-- The runtime errors of the builtins modelled so far: one constructor per
diagnostic code. -/
inductive RuntimeError where
  /-- A count outside its allowed range, for example a negative shift. -/
  | invalidCount
  /-- Signed overflow of `+`, `-`, `*`, `MIN / -1` or unary `-` (`vm/interp.c`,
  `agc_op_add_i`, `agc_op_mul_i`, `agc_op_div_i`, `agc_op_neg_i`). -/
  | integerOverflow
  /-- `x / 0` or `x % 0` on `Int` (`vm/interp.c`, `agc_op_div_i`, `agc_op_mod_i`). -/
  | divisionByZero
  /-- An index outside a collection, for example `b[i]` outside the bytes. -/
  | indexOutOfRange
  /-- `r.unwrap!` on an error (`vm/builtins.c`, `builtin_result_unwrap`). -/
  | unwrapError
  /-- Not a VM code: the translation reached a cutoff, an expression it does
  not model (`Agentica.cutoff`). A theorem that a function is `.ok` or halts
  with a `RUNTIME-` code shows that it is never reached. -/
  | cutoff
  deriving DecidableEq, Repr

/-- The diagnostic code, as the VM reports it. -/
def RuntimeError.code : RuntimeError → String
  | .invalidCount => "RUNTIME-INVALID-COUNT"
  | .integerOverflow => "RUNTIME-INTEGER-OVERFLOW"
  | .divisionByZero => "RUNTIME-DIVISION-BY-ZERO"
  | .indexOutOfRange => "RUNTIME-INDEX-OUT-OF-RANGE"
  | .unwrapError => "RUNTIME-UNWRAP-ERROR"
  | .cutoff => "CUTOFF"

/-- Code that can halt: translated functions and the builtins that can fail. -/
abbrev M := Except RuntimeError

end Agentica
