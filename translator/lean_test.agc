import Analysis from "std/analysis"
import Lean from "lean"

CUT_SOURCE = <<~AGC
  def total(shape: List[Int]) -> Result[Int]
    sum = 0
    for d in shape
      return error("negative in \#{shape}") if d < 0
      sum = sum + d
    end
    ok(sum)
  end
AGC

def test_writes_branches_and_short_circuits() -> Result[Void]
  source = <<~AGC
    def pick(at: Int, flag: Bool) -> Result[Int]
      if at > 0 and flag
        return ok(at)
      elsif at == 0
        return error("zero")
      else
        return error("at \#{at}", kind: "argument")
      end
    end
  AGC
  text = try translate(source, ["pick"])
  Test.eq(
    body(text),
    <<~LEAN,
    def pick («at» : AInt) (flag : Bool) : M (Result AInt) := do
      if (if Agentica.AInt.gt «at» (Agentica.AInt.ofInt 0) then flag else false) then
        return .ok «at»
      else
        if Agentica.AInt.eq «at» (Agentica.AInt.ofInt 0) then
          return .error { message := "zero" }
        else
          return .error { kind := "argument", message := "at " ++ Agentica.String.from_int «at» }
  LEAN
  )
end

def test_binds_try_inside_an_expression() -> Result[Void]
  source = <<~AGC
    def half(n: Int) -> Result[Int]
      return error("odd") if n.bit_and(1) == 1

      ok(n.shift_right(1))
    end

    def quarter(n: Int) -> Result[Int] = ok((try half(n)).shift_right(1))
  AGC
  text = try translate(source, ["quarter"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def quarter (n : AInt) : M (Result AInt) := do
      match ← Agentica.Out.half n with
      | .error e => return .error e
      | .ok t1 =>
        let t2 ← Agentica.AInt.shift_right t1 (Agentica.AInt.ofInt 1)
        return .ok t2
  LEAN
    ),
    text,
  )
end

def test_writes_sized_types_and_their_literals() -> Result[Void]
  source = <<~AGC
    def low(value: UInt64) -> Int = value.shift_right(8).bit_and(255).to_i!

    def narrow(n: Int) -> UInt16 = n.wrap_uint16

    def widen(n: Int8) -> Int = n.to_i
  AGC
  text = try translate(source, ["low", "narrow", "widen"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def low (value : AUInt64) : M AInt := do
      let t1 ← Agentica.AUInt64.shift_right value (Agentica.AInt.ofInt 8)
      let t2 := Agentica.AUInt64.bit_and t1 (Agentica.AUInt64.ofInt 255)
      Agentica.AUInt64.to_i! t2

    def narrow (n : AInt) : M AUInt16 := do
      return Agentica.AInt.wrap_uint16 n

    def widen (n : AInt8) : M AInt := do
      return Agentica.AInt8.to_i n
  LEAN
    ),
    text,
  )
end

def test_writes_lists_and_a_for_over_a_list() -> Result[Void]
  source = <<~AGC
    def strides(shape: List[Int]) -> List[Int]
      out: List[Int] = []
      acc = 1
      for d in shape.reverse
        out = out.push(acc)
        acc = acc + d
      end

      return out if out.include?(0)

      (out + [shape.size]).set(0, shape[1])
    end
  AGC
  text = try translate(source, ["strides"])
  Test.eq(
    body(text),
    <<~LEAN,
    def strides (shape : List AInt) : M (List AInt) := do
      let mut out := ([] : List AInt)
      let mut acc := (Agentica.AInt.ofInt 1)
      for d in Agentica.List.reverse shape do
        out := Agentica.List.append out acc
        acc ← Agentica.AInt.add acc d
      if Agentica.List.include? out (Agentica.AInt.ofInt 0) then
        return out
      let t1 ← Agentica.List.at shape (Agentica.AInt.ofInt 1)
      Agentica.List.set (Agentica.List.plus out [(Agentica.List.size shape)]) (Agentica.AInt.ofInt 0) t1
  LEAN
  )
end

def test_gives_a_new_value_from_try_in_a_loop() -> Result[Void]
  source = <<~AGC
    def step(n: Int) -> Result[Int]
      return error("negative") if n < 0

      ok(n + 1)
    end

    def walk(n: Int) -> Result[Int]
      at = 0
      for _ in 0..n
        at = try step(at)
      end

      ok(at)
    end
  AGC
  text = try translate(source, ["walk"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def walk (n : AInt) : M (Result AInt) := do
      let mut «at» := (Agentica.AInt.ofInt 0)
      for _ in Agentica.Range.inclusive (Agentica.AInt.ofInt 0) n do
        match ← Agentica.Out.step «at» with
        | .error e => return .error e
        | .ok t1 =>
          «at» := t1
      return .ok «at»
  LEAN
    ),
    text,
  )
end

def test_gives_a_parameter_a_new_value() -> Result[Void]
  source = <<~AGC
    def bump(n: Int) -> Int
      n = n + 1
      n
    end
  AGC
  text = try translate(source, ["bump"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def bump (n : AInt) : M AInt := do
      let mut n := n
      n ← Agentica.AInt.add n (Agentica.AInt.ofInt 1)
      return n
  LEAN
    ),
    text,
  )
end

def test_refuses_include_on_a_list_of_strings() -> Result[Void]
  source = <<~AGC
    def has(xs: List[String]) -> Bool
      xs.include?("a")
    end
  AGC
  refused(source, ["has"], "include? on a List[String]")
end

def test_refuses_a_for_over_a_set() -> Result[Void]
  source = <<~AGC
    def count(items: Set[Int]) -> Int
      n = 0
      for _ in items
        n = n + 1
      end
      n
    end
  AGC
  refused(source, ["count"], "Set")
end

def test_gives_a_new_value_to_a_local_from_try() -> Result[Void]
  source = <<~AGC
    def step(n: Int) -> Result[Int]
      return error("negative") if n < 0

      ok(n + 1)
    end

    def walk(start: Int, n: Int) -> Result[Int]
      at = try step(start)
      for x in [n]
        _ = try step(x)
        at = try step(at)
      end

      ok(at)
    end
  AGC
  text = try translate(source, ["walk"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def walk (start n : AInt) : M (Result AInt) := do
      match ← Agentica.Out.step start with
      | .error e => return .error e
      | .ok t1 =>
        let mut «at» := t1
        for x in [n] do
          match ← Agentica.Out.step x with
          | .error e => return .error e
          | .ok _ =>
            match ← Agentica.Out.step «at» with
            | .error e => return .error e
            | .ok t2 =>
              «at» := t2
        return .ok «at»
  LEAN
    ),
    text,
  )
end

def test_ends_a_loop_body_after_a_let() -> Result[Void]
  source = <<~AGC
    def check(xs: List[Int]) -> Void
      for i in 0...xs.size
        _ = xs[i]
      end
    end
  AGC
  text = try translate(source, ["check"])
  Test.assert(text.include?("    let _ ← Agentica.List.at xs i\n    Pure.pure ()\n"), text)
end

def test_keeps_an_index_as_a_statement() -> Result[Void]
  source = <<~AGC
    def check(xs: List[Int]) -> Int
      for i in 0...3
        xs[i]
      end
      xs.size
    end
  AGC
  text = try translate(source, ["check"])
  Test.assert(text.include?("    let _ ← Agentica.List.at xs i\n    Pure.pure ()\n"), text)
end

def test_writes_mul_div_and_mod() -> Result[Void]
  source = <<~AGC
    def cell(at: Int, group: Int, seq: Int) -> Int
      (at % group) * seq + at / group
    end
  AGC
  text = try translate(source, ["cell"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def cell («at» group seq : AInt) : M AInt := do
      let t1 ← Agentica.AInt.mod «at» group
      let t2 ← Agentica.AInt.mul t1 seq
      let t3 ← Agentica.AInt.div «at» group
      Agentica.AInt.add t2 t3
  LEAN
    ),
    text,
  )
end

def test_refuses_division_on_floats() -> Result[Void]
  source = <<~AGC
    def half(x: Float) -> Float
      x / 2.0
    end
  AGC
  refused(source, ["half"], "Float")
end

def test_refuses_a_for_over_bytes() -> Result[Void]
  source = <<~AGC
    def total(data: Bytes) -> Int
      sum = 0
      for b in data
        sum = sum + b
      end

      sum
    end
  AGC
  refused(source, ["total"], "a for over Bytes")
end

def test_runs_named_arguments_in_source_order() -> Result[Void]
  source = <<~AGC
    def sub2(a: Int, b: Int) -> Int = a - b

    def use(x: Int, data: Bytes) -> Int = sub2(b: x + 9223372036854775807, a: data[5])
  AGC
  text = try translate(source, ["use"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def use (x : AInt) (data : Bytes) : M AInt := do
      let t1 ← Agentica.AInt.add x (Agentica.AInt.ofInt 9223372036854775807)
      let t2 ← Agentica.Bytes.at data (Agentica.AInt.ofInt 5)
      Agentica.Out.sub2 t2 t1
  LEAN
    ),
    text,
  )
end

def test_keeps_its_names_apart_from_the_source_names() -> Result[Void]
  source = <<~AGC
    def pure(b: Bool) -> Bool = !b

    def t1(n: Int) -> Result[Int] = ok(n)

    def f(a: Bool, n: Int, m: Int) -> Result[Bool]
      x = pure(a)
      y = try t1(n)
      ok(x and y > m)
    end

    def g(window: Bool) -> Bool = window(window)

    def window(w: Bool) -> Bool = w
  AGC
  text = try translate(source, ["f", "g"])
  try Test.assert(text.include?("let x ← Agentica.Out.pure a\n"), text)
  try Test.assert(text.include?("match ← Agentica.Out.t1 n with\n"), text)
  try Test.assert(!text.include?("let t1 "), text)
  Test.assert(text.include?("Agentica.Out.window window\n"), text)
end

def test_writes_try_in_a_condition_inside_its_arm() -> Result[Void]
  source = <<~AGC
    def pos(n: Int) -> Result[Int]
      return error("neg") if n < 0

      ok(n)
    end

    def cond_try(n: Int) -> Result[Int]
      if (try pos(n)) > 1
        return ok(1)
      end
      ok(2)
    end
  AGC
  text = try translate(source, ["cond_try"])
  Test.assert(
    text.include?(
      <<~LEAN,
    def cond_try (n : AInt) : M (Result AInt) := do
      match ← Agentica.Out.pos n with
      | .error e => return .error e
      | .ok t1 =>
        if Agentica.AInt.gt t1 (Agentica.AInt.ofInt 1) then
          return .ok (Agentica.AInt.ofInt 1)
        return .ok (Agentica.AInt.ofInt 2)
  LEAN
    ),
    text,
  )
end

def test_wraps_an_int_interpolation_as_an_argument() -> Result[Void]
  source = <<~AGC
    def h(s: String) -> String = s

    def k(n: Int) -> String = h("\#{n}")
  AGC
  text = try translate(source, ["k"])
  Test.assert(text.include?("  Agentica.Out.h (Agentica.String.from_int n)\n"), text)
end

def test_refuses_an_error_with_a_code() -> Result[Void]
  refused("def m(n: Int) -> Result[Int] = error(\"x\", code: 3)\n", ["m"], "code, details or cause")
end

def test_refuses_try_on_the_right_of_or() -> Result[Void]
  source = <<~AGC
    def g(n: Int) -> Result[Int] = ok(n)

    def f(a: Bool, n: Int) -> Result[Bool] = ok(a or (try g(n)) > 0)
  AGC
  refused(source, ["f"], "try on the right of or")
end

def test_refuses_an_impure_function() -> Result[Void]
  source = <<~AGC
    def shout(n: Int) -> Int
      puts(n)
      n
    end
  AGC
  refused(source, ["shout"], "shout: not pure")
end

def test_writes_structural_recursion_on_a_list() -> Result[Void]
  source = <<~AGC
    def total(items: List[Int], start: Int) -> Int
      return start if items.empty?

      total(start: start + items[0], items: items.drop(1))
    end
  AGC
  text = try translate(source, ["total"])
  Test.eq(
    body(text),
    <<~LEAN,
    def total (items : List AInt) (start : AInt) : M AInt := do
      match items with
      | [] =>
        return start
      | _ :: t1 =>
        let t2 ← Agentica.List.at items (Agentica.AInt.ofInt 0)
        let t3 ← Agentica.AInt.add start t2
        Agentica.Out.total t1 t3
    termination_by structural items
  LEAN
  )
end

def test_writes_structural_recursion_from_an_if_else() -> Result[Void]
  source = <<~AGC
    def count(items: List[Int]) -> Int
      if items.size == 0
        0
      else
        1 + count(items.drop(1))
      end
    end
  AGC
  text = try translate(source, ["count"])
  try Test.assert(text.include?("| _ :: t1 =>\n    let t2 ← Agentica.Out.count t1\n"), text)
  Test.assert(text.include?("termination_by structural items"), text)
end

def test_runs_a_halting_argument_before_the_call_to_itself() -> Result[Void]
  source = <<~AGC
    def sa(items: List[Int], k: Int) -> Int
      return k if items.empty?

      sa(items.drop(1), 10 / k)
    end
  AGC
  text = try translate(source, ["sa"])
  Test.eq(
    body(text),
    <<~LEAN,
    def sa (items : List AInt) (k : AInt) : M AInt := do
      match items with
      | [] =>
        return k
      | _ :: t1 =>
        let t2 ← Agentica.AInt.div (Agentica.AInt.ofInt 10) k
        Agentica.Out.sa t1 t2
    termination_by structural items
  LEAN
  )
end

def test_writes_a_call_to_itself_inside_an_argument() -> Result[Void]
  source = <<~AGC
    def so(items: List[Int], k: Int) -> Int
      return k if items.empty?

      so(items.drop(1), so(items.drop(1), k))
    end
  AGC
  text = try translate(source, ["so"])
  Test.eq(
    body(text),
    <<~LEAN,
    def so (items : List AInt) (k : AInt) : M AInt := do
      match items with
      | [] =>
        return k
      | _ :: t1 =>
        let t2 ← Agentica.Out.so t1 k
        Agentica.Out.so t1 t2
    termination_by structural items
  LEAN
  )
end

def test_names_the_list_of_a_recursion_of_another_shape() -> Result[Void]
  source = <<~AGC
    def two(items: List[Int]) -> Int
      if items.empty?
        return 0
      elsif items.size == 1
        return 1
      end
      two(items.drop(1))
    end
  AGC
  refused(source, ["two"], "two: recursion is translated only on the tail of a List parameter xs (here: items)")
end

def test_refuses_recursion() -> Result[Void]
  source = <<~AGC
    def down(n: Int) -> Int
      return 0 if n <= 0

      down(n - 1)
    end
  AGC
  refused(source, ["down"], "down: recursion is translated only on the tail of a List parameter")
end

def test_refuses_recursion_on_more_than_the_tail() -> Result[Void]
  source = <<~AGC
    def skip(items: List[Int]) -> Int
      return 0 if items.empty?

      1 + skip(items.drop(2))
    end
  AGC
  refused(source, ["skip"], "skip: calls itself without items.drop(1) in place of items")
end

def test_refuses_recursion_where_the_list_is_empty() -> Result[Void]
  source = <<~AGC
    def loop(items: List[Int]) -> Int
      return loop(items) if items.empty?

      loop(items.drop(1))
    end
  AGC
  refused(source, ["loop"], "loop: calls itself where items is empty")
end

def test_refuses_recursion_on_a_list_that_gets_a_new_value() -> Result[Void]
  source = <<~AGC
    def again(items: List[Int]) -> Int
      return 0 if items.empty?

      items = items.push(1)
      again(items.drop(1))
    end
  AGC
  refused(source, ["again"], "again: its list items gets a new value")
end

def test_refuses_an_empty_branch_that_does_not_return() -> Result[Void]
  source = <<~AGC
    def fall(items: List[Int]) -> Int
      if items.empty?
        x = 1
      end
      fall(items.drop(1))
    end
  AGC
  refused(source, ["fall"], "fall: the branch where items is empty must return")
end

def test_refuses_recursion_inside_a_block() -> Result[Void]
  source = <<~AGC
    def deep(items: List[Int]) -> Int
      return 0 if items.empty?

      [1].map { |k| deep(items.drop(1)) + k }.size
    end
  AGC
  refused(source, ["deep"], "deep: calls itself inside a block")
end

def test_refuses_mutual_recursion() -> Result[Void]
  source = <<~AGC
    def even(items: List[Int]) -> Bool
      return true if items.empty?

      odd(items.drop(1))
    end

    def odd(items: List[Int]) -> Bool
      return false if items.empty?

      even(items.drop(1))
    end
  AGC
  refused(source, ["even"], "even: mutual recursion (even -> odd -> even) is not translated")
end

def test_refuses_a_loop() -> Result[Void]
  source = <<~AGC
    def count(n: Int) -> Int
      i = 0
      while i < n
        i += 1
      end
      i
    end
  AGC
  refused(source, ["count"], "is a later step")
end

def test_writes_a_law_as_a_prop() -> Result[Void]
  source = <<~AGC
    def even(n: Int) -> Bool = n.bit_and(1) == 0

    def even_zero(n: Int) -> Bool = !even(n)
  AGC
  text = try translate_laws(source, ["even_zero"], ["even_zero"])
  try Test.assert(
    text.include?(
      <<~LEAN,
    /-- The law `even_zero`: its `Bool` is true whatever the input. A runtime
    error is not success. -/
    def even_zero_law : Prop :=
      ∀ (n : AInt), Agentica.Out.even_zero n = .ok true
  LEAN
    ),
    text,
  )

  try Test.assert(
    text.include?("def even_zero_law : Prop :=\n  ∀ (n : AInt), Agentica.Out.even_zero n = .ok true\n"),
    text,
  )

  Test.assert(text.end_with?("\n\nend Agentica.Out\n"), text)
end

def test_writes_a_law_over_every_parameter() -> Result[Void]
  source = <<~AGC
    def below(a: Int, b: Int) -> Bool = a < b

    def below_self(a: Int, b: Int) -> Bool = !(below(a, a)) and !(below(b, b))
  AGC
  text = try translate_laws(source, ["below_self"], ["below_self"])
  Test.assert(text.include?("\n  ∀ (a b : AInt), Agentica.Out.below_self a b = .ok true\n"), text)
end

def test_writes_a_law_only_for_the_laws() -> Result[Void]
  source = "def even(n: Int) -> Bool = n.bit_and(1) == 0\n"
  text = try translate_laws(source, ["even"], [])
  Test.assert(!text.include?("_law : Prop"), text)
end

def test_refuses_a_law_that_does_not_return_Bool() -> Result[Void]
  source = <<~AGC
    def half(n: Int) -> Result[Int] = ok(n)

    def at_most(n: Int) -> Int = n
  AGC
  refused_law(source, ["at_most", "half"], ["at_most"], "at_most: a law returns Bool")
end

def test_refuses_a_law_that_is_not_a_function() -> Result[Void]
  source = "def even(n: Int) -> Bool = n.bit_and(1) == 0\n"
  refused_law(source, ["even"], ["even", "even_missing"], "even_missing: no such function with a body")
end

def test_refuses_a_law_listed_twice() -> Result[Void]
  source = "def even(n: Int) -> Bool = n.bit_and(1) == 0\n"
  refused_law(source, ["even"], ["even", "even"], "even: listed twice in laws")
end

def test_refuses_a_law_whose_prop_name_is_taken() -> Result[Void]
  source = <<~AGC
    def even(n: Int) -> Bool = n.bit_and(1) == 0

    def even_law(n: Int) -> Bool = even(n)
  AGC
  refused_law(source, ["even", "even_law"], ["even"], "even: the name even_law of its law is a function")
end

def test_refuses_a_law_that_is_not_a_root() -> Result[Void]
  source = <<~AGC
    def even(n: Int) -> Bool = n.bit_and(1) == 0

    def even_zero(n: Int) -> Bool = even(n)
  AGC
  try refused_law(source, ["even"], ["even_zero"], "even_zero: a law is a function of the job's roots")
  refused_law(source, ["even_zero"], ["even"], "even: a law is a function of the job's roots")
end

def test_writes_a_law_with_no_parameters() -> Result[Void]
  source = <<~AGC
    def zero() -> Bool = 0 == 0

    def is_zero() -> Bool = zero()
  AGC
  text = try translate_laws(source, ["is_zero"], ["is_zero"])
  Test.assert(text.include?("def is_zero_law : Prop :=\n  Agentica.Out.is_zero = .ok true\n"), text)
end

def test_writes_a_law_over_a_list_parameter() -> Result[Void]
  source = <<~AGC
    def empty?(xs: List[Int]) -> Bool = xs.size == 0

    def none_in(xs: List[Int], v: Int) -> Bool = !xs.include?(v) or empty?(xs)
  AGC
  text = try translate_laws(source, ["none_in"], ["none_in"])
  Test.assert(text.include?("∀ (xs : List AInt) (v : AInt), Agentica.Out.none_in xs v = .ok true\n"), text)
end

def test_escapes_a_law_parameter_that_is_a_keyword() -> Result[Void]
  source = "def self(at: Int) -> Bool = at == at\n"
  text = try translate_laws(source, ["self"], ["self"])
  Test.assert(text.include?("∀ («at» : AInt), Agentica.Out.self «at» = .ok true\n"), text)
end

def test_writes_a_law_with_a_precondition() -> Result[Void]
  source = <<~AGC
    def in_range(n: Int) -> Bool = 0 <= n and n <= 2

    def double_half(n: Int) -> Bool = n / 2 * 2 == n
  AGC
  text = try translate_requires(source, ["in_range", "double_half"], ["double_half"], {"double_half": "in_range"})
  try Test.assert(
    text.include?(
      <<~LEAN,
    /-- The law `double_half` under the precondition `in_range`: if `in_range` is
    `.ok true` for an input, `double_half` is `.ok true` too. A runtime error
    in either is not success. -/
    def double_half_law : Prop :=
      ∀ (n : AInt), Agentica.Out.in_range n = .ok true → Agentica.Out.double_half n = .ok true

    /-- The witness that the precondition `in_range` of the law `double_half` is
    `.ok true` for some input, so the law is not vacuous. -/
    def double_half_law_witness : Prop :=
      ∃ (n : AInt), Agentica.Out.in_range n = .ok true
  LEAN
    ),
    text,
  )

  Test.assert(text.end_with?("\n\nend Agentica.Out\n"), text)
end

def test_writes_a_law_with_a_precondition_over_no_parameters() -> Result[Void]
  source = <<~AGC
    def ready() -> Bool = 0 == 0

    def is_ready() -> Bool = 0 == 1
  AGC
  text = try translate_requires(source, ["ready", "is_ready"], ["is_ready"], {"is_ready": "ready"})
  try Test.assert(
    text.include?("def is_ready_law : Prop :=\n  Agentica.Out.ready = .ok true → Agentica.Out.is_ready = .ok true\n"),
    text,
  )

  Test.assert(text.include?("def is_ready_law_witness : Prop :=\n  Agentica.Out.ready = .ok true\n"), text)
end

def test_writes_a_law_with_a_precondition_over_every_parameter() -> Result[Void]
  source = <<~AGC
    def fits(n: Int, ys: List[Int]) -> Bool = n == n and ys.size == ys.size

    def fits_law(a: Int, xs: List[Int]) -> Bool = a == a and xs.size == xs.size
  AGC
  text = try translate_requires(source, ["fits", "fits_law"], ["fits_law"], {"fits_law": "fits"})
  try Test.assert(
    text.include?(
      "∀ (a : AInt) (xs : List AInt), Agentica.Out.fits a xs = .ok true → Agentica.Out.fits_law a xs = .ok true\n",
    ),
    text,
  )

  Test.assert(text.include?("∃ (a : AInt) (xs : List AInt), Agentica.Out.fits a xs = .ok true\n"), text)
end

def test_writes_a_precondition_only_for_the_law_that_has_one() -> Result[Void]
  source = <<~AGC
    def small(n: Int) -> Bool = n == 1

    def guarded(n: Int) -> Bool = n == 1

    def plain(n: Int) -> Bool = n == n
  AGC
  text = try translate_requires(source, ["small", "guarded", "plain"], ["guarded", "plain"], {"guarded": "small"})
  try Test.assert(text.include?("def guarded_law_witness : Prop :="), text)
  try Test.assert(
    text.include?(
      <<~LEAN,
    /-- The law `plain`: its `Bool` is true whatever the input. A runtime
    error is not success. -/
    def plain_law : Prop :=
      ∀ (n : AInt), Agentica.Out.plain n = .ok true
  LEAN
    ),
    text,
  )

  Test.assert(!text.include?("plain_law_witness"), text)
end

def test_refuses_a_precondition_that_is_not_a_function() -> Result[Void]
  source = "def even_zero(n: Int) -> Bool = n == 0\n"
  refused_requires(
    source,
    ["even_zero"],
    ["even_zero"],
    {"even_zero": "missing_req"},
    "even_zero: its precondition missing_req is no such function with a body",
  )
end

def test_refuses_a_precondition_that_is_not_a_root() -> Result[Void]
  source = <<~AGC
    def small(n: Int) -> Bool = n == 1

    def checked(n: Int) -> Bool = n == n
  AGC
  refused_requires(
    source,
    ["checked"],
    ["checked"],
    {"checked": "small"},
    "checked: its precondition small is not a function of the job's roots",
  )
end

def test_refuses_a_precondition_that_does_not_return_Bool() -> Result[Void]
  source = <<~AGC
    def small_count(n: Int) -> Int = n

    def checked(n: Int) -> Bool = n == n
  AGC
  refused_requires(
    source,
    ["small_count", "checked"],
    ["checked"],
    {"checked": "small_count"},
    "checked: its precondition small_count returns Bool, not Int",
  )
end

def test_refuses_a_precondition_with_different_arity() -> Result[Void]
  source = <<~AGC
    def small(n: Int) -> Bool = n == 1

    def pair_checked(a: Int, b: Int) -> Bool = a == b
  AGC
  refused_requires(
    source,
    ["small", "pair_checked"],
    ["pair_checked"],
    {"pair_checked": "small"},
    "pair_checked: its precondition small has 1 parameters, not 2",
  )
end

def test_refuses_a_precondition_with_different_parameter_types() -> Result[Void]
  source = <<~AGC
    def sized(xs: List[Int], b: Int) -> Bool = xs.size == b

    def pair_checked(a: Int, b: Int) -> Bool = a == b
  AGC
  refused_requires(
    source,
    ["sized", "pair_checked"],
    ["pair_checked"],
    {"pair_checked": "sized"},
    "pair_checked: its precondition sized has different parameter types",
  )
end

def test_refuses_a_precondition_with_an_empty_name() -> Result[Void]
  source = "def even(n: Int) -> Bool = n.bit_and(1) == 0\n"
  refused_requires(source, ["even"], ["even"], {"even": ""}, "even: its precondition has an empty name")
end

def test_refuses_a_law_as_its_own_precondition() -> Result[Void]
  source = "def even(n: Int) -> Bool = n.bit_and(1) == 0\n"
  refused_requires(source, ["even"], ["even"], {"even": "even"}, "even: its precondition is the law itself")
end

def test_refuses_requires_for_a_law_that_is_not_listed() -> Result[Void]
  source = "def even(n: Int) -> Bool = n.bit_and(1) == 0\n"
  refused_requires(source, ["even"], ["even"], {"ghost": "even"}, "ghost: listed in requires but not in laws")
end

def test_refuses_a_law_witness_whose_name_is_taken() -> Result[Void]
  source = <<~AGC
    def small(n: Int) -> Bool = n == 1

    def is_small(n: Int) -> Bool = n == 1

    def is_small_law_witness(n: Int) -> Bool = n == n
  AGC
  refused_requires(
    source,
    ["small", "is_small", "is_small_law_witness"],
    ["is_small"],
    {"is_small": "small"},
    "is_small: the name is_small_law_witness of its law witness is a function",
  )
end

def test_writes_a_call_to_an_imported_function() -> Result[Void]
  source = <<~AGC
    import Dep from "translator_fixture_dep"

    def law_double(n: Int) -> Bool = Dep.double_it(n) == n + n
  AGC
  dep = "def double_it(n: Int) -> Int = n + n\n"
  text = try translate_imports(source, dep, ["law_double"], {"translator_fixture_dep.agc": "Agentica.Dep"})
  try Test.assert(text.include?("import Agentica.Dep\n"), text)
  try Test.assert(text.include?("Agentica.Dep.double_it n"), text)

  Test.assert(!text.include?("def double_it"), text)
end

def test_refuses_an_imported_call_the_job_does_not_name() -> Result[Void]
  source = <<~AGC
    import Dep from "translator_fixture_dep"

    def law_double(n: Int) -> Bool = Dep.double_it(n) == n + n
  AGC
  dep = "def double_it(n: Int) -> Int = n + n\n"
  refused_imports(source, dep, ["law_double"], {}, "::double_it is a later step")
end

def test_refuses_named_arguments_to_an_imported_function() -> Result[Void]
  source = <<~AGC
    import Dep from "translator_fixture_dep"

    def law_double(n: Int) -> Bool = Dep.double_it(n: n) == n + n
  AGC
  dep = "def double_it(n: Int) -> Int = n + n\n"
  refused_imports(
    source,
    dep,
    ["law_double"],
    {"translator_fixture_dep.agc": "Agentica.Dep"},
    "the named argument n is a later step",
  )
end

def test_refuses_an_import_outside_agentica() -> Result[Void]
  source = <<~AGC
    import Dep from "translator_fixture_dep"

    def law_double(n: Int) -> Bool = Dep.double_it(n) == n + n
  AGC
  dep = "def double_it(n: Int) -> Int = n + n\n"
  refused_imports(
    source,
    dep,
    ["law_double"],
    {"translator_fixture_dep.agc": "Elsewhere.Dep"},
    "translator_fixture_dep.agc: its import namespace Elsewhere.Dep is not inside Agentica",
  )
end

private

def translate(source: String, roots: List[String]) -> Result[String] = translate_laws(source, roots, [])

def translate_laws(source: String, roots: List[String], laws: List[String]) -> Result[String]
  translate_requires(source, roots, laws, {})
end

def translate_requires(
  source: String,
  roots: List[String],
  laws: List[String],
  requires: Map[String, String],
) -> Result[String]
  path = "translator_fixture.agc"
  session = Analysis.workspace()
    |> Analysis.open()
    |> Analysis.update(path, source)

  found = try Analysis.bodies(session, path)
  outline = try Analysis.outline(session, path)
  job = Lean.Job(
    source: path,
    roots: roots,
    path: "Out.lean",
    namespace: "Agentica.Out",
    laws: laws,
    requires: requires,
  )

  Lean.translate(job, found, outline)
end

def body(text: String) -> String
  start = text.index_of("def ").unwrap_or(0)
  stop = text.index_of("\n\nend Agentica.Out").unwrap_or(text.length)
  text.slice(start, stop - start) + "\n"
end

def refused(source: String, roots: List[String], part: String) -> Result[Void]
  case translate(source, roots)
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?(part), e.message)
  end
end

def refused_law(source: String, roots: List[String], laws: List[String], part: String) -> Result[Void]
  case translate_laws(source, roots, laws)
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?(part), e.message)
  end
end

def refused_requires(
  source: String,
  roots: List[String],
  laws: List[String],
  requires: Map[String, String],
  part: String,
) -> Result[Void]
  case translate_requires(source, roots, laws, requires)
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?(part), e.message)
  end
end

def translate_imports(source: String, dep: String, roots: List[String], imports: Map[String, String]) -> Result[String]
  path = "translator_fixture.agc"
  session = Analysis.workspace()
    |> Analysis.open()
    |> Analysis.update(path, source)
    |> Analysis.update("translator_fixture_dep.agc", dep)

  found = try Analysis.bodies(session, path)
  outline = try Analysis.outline(session, path)
  job = Lean.Job(source: path, roots: roots, path: "Out.lean", namespace: "Agentica.Out", imports: imports)

  Lean.translate(job, found, outline)
end

def refused_imports(
  source: String,
  dep: String,
  roots: List[String],
  imports: Map[String, String],
  part: String,
) -> Result[Void]
  case translate_imports(source, dep, roots, imports)
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?(part), e.message)
  end
end

def test_writes_structs_enums_and_optional() -> Result[Void]
  source = <<~AGC
    struct Pair
      a: Int
      b: Optional[Int]
    end

    enum Pick
      First
      Both(Int, Pair)
    end

    def pick(p: Pair, k: Pick) -> Int
      case k
        Pick.First -> return p.a
        Pick.Both(n, _) -> return n
      end
    end

    def second(p: Pair) -> Int
      case p.b
        some(v) -> return v
        none -> return 0
      end
    end

    def build(x: Int) -> Int
      p = Pair(b: none, a: x + 1)
      q = p.with(b: some(x))
      pick(q, Pick.Both(x, q)) + second(q)
    end
  AGC
  text = try translate(source, ["build"])
  start = text.index_of("structure").unwrap_or(0)
  stop = text.index_of("\n\nend Agentica.Out").unwrap_or(text.length)
  Test.eq(
    text.slice(start, stop - start) + "\n",
    <<~LEAN,
    structure Pair where
      a : AInt
      b : Option AInt

    inductive Pick where
      | First
      | Both : AInt → Pair → Pick

    def pick (p : Pair) (k : Pick) : M AInt := do
      match k with
      | Pick.First =>
        return p.a
      | Pick.Both n _ =>
        return n

    def second (p : Pair) : M AInt := do
      match p.b with
      | some v =>
        return v
      | none =>
        return (Agentica.AInt.ofInt 0)

    def build (x : AInt) : M AInt := do
      let t1 ← Agentica.AInt.add x (Agentica.AInt.ofInt 1)
      let p := ({ b := (none : Option AInt), a := t1 } : Pair)
      let q := { p with b := some x }
      let t2 ← Agentica.Out.pick q (Pick.Both x q)
      let t3 ← Agentica.Out.second q
      Agentica.AInt.add t2 t3
  LEAN
  )
end

def test_refuses_a_field_left_to_its_default() -> Result[Void]
  source = <<~AGC
    struct Pair
      a: Int
      b: Int = 0
    end

    def make(x: Int) -> Int = Pair(a: x).b
  AGC
  refused(source, ["make"], "make: line 6:27: the default of the field Pair.b is a later step")
end

def test_refuses_generic_and_private_structs() -> Result[Void]
  generic = <<~AGC
    struct Box[T]
      item: T
    end

    def item(b: Box[Int]) -> Int = b.item
  AGC
  try refused(generic, ["item"], "item: the type Box: generic types are a later step")
  hidden = <<~AGC
    struct Hidden
      a: Int

      private

      b: Int
    end

    def first(h: Hidden) -> Int = h.a
  AGC
  refused(hidden, ["first"], "first: the struct Hidden: private fields are a later step")
end

def test_refuses_a_type_that_holds_itself() -> Result[Void]
  source = <<~AGC
    struct Chain
      next: Optional[Chain]
    end

    def ends(c: Chain) -> Bool = c.next.none?
  AGC
  refused(source, ["ends"], "a type that holds itself is a later step")
end

def test_refuses_guards_and_nested_patterns() -> Result[Void]
  guarded = <<~AGC
    def sign(v: Optional[Int]) -> Int
      case v
        some(n) if n > 0 -> return 1
        _ -> return 0
      end
    end
  AGC
  try refused(guarded, ["sign"], "sign: line 3:5: a guard in a case arm is a later step")
  nested = <<~AGC
    def deep(v: Optional[Optional[Int]]) -> Int
      case v
        some(some(n)) -> return n
        _ -> return 0
      end
    end
  AGC
  refused(nested, ["deep"], "deep: line 3:10: a nested pattern is a later step")
end

def test_writes_a_case_over_a_try() -> Result[Void]
  source = <<~AGC
    enum E
      A
      B
    end

    def get(n: Int) -> Result[E]
      return error("neg") if n < 0

      ok(E.A)
    end

    def pick(n: Int) -> Result[Int]
      m = 0
      case try get(n)
        E.A -> m = 1
        E.B -> m = 2
      end
      ok(m + 10)
    end
  AGC
  text = try translate(source, ["pick"])
  start = text.index_of("def pick").unwrap_or(0)
  stop = text.index_of("\n\nend Agentica.Out").unwrap_or(text.length)
  Test.eq(
    text.slice(start, stop - start) + "\n",
    <<~LEAN,
    def pick (n : AInt) : M (Result AInt) := do
      let mut m := (Agentica.AInt.ofInt 0)
      match ← Agentica.Out.get n with
      | .error e => return .error e
      | .ok t1 =>
        match t1 with
        | E.A =>
          m := (Agentica.AInt.ofInt 1)
          Pure.pure ()
        | E.B =>
          m := (Agentica.AInt.ofInt 2)
          Pure.pure ()
        let t2 ← Agentica.AInt.add m (Agentica.AInt.ofInt 10)
        return .ok t2
  LEAN
  )
end

def test_refuses_a_type_named_like_the_translation() -> Result[Void]
  source = <<~AGC
    struct AInt
      flag: Bool
    end

    def flag(a: AInt) -> Bool = a.flag
  AGC
  refused(source, ["flag"], "flag: the type AInt: its name is one the translation writes")
end

def test_escapes_lean_sorts_and_refuses_a_field_named_mk() -> Result[Void]
  source = <<~AGC
    struct Sort
      sorry: Int
      admit: Int
    end

    def total(k: Sort) -> Int = k.sorry
  AGC
  text = try translate(source, ["total"])
  try Test.assert(text.include?("structure «Sort» where\n  «sorry» : AInt\n  «admit» : AInt\n"), text)
  try Test.assert(text.include?("def total (k : «Sort») : M AInt := do\n  return k.«sorry»"), text)
  maker = <<~AGC
    struct Made
      mk: Int
    end

    def made(m: Made) -> Int = m.mk
  AGC
  refused(maker, ["made"], "made: the struct Made: a field named mk is the name of its Lean constructor")
end

def test_writes_a_cutoff_where_the_job_names_one() -> Result[Void]
  text = try translate_cutoffs(CUT_SOURCE, {"total": ["4:18"]})
  Test.eq(
    body(text),
    <<~LEAN,
    def total (shape : List AInt) : M (Result AInt) := do
      let mut sum := (Agentica.AInt.ofInt 0)
      for d in shape do
        if Agentica.AInt.lt d (Agentica.AInt.ofInt 0) then
          let t1 ← (Agentica.cutoff : M String)
          return .error { message := t1 }
        sum ← Agentica.AInt.add sum d
      return .ok sum
  LEAN
  )
end

def test_refuses_a_cutoff_without_a_job_entry() -> Result[Void]
  refused(CUT_SOURCE, ["total"], "total: line 4:33: an interpolation of List is a later step")
end

def test_refuses_a_cutoff_on_an_expression_it_writes() -> Result[Void]
  case translate_cutoffs(CUT_SOURCE, {"total": ["4:18", "5:11"]})
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?("total: the cutoff at 5:11: the translator writes this op"), e.message)
  end
end

def test_refuses_a_cutoff_that_matches_nothing() -> Result[Void]
  case translate_cutoffs(CUT_SOURCE, {"total": ["4:18", "9:1"]})
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?("total: the cutoff at 9:1 matches no expression"), e.message)
  end
end

def test_refuses_a_cutoff_of_a_function_it_does_not_translate() -> Result[Void]
  case translate_cutoffs(CUT_SOURCE, {"total": ["4:18"], "other": ["1:1"]})
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?("other: has cutoffs but is not translated"), e.message)
  end
end

def translate_cutoffs(source: String, cutoffs: Map[String, List[String]]) -> Result[String]
  path = "translator_fixture.agc"
  session = Analysis.workspace()
    |> Analysis.open()
    |> Analysis.update(path, source)

  found = try Analysis.bodies(session, path)
  outline = try Analysis.outline(session, path)
  job = Lean.Job(source: path, roots: ["total"], path: "Out.lean", namespace: "Agentica.Out", cutoffs: cutoffs)
  Lean.translate(job, found, outline)
end

def test_refuses_a_precondition_that_reaches_a_cutoff() -> Result[Void]
  source = (
    CUT_SOURCE +
    "\n" +
    <<~AGC
    def small(shape: List[Int]) -> Bool = total(shape).unwrap! < 10

    def same(shape: List[Int]) -> Bool = shape.size >= 0
  AGC
  )

  path = "translator_fixture.agc"
  session = Analysis.workspace()
    |> Analysis.open()
    |> Analysis.update(path, source)

  found = try Analysis.bodies(session, path)
  outline = try Analysis.outline(session, path)
  job = Lean.Job(
    source: path,
    roots: ["small", "same"],
    path: "Out.lean",
    namespace: "Agentica.Out",
    laws: ["same"],
    requires: {"same": "small"},
    cutoffs: {"total": ["4:18"]},
  )

  case Lean.translate(job, found, outline)
    ok(text) -> error("translated:\n#{text}")
    error(e) ->
      Test.assert(
        e.message.include?("same: its precondition small reaches the cutoff in total of Agentica.Out"),
        e.message,
      )
  end
end

def test_refuses_a_precondition_that_reaches_a_cutoff_of_an_import() -> Result[Void]
  lib = "cut_lib.agc"
  path = "translator_fixture.agc"
  source = <<~AGC
    import Lib from "cut_lib"

    def small(shape: List[Int]) -> Bool = Lib.total(shape).unwrap! < 10

    def same(shape: List[Int]) -> Bool = shape.size >= 0
  AGC
  session = Analysis.workspace()
    |> Analysis.open()
    |> Analysis.update(lib, CUT_SOURCE)
    |> Analysis.update(path, source)

  lib_found = try Analysis.bodies(session, lib)
  found = try Analysis.bodies(session, path)
  outline = try Analysis.outline(session, path)
  # The library's job spells its source another way: the reach goes by namespace, as the translation does.
  lib_job = Lean.Job(
    source: "./#{lib}",
    roots: ["total"],
    path: "Lib.lean",
    namespace: "Agentica.Lib",
    cutoffs: {"total": ["4:18"]},
  )

  job = Lean.Job(
    source: path,
    roots: ["small", "same"],
    path: "Out.lean",
    namespace: "Agentica.Out",
    laws: ["same"],
    requires: {"same": "small"},
    imports: {lib: "Agentica.Lib"},
  )

  case Lean.translate(job, found, outline)
    ok(_) -> nil
    error(e) -> return error("without the reach of the import: #{e.message}")
  end
  reach = Lean.cut_reach([lib_job, job], [lib_found, found], {})
  case Lean.translate_with(job, found, outline, reach)
    ok(text) -> error("translated:\n#{text}")
    error(e) ->
      Test.assert(
        e.message.include?("same: its precondition small reaches the cutoff in total of Agentica.Lib"),
        e.message,
      )
  end
end

def test_refuses_a_cutoff_as_a_statement() -> Result[Void]
  source = <<~AGC
    def total(shape: List[Int]) -> Int
      shape.size + 1
      shape.size
    end
  AGC
  path = "translator_fixture.agc"
  session = Analysis.workspace()
    |> Analysis.open()
    |> Analysis.update(path, source)

  found = try Analysis.bodies(session, path)
  outline = try Analysis.outline(session, path)
  job = Lean.Job(
    source: path,
    roots: ["total"],
    path: "Out.lean",
    namespace: "Agentica.Out",
    cutoffs: {"total": ["2:3"]},
  )

  case Lean.translate(job, found, outline)
    ok(text) -> error("translated:\n#{text}")
    error(e) -> Test.assert(e.message.include?("total: line 2:3: a cutoff as a statement is a later step"), e.message)
  end
end
