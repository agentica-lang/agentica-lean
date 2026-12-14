## Translates the pure functions of an Agentica file to Lean 4, from the typed tree of `Analysis.bodies`. The shape of
## the output is in `docs/translator.md`; a function outside the subset is refused with the reason.

import Analysis from "std/analysis"

## What to translate: the functions `roots` of the file `source` and every function of that file they call, into the
## module `namespace` (one Lean file), which is inside `Agentica` so that the prelude types keep their short names.
## Each function of `laws` is also a law: the file ends with the property `NAME_law`, that the function is `.ok true`
## for every input (`docs/translator.md`). A law must be a `roots` function returning `Bool`, and no function of the
## file may already be called `NAME_law`. `requires` maps a law to a precondition: another `roots` function returning
## `Bool` over the same parameters. The law is then the implication from the precondition, and the file also ends
## with `NAME_law_witness`, that the precondition is `.ok true` for some input; no function of the file may already
## be called that either. `imports` maps a file the source imports to the Lean namespace (also its module) of an
## already translated module: a call to a function of that file is written by its full name there, and the
## function is not written again. A named argument to such a call is refused, because the job's file does not
## carry the callee's parameter names. `cutoffs` maps a function to the places (`LINE:COLUMN`) of expressions the
## translator cannot write (the outermost expression starting there; the column counts characters from 1), each
## written as `Agentica.cutoff` instead (`docs/translator.md`): an outcome no theorem can pass, so a proof about the
## function must show the path never gets there. A cutoff on an expression the translator can write, or one that
## matches no expression, is refused, and so is a law whose precondition reaches a cutoff.
struct Job
  source: String
  roots: List[String]
  path: String
  namespace: String
  laws: List[String] = []
  requires: Map[String, String] = {}
  imports: Map[String, String] = {}
  cutoffs: Map[String, List[String]] = {}
end

## Translates `job` from `found`, the answer of `Analysis.bodies` for `job.source`, and `outline`, the answer of
## `Analysis.outline` for it, which gives the fields of its structs and the variants of its enums: the text of the Lean
## file.
## It sees the cutoffs of `job` alone: a precondition that reaches a cutoff of another file passes. `main.agc` calls
## `translate_with`; this form is for tests of one file.
def translate(job: Job, found: Analysis.Bodies, outline: Analysis.Outline) -> Result[String]
  translate_with(job, found, outline, {})
end

## `translate`, given `reach`, the answer of `cut_reach` over every job, so a law of this job knows the functions of
## other files that reach a cutoff.
def translate_with(
  job: Job,
  found: Analysis.Bodies,
  outline: Analysis.Outline,
  reach: Map[String, Map[String, String]],
) -> Result[String]
  return error("the namespace #{job.namespace} is not inside Agentica") if !job.namespace.start_with?("Agentica.")

  for file in job.imports.keys
    ns = job.imports[file]
    return error("#{file}: its import namespace #{ns} is not inside Agentica") if !ns.start_with?("Agentica.")
  end

  prefixes: Map[String, String] = {}
  for mod in found.modules
    if mod.prefix != "" and job.imports.key?(mod.file)
      prefixes = prefixes.put(mod.prefix, job.imports[mod.file])
    end
  end

  functions = found.functions.reduce({}) do |m: Map[String, Analysis.Body], f| m.put(f.linked, f) end
  order = try ordered(functions, job.roots)
  reaching = cut_reach([job], [found], reach).get(job.namespace).unwrap_or({})
  laws = try law_texts(job, functions, reaching)
  for name in job.cutoffs.keys
    return error("#{name}: has cutoffs but is not translated") if !order.include?(name)
  end
  decls = outline.items.reduce({}) do |m: Map[String, Analysis.Item], item|
    choose(item.kind == "struct" or item.kind == "enum", m.put(item.name, item), m)
  end

  types = try type_texts(functions, order, decls)
  modules: Set[String] = types.modules.union(Set.new(["Agentica.Prelude.Result", "Agentica.Prelude.RuntimeError"]))
  defs = types.texts
  for name in order
    body = functions[name]
    cut = job.cutoffs.get(name).unwrap_or([])
    case function_text(functions, body, job.namespace, prefixes, types.fields, cut)
      ok(out) ->
        defs = defs.push(out.text)
        modules = modules.union(out.modules)
      error(e) ->
        return error(e.message) if e.message.start_with?("#{body.name}: ")

        return error("#{body.name}: #{e.message}")
    end
  end
  imports = modules.to_a.sort.map { |m| "import #{m}" }.join("\n")
  ok(
    header(job) +
    imports +
    "\n\n" +
    doc(job) +
    "namespace #{job.namespace}\n\n" +
    defs.join("\n\n") +
    laws +
    "\n\nend #{job.namespace}\n",
  )
end

## The laws of a job, each a `def NAME_law : Prop` after the functions: every parameter quantified, and the result
## `.ok true`. It is the only shape the translator writes for a law, and it is opt-in by `laws`. A law in
## `job.requires` carries that precondition instead: the proposition is the implication from the precondition
## being `.ok true`, and a `def NAME_law_witness : Prop` after it says the precondition is `.ok true` for some
## input, so an impossible precondition cannot pass silently.
def law_texts(job: Job, functions: Map[String, Analysis.Body], cut: Map[String, String]) -> Result[String]
  for name in job.requires.keys
    return error("#{name}: listed in requires but not in laws") if !job.laws.include?(name)
  end

  seen: List[String] = []
  texts: List[String] = []
  for name in job.laws
    return error("#{name}: listed twice in laws") if seen.include?(name)

    seen = seen.push(name)
    return error("#{name}: no such function with a body") if !functions.key?(name)

    body = functions[name]
    return error("#{name}: a law is a function of the job's roots") if !job.roots.include?(name)
    return error("#{name}: a law returns Bool, not #{body.result.name}") if body.result.name != "Bool"

    prop = "#{name}_law"
    return error("#{name}: the name #{prop} of its law is a function") if functions.key?(prop)

    witness = "#{prop}_witness"
    has_req = job.requires.key?(name)
    req = ""
    if has_req
      req = job.requires[name]
    end
    if has_req
      return error("#{name}: its precondition is the law itself") if req == name
      return error("#{name}: its precondition has an empty name") if req == ""
      return error("#{name}: its precondition #{req} is no such function with a body") if !functions.key?(req)

      req_body = functions[req]
      return error("#{name}: its precondition #{req} is not a function of the job's roots") if !job.roots.include?(req)
      if cut.key?(req)
        # Where a precondition is a cutoff, it is not `.ok true`, so the law would hold there whatever the VM says.
        return error("#{name}: its precondition #{req} reaches the cutoff in #{cut[req]}")
      end
      if req_body.result.name != "Bool"
        return error("#{name}: its precondition #{req} returns Bool, not #{req_body.result.name}")
      end
      if req_body.params.size != body.params.size
        return error(
          "#{name}: its precondition #{req} has #{req_body.params.size} parameters, not #{body.params.size}",
        )
      end

      same = try same_parameters(body, req_body)
      return error("#{name}: its precondition #{req} has different parameter types") if !same
      return error("#{name}: the name #{witness} of its law witness is a function") if functions.key?(witness)
    end

    binders = try parameters(body)
    args = body.params.map { |p| ident(p.name) }
    call = (["#{job.namespace}.#{ident(name)}"] + args).join(" ")
    if has_req
      req_call = (["#{job.namespace}.#{ident(req)}"] + args).join(" ")
      antecedent = "#{req_call} = .ok true"
      consequent = "#{call} = .ok true"
      opened = (
        "/-- The law `#{name}` under the precondition `#{req}`: if `#{req}` is\n" +
        "`.ok true` for an input, `#{name}` is `.ok true` too. A runtime error\n" +
        "in either is not success. -/\n" +
        "def #{prop} : Prop :=\n"
      )

      quantified = choose(
        binders.empty?,
        opened + "  #{antecedent} → #{consequent}",
        opened + "  ∀#{binders}, #{antecedent} → #{consequent}",
      )

      witness_opened = (
        "/-- The witness that the precondition `#{req}` of the law `#{name}` is\n" +
        "`.ok true` for some input, so the law is not vacuous. -/\n" +
        "def #{witness} : Prop :=\n"
      )

      witness_body = choose(
        binders.empty?,
        witness_opened + "  #{antecedent}",
        witness_opened + "  ∃#{binders}, #{antecedent}",
      )

      texts = texts.push(quantified + "\n\n" + witness_body)
    else
      opened = (
        "/-- The law `#{name}`: its `Bool` is true whatever the input. A runtime\nerror is not success. -/\n" +
        "def #{prop} : Prop :=\n"
      )

      quantified = choose(binders.empty?, opened + "  #{call}", opened + "  ∀#{binders}, #{call}")
      texts = texts.push(quantified + " = .ok true")
    end
  end
  return ok("") if texts.empty?

  ok("\n\n" + texts.join("\n\n"))
end

## The functions of each job that reach a cutoff, by the job's namespace, each mapped to the function with the cutoff
## (`NAME of NAMESPACE`): a function in `cutoffs`, and every function of the jobs that calls one, through the imports
## too. A call into another file is found by the namespace the job's `imports` give that file, as the translation
## writes it. `founds` are the answers of `Analysis.bodies` for the jobs, in order; `seed` is an earlier answer to
## start from.
def cut_reach(
  jobs: List[Job],
  founds: List[Analysis.Bodies],
  seed: Map[String, Map[String, String]],
) -> Map[String, Map[String, String]]
  reach = seed
  for job in jobs
    own = reach.get(job.namespace).unwrap_or({})
    for name in job.cutoffs.keys
      own = own.put(name, "#{name} of #{job.namespace}")
    end
    reach = reach.put(job.namespace, own)
  end
  changed = true
  while changed
    changed = false
    for k in 0...jobs.size
      job = jobs[k]
      for f in founds[k].functions
        own = reach.get(job.namespace).unwrap_or({})
        if !own.key?(f.linked)
          case reached(f.body, job, founds[k], reach)
            some(cut) ->
              reach = reach.put(job.namespace, own.put(f.linked, cut))
              changed = true
            none -> nil
          end
        end
      end
    end
  end
  reach
end

private

ARITH = "Agentica.Prelude.Int.Arith"
COMPARE = "Agentica.Prelude.Int.Compare"
BITS = "Agentica.Prelude.Int.Bits"
WRAP = "Agentica.Prelude.Int.Wrap"
LIST = "Agentica.Prelude.List"
TO_I = "Agentica.Prelude.Sized.ToI"
BUILTINS = {
  "Int.shift_left": Builtin(lean: "Agentica.AInt.shift_left", halts: true, module: "Agentica.Prelude.Int.ShiftLeft"),
  "Int.shift_right": Builtin(
    lean: "Agentica.AInt.shift_right",
    halts: true,
    module: "Agentica.Prelude.Int.ShiftRight",
  ),
  "Int.shift_right_unsigned": Builtin(
    lean: "Agentica.AInt.shift_right_unsigned",
    halts: true,
    module: "Agentica.Prelude.Int.ShiftRightUnsigned",
  ),
  "Int.bit_and": Builtin(lean: "Agentica.AInt.bit_and", halts: false, module: BITS),
  "Int.bit_or": Builtin(lean: "Agentica.AInt.bit_or", halts: false, module: BITS),
  "Int.bit_xor": Builtin(lean: "Agentica.AInt.bit_xor", halts: false, module: BITS),
  "Int.bit_not": Builtin(lean: "Agentica.AInt.bit_not", halts: false, module: BITS),
  "Int.to_s": Builtin(lean: "Agentica.String.from_int", halts: false, module: "Agentica.Prelude.String.FromInt"),
  "Bytes.length": Builtin(lean: "Agentica.Bytes.length", halts: false, module: "Agentica.Prelude.Bytes"),
  "Bytes.at": Builtin(lean: "Agentica.Bytes.at", halts: true, module: "Agentica.Prelude.Bytes"),
  "Bytes.from_list": Builtin(
    lean: "Agentica.Bytes.from_list",
    halts: false,
    module: "Agentica.Prelude.Bytes.FromList",
  ),
  "Result.unwrap!": Builtin(lean: "Agentica.Result.unwrap!", halts: true, module: "Agentica.Prelude.Result.Unwrap"),
  "Int.wrap_uint8": Builtin(lean: "Agentica.AInt.wrap_uint8", halts: false, module: WRAP),
  "Int.wrap_uint16": Builtin(lean: "Agentica.AInt.wrap_uint16", halts: false, module: WRAP),
  "Int.wrap_uint32": Builtin(lean: "Agentica.AInt.wrap_uint32", halts: false, module: WRAP),
  "Int.wrap_uint64": Builtin(lean: "Agentica.AInt.wrap_uint64", halts: false, module: WRAP),
  "Int.wrap_int8": Builtin(lean: "Agentica.AInt.wrap_int8", halts: false, module: WRAP),
  "Int.wrap_int16": Builtin(lean: "Agentica.AInt.wrap_int16", halts: false, module: WRAP),
  "Int.wrap_int32": Builtin(lean: "Agentica.AInt.wrap_int32", halts: false, module: WRAP),
  "UInt8.to_i": Builtin(lean: "Agentica.AUInt8.to_i", halts: false, module: TO_I),
  "UInt16.to_i": Builtin(lean: "Agentica.AUInt16.to_i", halts: false, module: TO_I),
  "UInt32.to_i": Builtin(lean: "Agentica.AUInt32.to_i", halts: false, module: TO_I),
  "Int8.to_i": Builtin(lean: "Agentica.AInt8.to_i", halts: false, module: TO_I),
  "Int16.to_i": Builtin(lean: "Agentica.AInt16.to_i", halts: false, module: TO_I),
  "Int32.to_i": Builtin(lean: "Agentica.AInt32.to_i", halts: false, module: TO_I),
  "UInt64.shift_right": Builtin(
    lean: "Agentica.AUInt64.shift_right",
    halts: true,
    module: "Agentica.Prelude.UInt64.ShiftRight",
  ),
  "UInt64.bit_and": Builtin(lean: "Agentica.AUInt64.bit_and", halts: false, module: "Agentica.Prelude.UInt64.Bits"),
  "UInt64.to_i!": Builtin(lean: "Agentica.AUInt64.to_i!", halts: true, module: "Agentica.Prelude.UInt64.ToI"),
  "List.size": Builtin(lean: "Agentica.List.size", halts: false, module: LIST),
  "List.append": Builtin(lean: "Agentica.List.append", halts: false, module: "Agentica.Prelude.List.Append"),
  "List.set": Builtin(lean: "Agentica.List.set", halts: true, module: "Agentica.Prelude.List.Set"),
  "List.reverse": Builtin(lean: "Agentica.List.reverse", halts: false, module: "Agentica.Prelude.List.Reverse"),
  "List.include?": Builtin(lean: "Agentica.List.include?", halts: false, module: "Agentica.Prelude.List.Include"),
}
LIST_AT = Builtin(lean: "Agentica.List.at", halts: true, module: LIST)
LIST_PLUS = Builtin(lean: "Agentica.List.plus", halts: false, module: "Agentica.Prelude.List.Plus")
# The mark of a written cutoff in `Gen.modules`, before its place.
CUT = "cutoff "
# The short names the translation writes, which a struct or enum of the file must not take: a type named `AInt` would
# stand for the prelude's in every signature after it.
RESERVED_TYPES = Set.new([
  "AInt", "M", "Option", "Pure", "Unit", "Bool", "Nat", "Int", "String", "List", "Bytes", "Result", "Except",
  "RuntimeError", "Agentica", "AUInt8", "AUInt16", "AUInt32", "AUInt64", "AInt8", "AInt16", "AInt32",
])
# The sized integer types, by their Lean names (`Agentica/Prelude/Sized.lean`).
SIZED = {
  "UInt8": "AUInt8",
  "UInt16": "AUInt16",
  "UInt32": "AUInt32",
  "UInt64": "AUInt64",
  "Int8": "AInt8",
  "Int16": "AInt16",
  "Int32": "AInt32",
}
BYTES_PLUS = Builtin(lean: "Agentica.Bytes.plus", halts: false, module: "Agentica.Prelude.Bytes.Plus")
NEG = Builtin(lean: "Agentica.AInt.neg", halts: true, module: "Agentica.Prelude.Int.Neg")
OPERATORS = {
  "+": Builtin(lean: "Agentica.AInt.add", halts: true, module: ARITH),
  "-": Builtin(lean: "Agentica.AInt.sub", halts: true, module: ARITH),
  "*": Builtin(lean: "Agentica.AInt.mul", halts: true, module: "Agentica.Prelude.Int.Mul"),
  "/": Builtin(lean: "Agentica.AInt.div", halts: true, module: "Agentica.Prelude.Int.Div"),
  "%": Builtin(lean: "Agentica.AInt.mod", halts: true, module: "Agentica.Prelude.Int.Mod"),
  "==": Builtin(lean: "Agentica.AInt.eq", halts: false, module: COMPARE),
  "!=": Builtin(lean: "Agentica.AInt.ne", halts: false, module: COMPARE),
  "<": Builtin(lean: "Agentica.AInt.lt", halts: false, module: COMPARE),
  "<=": Builtin(lean: "Agentica.AInt.le", halts: false, module: COMPARE),
  ">": Builtin(lean: "Agentica.AInt.gt", halts: false, module: COMPARE),
  ">=": Builtin(lean: "Agentica.AInt.ge", halts: false, module: COMPARE),
}
KEYWORDS = Set.new([
  "abbrev", "at", "attribute", "axiom", "by", "calc", "catch", "class", "decreasing_by", "def", "deriving", "do",
  "else", "end", "example", "export", "extends", "finally", "for", "from", "fun", "have", "hiding", "if", "import",
  "in", "include", "inductive", "infix", "infixl", "infixr", "instance", "lemma", "let", "local", "macro",
  "macro_rules", "match", "mutual", "mut", "namespace", "noncomputable", "nofun", "nomatch", "notation", "omit",
  "opaque", "open", "partial", "postfix", "prefix", "private", "protected", "public", "renaming", "return", "rfl",
  "section", "set_option", "show", "structure", "suffices", "syntax", "termination_by", "then", "theorem", "try",
  "universe", "unless", "variable", "where", "with", "Type", "Prop", "Sort", "sorry", "admit",
])

# A Lean term and the generator after it: `atom` when it needs no parentheses as an argument, `hoisted` when making
# it wrote a line.
struct LeanTerm
  gen: Gen
  text: String
  atom: Bool
  hoisted: Bool
end

# A call or operator before it is bound: `halts` when it returns `M`.
struct Parts
  gen: Gen
  text: String
  atom: Bool
  halts: Bool
  hoisted: Bool
end

# The lines of one function so far, at `indent`, with the next fresh name, the names it must not take, and the
# prelude modules it uses. `terminal` is true when the last line leaves the function (or, in a loop, its pass).
struct Gen
  lines: List[String]
  indent: Int
  next: Int
  taken: Set[String]
  modules: Set[String]
  terminal: Bool
  namespace: String
  imports: Map[String, String]
  mutable: Set[String]
  # In the non-empty arm of a structural recursion: the function, the place of its List parameter and the name of
  # the tail, which a call to itself passes in place of `xs.drop(1)`.
  recursive: String
  tail_index: Int
  tail_name: String
  # The field names of each struct the functions use, to check that a construction writes every one.
  fields: Map[String, List[String]]
  # The places of the function's cutoffs. A cutoff written is recorded in `modules` as `CUT` and its place, as the
  # modules reach the end of the function through every branch.
  cutoffs: Set[String]
end

# The structs and enums the functions use, each after the types it holds: their Lean texts, the field names of each
# struct, and the prelude modules of their fields.
struct Types
  names: List[String]
  texts: List[String]
  fields: Map[String, List[String]]
  modules: Set[String]
end

# The Lean type of a field or a payload, written as text in the outline, with the structs and enums it names.
struct FieldType
  lean: String
  refs: List[String]
  modules: Set[String]
end

struct Arguments
  gen: Gen
  texts: List[String]
  hoisted: Bool
end

struct Function
  text: String
  modules: Set[String]
end

# A function by structural recursion: its lines and the List parameter it recurses on.
struct Rec
  gen: Gen
  param: String
end

# A builtin of the prelude: its Lean name, whether it returns `M`, and its module.
struct Builtin
  lean: String
  halts: Bool
  module: String
end

def header(job: Job) -> String
  "-- Generated by translator/main.agc from #{job.source}. Do not edit: CI checks it with --check.\n"
end

def doc(job: Job) -> String
  (
    "/-!\n# `#{job.source}`, translated\n\nGenerated by `translator/main.agc` from `#{job.source}`\n#{origin(job)},\n" +
    "with the rules of `docs/translator.md`.\n-/\n\n"
  )
end

def origin(job: Job) -> String
  return "of the pinned agentica (`.github/workflows/ci.yml`)" if job.source.start_with?("std/")
  return "at the ml commit of `ml-commit` (`scripts/ml.sh`)" if job.source.start_with?("vendor/ml/")
  "of this repository"
end

# The functions to write, callees first, each once; a cycle is refused.
def ordered(functions: Map[String, Analysis.Body], roots: List[String]) -> Result[List[String]]
  done: List[String] = []
  for root in roots
    done = try visit(functions, root, [], done)
  end
  ok(done)
end

def visit(
  functions: Map[String, Analysis.Body],
  name: String,
  path: List[String],
  done: List[String],
) -> Result[List[String]]
  return ok(done) if done.include?(name)
  return error("#{name}: mutual recursion (#{path.push(name).join(" -> ")}) is not translated") if path.include?(name)
  return error("#{name}: no such function with a body") if !functions.key?(name)

  result = done
  for callee in calls(functions[name].body, functions)
    if callee != name
      result = try visit(functions, callee, path.push(name), result)
    end
  end
  ok(result.push(name))
end

# The functions of the file that `nodes` call, in order, each once.
def calls(nodes: List[Analysis.Node], functions: Map[String, Analysis.Body]) -> List[String]
  nodes.reduce([]) do |found: List[String], node|
    inner = calls(node.children, functions)
    own = choose(node.kind == "call" and functions.key?(node.target), [node.target], [])
    (found + own + inner).uniq
  end
end

def function_text(
  functions: Map[String, Analysis.Body],
  body: Analysis.Body,
  namespace: String,
  imports: Map[String, String],
  fields: Map[String, List[String]],
  cutoffs: List[String],
) -> Result[Function]
  return error("#{body.name}: not pure (#{reasons(body)})") if !body.pure
  return error("#{body.name}: generic functions are a later step") if !body.generics.empty?

  params = try parameters(body)
  result = try lean_type(body.result, body.name)
  taken = Set.new(names(body) + functions.keys)
  start = Gen(
    lines: [],
    indent: 2,
    next: 1,
    taken: taken,
    modules: Set.new([]),
    terminal: false,
    namespace: namespace,
    imports: imports,
    mutable: Set.new(rebound(body.body)),
    recursive: "",
    tail_index: 0,
    tail_name: "",
    fields: fields,
    cutoffs: Set.new(cutoffs),
  )

  for p in body.params
    if start.mutable.include?(p.name)
      start = emit(start, "let mut #{ident(p.name)} := #{ident(p.name)}")
    end
  end

  head = "def #{ident(body.linked)}#{params} : M #{wrap(result)} :="
  if calls(body.body, functions).include?(body.linked)
    rec = try structural(functions, start, body, result)
    text = "#{head} do\n#{rec.gen.lines.join("\n")}\ntermination_by structural #{ident(rec.param)}"
    return ok(Function(text: text, modules: try cut_modules(rec.gen.modules, cutoffs)))
  end

  gen = try ends(try block(functions, start, body.body, true), body, result)
  one = gen.lines.size == 1 and simple?(gen.lines[0])
  text = choose(one, "#{head}\n#{gen.lines.join("\n")}", "#{head} do\n#{gen.lines.join("\n")}")
  ok(Function(text: text, modules: try cut_modules(gen.modules, cutoffs)))
end

# A path that does not return ends a `Void` function with `pure ()`.
def ends(gen: Gen, body: Analysis.Body, result: String) -> Result[Gen]
  return ok(gen) if gen.terminal
  return error("#{body.name}: a path ends without a value") if !(result == "Unit")

  ok(emit(gen, "Pure.pure ()"))
end

# A recursive function, as Lean's structural recursion on a `List` parameter `xs`: the body starts with
# `return ... if xs.empty?` (or `xs.size == 0`), or is one `if xs.empty? ... else ... end`, and every call of the
# function to itself is outside that branch and outside a block, with `xs.drop(1)` in place of `xs`. It is written as
# a `match` on `xs`: the empty branch for `[]`, the rest for `_ :: tail`, with `tail` in place of `xs.drop(1)`, which
# on a list that is not empty is its tail: agentica's `List.drop` (`builtin_list_drop`, `vm/builtins.c`) halts only
# on a negative count, and a count of 1 below the length keeps the items from the second on. `termination_by
# structural` makes Lean check that the Lean function ends; on the VM a call that is not in tail position still
# halts with `RUNTIME-STACK-OVERFLOW` past `AGC_MAX_DEPTH` (10000) levels, which the model does not show.
def structural(functions: Map[String, Analysis.Body], start: Gen, body: Analysis.Body, result: String) -> Result[Rec]
  name = body.name
  return error(not_tail(name, "")) if body.body.empty? or body.body[0].kind != "if"

  first = body.body[0]
  branch = first.children[0]
  return error(not_tail(name, "")) if branch.kind != "branch"

  param = empty_test(branch.children[0])
  found = (0...body.params.size).to_a.select { |k| body.params[k].name == param }
  return error(not_tail(name, "")) if param == "" or found.empty?

  index = found[0]
  shape = not_tail(name, param)
  return error(shape) if body.params[index].type.name != "List"
  if start.mutable.include?(param)
    return error("#{name}: its list #{param} gets a new value, so a call to itself is not on its tail")
  end

  empty_nodes = branch.children[1].children
  rest_nodes: List[Analysis.Node] = []
  if first.children.size == 1
    rest_nodes = body.body.drop(1)
  elsif first.children.size == 2 and first.children[1].kind == "block" and body.body.size == 1
    rest_nodes = first.children[1].children
  else
    return error(shape)
  end
  return error("#{name}: calls itself where #{param} is empty") if calls(empty_nodes, functions).include?(body.linked)

  params = body.params.map { |p| p.name }
  try tail_calls(body.linked, name, params, index, rest_nodes)
  g = emit(emit(start, "match #{ident(param)} with"), "| [] =>")
  empty_gen = try block(functions, g.with(indent: start.indent + 2), empty_nodes, true)
  return error("#{name}: the branch where #{param} is empty must return") if !empty_gen.terminal

  tail = fresh(empty_gen)
  g = emit(tail.gen.with(indent: start.indent), "| _ :: #{tail.text} =>")
  arm = g.with(indent: start.indent + 2, recursive: body.linked, tail_index: index, tail_name: tail.text)
  rest_gen = try ends(try block(functions, arm, rest_nodes, true), body, result)
  ok(Rec(gen: rest_gen.with(recursive: "", indent: start.indent), param: param))
end

# The refusal of a recursion that is not on the tail of a list, naming the list when the body tests one.
def not_tail(name: String, param: String) -> String
  here = choose(param == "", "", " (here: #{param})")
  (
    "#{name}: recursion is translated only on the tail of a List parameter xs#{here}: the body starts with " +
    "`return ... if xs.empty?` or is `if xs.empty? ... else ... end`, and each call to itself passes xs.drop(1)"
  )
end

# The parameter that `node` tests for empty: `xs.empty?` or `xs.size == 0`; "" for any other condition.
def empty_test(node: Analysis.Node) -> String
  if node.kind == "call" and node.target == "List.empty?" and node.children[0].kind == "local"
    return node.children[0].text
  end
  return "" if node.kind != "op" or node.text != "==" or node.children[1].kind != "int" or node.children[1].text != "0"

  size = node.children[0]
  return "" if size.kind != "call" or size.target != "List.size" or size.children[0].kind != "local"

  size.children[0].text
end

# Each call of `linked` to itself in `nodes` passes `xs.drop(1)` for its parameter `index`, and none is in a block.
def tail_calls(
  linked: String,
  name: String,
  params: List[String],
  index: Int,
  nodes: List[Analysis.Node],
) -> Result[Void]
  for node in nodes
    if node.kind == "lambda" and calls_itself(node.children, linked)
      return error("#{name}: calls itself inside a block, which is not translated")
    end
    if node.kind == "call" and node.target == linked
      a = tail_argument(node, params, index)
      dropped = a.kind == "call" and a.target == "List.drop" and a.children[0].kind == "local"
      one = (
        dropped and
        a.children[0].text == params[index] and
        a.children[1].kind == "int" and
        a.children[1].text == "1"
      )

      return error("#{name}: calls itself without #{params[index]}.drop(1) in place of #{params[index]}") if !one
    end
    try tail_calls(linked, name, params, index, node.children)
  end
  ok()
end

def calls_itself(nodes: List[Analysis.Node], linked: String) -> Bool
  nodes.any? { |node| (node.kind == "call" and node.target == linked) or calls_itself(node.children, linked) }
end

# The argument of a call for the parameter `index`: by position, or the `named` argument of that parameter.
def tail_argument(node: Analysis.Node, params: List[String], index: Int) -> Analysis.Node
  for child in node.children
    return child.children[0] if child.kind == "named" and child.text == params[index]
  end
  node.children[index]
end

def reasons(body: Analysis.Body) -> String = body.impure.map { |r| "#{r.effect} in #{r.call}" }.join(", ")

def simple?(line: String) -> Bool
  text = line.strip
  !(
    text.start_with?("return ") or
    text.start_with?("let ") or
    text.start_with?("match ") or
    text.start_with?("if ") or
    text.start_with?("|")
  )
end

# Whether `a` and `b` take the same parameter types, in order: the names need
# not agree, because a call passes the arguments by position.
def same_parameters(a: Analysis.Body, b: Analysis.Body) -> Result[Bool]
  return ok(false) if a.params.size != b.params.size

  for i in 0...a.params.size
    ta = try lean_type(a.params[i].type, a.name)
    tb = try lean_type(b.params[i].type, b.name)
    return ok(false) if ta != tb
  end
  ok(true)
end

# The parameters, with the names of a run of one type together: ` (offset n : AInt)`.
def parameters(body: Analysis.Body) -> Result[String]
  groups: List[String] = []
  names: List[String] = []
  current = ""
  for p in body.params
    return error("#{body.name}: a default for #{p.name} is a later step") if !p.default.empty?

    t = try lean_type(p.type, body.name)
    if t != current and !names.empty?
      groups = groups.push(" (#{names.join(" ")} : #{current})")
      names = []
    end
    names = names.push(ident(p.name))
    current = t
  end
  if !names.empty?
    groups = groups.push(" (#{names.join(" ")} : #{current})")
  end
  ok(groups.join(""))
end

def lean_type(shape: Analysis.TypeShape, where: String) -> Result[String]
  known = shape.kind == "builtin" or shape.kind == "struct" or shape.kind == "enum"
  return error("#{where}: the type #{shape.name} is a later step") if !known

  case shape.name
    "Int" -> ok("AInt")
    "Bool" -> ok("Bool")
    "String" -> ok("String")
    "Bytes" -> ok("Bytes")
    "Void" -> ok("Unit")
    "Result" -> ok("Result #{wrap(try lean_type(shape.args[0], where))}")
    "Optional" -> ok("Option #{wrap(try lean_type(shape.args[0], where))}")
    "List" -> ok("List #{wrap(try lean_type(shape.args[0], where))}")
    _ ->
      if shape.kind == "struct" or shape.kind == "enum"
        return error("#{where}: the type #{shape.name} of another file is a later step") if shape.name.include?("::")

        return ok(ident(shape.name))
      end
      return ok(SIZED[shape.name]) if SIZED.key?(shape.name)

      error("#{where}: the type #{shape.name} is a later step")
  end
end

def wrap(text: String) -> String = choose(text.include?(" "), "(#{text})", text)

def arg(term: LeanTerm) -> String = choose(term.atom, term.text, "(#{term.text})")

# Every name of the function: its parameters, locals and pattern bindings, which a fresh name must not take.
def names(body: Analysis.Body) -> List[String] = body.params.map { |p| p.name } + node_names(body.body)

def node_names(nodes: List[Analysis.Node]) -> List[String]
  nodes.reduce([]) do |found: List[String], node|
    own = choose(node.kind == "let" or node.kind == "bind" or node.kind == "for", [node.text], [])
    found + own + node_names(node.children)
  end
end

# The locals that get a new value somewhere: they are `let mut` in Lean.
def rebound(nodes: List[Analysis.Node]) -> List[String]
  nodes.reduce([]) do |found: List[String], node|
    own = choose(node.kind == "let" and !node.new, [node.text], [])
    found + own + rebound(node.children)
  end
end

def ident(name: String) -> String = choose(KEYWORDS.include?(name), "«#{name}»", name)

def emit(gen: Gen, line: String) -> Gen = gen.with(lines: gen.lines.push(" " * gen.indent + line), terminal: false)

def fresh(gen: Gen) -> LeanTerm
  name = "t#{gen.next}"
  next_gen = gen.with(next: gen.next + 1)
  return fresh(next_gen) if gen.taken.include?(name)

  LeanTerm(gen: next_gen.with(taken: next_gen.taken.add(name)), text: name, atom: true, hoisted: true)
end

def refuse(node: Analysis.Node, what: String) -> String
  "line #{node.range.start.line}:#{node.range.start.column}: #{what} is a later step"
end

# The statements `nodes` at the generator's indent. `last` is true for the end of the function, where a call that
# returns `M` of the result is written as it is.
def block(functions: Map[String, Analysis.Body], start: Gen, nodes: List[Analysis.Node], last: Bool) -> Result[Gen]
  gen = start
  count = nodes.size
  for i in 0...count
    gen = try statement(functions, gen, nodes[i], last and i == count - 1)
  end
  ok(gen)
end

def statement(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, last: Bool) -> Result[Gen]
  case node.kind
    "let" -> bind(functions, gen, node, ident(node.text))
    "discard" -> bind(functions, gen, node, "_")
    "try" -> try_statement(functions, gen, node)
    "return" -> return_statement(functions, gen, node, last)
    "if" -> if_statement(functions, gen, node.children)
    "for" -> for_statement(functions, gen, node)
    "case" -> case_statement(functions, gen, node, last)
    "next" -> ok(emit(gen, "continue").with(terminal: true))
    "break" -> ok(emit(gen, "break").with(terminal: true))
    "call", "op", "neg", "index" ->
      return error(refuse(node, "a cutoff as a statement")) if gen.cutoffs.include?(place(node))

      parts = try value(functions, gen, node)
      return error(refuse(node, "a pure value as a statement")) if !parts.halts
      return ok(emit(parts.gen, parts.text)) if node.type.name == "Void"

      ok(emit(parts.gen, "let _ ← #{parts.text}"))
    _ -> error(refuse(node, "the statement #{node.kind}"))
  end
end

# `x = value`: a new local is `let` (`let mut` when it gets a new value later), a new value for one is `x := value`.
def bind(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, name: String) -> Result[Gen]
  again = node.kind == "let" and !node.new
  head = choose(
    again,
    name,
    choose(gen.mutable.include?(node.text) and node.kind == "let", "let mut #{name}", "let #{name}"),
  )

  child = node.children[0]
  if child.kind == "try"
    return match_try(functions, gen, child, "| .ok #{name} =>", true) if !again and !gen.mutable.include?(node.text)

    t = fresh(gen)
    g = try match_try(functions, t.gen, child, "| .ok #{t.text} =>", true)
    return ok(emit(g, "#{head} := #{t.text}"))
  end

  parts = try value(functions, gen, child)
  arrow = choose(parts.halts, "←", ":=")
  ok(emit(parts.gen, "#{head} #{arrow} #{parts.text}"))
end

# `for x in xs` over a List, or `for i in a...b` (and `a..b`) over a range of Ints: a Lean `for` over a List, which
# ends without fuel. The VM reads the list or the two ends once, before the first pass (`lower_for`,
# `lower_range_for`); `Agentica.Range` lists the values of a range as the VM counts them.
def for_statement(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[Gen]
  iterable = node.children[0]
  g = gen
  source = ""
  if iterable.kind == "range"
    first = try expr(functions, g, iterable.children[0], false)
    last = try expr(functions, first.gen, iterable.children[1], false)
    g = last.gen.with(modules: last.gen.modules.add("Agentica.Prelude.Range"))
    range = choose(iterable.text == "...", "Agentica.Range.exclusive", "Agentica.Range.inclusive")
    source = "#{range} #{arg(first)} #{arg(last)}"
  else
    return error(refuse(iterable, "a for over #{iterable.type.name}")) if iterable.type.name != "List"

    items = try expr(functions, g, iterable, false)
    g = items.gen
    source = items.text
  end

  inner = g.with(lines: [], indent: g.indent + 2)
  body = try block(functions, inner, node.children[1].children, false)
  # A do block cannot end with a `let` or an empty match arm.
  last = ""
  if !body.lines.empty?
    last = body.lines.last.strip
  end
  if !body.terminal and (last == "" or last.start_with?("let ") or last.end_with?("=>"))
    body = emit(body, "Pure.pure ()")
  end

  lines = emit(g, "for #{ident(node.text)} in #{source} do").lines + body.lines
  ok(g.with(lines: lines, next: body.next, taken: body.taken, modules: body.modules, terminal: false))
end

def try_statement(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[Gen]
  match_try(functions, gen, node, "| .ok _ => Pure.pure ()", false)
end

# `try e`: a `match` whose `error` arm returns the error. With `nested`, the rest of the block goes in the `ok` arm,
# one level in.
def match_try(
  functions: Map[String, Analysis.Body],
  gen: Gen,
  node: Analysis.Node,
  ok_line: String,
  nested: Bool,
) -> Result[Gen]
  parts = try value(functions, gen, node.children[0])
  head = choose(parts.halts, "match ← #{parts.text} with", "match #{parts.text} with")
  lines = parts.gen
    |> emit(head)
    |> emit("| .error e => return .error e")
    |> emit(ok_line)

  ok(lines.with(indent: choose(nested, gen.indent + 2, gen.indent)))
end

def return_statement(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, last: Bool) -> Result[Gen]
  return ok(emit(gen, "return ()").with(terminal: true)) if node.children.empty?

  parts = try value(functions, gen, node.children[0])
  if parts.halts
    return ok(emit(parts.gen, parts.text).with(terminal: true)) if last

    name = fresh(parts.gen)
    return ok(emit(emit(name.gen, "let #{name.text} ← #{parts.text}"), "return #{name.text}").with(terminal: true))
  end
  ok(emit(parts.gen, "return #{parts.text}").with(terminal: true))
end

# `if`, `elsif` and `else`: the condition of a branch is made before its `if`, an `elsif` inside the `else`.
def if_statement(functions: Map[String, Analysis.Body], gen: Gen, branches: List[Analysis.Node]) -> Result[Gen]
  first = branches[0]
  return block(functions, gen, first.children, false) if first.kind == "block"

  condition = try expr(functions, gen, first.children[0], true)
  at = condition.gen
  inner = at.with(lines: [], indent: at.indent + 2)
  then_gen = try closed(try block(functions, inner, first.children[1].children, false))
  lines = emit(at, "if #{condition.text} then").lines + then_gen.lines
  rest = branches.drop(1)
  if rest.empty?
    return ok(
      at.with(lines: lines, next: then_gen.next, taken: then_gen.taken, modules: then_gen.modules, terminal: false),
    )
  end
  else_start = then_gen.with(lines: [], indent: at.indent + 2)
  else_gen = try closed(try if_statement(functions, else_start, rest))
  all = emit(at.with(lines: lines), "else").lines + else_gen.lines
  ok(
    at.with(
      lines: all,
      next: else_gen.next,
      taken: else_gen.taken,
      modules: else_gen.modules,
      terminal: then_gen.terminal and else_gen.terminal,
    ),
  )
end

# A branch that does not leave the function ends with `pure ()`, so it is a statement of the block around it.
def closed(gen: Gen) -> Result[Gen]
  return ok(gen) if gen.terminal

  ok(emit(gen, "Pure.pure ()"))
end

# A call or an operator, not yet bound, or any other expression as a term.
def value(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[Parts]
  if gen.cutoffs.include?(place(node))
    t = try cutoff(functions, gen, node, true, true)
    return ok(Parts(gen: t.gen, text: t.text, atom: true, halts: false, hoisted: true))
  end
  routed = node.kind == "call" or node.kind == "op" or node.kind == "neg" or node.kind == "index"
  return parts(functions, gen, node, true) if routed

  term = try expr(functions, gen, node, true)
  ok(Parts(gen: term.gen, text: term.text, atom: term.atom, halts: false, hoisted: term.hoisted))
end

# An expression as a term. A call that returns `M` is bound to a fresh name first (`let t ← ...`), and so is a call
# below the top of a statement whose arguments needed lines of their own (`let t := ...`).
def expr(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, top: Bool) -> Result[LeanTerm]
  return cutoff(functions, gen, node, top, false) if gen.cutoffs.include?(place(node))

  case node.kind
    "int" -> int_term(gen, node)
    "string" -> ok(LeanTerm(gen: gen, text: lean_string(node.text), atom: true, hoisted: false))
    "bool" -> ok(LeanTerm(gen: gen, text: node.text, atom: true, hoisted: false))
    "local" -> ok(LeanTerm(gen: gen, text: ident(node.text), atom: true, hoisted: false))
    "field" ->
      t = try expr(functions, gen, node.children[0], false)
      ok(LeanTerm(gen: t.gen, text: "#{arg(t)}.#{ident(node.text)}", atom: true, hoisted: t.hoisted))
    "struct" -> struct_term(functions, gen, node)
    "with" -> with_term(functions, gen, node)
    "variant" -> variant_term(functions, gen, node)
    "call", "op", "neg", "index" ->
      p = try parts(functions, gen, node, top)
      if p.halts
        name = fresh(p.gen)
        return ok(name.with(gen: emit(name.gen, "let #{name.text} ← #{p.text}")))
      end
      if p.hoisted and !top
        name = fresh(p.gen)
        return ok(name.with(gen: emit(name.gen, "let #{name.text} := #{p.text}")))
      end
      ok(LeanTerm(gen: p.gen, text: p.text, atom: p.atom, hoisted: p.hoisted))
    "or" -> short(functions, gen, node, true)
    "and" -> short(functions, gen, node, false)
    "not" ->
      t = try expr(functions, gen, node.children[0], false)
      ok(LeanTerm(gen: t.gen, text: "(!#{arg(t)})", atom: true, hoisted: t.hoisted))
    "interpolation" -> interpolation(functions, gen, node)
    "list" ->
      if node.children.empty?
        return ok(LeanTerm(gen: gen, text: "([] : #{try lean_type(node.type, "a list")})", atom: true, hoisted: false))
      end

      a = try arguments(functions, gen, node, [])
      ok(LeanTerm(gen: a.gen, text: "[#{a.texts.join(", ")}]", atom: true, hoisted: a.hoisted))
    "try" ->
      name = fresh(gen)
      g = try match_try(functions, name.gen, node, "| .ok #{name.text} =>", true)
      ok(name.with(gen: g))
    _ -> error(refuse(node, "the expression #{node.kind}"))
  end
end

# `a or b` is `if a then true else b`, and `a and b` is `if a then b else false`: `b` runs only when the VM runs it.
# When `b` needs lines, they go in a `do` of their own.
def short(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, is_or: Bool) -> Result[LeanTerm]
  left = try expr(functions, gen, node.children[0], true)
  inner = left.gen.with(lines: [], indent: left.gen.indent + 2)
  right = try expr(functions, inner, node.children[1], true)
  return error(refuse(node, "try on the right of #{node.kind}")) if right.gen.indent != inner.indent
  after = left.gen.with(next: right.gen.next, taken: right.gen.taken, modules: right.gen.modules)
  if right.gen.lines.empty?
    text = choose(
      is_or,
      "if #{left.text} then true else #{right.text}",
      "if #{left.text} then #{right.text} else false",
    )

    return ok(LeanTerm(gen: after, text: "(#{text})", atom: true, hoisted: left.hoisted))
  end
  name = fresh(after)
  body = right.gen.lines.push(" " * (gen.indent + 2) + "Pure.pure #{arg(right)}")
  head = choose(
    is_or,
    "let #{name.text} ← if #{left.text} then Pure.pure true else do",
    "let #{name.text} ← if #{left.text} then do",
  )

  g = emit(name.gen, head)
  lines = g.lines + body
  if !is_or
    lines = lines.push(" " * gen.indent + "else Pure.pure false")
  end
  ok(name.with(gen: g.with(lines: lines)))
end

def interpolation(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[LeanTerm]
  g = gen
  pieces: List[String] = []
  hoisted = false
  for child in node.children
    t = try expr(functions, g, child, false)
    g = t.gen
    hoisted = hoisted or t.hoisted
    if child.type.name == "Int"
      g = g.with(modules: g.modules.add("Agentica.Prelude.String.FromInt"))
      pieces = pieces.push("Agentica.String.from_int #{arg(t)}")
    elsif child.type.name == "String"
      pieces = pieces.push(t.text)
    else
      return error(refuse(child, "an interpolation of #{child.type.name}"))
    end
  end
  return ok(LeanTerm(gen: g, text: "\"\"", atom: true, hoisted: false)) if pieces.empty?

  ok(
    LeanTerm(gen: g, text: pieces.join(" ++ "), atom: pieces.size == 1 and !pieces[0].include?(" "), hoisted: hoisted),
  )
end

# A call or an operator: its target, and its arguments as terms.
def parts(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, top: Bool) -> Result[Parts]
  return operator(functions, gen, node) if node.kind == "neg" or node.kind == "op"
  if node.kind == "index"
    return error(refuse(node, "an index of #{node.children[0].type.name}")) if node.children[0].type.name != "List"

    return builtin_call(functions, gen, node, LIST_AT)
  end
  case node.target
    "some" ->
      t = try expr(functions, gen, node.children[0], top)
      ok(Parts(gen: t.gen, text: "some #{arg(t)}", atom: false, halts: false, hoisted: t.hoisted))
    "none" ->
      text = "(none : #{try lean_type(node.type, "none")})"
      ok(Parts(gen: gen, text: text, atom: true, halts: false, hoisted: false))
    "ok" -> result_call(functions, gen, node, top)
    "error" -> error_call(functions, gen, node, top)
    _ ->
      if functions.key?(node.target)
        params = functions[node.target].params.map { |p| p.name }
        a = try arguments(functions, gen, node, params)
        text = (["#{gen.namespace}.#{ident(node.target)}"] + a.texts).join(" ")
        return ok(Parts(gen: a.gen, text: text, atom: a.texts.empty?, halts: true, hoisted: a.hoisted))
      end
      if node.target.include?("::")
        cut = node.target.index_of("::").unwrap_or(0)
        prefix = node.target.slice(0, cut + 2)
        if gen.imports.key?(prefix)
          a = try arguments(functions, gen, node, [])
          g = a.gen.with(modules: a.gen.modules.add(gen.imports[prefix]))
          name = node.target.slice(cut + 2, node.target.length - cut - 2)
          text = ([gen.imports[prefix] + "." + ident(name)] + a.texts).join(" ")
          return ok(Parts(gen: g, text: text, atom: a.texts.empty?, halts: true, hoisted: a.hoisted))
        end
      end
      return error(refuse(node, "the builtin #{node.target}")) if !BUILTINS.key?(node.target)
      if node.target == "List.include?"
        item = node.children[0].type.args[0].name
        return error(refuse(node, "include? on a List[#{item}]")) if item != "Int"
      end

      builtin_call(functions, gen, node, BUILTINS[node.target])
  end
end

# A unary minus or a binary operator, by the type of its first operand.
def operator(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[Parts]
  operand = node.children[0].type.name
  if node.kind == "neg"
    return error(refuse(node, "unary minus on #{operand}")) if operand != "Int"

    return builtin_call(functions, gen, node, NEG)
  end
  if node.kind == "op"
    return builtin_call(functions, gen, node, BYTES_PLUS) if operand == "Bytes" and node.text == "+"
    return builtin_call(functions, gen, node, LIST_PLUS) if operand == "List" and node.text == "+"

    known = operand == "Int" and OPERATORS.key?(node.text)
    return error(refuse(node, "the operator #{node.text} on #{operand}")) if !known

    return builtin_call(functions, gen, node, OPERATORS[node.text])
  end
  error(refuse(node, "the expression #{node.kind}"))
end

# The arguments in the order the VM runs them, which is the order of `children`; a `named` node (its text the
# parameter name) goes to the place of its parameter in `params`.
def arguments(
  functions: Map[String, Analysis.Body],
  gen: Gen,
  node: Analysis.Node,
  params: List[String],
) -> Result[Arguments]
  g = gen
  texts: Map[Int, String] = {}
  hoisted = false
  for i in 0...node.children.size
    child = node.children[i]
    place = i
    value = child
    if child.kind == "named"
      found = (0...params.size).to_a.select { |k| params[k] == child.text }
      return error(refuse(child, "the named argument #{child.text}")) if found.empty?

      place = found[0]
      value = child.children[0]
    end
    # A call to itself in a structural recursion passes the tail in place of `xs.drop(1)`.
    if node.kind == "call" and node.target == g.recursive and place == g.tail_index
      texts = texts.put(place, g.tail_name)
      next
    end
    t = try expr(functions, g, value, false)
    g = t.gen
    texts = texts.put(place, arg(t))
    hoisted = hoisted or t.hoisted
  end
  ok(Arguments(gen: g, texts: (0...texts.size).map { |i| texts[i] }, hoisted: hoisted))
end

def builtin_call(
  functions: Map[String, Analysis.Body],
  gen: Gen,
  node: Analysis.Node,
  builtin: Builtin,
) -> Result[Parts]
  a = try arguments(functions, gen, node, [])
  g = a.gen.with(modules: a.gen.modules.add(builtin.module))
  ok(Parts(gen: g, text: ([builtin.lean] + a.texts).join(" "), atom: false, halts: builtin.halts, hoisted: a.hoisted))
end

# `ok(x)` and `ok()`: the argument stays at the top of the statement.
def result_call(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, top: Bool) -> Result[Parts]
  return ok(Parts(gen: gen, text: ".ok ()", atom: false, halts: false, hoisted: false)) if node.children.empty?

  t = try expr(functions, gen, node.children[0], top)
  ok(Parts(gen: t.gen, text: ".ok #{arg(t)}", atom: false, halts: false, hoisted: t.hoisted))
end

# `error(message)` and `error(message, kind: k)`: the `Error` record, its kind `"error"` by default.
def error_call(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, top: Bool) -> Result[Parts]
  return error(refuse(node, "error(e) with an Error")) if node.children[0].type.name != "String"

  kind_node = node.children.size == 2 and node.children[1].kind == "named" and node.children[1].text == "kind"
  only_kind = node.children.size == 1 or (kind_node and node.children[1].children[0].type.name == "String")
  return error(refuse(node, "error(...) with code, details or cause")) if !only_kind

  message = try expr(functions, gen, node.children[0], top)
  g = message.gen
  kind = ""
  hoisted = message.hoisted
  if node.children.size == 2
    k = try expr(functions, g, node.children[1].children[0], top)
    g = k.gen
    kind = "kind := #{k.text}, "
    hoisted = hoisted or k.hoisted
  end
  ok(Parts(gen: g, text: ".error { #{kind}message := #{message.text} }", atom: false, halts: false, hoisted: hoisted))
end

def choose[T](condition: Bool, yes: T, no: T) -> T
  return yes if condition

  no
end

# An integer literal of its type: `Int` or a sized type.
def int_term(gen: Gen, node: Analysis.Node) -> Result[LeanTerm]
  type = node.type.name
  sized = SIZED.key?(type)
  return error(refuse(node, "a literal of #{type}")) if type != "Int" and !sized

  lean = SIZED.get(type).unwrap_or("AInt")
  module = choose(sized, "Agentica.Prelude.Sized", "Agentica.Prelude.Int")
  ok(
    LeanTerm(
      gen: gen.with(modules: gen.modules.add(module)),
      text: int_literal(lean, node.text),
      atom: true,
      hoisted: false,
    ),
  )
end

def int_literal(lean: String, text: String) -> String
  return "(Agentica.#{lean}.ofInt (#{text}))" if text.start_with?("-")

  "(Agentica.#{lean}.ofInt #{text})"
end

def lean_string(text: String) -> String
  body = text.split("").map { |c| lean_char(c) }.join("")
  "\"#{body}\""
end

def lean_char(c: String) -> String
  case c
    "\\" -> "\\\\"
    "\"" -> "\\\""
    "\n" -> "\\n"
    "\t" -> "\\t"
    "\r" -> "\\r"
    _ -> choose(c.code < 32, format("\\x%02x", c.code), c)
  end
end

# The structs and enums that the functions `order` use, from their declarations in `decls`.
def type_texts(
  functions: Map[String, Analysis.Body],
  order: List[String],
  decls: Map[String, Analysis.Item],
) -> Result[Types]
  types = Types(names: [], texts: [], fields: {}, modules: Set.new([]))
  for name in order
    body = functions[name]
    used = node_types(body.body)
    for shape in body.params.map { |p| p.type }.push(body.result)
      used = used + shape_types(shape)
    end
    for type in used.uniq
      case visit_type(decls, type, [], types)
        ok(t) -> types = t
        error(e) -> return error("#{body.name}: #{e.message}")
      end
    end
  end
  ok(types)
end

def shape_types(shape: Analysis.TypeShape) -> List[String]
  own = choose(shape.kind == "struct" or shape.kind == "enum", [shape.name], [])
  found = own
  for a in shape.args
    found = found + shape_types(a)
  end
  found
end

def node_types(nodes: List[Analysis.Node]) -> List[String]
  nodes.reduce([]) do |found: List[String], node| found + shape_types(node.type) + node_types(node.children) end
end

# A struct becomes a Lean `structure` and an enum an `inductive`, after the types of their fields and payloads.
def visit_type(decls: Map[String, Analysis.Item], name: String, path: List[String], types: Types) -> Result[Types]
  return ok(types) if types.names.include?(name)
  return error("the type #{name}: a type that holds itself is a later step") if path.include?(name)
  return error("the type #{name} of another file is a later step") if !decls.key?(name)

  item = decls[name]
  return error("the type #{name}: its name is one the translation writes") if RESERVED_TYPES.include?(name)
  return error("the type #{name}: generic types are a later step") if item.signature.include?("[")
  return error("the struct #{name}: private fields are a later step") if !item.private_range.empty?

  t = types
  lines: List[String] = []
  modules = t.modules
  for f in item.fields
    return error("the struct #{name}: a field named mk is the name of its Lean constructor") if f.name == "mk"

    ft = try field_type(f.type, decls, "the field #{name}.#{f.name}")
    for ref in ft.refs
      t = try visit_type(decls, ref, path.push(name), t)
    end
    modules = modules.union(ft.modules)
    lines = lines.push("  #{ident(f.name)} : #{ft.lean}")
  end
  for v in item.variants
    payload: List[String] = []
    for text in v.payload
      ft = try field_type(text, decls, "the variant #{name}.#{v.name}")
      for ref in ft.refs
        t = try visit_type(decls, ref, path.push(name), t)
      end
      modules = modules.union(ft.modules)
      payload = payload.push(ft.lean)
    end
    lines = lines.push(
      choose(
        payload.empty?,
        "  | #{ident(v.name)}",
        "  | #{ident(v.name)} : #{payload.push(ident(name)).join(" → ")}",
      ),
    )
  end
  head = choose(item.kind == "struct", "structure #{ident(name)} where", "inductive #{ident(name)} where")
  ok(
    t.with(
      names: t.names.push(name),
      texts: t.texts.push(([head] + lines).join("\n")),
      fields: t.fields.put(name, item.fields.map { |f| f.name }),
      modules: modules.union(t.modules),
    ),
  )
end

# A type as the outline writes it (`Int`, `List[Point]`, `Optional[Int]`): its Lean type.
def field_type(text: String, decls: Map[String, Analysis.Item], where: String) -> Result[FieldType]
  open = text.index_of("[").unwrap_or(-1)
  name = text
  args: List[String] = []
  if open >= 0
    return error("#{where}: the type #{text} is a later step") if !text.end_with?("]")

    name = text.slice(0, open)
    args = type_args(text.slice(open + 1, text.length - open - 2))
  end
  inner: List[FieldType] = []
  refs: List[String] = []
  modules: Set[String] = Set.new([])
  for a in args
    ft = try field_type(a.strip, decls, where)
    inner = inner.push(ft)
    refs = refs + ft.refs
    modules = modules.union(ft.modules)
  end
  one = inner.size == 1
  case name
    "Int" -> return ok(FieldType(lean: "AInt", refs: [], modules: Set.new(["Agentica.Prelude.Int"])))
    "Bool", "String" -> return ok(FieldType(lean: name, refs: [], modules: Set.new([])))
    "Bytes" -> return ok(FieldType(lean: "Bytes", refs: [], modules: Set.new(["Agentica.Prelude.Bytes"])))
    "List" -> return ok(FieldType(lean: "List #{wrap(inner[0].lean)}", refs: refs, modules: modules)) if one
    "Optional" -> return ok(FieldType(lean: "Option #{wrap(inner[0].lean)}", refs: refs, modules: modules)) if one
    "Result" -> return ok(FieldType(lean: "Result #{wrap(inner[0].lean)}", refs: refs, modules: modules)) if one
    _ -> nil
  end
  if args.empty? and SIZED.key?(name)
    return ok(FieldType(lean: SIZED[name], refs: [], modules: Set.new(["Agentica.Prelude.Sized"])))
  end
  return ok(FieldType(lean: ident(name), refs: [name], modules: Set.new([]))) if args.empty? and decls.key?(name)

  error("#{where}: the type #{text} is a later step")
end

# The type arguments of `A, Map[B, C]`: split at the commas outside brackets.
def type_args(text: String) -> List[String]
  parts: List[String] = []
  depth = 0
  current = ""
  for c in text.split("")
    if c == "," and depth == 0
      parts = parts.push(current)
      current = ""
      next
    end
    if c == "["
      depth += 1
    elsif c == "]"
      depth -= 1
    end
    current += c
  end
  parts.push(current)
end

# `Point(x: a, y: b)`: every field written, in the order written, which is the order the VM runs them in. A field
# left to its default is a later step: the typed tree does not carry the default's value.
def struct_term(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[LeanTerm]
  return error(refuse(node, "the struct #{node.target} of another file")) if node.target.include?("::")

  written = node.children.map { |c| c.text }
  missing = gen.fields.get(node.target).unwrap_or([]).select { |f| !written.include?(f) }
  return error(refuse(node, "the default of the field #{node.target}.#{missing[0]}")) if !missing.empty?

  named = try named_values(functions, gen, node.children)
  text = "({ #{named.texts.join(", ")} } : #{ident(node.target)})"
  ok(LeanTerm(gen: named.gen, text: text, atom: true, hoisted: named.hoisted))
end

# `s.with(x: a)`: the struct first, then the new values in the order written.
def with_term(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[LeanTerm]
  base = try expr(functions, gen, node.children[0], false)
  named = try named_values(functions, base.gen, node.children.drop(1))
  text = "{ #{arg(base)} with #{named.texts.join(", ")} }"
  ok(LeanTerm(gen: named.gen, text: text, atom: true, hoisted: base.hoisted or named.hoisted))
end

def named_values(functions: Map[String, Analysis.Body], gen: Gen, nodes: List[Analysis.Node]) -> Result[Arguments]
  g = gen
  texts: List[String] = []
  hoisted = false
  for child in nodes
    t = try expr(functions, g, child.children[0], false)
    g = t.gen
    texts = texts.push("#{ident(child.text)} := #{t.text}")
    hoisted = hoisted or t.hoisted
  end
  ok(Arguments(gen: g, texts: texts, hoisted: hoisted))
end

# `Shape.Box(w, h)` as a value: the constructor of the Lean `inductive`.
def variant_term(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node) -> Result[LeanTerm]
  return error(refuse(node, "the variant #{node.target} of another file")) if node.target.include?("::")
  return error(refuse(node, "a named payload")) if node.children.any? { |c| c.kind == "named" }

  a = try arguments(functions, gen, node, [])
  text = ([qualified(node.target)] + a.texts).join(" ")
  ok(LeanTerm(gen: a.gen, text: text, atom: a.texts.empty?, hoisted: a.hoisted))
end

def qualified(name: String) -> String = name.split(".").map { |part| ident(part) }.join(".")

# `case` over an enum or an `Optional`: a Lean `match`, one arm per arm. The checker has made it cover every
# variant. An arm that does not leave the function ends with `pure ()`, as a branch of an `if` does.
def case_statement(functions: Map[String, Analysis.Body], gen: Gen, node: Analysis.Node, last: Bool) -> Result[Gen]
  subject = try expr(functions, gen, node.children[0], true)
  # A `try` in the subject puts the rest of the block one level in, as for the condition of an `if`.
  at = subject.gen.indent
  g = emit(subject.gen, "match #{subject.text} with")
  terminal = true
  for arm in node.children.drop(1)
    return error(refuse(arm, "a guard in a case arm")) if arm.children.size != 2

    statements = arm.children[1].children
    pattern = try pattern_text(arm.children[0], statements)
    g = emit(g, "| #{pattern} =>")
    body = try block(functions, g.with(indent: at + 2), statements, last)
    terminal = terminal and body.terminal
    g = try closed(body)
    g = g.with(indent: at)
  end
  ok(g.with(terminal: terminal))
end

# A pattern of one level: `_`, `none`, `some(x)` or a variant of an enum of the file with its slots. A binding the arm
# does not read is `_`, so Lean does not warn about it.
def pattern_text(pattern: Analysis.Node, statements: List[Analysis.Node]) -> Result[String]
  return ok("_") if pattern.kind == "wildcard"
  return error(refuse(pattern, "the pattern #{pattern.kind}")) if pattern.kind != "variant"

  target = pattern.target
  outside = target == "ok" or target == "error" or target.include?("::")
  return error(refuse(pattern, "the pattern #{target}")) if outside

  slots: List[String] = []
  for slot in pattern.children
    if slot.kind == "bind"
      slots = slots.push(choose(reads(statements, slot.text), ident(slot.text), "_"))
    elsif slot.kind == "skip"
      slots = slots.push("_")
    else
      return error(refuse(slot, "a nested pattern"))
    end
  end
  head = choose(target == "some" or target == "none", target, qualified(target))
  ok(([head] + slots).join(" "))
end

def reads(nodes: List[Analysis.Node], name: String) -> Bool
  nodes.any? { |node| (node.kind == "local" and node.text == name) or reads(node.children, name) }
end

# Where `node` starts, as `std/analysis` counts: line and column from 1, the column in characters.
def place(node: Analysis.Node) -> String = "#{node.range.start.line}:#{node.range.start.column}"

# The expression at a cutoff: `Agentica.cutoff` of its type, bound like a call that can halt. It must be one the
# translator refuses where it stands (as a value, or as an expression at `top`), with no cutoff inside it, so a
# cutoff never stands in for code it could write.
def cutoff(
  functions: Map[String, Analysis.Body],
  gen: Gen,
  node: Analysis.Node,
  top: Bool,
  as_value: Bool,
) -> Result[LeanTerm]
  at = place(node)
  plain = gen.with(cutoffs: Set.new([]))
  writes = false
  if as_value
    writes = value(functions, plain, node).ok?
  else
    writes = expr(functions, plain, node, top).ok?
  end
  return error("the cutoff at #{at}: the translator writes this #{node.kind}, so it needs no cutoff") if writes

  type = try lean_type(node.type, "the cutoff at #{at}")
  name = fresh(gen)
  g = emit(name.gen, "let #{name.text} ← (Agentica.cutoff : M #{wrap(type)})")
  modules = g.modules.add("Agentica.Prelude.Cutoff").add(CUT + at)
  ok(name.with(gen: g.with(modules: modules)))
end

# The prelude modules of a function, after checking that each of its cutoffs was written once it is done.
def cut_modules(modules: Set[String], cutoffs: List[String]) -> Result[Set[String]]
  for at in cutoffs
    return error("the cutoff at #{at} matches no expression") if !modules.include?(CUT + at)
  end
  ok(Set.new(modules.to_a.select { |m| !m.start_with?(CUT) }))
end

# The function with a cutoff that a call in `nodes` reaches, if one does. A call into a file the job does not import
# is not translated, so it reaches nothing here.
def reached(
  nodes: List[Analysis.Node],
  job: Job,
  found: Analysis.Bodies,
  reach: Map[String, Map[String, String]],
) -> Optional[String]
  for node in nodes
    if node.kind == "call"
      namespace = job.namespace
      callee = node.target
      for mod in found.modules
        if mod.prefix != "" and node.target.start_with?(mod.prefix)
          namespace = job.imports.get(mod.file).unwrap_or("")
          callee = node.target.slice(mod.prefix.length, node.target.length - mod.prefix.length)
        end
      end
      cut = reach.get(namespace).unwrap_or({}).get(callee)
      return cut if cut.some?
    end
    inner = reached(node.children, job, found, reach)
    return inner if inner.some?
  end
  none
end
