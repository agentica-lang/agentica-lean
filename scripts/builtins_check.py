#!/usr/bin/env python3
"""Consistency check of the builtin registrations (issue #59, phase 2).

Three places register a prelude builtin, and they can drift apart:

- the translator table in `translator/lean.agc` (`Builtin` entries: the
  Agentica name, the Lean full name, `halts`, and the module);
- the definitions in `Agentica/Prelude/` (name, signature, module);
- the differential test: a name in `FUNCTIONS` (`scripts/difftest.py`), a
  `call_` function (`diff/run.agc`), and cases (`Diff/Main.lean`).

This script parses all three from source and fails on any mismatch. It keeps
no list of builtins of its own. The one convention it encodes is the
differential name of a builtin, read off its Lean name the way
`Diff/Main.lean` and `diff/run.agc` name it: the method, prefixed with
`list_` for a `List` builtin and with the sized type (`uint8`, `int32`, ...)
for a sized one, with a trailing `!` or `?` dropped (`UInt64.to_i!` is
`uint64_to_i`, `Int.to_s` goes through `String.from_int`, so `from_int`).

The translator table records no arity or argument types, so there is nothing
to compare them with on that side. Arity is checked where it is recorded
twice: the explicit binders of the Lean definition against the parameters
of its `call_` function. `halts` is checked against the Lean return type
(`M _` or not, after the last arrow of an arrow-style signature such as
`Result.unwrap!`).

Not covered, because the translator emits them outside the `Builtin` table
and they have no differential entry of their own: `Range.exclusive` and
`Range.inclusive` (the ranges of a `for`) and the sized `*.ofInt` (integer
literals).

`--self-test` plants mismatches in a temp copy of the tree and checks that
each one fails.
"""

import ast
import dataclasses
import pathlib
import re
import shutil
import sys
import tempfile


@dataclasses.dataclass
class Builtin:
    key: str  # the table key: an Agentica name, an operator, or a variable name
    lean: str  # the Lean full name, e.g. `Agentica.AInt.shift_left`
    halts: bool  # the table's `halts`: the call returns `M`
    module: str  # the module the table claims the definition lives in


@dataclasses.dataclass
class LeanDef:
    module: str
    arity: int  # explicit arguments (implicit binders excluded)
    returns_m: bool  # the final codomain is `M _`
    ret: str  # the return type text, for messages
    file: str  # path relative to the root, for messages


def strip_lean_comments(text: str) -> str:
    """Lean source without `--` and `/- -/` comments (the latter nest).

    String literals are kept verbatim, so a `--` inside one survives; the
    newlines of a block comment are kept, so line boundaries survive.
    """
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif text[i] == '"':
            out.append('"')
            i += 1
            while i < n:
                c = text[i]
                out.append(c)
                i += 1
                if c == "\\" and i < n:
                    out.append(text[i])
                    i += 1
                elif c in '"\n':
                    break
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


# --- the translator table -------------------------------------------------

BUILTIN_ARGS = re.compile(
    r'Builtin\(\s*lean:\s*"([^"]+)"\s*,\s*halts:\s*(true|false)\s*,'
    r'\s*module:\s*(?:"([^"]+)"|(\w+))'
)


def parse_translator(text: str) -> list[Builtin]:
    """The `Builtin` entries of `translator/lean.agc`, in file order."""
    constants = {
        name: module
        for name, module in re.findall(r'^(\w+) = "(Agentica\.[\w.]+)"', text, re.M)
    }
    starts: list[tuple[int, str]] = []
    for m in re.finditer(r'"([^"]+)"\s*:\s*Builtin\(', text):
        starts.append((m.start(), m.group(1)))
    for m in re.finditer(r"^(\w+)\s*=\s*Builtin\(", text, re.M):
        starts.append((m.start(), m.group(1)))
    entries: list[Builtin] = []
    for pos, key in sorted(starts):
        m = BUILTIN_ARGS.match(text, text.index("Builtin(", pos))
        if m is None:
            raise ValueError(f"translator/lean.agc: cannot parse the Builtin entry {key}")
        module = m.group(3) or constants.get(m.group(4) or "")
        if module is None:
            raise ValueError(
                f"translator/lean.agc: entry {key} names the unknown module {m.group(4)} "
                "(no such string constant)")
        entries.append(Builtin(key, m.group(1), m.group(2) == "true", module))
    if len(entries) != text.count("Builtin("):
        raise ValueError(
            f"translator/lean.agc: parsed {len(entries)} Builtin entries but the file "
            f"has {text.count('Builtin(')} `Builtin(`; the table format has changed")
    return entries


# --- the prelude definitions ----------------------------------------------

OPEN, CLOSE = "([{", ")]}"


def matching(text: str, start: int) -> int:
    """The index of the bracket closing the group opened at `start`."""
    opener = text[start]
    closer = CLOSE[OPEN.index(opener)]
    depth = 0
    for i in range(start, len(text)):
        if text[i] == opener:
            depth += 1
        elif text[i] == closer:
            depth -= 1
            if depth == 0:
                return i
    raise ValueError(f"unbalanced {opener} in signature: {text!r}")


def top_level(text: str, char: str) -> list[int]:
    """Indexes of `char` at bracket depth 0."""
    depth, found = 0, []
    for i, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif c == char and depth == 0:
            found.append(i)
    return found


def signature_info(signature: str) -> tuple[int, bool, str]:
    """(explicit arity, returns `M`, return type) of a Lean signature.

    The signature is the text after the name, before `:=`: binder groups,
    then a `:` and the return type, which may itself be an arrow type
    (`Result α → M α`). Implicit `{...}` and instance `[...]` binders are
    not explicit arguments; the arrows of the return type are.
    """
    colons = top_level(signature, ":")
    binders, ret = (signature[:colons[0]], signature[colons[0] + 1:].strip()) if colons \
        else (signature, "")
    arity = 0
    i = 0
    while i < len(binders):
        if binders[i] in OPEN:
            j = matching(binders, i)
            if binders[i] == "(":
                names = binders[i + 1:j].split(":", 1)[0]
                arity += len(names.split())
            i = j + 1
        else:
            i += 1
    # Split the return type at its top-level arrows: each one is an argument
    # of an arrow-style definition, and the last segment is the codomain.
    cuts = top_level(ret, "→")
    arity += len(cuts)
    codomain = ret[cuts[-1] + 1:].strip() if cuts else ret
    return arity, bool(re.match(r"M(?:\s|\(|$)", codomain)), ret


def collect_signature(lines: list[str], i: int, first: str) -> tuple[str, int]:
    """The signature starting at line `i`, and the last line it uses.

    It ends at `:=`, or at the first match arm (`| ...`) of an equation-style
    definition, whose signature is complete on the lines gathered so far.
    """
    sig = first
    while ":=" not in sig:
        if i + 1 >= len(lines):
            break
        nxt = lines[i + 1].strip()
        if not nxt or nxt.startswith("|"):
            break
        depth = sum(sig.count(a) - sig.count(b)
                    for a, b in zip(OPEN, CLOSE))
        if depth > 0 or nxt[0] in OPEN or sig.rstrip().endswith((":", "→")):
            i += 1
            sig += " " + nxt
        elif top_level(sig, ":"):
            break  # a complete arrow-style or typed signature
        else:
            i += 1
            sig += " " + nxt
    return sig.split(":=", 1)[0], i


def parse_prelude(root: pathlib.Path) -> dict[str, LeanDef]:
    """Every `def`/`abbrev` under `Agentica/Prelude/`, by its full name."""
    defs: dict[str, LeanDef] = {}
    for path in sorted((root / "Agentica/Prelude").rglob("*.lean")):
        text = strip_lean_comments(path.read_text(encoding="utf-8"))
        lines = text.splitlines()
        module = str(path.relative_to(root))[: -len(".lean")].replace("/", ".")
        stack: list[str] = []
        i = 0
        while i < len(lines):
            line = lines[i].strip()
            m = re.match(r"namespace\s+([\w.]+)$", line)
            if m:
                name = m.group(1)
                joined = ".".join(stack)
                if joined and name.startswith(joined + "."):
                    stack = name.split(".")
                else:
                    stack += name.split(".")
                i += 1
                continue
            m = re.match(r"end(?:\s+([\w.]+))?$", line)
            if m:
                count = len(m.group(1).split(".")) if m.group(1) else 1
                del stack[max(0, len(stack) - count):]
                i += 1
                continue
            m = re.match(r"(?:noncomputable\s+)?(?:def|abbrev)\s+(\S+)(.*)$", line)
            if m:
                name, rest = m.group(1), m.group(2)
                if "(" in name:  # `def foo(...)` with no space
                    name, rest = name.split("(", 1)[0], "(" + name.split("(", 1)[1] + rest
                sig, i = collect_signature(lines, i, rest)
                arity, returns_m, ret = signature_info(sig)
                full = ".".join(stack + [name]) if stack else name
                defs[full] = LeanDef(module, arity, returns_m, ret,
                                     str(path.relative_to(root)))
            i += 1
    return defs


def parse_imports(text: str) -> set[str]:
    """The modules `Agentica.lean` imports (comments stripped per line)."""
    modules = set()
    for line in text.splitlines():
        words = line.split("--", 1)[0].split()
        if words[:1] == ["public"]:
            words = words[1:]
        if words[:1] == ["import"]:
            modules.update(words[1:])
    return modules


# --- the differential test -------------------------------------------------


def parse_functions(text: str, name: str = "FUNCTIONS") -> set[str]:
    """The `FUNCTIONS` set (or another set) of `scripts/difftest.py`, read as data."""
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and any(
                isinstance(t, ast.Name) and t.id == name for t in node.targets):
            values = ast.literal_eval(node.value)
            return {str(v) for v in values}
    raise ValueError(f"scripts/difftest.py: no {name} assignment found")


def parse_calls(text: str) -> dict[str, int]:
    """`call_` functions of `diff/run.agc`, by name without `call_`, with arity."""
    calls = {}
    for m in re.finditer(r"^def (call_\w+)\(([^)]*)\)", text, re.M):
        params = m.group(2).strip()
        if not params:
            calls[m.group(1)[5:]] = 0
            continue
        depth, commas = 0, 0
        for c in params:
            if c in OPEN:
                depth += 1
            elif c in CLOSE:
                depth -= 1
            elif c == "," and depth == 0:
                commas += 1
        calls[m.group(1)[5:]] = commas + 1
    return calls


def differential_name(lean: str) -> str:
    """The `FUNCTIONS` name of a builtin, from its Lean full name.

    `Agentica.List.at` is `list_at`, `Agentica.AUInt8.to_i` is `uint8_to_i`,
    `Agentica.AInt.add` is `add`, `Agentica.String.from_int` is `from_int`,
    `Agentica.Result.unwrap!` is `unwrap`.
    """
    parts = lean.split(".")
    typ, method = parts[-2], parts[-1].rstrip("?!")
    if typ == "List":
        return "list_" + method
    if re.fullmatch(r"A(?:U)?Int[0-9]+", typ):
        return typ[1:].lower() + "_" + method
    return method


# --- the check --------------------------------------------------------------


def check(root: pathlib.Path) -> tuple[int, list[str]]:
    """(number of translator builtins, mismatches) of the tree at `root`."""
    errors: list[str] = []
    entries = parse_translator((root / "translator/lean.agc").read_text(encoding="utf-8"))
    defs = parse_prelude(root)
    imports = parse_imports((root / "Agentica.lean").read_text(encoding="utf-8"))
    difftest = (root / "scripts/difftest.py").read_text(encoding="utf-8")
    functions = parse_functions(difftest)
    planted = parse_functions(difftest, "PLANTED")
    lawtest = (root / "scripts/lawtest.py").read_text(encoding="utf-8")
    for name in sorted(planted & functions):
        errors.append(f"PLANTED entry {name!r} is also in FUNCTIONS")
    for name in sorted(planted):
        if f'"{name}"' not in lawtest:
            errors.append(f"PLANTED entry {name!r} is not run by scripts/lawtest.py")
    calls = parse_calls((root / "diff/run.agc").read_text(encoding="utf-8"))
    diff_raw = (root / "Diff/Main.lean").read_text(encoding="utf-8")
    diff = strip_lean_comments(diff_raw)

    seen_lean: dict[str, str] = {}
    seen_fn: dict[str, str] = {}
    for entry in entries:
        where = f"translator entry {entry.key!r} ({entry.lean})"
        if entry.lean in seen_lean:
            errors.append(f"{where}: the Lean name is also emitted by {seen_lean[entry.lean]}")
        seen_lean[entry.lean] = entry.key
        fn = differential_name(entry.lean)
        if fn in seen_fn:
            errors.append(f"{where}: the differential name {fn!r} is also used by "
                          f"{seen_fn[fn]}")
        seen_fn[fn] = entry.key

        definition = defs.get(entry.lean)
        if definition is None:
            errors.append(f"{where}: no definition in Agentica/Prelude/ "
                          f"(the table claims module {entry.module})")
        else:
            if definition.module != entry.module:
                errors.append(f"{where}: the table claims module {entry.module} but the "
                              f"definition is in {definition.module} ({definition.file})")
            if entry.halts != definition.returns_m:
                errors.append(f"{where}: the table says halts={str(entry.halts).lower()} "
                              f"but the Lean definition returns `{definition.ret}` "
                              f"({definition.file})")

        if entry.module not in imports:
            errors.append(f"{where}: the claimed module {entry.module} is not imported "
                          "by Agentica.lean")

        if fn not in functions:
            errors.append(f"{where}: no entry {fn!r} in FUNCTIONS (scripts/difftest.py)")
        if fn not in calls:
            errors.append(f"{where}: no call_{fn} in diff/run.agc")
        elif definition is not None and calls[fn] != definition.arity:
            errors.append(f"{where}: arity mismatch: the Lean definition takes "
                          f"{definition.arity} explicit arguments but call_{fn} takes "
                          f"{calls[fn]} (the translator table records no arity)")
        if f'"{fn}"' not in diff:
            errors.append(f"{where}: no case named {fn!r} in Diff/Main.lean")
        short = entry.lean.removeprefix("Agentica.")
        method = entry.lean.rsplit(".", 1)[-1]
        # The sized `to_i` cases reach the builtin by dot notation on the
        # wrap result (`(AInt.wrap_uint8 x).to_i`), so `).to_i` also counts.
        if short not in diff and f").{method}" not in diff:
            errors.append(f"{where}: Diff/Main.lean never references {short} "
                          f"(nor dot notation .{method})")

    # Conversely: a registered differential name with no harness or cases,
    # and a harness function with no registration, are drift too. Names in
    # FUNCTIONS that are no builtin (the translated std/ml/sample functions)
    # are legitimate; they still need their call_ and their cases.
    for fn in sorted(functions):
        harness = fn.rstrip("?")
        if harness not in calls:
            errors.append(f"FUNCTIONS entry {fn!r} has no call_{harness} in diff/run.agc")
        if f'"{fn}"' not in diff:
            errors.append(f"FUNCTIONS entry {fn!r} has no case literal in Diff/Main.lean")
    for name in sorted(calls):
        if name not in functions and name + "?" not in functions and name not in planted:
            errors.append(f"call_{name} in diff/run.agc has no entry in FUNCTIONS")
    for fn in sorted(set(re.findall(r'fn\s*:=\s*"([^"]+)"', diff))):
        if fn not in functions:
            errors.append(f"Diff/Main.lean case fn {fn!r} is not in FUNCTIONS")

    # Deduplicate, keeping the order the checks above produced.
    return len(entries), list(dict.fromkeys(errors))


# --- the self-test ----------------------------------------------------------


def copy_tree(root: pathlib.Path, dst: pathlib.Path) -> None:
    names = ["translator/lean.agc", "Agentica.lean", "scripts/difftest.py",
             "scripts/lawtest.py", "diff/run.agc", "Diff/Main.lean"]
    names += [str(p.relative_to(root)) for p in (root / "Agentica/Prelude").rglob("*.lean")]
    for name in names:
        target = dst / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(root / name, target)


def replace(root: pathlib.Path, name: str, old: str, new: str) -> None:
    path = root / name
    text = path.read_text(encoding="utf-8")
    if old not in text:
        raise AssertionError(f"self-test plant: {old!r} not in {name}")
    path.write_text(text.replace(old, new, 1), encoding="utf-8")


def self_test(root: pathlib.Path) -> int:
    """Each planted mismatch must make the check fail, for its own reason."""
    plants = [
        ("a fake FUNCTIONS entry",
         lambda t: replace(t, "scripts/difftest.py", '"add",', '"add", "no_such_builtin",'),
         "no_such_builtin"),
        ("a renamed translator entry",
         lambda t: replace(t, "translator/lean.agc",
                           "Agentica.AInt.shift_left", "Agentica.AInt.shift_lef"),
         "shift_lef"),
        ("a Lean arity that disagrees with its call_",
         lambda t: replace(t, "Agentica/Prelude/Int/Arith.lean",
                           "def AInt.add (a b : AInt)", "def AInt.add (a : AInt)"),
         "arity mismatch"),
        ("a planted call_ that lawtest.py never runs",
         lambda t: replace(t, "scripts/lawtest.py", '"split_landing_unchecked_to"', '"unrun"'),
         "is not run by scripts/lawtest.py"),
        ("a planted name that is also in FUNCTIONS",
         lambda t: replace(t, "scripts/difftest.py", '"add",', '"add", "split_landing_unchecked",'),
         "is also in FUNCTIONS"),
        ("a halts flag that disagrees with the return type",
         lambda t: replace(t, "translator/lean.agc",
                           'Agentica.AInt.shift_left", halts: true',
                           'Agentica.AInt.shift_left", halts: false'),
         "halts=false"),
    ]
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        clean = pathlib.Path(tmp) / "clean"
        copy_tree(root, clean)
        _, errors = check(clean)
        ok = not errors
        bad += 0 if ok else 1
        print(f"self-test: the clean copy: {'passes as it should' if ok else 'FAILS'}"
              + ("" if ok else f" ({errors[0]})"))
        for name, plant, expected in plants:
            tree = pathlib.Path(tmp) / name.replace(" ", "_")
            copy_tree(root, tree)
            plant(tree)
            _, errors = check(tree)
            found = [e for e in errors if expected in e]
            ok = bool(found)
            bad += 0 if ok else 1
            print(f"self-test: {name}: {'fails as it should' if ok else 'NOT CAUGHT'}"
                  + (f" ({found[0]})" if found else
                     f" ({errors[0] if errors else 'no errors'})"))
    return 1 if bad else 0


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    if sys.argv[1:] == ["--self-test"]:
        return self_test(root)
    if sys.argv[1:]:
        print("usage: builtins_check.py [--self-test]", file=sys.stderr)
        return 2
    try:
        count, errors = check(root)
    except (OSError, ValueError, SyntaxError) as err:
        print(f"builtins_check: {err}", file=sys.stderr)
        return 1
    if errors:
        for error in errors:
            print(f"builtins_check: {error}", file=sys.stderr)
        print(f"builtins_check: {len(errors)} mismatch(es)", file=sys.stderr)
        return 1
    print(f"builtins_check: ok ({count} translator builtins agree with the prelude and "
          "the differential test; arity is checked Lean against call_, the table "
          "records none)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
