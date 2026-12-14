#!/usr/bin/env python3
"""Property test: every law of translator/main.agc, run by the agentica binary.

A law is a `Bool` function listed in a job's `laws`, maybe with a precondition
in its `requires`. Its inputs are the arguments of the difftest's cases (`lake
exe diffcases`: the edges and the random cases of its fixed seeds) of the law
and of its precondition. `diff/run.agc` runs them. A case passes only when the
law gives `bool true`; a halt is a failure, as in the proofs. Where the
precondition is not `bool true` the case is skipped, and a law fails when fewer
than MIN_HOLDING cases (FEW_HOLDING for a few) are left.

The binary is `$AGENTICA`, or `agentica` on PATH, as in scripts/difftest.py.

`--self-test` plants broken inputs and checks that each one fails.
"""

import contextlib
import importlib.util
import io
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
JOBS = os.path.join(ROOT, "translator", "main.agc")

sys.dont_write_bytecode = True  # no scripts/__pycache__ in the tree
_spec = importlib.util.spec_from_file_location("difftest", os.path.join(ROOT, "scripts", "difftest.py"))
difftest = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(difftest)
HarnessError = difftest.HarnessError

# Each law needs as many distinct inputs as the difftest needs cases.
MIN_CASES = difftest.MIN_CASES
# Each law with a precondition needs this many inputs where it holds.
MIN_HOLDING = 10
# `small_divisor` holds at four Ints only (1, 2, 5, 10); the cases have all four.
FEW_HOLDING = {"ten_div_mul": 4}


def read_laws(source: str) -> dict[str, str | None]:
    """The laws of the jobs and their preconditions."""
    laws: dict[str, str | None] = {}
    for listed in re.findall(r"\blaws:\s*\[(.*?)\]", source, re.S):
        for name in re.findall(r'"([^"]+)"', listed):
            laws[name] = None
    for mapped in re.findall(r"\brequires:\s*\{(.*?)\}", source, re.S):
        for law, pre in re.findall(r'"([^"]+)"\s*:\s*"([^"]+)"', mapped):
            if law not in laws:
                raise HarnessError(f"precondition {pre} of {law}, which is not a law")
            laws[law] = pre
    if not laws:
        raise HarnessError("no laws found")
    return laws


def read_inputs(text: str) -> dict[str, list[str]]:
    """The distinct arguments of each function's cases, in order."""
    inputs: dict[str, dict[str, None]] = {}
    for number, line in enumerate(text.splitlines(), 1):
        fields = line.split("\t")
        if len(fields) != 4 or not fields[0].isdigit() or not fields[1]:
            raise HarnessError(f"unreadable case on line {number}: {line!r}")
        inputs.setdefault(fields[1], {})[fields[2]] = None
    return {fn: list(args) for fn, args in inputs.items()}


def run(agentica: str, laws: dict[str, str | None], text: str) -> list[str]:
    """Runs every law on its inputs; returns the VM results of the failing cases."""
    inputs = read_inputs(text)
    # (function, arguments, whether the row is a precondition)
    rows: list[tuple[str, str, bool]] = []
    for law, pre in laws.items():
        args = list(dict.fromkeys(inputs.get(law, []) + (inputs.get(pre, []) if pre else [])))
        if len(args) < MIN_CASES:
            raise HarnessError(f"law {law}: {len(args)} cases (< {MIN_CASES})")
        for a in args:
            if pre:
                rows.append((pre, a, True))
            rows.append((law, a, False))
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "laws.tsv")
        with open(path, "w", encoding="utf-8") as f:
            f.writelines(f"{k}\t{fn}\t{a}\t-\n" for k, (fn, a, _) in enumerate(rows))
        actual = difftest.run_vm(agentica, path, len(rows))
    failures: list[str] = []
    held = {law: 0 for law in laws}
    skipped = {law: 0 for law in laws}
    holds = True
    for k, (fn, a, is_pre) in enumerate(rows):
        got = actual.get(k, "<no result>")
        if is_pre:
            holds = got == "bool true"
            continue
        if laws[fn] is not None and not holds:
            skipped[fn] += 1
            continue
        held[fn] += 1
        if got != "bool true":
            failures.append(got)
            print(f"law {fn}({a.replace(' ', ', ')}): VM {got}")
    for law, pre in laws.items():
        line = f"lawtest: {law}: {held[law]} cases"
        if pre:
            line += f", {skipped[law]} skipped where {pre} is not true"
            need = FEW_HOLDING.get(law, MIN_HOLDING)
            if held[law] < need:
                raise HarnessError(f"law {law}: {pre} holds in {held[law]} cases (< {need})")
        print(line)
    print(f"lawtest: {len(laws)} laws, {len(failures)} failing cases")
    return failures


def self_test(agentica: str, laws: dict[str, str | None], text: str) -> int:
    """Each planted input must fail, for its own reason."""
    lines = text.splitlines(keepends=True)

    def without(drop) -> str:
        return "".join(line for line in lines if not drop(line.split("\t")))

    divisors = {"1", "2", "5", "10"}
    planted = [
        ("no laws", None, text, "no laws found"),
        ("a law with no cases", laws,
         without(lambda f: f[1] == "sum_empty_range"), "law sum_empty_range: 0 cases"),
        ("an unreadable case", laws, text.replace("\t", " ", 1), "unreadable case on line 1"),
        ("a false law", {"small_divisor": None}, text, "bool false"),
        ("a law that halts outside its precondition", {"ten_div_mul": None}, text,
         "halt RUNTIME-DIVISION-BY-ZERO"),
        ("a vacuous precondition", {"ten_div_mul": "small_divisor"},
         without(lambda f: f[1] in ("ten_div_mul", "small_divisor") and f[2] in divisors),
         "law ten_div_mul: small_divisor holds in 0 cases"),
    ]
    bad = 0
    # `reason` is the harness error, or the VM result of a failing case.
    for name, planted_laws, planted_text, reason in planted:
        try:
            if planted_laws is None:
                read_laws("")
            with contextlib.redirect_stdout(io.StringIO()):
                failures = run(agentica, planted_laws, planted_text)
            ok = reason in failures
            got = f"{len(failures)} failing cases"
        except HarnessError as err:
            ok = reason in str(err)
            got = f"harness error: {str(err).splitlines()[0]}"
        print(f"self-test: {name}: {'fails as it should' if ok else 'NOT CAUGHT'} ({got})")
        bad += 0 if ok else 1
    return 1 if bad else 0


def main() -> int:
    agentica = difftest.find_agentica()
    if agentica is None:
        if os.environ.get("REQUIRE_AGENTICA") == "1":
            print("lawtest: no agentica binary (set AGENTICA or PATH)", file=sys.stderr)
            return 1
        print("lawtest: skipped, no agentica binary (set AGENTICA or put it on PATH)")
        return 0
    if os.environ.get("DIFF_CASES"):
        with open(os.environ["DIFF_CASES"], encoding="utf-8") as f:
            text = f.read()
    else:
        text = subprocess.run(["lake", "exe", "diffcases"], capture_output=True, text=True,
                              check=True, cwd=ROOT).stdout
    try:
        with open(JOBS, encoding="utf-8") as f:
            laws = read_laws(f.read())
        if sys.argv[1:] == ["--self-test"]:
            return self_test(agentica, laws, text)
        return 1 if run(agentica, laws, text) else 0
    except HarnessError as err:
        print(f"lawtest: harness error: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
