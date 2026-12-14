#!/usr/bin/env python3
"""Differential test: the Lean prelude against the agentica binary.

`lake exe diffcases` prints the cases with the Lean results (the only source
of cases). `diff/run.agc` runs the same cases on agentica. A case that halts
ends that run; this script records its diagnostic code and starts again after
it. Then it compares each case, values and diagnostic codes only (a message
is compared only when it is a `Result` value).

The binary is `$AGENTICA`, or `agentica` on PATH. Without one the test skips,
unless `REQUIRE_AGENTICA=1` (CI), which makes it fail.

`--self-test` plants broken inputs and checks that each one fails.
"""

import json
import math
import os
import shutil
import subprocess
import sys
import tempfile

# The functions diff/run.agc runs. The cases must cover exactly these, each
# with at least MIN_CASES, so a lost function or a shrunken list fails.
FUNCTIONS = {
    "add", "sub", "bit_and", "bit_or", "bit_xor", "bit_not", "from_int", "shift_left",
    "shift_right", "shift_right_unsigned", "eq", "ne", "lt", "le", "gt", "ge", "length", "at",
    "read_u16_le", "read_u16_be", "read_u32_le", "read_u64_le", "read_i64_le", "read_i16_le",
    "read_i32_le", "read_u8", "read_i8", "read_u32_be", "read_u64_be", "read_i16_be",
    "read_i32_be", "read_i64_be", "read_frame_length", "neg", "from_list", "unwrap", "plus",
    "write_u8", "write_i8", "write_u16_be", "write_u16_le", "write_i16_be", "write_i16_le", "write_u32_be",
    "write_u32_le", "write_i32_be", "write_i32_le", "write_u64_be", "write_u64_le", "write_i64_be", "write_i64_le",
    "frame", "wrap_uint8", "wrap_uint16", "wrap_uint32", "wrap_uint64", "wrap_int8", "wrap_int16",
    "wrap_int32", "uint8_to_i", "uint16_to_i", "uint32_to_i", "int8_to_i", "int16_to_i", "int32_to_i",
    "uint64_to_i", "uint64_bit_and", "uint64_shift_right", "list_size", "list_at", "list_append",
    "list_plus", "list_set", "list_reverse", "list_include", "sum_range", "count_even",
    "first_above", "walk", "prefix_sums", "index_of", "unique_reversed", "bump", "sum_empty_range",
    "small_divisor", "ten_div_mul", "member", "length_of", "member_agrees",
    "capped", "capped_or", "normalize_twice", "build_order", "volume", "volume_fits", "volume_exact",
    "count_inclusive", "grow", "twice", "pairs_to", "walk_from", "mul", "div", "mod",
    "gqa_group", "gqa_kv_head", "gqa_folded_query", "gqa_scores_shape", "gqa_full_scores",
    "gqa_context_shape", "gqa_batch_dims", "folded_index", "offset", "offset_volume", "offset_valid",
    "offset_in_range", "matmul_rhs_contract",
    "matmul_lhs_contract", "matmul_shape", "batch_matmul_batch", "batch_matmul_contract",
    "broadcast_dims", "broadcast_mismatch", "free_slot", "slot_width", "slot_of_row",
    "slot_write_index", "slot_write_axes", "slot_prefill_start", "slot_range", "slots_valid", "dot",
    "v_head_order", "v_head_inverse", "attn_qkv_gate_splits", "ssm_qkv_splits",
    "ssm_beta_alpha_splits", "hc_down_inject_splits", "splits_cover?", "tiled_key_head",
    "tiled_key_heads", "tiled_key_head_valid", "tiled_key_head_in_range",
    "ple_table_offset", "ple_row_bytes", "ple_row_offset", "ple_bad_head",
    "ple_row_id", "ple_row_ids_valid?", "split_landing", "split_holder", "split_landing_valid",
    "split_landing_keeps_device", "windowed_length", "window_valid", "windowed_length_counts",
    "conv1d_output_shape", "avg_pool1d_output_shape", "conv2d_output_shape", "pool2d_output_shape",
    "window1d_valid", "conv1d_valid", "conv1d_shape_counts", "avg_pool1d_shape_counts", "window2d_valid",
    "conv2d_valid", "conv2d_shape_counts", "pool2d_valid", "pool2d_shape_counts",
}
MIN_CASES = 40
# `call_` functions of diff/run.agc that only `scripts/lawtest.py --self-test`
# runs: planted bugs, with no cases of their own.
PLANTED = {"split_landing_unchecked", "split_landing_unchecked_to", "window_valid_unguarded", "volume_nonneg"}
# A case whose Lean result is a cutoff (`Agentica.cutoff`, an expression the
# translation leaves out) is not compared: the VM still runs it, and must give
# a result. Only these functions reach one (`cutoffs` in translator/main.agc,
# and their callers); a cutoff in any other function's cases is a harness
# error, and so is an entry here with no case at a cutoff. MIN_CASES counts
# only the cases that are compared.
CUTOFF = "halt CUTOFF"
CUTOFF_FUNCTIONS = {"volume", "volume_exact"}
INT_MAX = 2**63 - 1
VOLUME_ERROR_KIND = "error"
# Functions with fewer possible inputs than MIN_CASES: every input is a case.
FEW_INPUTS = {"gqa_batch_dims": 1, "matmul_lhs_contract": 1, "matmul_rhs_contract": 2,
              "slot_write_axes": 1}

def volume_error(args: str) -> str | None:
    """The `error` kind and message that `volume` (ml's `shapes.agc`) gives for the shape `args`, from Python's
    exact integers: a negative dimension, or a product past `Int.MAX`. None when the shape has a volume."""
    dims = [] if args == "-" else [int(d) for d in args.split(",")]
    shown = "[" + ", ".join(map(str, dims)) + "]"
    if any(d < 0 for d in dims):
        return f"a shape holds no negative dimension, got {shown}"
    if math.prod(dims) > INT_MAX:
        return f"a shape of {shown} holds more elements than an Int counts"
    return None


# The functions of diff/run.agc. A halt is a result only when the first of
# them on the stack (from the top; frames of std/ come before) is a `call_`
# function of diff/run.agc, the one that calls the builtin.
HARNESS = {
    "main", "run_case", "arity", "takes_bytes", "parse_bytes", "result_text", "bytes_text", "error_text",
    "parse_ints", "run_list_case", "result_bytes_text", "run_ints_case", "ints_text",
    "run_shape_case", "dot_values", "run_line",
}
PROGRAM = "diff/run.agc"

RUN_TIMEOUT = 60


class HarnessError(Exception):
    """The test cannot trust its own run: not a difference of the VM."""


def find_agentica() -> str | None:
    path = os.environ.get("AGENTICA") or shutil.which("agentica")
    return path if path and os.access(path, os.X_OK) else None


def read_cases(text: str) -> list[tuple[int, str, str, str]]:
    cases = []
    for line in text.splitlines():
        id_, fn, args, expected = line.split("\t")
        cases.append((int(id_), fn, args, expected))
    if not cases:
        raise HarnessError("no cases")
    counts: dict[str, int] = {}
    cut: set[str] = set()
    for id_, fn, _, expected in cases:
        if expected == CUTOFF:
            if fn not in CUTOFF_FUNCTIONS:
                raise HarnessError(f"case {id_}: a cutoff in {fn}, which has none")
            cut.add(fn)
            counts.setdefault(fn, 0)
            continue
        counts[fn] = counts.get(fn, 0) + 1
    if CUTOFF_FUNCTIONS - cut:
        raise HarnessError(f"no case at a cutoff for {sorted(CUTOFF_FUNCTIONS - cut)}")
    if set(counts) != FUNCTIONS:
        raise HarnessError(f"functions differ: missing {sorted(FUNCTIONS - set(counts))}, "
                           f"unknown {sorted(set(counts) - FUNCTIONS)}")
    few = sorted(f"{fn} ({n} < {FEW_INPUTS.get(fn, MIN_CASES)})" for fn, n in counts.items()
                 if n < FEW_INPUTS.get(fn, MIN_CASES))
    if few:
        raise HarnessError(f"too few cases for {few}")
    return cases


def halt_frame(stack: list[dict]) -> str | None:
    """The first function of the harness on the stack, from the top."""
    for frame in stack:
        name = frame.get("function", "")
        file = frame.get("file", "")
        if name.startswith("call_") and (file == PROGRAM or file.endswith("/" + PROGRAM)):
            return name
        if name.startswith("call_") or name in HARNESS:
            return f"{name} ({frame.get('file', '')})"
    return None


def run_vm(agentica: str, cases_path: str, count: int,
           program: str = PROGRAM) -> dict[int, str]:
    """Runs every case on agentica, restarting after each halt."""
    actual: dict[int, str] = {}
    start = 0
    while start < count:
        try:
            proc = subprocess.run(
                [agentica, "--json", program, cases_path, str(start)],
                capture_output=True, text=True, check=False, timeout=RUN_TIMEOUT)
        except subprocess.TimeoutExpired as err:
            raise HarnessError(f"agentica ran over {RUN_TIMEOUT} s from case {start}") from err
        last = start - 1
        for line in proc.stdout.splitlines():
            if line.startswith("harness ") or "\t" not in line:
                raise HarnessError(line)
            id_, result = line.split("\t", 1)
            if result.startswith("harness "):
                raise HarnessError(f"case {id_}: {result}")
            actual[int(id_)] = result
            last = int(id_)
        if proc.returncode == 0:
            break
        halted = last + 1
        if halted >= count:
            raise HarnessError(f"agentica failed after the last case:\n{proc.stderr}")
        try:
            diagnostic = json.loads(proc.stderr.strip().splitlines()[-1])
        except (ValueError, IndexError) as err:
            raise HarnessError(f"case {halted}: agentica failed without a diagnostic:\n"
                               f"{proc.stderr}") from err
        code = diagnostic.get("code", "")
        if not code.startswith("RUNTIME-"):
            raise HarnessError(f"case {halted}: {code} is not a runtime error:\n{proc.stderr}")
        frame = halt_frame(diagnostic.get("stack") or [])
        if frame is None or " (" in frame:
            raise HarnessError(f"case {halted}: the harness halted in {frame}:\n{proc.stderr}")
        actual[halted] = f"halt {code}"
        start = halted + 1
    return actual


def compare(agentica: str, text: str) -> int:
    """Runs the cases of `text`; returns the number of differences."""
    cases = read_cases(text)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "cases.tsv")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        actual = run_vm(agentica, path, len(cases))
    failures = 0
    cut = 0
    for id_, fn, args, expected in cases:
        got = actual.get(id_, "<no result>")
        if expected == CUTOFF:
            if id_ not in actual:
                raise HarnessError(f"case {id_}: no VM result at a cutoff")
            if fn == "volume":
                # The cutoff is a message the translation leaves out: the VM must give that `error`, never a halt.
                message = volume_error(args)
                want = None if message is None else f"error {VOLUME_ERROR_KIND} {message}"
                if got != want:
                    failures += 1
                    print(f"case {id_}: {fn}({args.replace(' ', ', ')})")
                    print(f"  Python: {want}")
                    print(f"  VM:     {got}")
                    continue
            cut += 1
            continue
        if got != expected:
            failures += 1
            print(f"case {id_}: {fn}({args.replace(' ', ', ')})")
            print(f"  Lean: {expected}")
            print(f"  VM:   {got}")
    compared = len(cases) - cut
    print(f"difftest: {compared - failures}/{compared} cases agree; "
          f"{cut} reach a cutoff in Lean and are not compared")
    return failures


def self_test(agentica: str, text: str) -> int:
    """Each planted input must fail, for its own reason."""
    lines = text.splitlines(keepends=True)

    def planted_missing_argument(function: str) -> str:
        # The first `function` case that halts, with its index argument
        # dropped: it must not pass as the halt of the index.
        out = list(lines)
        for k, line in enumerate(out):
            id_, fn, args, expected = line.rstrip("\n").split("\t")
            if fn == function and expected.startswith("halt"):
                out[k] = "\t".join([id_, fn, args.split(" ")[0], expected]) + "\n"
                return "".join(out)
        raise AssertionError(f"no halting {function} case")

    def planted_changed_value() -> str:
        out = list(lines)
        id_, fn, args, expected = out[0].rstrip("\n").split("\t")
        out[0] = "\t".join([id_, fn, args, expected + "1"]) + "\n"
        return "".join(out)

    def planted_wrong_kind() -> str:
        # The first Result error, with another kind and the same message.
        out = list(lines)
        for k, line in enumerate(out):
            id_, fn, args, expected = line.rstrip("\n").split("\t")
            if expected.startswith("error argument "):
                wrong = expected.replace("error argument ", "error number.range ", 1)
                out[k] = "\t".join([id_, fn, args, wrong]) + "\n"
                return "".join(out)
        raise AssertionError("no error argument case")

    def planted_false_law() -> str:
        # A law case, its expectation flipped: a law that is not true at that
        # input must show as a difference, so the cases do check the law.
        out = list(lines)
        for k, line in enumerate(out):
            id_, fn, args, expected = line.rstrip("\n").split("\t")
            if fn == "sum_empty_range" and expected == "bool true":
                out[k] = "\t".join([id_, fn, args, "bool false"]) + "\n"
                return "".join(out)
        raise AssertionError("no sum_empty_range case that holds")

    def planted_cutoff() -> str:
        # An `add` case whose Lean result is a cutoff: `add` has none, so a
        # cutoff there would hide a difference.
        out = list(lines)
        for k, line in enumerate(out):
            id_, fn, args, _ = line.rstrip("\n").split("\t")
            if fn == "add":
                out[k] = "\t".join([id_, fn, args, CUTOFF]) + "\n"
                return "".join(out)
        raise AssertionError("no add case")

    def planted_no_cutoff() -> str:
        # Every `volume` case at a cutoff dropped: the entry of
        # CUTOFF_FUNCTIONS is stale.
        return "".join(line for line in lines
                       if not (line.split("\t")[1] == "volume" and line.rstrip("\n").endswith(CUTOFF)))

    def planted_volume_cutoff(shape: str) -> str:
        # The first `volume` case at a cutoff, run on `shape` instead: the VM
        # answer must be the one Python computes for it, so a shape that fits
        # (the VM gives `ok`) fails.
        out = list(lines)
        for k, line in enumerate(out):
            id_, fn, args, expected = line.rstrip("\n").split("\t")
            if fn == "volume" and expected == CUTOFF:
                out[k] = "\t".join([id_, fn, shape, expected]) + "\n"
                return "".join(out)
        raise AssertionError("no volume case at a cutoff")

    def planted_halt(function: str, expected: str) -> tuple[bool, str]:
        # A halt in `function` of a program other than diff/run.agc: the run
        # must be refused, naming that frame.
        with tempfile.TemporaryDirectory() as tmp:
            program = os.path.join(tmp, "halts.agc")
            with open(program, "w", encoding="utf-8") as f:
                f.write(f"def {function}(n: Int) -> Int\n  return [1][n]\nend\n\n"
                        f"def main() -> Void\n  puts({function}(System.args().size))\nend\n")
            try:
                run_vm(agentica, os.path.join(tmp, "none.tsv"), 1, program)
            except HarnessError as err:
                return expected in str(err), f"harness error: {str(err).splitlines()[0]}"
            return False, "no error"

    halt_bad = 0
    for name, function, expected in [
        ("a halt in the harness", "run_case", "halted in run_case"),
        ("a call_ frame in another file", "call_at", "halted in call_at ("),
    ]:
        ok, got = planted_halt(function, expected)
        print(f"self-test: {name}: {'fails as it should' if ok else 'NOT CAUGHT'} ({got})")
        halt_bad += 0 if ok else 1

    planted = [
        ("an empty case file", "", "no cases"),
        ("a case list without add", "".join(l for l in lines if "\tadd\t" not in l),
         "functions differ"),
        ("an at case with a missing argument", planted_missing_argument("at"), "harness bad case"),
        ("a list_at case with a missing argument", planted_missing_argument("list_at"),
         "harness bad case"),
        ("an offset case with a missing argument", planted_missing_argument("offset"),
         "harness bad case"),
        ("a changed expected value", planted_changed_value(), None),
        ("a wrong error kind", planted_wrong_kind(), None),
        ("a false law", planted_false_law(), None),
        ("a cutoff in a function without one", planted_cutoff(), "a cutoff in add"),
        ("a volume cutoff whose shape fits", planted_volume_cutoff("2,3"), None),
        ("a cutoff function with no case at a cutoff", planted_no_cutoff(), "no case at a cutoff for ['volume']"),
    ]
    bad = 0
    for name, planted_text, reason in planted:
        try:
            failures = compare(agentica, planted_text)
            ok = reason is None and failures > 0
            got = f"{failures} differences"
        except HarnessError as err:
            ok = reason is not None and reason in str(err)
            got = f"harness error: {str(err).splitlines()[0]}"
        print(f"self-test: {name}: {'fails as it should' if ok else 'NOT CAUGHT'} ({got})")
        bad += 0 if ok else 1
    return 1 if bad or halt_bad else 0


def main() -> int:
    agentica = find_agentica()
    if agentica is None:
        if os.environ.get("REQUIRE_AGENTICA") == "1":
            print("difftest: no agentica binary (set AGENTICA or PATH)", file=sys.stderr)
            return 1
        print("difftest: skipped, no agentica binary (set AGENTICA or put it on PATH)")
        return 0
    version = subprocess.run([agentica, "--version"], capture_output=True, text=True,
                             check=True).stdout.strip()
    print(f"difftest: agentica {version}")
    if os.environ.get("DIFF_CASES"):
        with open(os.environ["DIFF_CASES"], encoding="utf-8") as f:
            text = f.read()
    else:
        text = subprocess.run(["lake", "exe", "diffcases"], capture_output=True, text=True,
                              check=True).stdout
    try:
        if sys.argv[1:] == ["--self-test"]:
            return self_test(agentica, text)
        return 1 if compare(agentica, text) else 0
    except HarnessError as err:
        print(f"difftest: harness error: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
