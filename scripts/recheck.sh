#!/usr/bin/env bash
# Rechecks the built proofs with the checkers that the pinned toolchain ships
# (README, "What is trusted"), after `lake build`. Run it from the repo root.
#   1. leanchecker replays every declaration of every Agentica module through
#      Lean's kernel, from the .olean files: it catches a declaration that
#      reached the environment without the kernel check.
#   2. leanexport writes the environment of `Agentica` (the root imports every
#      module) and nanoda, a type checker written apart from Lean's kernel,
#      checks all of it, with only propext, Classical.choice and Quot.sound
#      permitted as axioms. It must check at least MIN_DECLARATIONS.
# --self-test builds tests/RecheckFixture.lean in a temporary copy of the
# project (a false theorem added with the kernel check off, which the build
# and the axiom check accept) and requires both checkers to reject it, and
# nanoda to pass a true theorem of the same module.
set -euo pipefail
cd "$(dirname "$0")/.."

# Lean 4.35.0 with Agentica exports about 63500 (some 2400 of them Agentica.*); fewer
# means part of the environment was not checked. Lower it only with a toolchain that has fewer.
MIN_DECLARATIONS=60000
# The true theorem of the fixture with what it uses is 38 declarations today;
# fewer means the export missed it.
MIN_CONTROL=30
# A translated function and a hand proof that the export must hold, so the
# floor is not met by Lean core alone.
REQUIRED=(matmul_shape_transpose volume_matches_law_holds)
# nanoda's success line, with `print_axioms` off. (With it on, a success
# also lists the pretty printer error "Unable to print axioms".) It may name
# the axioms it skipped: exported (Lean core declares `sorryAx`) but not
# permitted, so not added, and no checked declaration uses them, or nanoda
# would fail on that declaration.
SUCCESS='^Checked ([0-9]+) declarations with no errors(, skipping exported but unpermitted axioms \[.*\])?$'

lean=$(lake env bash -c 'command -v lean')
nanoda=$(dirname "$lean")/nanoda_bin
if [ ! -x "$nanoda" ]; then
  echo "nanoda_bin not found at $nanoda"
  exit 1
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export_file=$tmp/export.ndjson

# run_nanoda MODULE [CONSTANT...]: exports MODULE (only the CONSTANTs and what
# they use, when given) and checks the export with nanoda. Prints nanoda's
# output. Returns 2 when the export or the setup fails, so that only nanoda's
# own answer is 0 or 1.
run_nanoda() {
  local module=$1
  shift
  local args=("$module")
  if [ "$#" -gt 0 ]; then args+=(-- "$@"); fi
  # leanexport reports a missing constant with a Lean panic, which exits 0
  # unless panics abort.
  if ! LEAN_ABORT_ON_PANIC=1 lake env leanexport "${args[@]}" >"$export_file"; then
    echo "leanexport $module failed"
    return 2
  fi
  if [ ! -s "$export_file" ]; then
    echo "leanexport $module wrote nothing"
    return 2
  fi
  if ! cat >"$tmp/nanoda.json" <<JSON; then
{
  "export_file_path": "$export_file",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4,
  "print_axioms": false,
  "print_success_message": true
}
JSON
    echo "cannot write the nanoda configuration"
    return 2
  fi
  "$nanoda" "$tmp/nanoda.json" 2>&1 || return 1
}

export_size() {
  du -h "$export_file" 2>/dev/null | cut -f1
}

if [ "${1:-}" = "--self-test" ]; then
  status=0
  project=$tmp/project
  mkdir "$project"
  cp -R lean-toolchain lakefile.toml Agentica.lean Agentica "$project/"
  cp tests/RecheckFixture.lean "$project/Agentica/RecheckFixture.lean"
  cd "$project"
  if ! output=$(lake build Agentica.RecheckFixture 2>&1); then
    echo "the fixture did not build: the self-test needs Lean to accept it"
    echo "$output"
    exit 1
  fi
  if output=$(lake env leanchecker Agentica.RecheckFixture 2>&1); then
    echo "leanchecker passed the fixture"
    status=1
  elif ! grep -qF "while replaying declaration 'recheckFixtureFalse'" <<<"$output"; then
    echo "expected leanchecker to reject recheckFixtureFalse"
    echo "$output"
    status=1
  fi
  # The same pipeline passes a true theorem of the module.
  rc=0
  output=$(run_nanoda Agentica.RecheckFixture recheckFixtureTrue) || rc=$?
  line=$(grep -E "$SUCCESS" <<<"$output" || true)
  if [ "$rc" -ne 0 ] || [ -z "$line" ]; then
    echo "nanoda did not pass the true theorem of the fixture (status $rc, export $(export_size))"
    echo "$output"
    status=1
  elif [ "$(sed -E "s/$SUCCESS/\1/" <<<"$line")" -lt "$MIN_CONTROL" ]; then
    echo "nanoda checked fewer than $MIN_CONTROL declarations for the true theorem: $line"
    status=1
  fi
  # nanoda rejects the false one: its type check asserts that the type of
  # the proof is the stated type, and panics.
  rc=0
  output=$(run_nanoda Agentica.RecheckFixture recheckFixtureUses) || rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "nanoda passed the fixture"
    echo "$output"
    status=1
  elif [ "$rc" -ne 1 ] || ! grep -qF 'assertion failed: self.def_eq' <<<"$output"; then
    echo "nanoda did not reject the fixture by a type check (status $rc, export $(export_size))"
    echo "$output"
    status=1
  fi
  if [ "$status" -eq 0 ]; then echo "recheck.sh --self-test: both checkers reject the fixture"; fi
  exit "$status"
fi

status=0
if ! output=$(lake env leanchecker Agentica 2>&1); then
  echo "leanchecker rejects a declaration"
  echo "$output"
  status=1
fi
rc=0
output=$(run_nanoda Agentica) || rc=$?
line=$(grep -E "$SUCCESS" <<<"$output" || true)
if [ "$rc" -ne 0 ] || [ -z "$line" ]; then
  echo "nanoda rejects the environment of Agentica (status $rc, export $(export_size))"
  echo "$output"
  status=1
else
  count=$(sed -E "s/$SUCCESS/\1/" <<<"$line")
  if [ "$count" -lt "$MIN_DECLARATIONS" ]; then
    echo "nanoda checked $count declarations, fewer than $MIN_DECLARATIONS (export $(export_size))"
    status=1
  else
    echo "nanoda: checked $count declarations (export $(export_size))${line#*declarations with no errors}"
  fi
  for name in "${REQUIRED[@]}"; do
    if ! grep -qF "\"str\":\"$name\"" "$export_file"; then
      echo "the export has no $name"
      status=1
    fi
  done
fi
if [ "$status" -eq 0 ]; then echo "recheck.sh: ok"; fi
exit "$status"
