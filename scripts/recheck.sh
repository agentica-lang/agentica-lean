#!/usr/bin/env bash
# Rechecks the built proofs with the checkers that the pinned toolchain ships
# (README, "What is trusted"), after `lake build`. Run it from the repo root.
#   1. leanchecker replays every declaration of every Agentica module through
#      Lean's kernel, from the .olean files: it catches a declaration that
#      reached the environment without the kernel check.
#   2. leanexport writes the environment of `Agentica` (the root imports every
#      module) and nanoda, a type checker written apart from Lean's kernel,
#      checks all of it, with only propext, Classical.choice and Quot.sound
#      permitted as axioms.
# --self-test builds tests/RecheckFixture.lean in a temporary copy of the
# project (a false theorem added with the kernel check off, which the build
# and the axiom check accept) and requires both checkers to reject it.
set -euo pipefail
cd "$(dirname "$0")/.."

bin=$(dirname "$(lake env which lean)")
nanoda=$bin/nanoda_bin
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# run_nanoda MODULE [CONSTANT...]: exports MODULE (only the CONSTANTs and what
# they use, when given) and checks the export. Prints nanoda's output.
run_nanoda() {
  local module=$1
  shift
  local args=("$module")
  if [ "$#" -gt 0 ]; then args+=(-- "$@"); fi
  lake env leanexport "${args[@]}" >"$tmp/export.ndjson"
  cat >"$tmp/nanoda.json" <<JSON
{
  "export_file_path": "$tmp/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
JSON
  "$nanoda" "$tmp/nanoda.json" 2>&1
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
  if output=$(run_nanoda Agentica.RecheckFixture recheckFixtureUses); then
    echo "nanoda passed the fixture"
    echo "$output"
    status=1
  elif grep -qF "no typechecker errors" <<<"$output"; then
    echo "nanoda failed on the fixture but reported no type error"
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
if ! output=$(run_nanoda Agentica); then
  echo "nanoda rejects the environment of Agentica"
  echo "$output"
  status=1
elif ! line=$(grep -E '^Checked [0-9]+ declarations with no typechecker errors' <<<"$output"); then
  echo "nanoda did not report a clean check"
  echo "$output"
  status=1
else
  echo "nanoda: ${line%%,*}"
fi
if [ "$status" -eq 0 ]; then echo "recheck.sh: ok"; fi
exit "$status"
