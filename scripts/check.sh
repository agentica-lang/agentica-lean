#!/usr/bin/env bash
# The checks around `lake build --wfail` (see AGENTS.md). Run it from the repo
# root after a build. It leaves the tree as it found it.
set -euo pipefail
cd "$(dirname "$0")/.."

status=0

# 1. Agentica.lean imports every file under Agentica/: Check/Axioms.lean
#    imports Agentica, so it sees only those modules. Reads `import A B`,
#    `public import` and a trailing `--` comment.
imports=$(sed -E 's/--.*$//' Agentica.lean |
  awk '$1 == "public" { $1 = "" } { $0 = $0 } $1 == "import" { for (i = 2; i <= NF; i++) print $i }')
while IFS= read -r file; do
  module=$(echo "${file%.lean}" | tr / .)
  if ! grep -qxF "$module" <<<"$imports"; then
    echo "Agentica.lean does not import $module ($file)"
    status=1
  fi
done < <(find Agentica -name '*.lean' | sort)

# 2. debug.skipKernelTC leaves no trace on a constant, so Check/Axioms.lean
#    cannot see it. (It catches unsafe, implemented_by and extern itself.)
if grep -rn 'skipKernelTC' Agentica Agentica.lean; then
  echo "a file under Agentica/ turns off the kernel check (see AGENTS.md)"
  status=1
fi

# 3. Self-test: the axiom check rejects each bad declaration of the fixture.
#    The fixture goes in, the build must fail naming each one with its
#    axiom or escape, and the tree is put back.
fixture=Agentica/AxiomCheckFixture.lean
backup=$(mktemp)
cp Agentica.lean "$backup"
restore() {
  cp "$backup" Agentica.lean
  rm -f "$fixture" "$backup"
}
trap restore EXIT
cp tests/AxiomFixture.lean "$fixture"
# Imports must come first in a Lean file.
sed -i '1i import Agentica.AxiomCheckFixture' Agentica.lean
if output=$(lake build 2>&1); then
  echo "the axiom check passed a fixture it must reject"
  status=1
else
  expected=(
    'axiomFixtureSorry uses [sorryAx]'
    'axiomFixtureNative uses [axiomFixtureNative._native.native_decide.ax_'
    'axiomFixtureBvDecide uses [axiomFixtureBvDecide._native.bv_decide.ax_'
    'axiomFixtureUnsafe is unsafe'
    'axiomFixtureImplementedBy has implemented_by'
    'axiomFixtureExtern is extern'
  )
  for line in "${expected[@]}"; do
    if ! grep -qF "$line" <<<"$output"; then
      echo "the axiom check did not report: $line"
      status=1
    fi
  done
  if [ "$status" -ne 0 ]; then echo "$output"; fi
fi
restore
trap - EXIT

# 4. Self-test: the hand proof of the law `sum_empty_range` depends on the
#    statement the translator wrote. The generated file goes in with its law
#    negated and the proof must fail; a proof that still builds would not
#    catch a law that changed. The tree is put back below.
law=Agentica/Samples/Loops.lean
statement='sum_empty_range a = .ok true'
backup=$(mktemp)
cp "$law" "$backup"
restore_law() {
  cp "$backup" "$law"
  rm -f "$backup"
}
trap restore_law EXIT
if ! grep -qF "$statement" "$law"; then
  echo "the law $statement is not in $law"
  status=1
else
  sed -i "s/$statement/sum_empty_range a = .ok false/" "$law"
  if lake build Agentica.Samples.Loops.Proofs.SumEmptyRange >/dev/null 2>&1; then
    echo "the proof of sum_empty_range_law passed a negated law"
    status=1
  fi
fi
restore_law
trap - EXIT

# Rebuild the clean tree, so .lake does not keep the fixture's modules or the
# negated law.
if ! lake build --wfail >/dev/null; then
  echo "the clean tree does not build after the self-tests"
  status=1
fi

if [ "$status" -eq 0 ]; then echo "check.sh: ok"; fi
exit "$status"
