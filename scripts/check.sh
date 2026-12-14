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

# 2. The builtin registrations agree (scripts/builtins_check.py): the
#    translator table, the prelude definitions, and the differential test's
#    FUNCTIONS, call_ functions and cases. Its self-test plants mismatches
#    in a temp copy and requires each one to fail.
if ! python3 scripts/builtins_check.py; then
  status=1
fi
if ! python3 scripts/builtins_check.py --self-test; then
  echo "the builtin registration check passed a planted mismatch"
  status=1
fi

# 3. debug.skipKernelTC leaves no trace on a constant, so Check/Axioms.lean
#    cannot see it. (It catches unsafe, implemented_by and extern itself.)
if grep -rn 'skipKernelTC' Agentica Agentica.lean; then
  echo "a file under Agentica/ turns off the kernel check (see AGENTS.md)"
  status=1
fi

# 4. Self-test: the axiom check rejects each bad declaration of the fixture.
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

# 5. Negate the law only in a temporary project. The translation must still
#    build, and the hand proof must fail at its final `rfl`.
project=$(mktemp -d)
trap 'rm -rf -- "$project"' EXIT
cp -R lean-toolchain lakefile.toml Agentica.lean Agentica "$project/"
law=$project/Agentica/Samples/Loops.lean
statement='sum_empty_range a = .ok true'
if ! grep -qF "$statement" "$law"; then
  echo "the law $statement is not in $law"
  status=1
else
  sed -i 's/sum_empty_range a = \.ok true/sum_empty_range a = .ok false/' "$law"
  if ! output=$(cd "$project" && lake build Agentica.Samples.Loops 2>&1); then
    echo "the translation with the negated law did not build"
    echo "$output"
    status=1
  elif output=$(cd "$project" && lake build Agentica.Samples.Loops.Proofs.SumEmptyRange 2>&1); then
    echo "the proof of sum_empty_range_law passed a negated law"
    status=1
  elif ! grep -Eq '^error: Agentica/Samples/Loops/Proofs/SumEmptyRange\.lean:[0-9]+:[0-9]+: Tactic `rfl` failed:' <<<"$output"; then
    echo "expected the negated law to fail in the hand proof"
    echo "$output"
    status=1
  fi
fi

# 6. Negate each half of the law with a precondition in the same temporary
#    project, restoring the translation between them. Each translation must
#    still build, and the hand proof must fail at the `rfl` of the negated
#    half (the other half is unchanged, so it still passes on its own).
negate_half() {
  description=$1
  pattern=$2
  replacement=$3
  statement=$4
  cp Agentica/Samples/Loops.lean "$law"
  if ! grep -qF "$statement" "$law"; then
    echo "the $description $statement is not in $law"
    status=1
    return
  fi
  sed -i "s/$pattern/$replacement/" "$law"
  if ! output=$(cd "$project" && lake build Agentica.Samples.Loops 2>&1); then
    echo "the translation with the negated $description did not build"
    echo "$output"
    status=1
  elif output=$(cd "$project" && lake build Agentica.Samples.Loops.Proofs.TenDivMul 2>&1); then
    echo "the proof of ten_div_mul passed a negated $description"
    status=1
  elif ! grep -Eq '^error: Agentica/Samples/Loops/Proofs/TenDivMul\.lean:[0-9]+:[0-9]+: Tactic `rfl` failed:' <<<"$output"; then
    echo "expected the negated $description to fail in the hand proof"
    echo "$output"
    status=1
  fi
}

negate_half implication \
  'ten_div_mul n = \.ok true' \
  'ten_div_mul n = .ok false' \
  'ten_div_mul n = .ok true'
negate_half witness \
  '∃ (n : AInt), Agentica\.Samples\.Loops\.small_divisor n = \.ok true' \
  '∃ (n : AInt), Agentica.Samples.Loops.small_divisor n = .ok false' \
  '∃ (n : AInt), Agentica.Samples.Loops.small_divisor n = .ok true'
cp Agentica/Samples/Loops.lean "$law"

# 7. Negate each half of each law with a precondition over ml's ShapeRules in
#    the same temporary project, restoring the translation between them. The
#    optional last argument is the message the hand proof must fail with (the
#    `rfl` of the negated half, unless given). The first error of the proof
#    file must be inside the theorem of that half (`<law>_law_holds` or
#    `<law>_law_witness_holds`) and have that message: an error elsewhere in
#    the file is not the negated half. Later errors are allowed (a proof by
#    cases fails in each case, and a corollary of the law fails after it).
ml_law=$project/Agentica/Ml/Tensor/ShapeRules/Laws.lean
negate_ml_half() {
  description=$1
  pattern=$2
  replacement=$3
  statement=$4
  proof_module=$5
  law=$6
  failure=${7:-'Tactic `rfl` failed:'}
  proof_path="$(echo "$proof_module" | tr . /).lean"
  proof_path_re=$(echo "$proof_path" | sed 's/\./\\./g')
  if [ "$description" = implication ]; then theorem="${law}_law_holds"; else theorem="${law}_law_witness_holds"; fi
  first=$(grep -n "^theorem $theorem " "$proof_path" | head -1 | cut -d: -f1)
  if [ -z "$first" ]; then
    echo "the theorem $theorem is not in $proof_path"
    status=1
    return
  fi
  last=$(awk -v s="$first" 'NR > s && (/^theorem / || /^\/--/ || /^end /) { print NR - 1; exit }' "$proof_path")
  last=${last:-$(wc -l <"$proof_path")}
  cp Agentica/Ml/Tensor/ShapeRules/Laws.lean "$ml_law"
  if ! grep -qF "$statement" "$ml_law"; then
    echo "the $description $statement is not in $ml_law"
    status=1
    return
  fi
  sed -i "s/$pattern/$replacement/" "$ml_law"
  if ! output=$(cd "$project" && lake build Agentica.Ml.Tensor.ShapeRules.Laws 2>&1); then
    echo "the translation with the negated $description did not build"
    echo "$output"
    status=1
  elif output=$(cd "$project" && lake build "$proof_module" 2>&1); then
    echo "the proof of $law passed a negated $description"
    status=1
  else
    errors=$(grep -E "^error: $proof_path_re:[0-9]+:[0-9]+:" <<<"$output" || true)
    first_error=$(head -1 <<<"$errors")
    where=$(sed -nE 's/^error: [^:]+:([0-9]+):[0-9]+:.*/\1/p' <<<"$first_error")
    if [ -z "$where" ]; then
      echo "expected the negated $description of $law to fail in $proof_path"
      echo "$output"
      status=1
    elif [ "$where" -lt "$first" ] || [ "$where" -gt "$last" ]; then
      echo "the first error of the negated $description of $law is at line $where, outside $theorem ($first-$last)"
      echo "$output"
      status=1
    elif ! grep -Eq "^error: $proof_path_re:[0-9]+:[0-9]+: $failure" <<<"$first_error"; then
      echo "expected the negated $description of $law to fail with $failure"
      echo "$output"
      status=1
    fi
  fi
}

negate_ml_half implication \
  'tiled_key_head_in_range v_index k_heads = \.ok true' \
  'tiled_key_head_in_range v_index k_heads = .ok false' \
  'tiled_key_head_in_range v_index k_heads = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.TiledKeyHeadRange tiled_key_head_in_range
negate_ml_half witness \
  '∃ (v_index k_heads : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.tiled_key_head_valid v_index k_heads = \.ok true' \
  '∃ (v_index k_heads : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.tiled_key_head_valid v_index k_heads = .ok false' \
  '∃ (v_index k_heads : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.tiled_key_head_valid v_index k_heads = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.TiledKeyHeadRange tiled_key_head_in_range
negate_ml_half implication \
  'offset_in_range shape index = \.ok true' \
  'offset_in_range shape index = .ok false' \
  'offset_in_range shape index = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.OffsetRange offset_in_range
negate_ml_half witness \
  '∃ (shape index : List AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.offset_valid shape index = \.ok true' \
  '∃ (shape index : List AInt), Agentica.Ml.Tensor.ShapeRules.Laws.offset_valid shape index = .ok false' \
  '∃ (shape index : List AInt), Agentica.Ml.Tensor.ShapeRules.Laws.offset_valid shape index = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.OffsetRange offset_in_range
negate_ml_half implication \
  'split_landing_keeps_device «from» to axis parts i = \.ok true' \
  'split_landing_keeps_device «from» to axis parts i = .ok false' \
  'split_landing_keeps_device «from» to axis parts i = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.SplitLanding split_landing_keeps_device
negate_ml_half witness \
  '∃ («from» to : List AInt) (axis parts i : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.split_landing_valid «from» to axis parts i = \.ok true' \
  '∃ («from» to : List AInt) (axis parts i : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.split_landing_valid «from» to axis parts i = .ok false' \
  '∃ («from» to : List AInt) (axis parts i : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.split_landing_valid «from» to axis parts i = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.SplitLanding split_landing_keeps_device
negate_ml_half implication \
  'windowed_length_counts length kernel stride padding = \.ok true' \
  'windowed_length_counts length kernel stride padding = .ok false' \
  'windowed_length_counts length kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.Window windowed_length_counts 'Type mismatch'
negate_ml_half witness \
  '∃ (length kernel stride padding : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.window_valid length kernel stride padding = \.ok true' \
  '∃ (length kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.window_valid length kernel stride padding = .ok false' \
  '∃ (length kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.window_valid length kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.Window windowed_length_counts 'Application type mismatch'
negate_ml_half implication \
  'volume_exact shape = \.ok true' \
  'volume_exact shape = .ok false' \
  'volume_exact shape = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.Volume volume_exact 'unsolved goals'
negate_ml_half witness \
  '∃ (shape : List AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.volume_fits shape = \.ok true' \
  '∃ (shape : List AInt), Agentica.Ml.Tensor.ShapeRules.Laws.volume_fits shape = .ok false' \
  '∃ (shape : List AInt), Agentica.Ml.Tensor.ShapeRules.Laws.volume_fits shape = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.Volume volume_exact 'Application type mismatch'
negate_ml_half implication \
  'conv1d_shape_counts shape out_channels kernel stride padding = \.ok true' \
  'conv1d_shape_counts shape out_channels kernel stride padding = .ok false' \
  'conv1d_shape_counts shape out_channels kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes conv1d_shape_counts 'unsolved goals'
negate_ml_half witness \
  '∃ (shape : List AInt) (out_channels kernel stride padding : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.conv1d_valid shape out_channels kernel stride padding = \.ok true' \
  '∃ (shape : List AInt) (out_channels kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.conv1d_valid shape out_channels kernel stride padding = .ok false' \
  '∃ (shape : List AInt) (out_channels kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.conv1d_valid shape out_channels kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes conv1d_shape_counts 'Application type mismatch'
negate_ml_half implication \
  'conv2d_shape_counts shape out_channels kh kw stride padding = \.ok true' \
  'conv2d_shape_counts shape out_channels kh kw stride padding = .ok false' \
  'conv2d_shape_counts shape out_channels kh kw stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes conv2d_shape_counts 'unsolved goals'
negate_ml_half witness \
  '∃ (shape : List AInt) (out_channels kh kw stride padding : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.conv2d_valid shape out_channels kh kw stride padding = \.ok true' \
  '∃ (shape : List AInt) (out_channels kh kw stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.conv2d_valid shape out_channels kh kw stride padding = .ok false' \
  '∃ (shape : List AInt) (out_channels kh kw stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.conv2d_valid shape out_channels kh kw stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes conv2d_shape_counts 'Application type mismatch'
negate_ml_half implication \
  'avg_pool1d_shape_counts shape kernel stride padding = \.ok true' \
  'avg_pool1d_shape_counts shape kernel stride padding = .ok false' \
  'avg_pool1d_shape_counts shape kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes avg_pool1d_shape_counts 'unsolved goals'
negate_ml_half witness \
  '∃ (shape : List AInt) (kernel stride padding : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.window1d_valid shape kernel stride padding = \.ok true' \
  '∃ (shape : List AInt) (kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.window1d_valid shape kernel stride padding = .ok false' \
  '∃ (shape : List AInt) (kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.window1d_valid shape kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes avg_pool1d_shape_counts 'Application type mismatch'
negate_ml_half implication \
  'pool2d_shape_counts shape kernel stride padding = \.ok true' \
  'pool2d_shape_counts shape kernel stride padding = .ok false' \
  'pool2d_shape_counts shape kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes pool2d_shape_counts 'unsolved goals'
negate_ml_half witness \
  '∃ (shape : List AInt) (kernel stride padding : AInt), Agentica\.Ml\.Tensor\.ShapeRules\.Laws\.pool2d_valid shape kernel stride padding = \.ok true' \
  '∃ (shape : List AInt) (kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.pool2d_valid shape kernel stride padding = .ok false' \
  '∃ (shape : List AInt) (kernel stride padding : AInt), Agentica.Ml.Tensor.ShapeRules.Laws.pool2d_valid shape kernel stride padding = .ok true' \
  Agentica.Ml.Tensor.ShapeRules.Proofs.WindowShapes pool2d_shape_counts 'Application type mismatch'
cp Agentica/Ml/Tensor/ShapeRules/Laws.lean "$ml_law"

# 8. Make the cutoff of `volume` reachable: a precondition that lets `-1`
#    through (`d < -1` in place of `d < 0` in `volume_fits`) holds at `[-1, -1]`,
#    where `volume` reaches its cutoff. The translation must still build, and the law must
#    then be provably false (its value there is `.error .cutoff`, not
#    `.ok true`): `VolumeCut.lean` is the test. The hand proof must fail too,
#    but that only shows it does not survive a changed guard: it states the
#    guard's text, so any edit of it breaks the proof.
cutoff_guard='Agentica.AInt.lt d (Agentica.AInt.ofInt 0)'
if [ "$(grep -cF "$cutoff_guard" "$ml_law")" != 1 ]; then
  echo "the guard $cutoff_guard is not once in $ml_law"
  status=1
else
  sed -i 's/Agentica\.AInt\.lt d (Agentica\.AInt\.ofInt 0)/Agentica.AInt.lt d (Agentica.AInt.ofInt (-1))/' "$ml_law"
  cat >"$project/Agentica/Ml/Tensor/ShapeRules/Proofs/VolumeCut.lean" <<'LEAN'
import Agentica.Ml.Tensor.ShapeRules.Laws

namespace Agentica.Ml.Tensor.ShapeRules.Laws

theorem volume_exact_law_false : ¬ volume_exact_law := by
  intro h
  have h1 := h [AInt.ofInt (-1), AInt.ofInt (-1)] rfl
  have h2 : volume_exact [AInt.ofInt (-1), AInt.ofInt (-1)] = .error .cutoff := rfl
  rw [h2] at h1
  cases h1

end Agentica.Ml.Tensor.ShapeRules.Laws
LEAN
  if ! output=$(cd "$project" && lake build Agentica.Ml.Tensor.ShapeRules.Laws 2>&1); then
    echo "the translation with a reachable cutoff did not build"
    echo "$output"
    status=1
  elif ! output=$(cd "$project" && lake env lean Agentica/Ml/Tensor/ShapeRules/Proofs/VolumeCut.lean 2>&1); then
    echo "the law volume_exact with a reachable cutoff is not provably false"
    echo "$output"
    status=1
  elif output=$(cd "$project" && lake build Agentica.Ml.Tensor.ShapeRules.Proofs.Volume 2>&1); then
    echo "the proof of volume_exact passed with a reachable cutoff"
    status=1
  elif ! grep -Eq '^error: Agentica/Ml/Tensor/ShapeRules/Proofs/Volume\.lean:[0-9]+:[0-9]+:' <<<"$output"; then
    echo "expected the reachable cutoff to fail in the hand proof"
    echo "$output"
    status=1
  fi
  rm -f "$project/Agentica/Ml/Tensor/ShapeRules/Proofs/VolumeCut.lean"
fi
cp Agentica/Ml/Tensor/ShapeRules/Laws.lean "$ml_law"

# 9. Counterexamples are checked against the transition rules: let
#    `stepMode` stop checking the caller of an edge, and the pin of a trace
#    that skips an edge (it starts at node 2, not at the start) must then
#    fail its `decide`.
trace=$project/Agentica/Model/ShortSearch/Trace.lean
caller_rule='  if e ∈ prob.edges ∧ e.caller = m.1 then'
if [ "$(grep -cF "$caller_rule" "$trace")" != 1 ]; then
  echo "the caller rule of stepMode is not once in $trace"
  status=1
else
  # The line of the `decide` of that pin, after its comment.
  pin=$(awk '/^-- A path that skips an edge does not replay\./ { found = 1 }
    found && /^  decide$/ { print NR; exit }' "$trace")
  sed -i 's/  if e ∈ prob.edges ∧ e.caller = m\.1 then/  if e ∈ prob.edges then/' "$trace"
  if [ -z "$pin" ]; then
    echo "the pin of a trace that skips an edge is not in $trace"
    status=1
  elif output=$(cd "$project" && lake build Agentica.Model.ShortSearch.Trace 2>&1); then
    echo "the counterexample pins passed without the caller rule"
    status=1
  elif ! grep -Eq "^error: Agentica/Model/ShortSearch/Trace\\.lean:$pin:[0-9]+: Tactic \`decide\` proved that the proposition" <<<"$output"; then
    echo "expected the pin of a trace that skips an edge (line $pin) to fail without the caller rule"
    echo "$output"
    status=1
  fi
fi
cp Agentica/Model/ShortSearch/Trace.lean "$trace"

# Rebuild the clean tree so .lake does not keep the axiom fixture's modules.
if ! lake build --wfail >/dev/null; then
  echo "the clean tree does not build after the self-tests"
  status=1
fi

if [ "$status" -eq 0 ]; then echo "check.sh: ok"; fi
exit "$status"
