#!/usr/bin/env bash
# Fails when a part of ml that the translator reads differs at ml main from
# the commit of `ml-commit`: the files tensor/src/shape_rules.agc and
# tensor/src/shapes.agc, and the two window guards `check_window` and
# `check_window_fits` of tensor/src/tensor.agc (the rest of that file changes
# often and is not translated). Then bump the pin, translate again and rerun
# the proofs. Needs gh and a token in GH_TOKEN.
set -euo pipefail
cd "$(dirname "$0")/.."

commit=$(cat ml-commit)
if [[ ! $commit =~ ^[0-9a-f]{40}$ ]]; then
  echo "ml-commit: not a full commit SHA" >&2
  exit 1
fi

# window_guards: the text of the two guards, from a copy of tensor.agc on stdin.
window_guards() {
  awk '/^def check_window(_fits)?\(/ { keep = 1 } keep { print } keep && /^end$/ { keep = 0 }'
}

raw() {
  gh api -H "Accept: application/vnd.github.raw" "repos/agentica-lang/ml/contents/$1?ref=$2"
}

status=0
fail() {
  echo "$1" >&2
  status=1
}
compare() {
  local label=$1 pinned=$2 latest=$3
  if [ -z "$pinned" ] || [ -z "$latest" ]; then
    fail "$label: empty text at ml-commit or at ml main"
  elif [ "$pinned" != "$latest" ]; then
    fail "$label changed at ml main: bump ml-commit"
  else
    echo "$label at ml main matches ml-commit"
  fi
}

for file in tensor/src/shape_rules.agc tensor/src/shapes.agc; do
  compare "$file" "$(raw "$file" "$commit")" "$(raw "$file" main)"
done

pinned_guards=$(raw tensor/src/tensor.agc "$commit" | window_guards)
latest_guards=$(raw tensor/src/tensor.agc main | window_guards)
if [ "$(grep -c '^def check_window' <<<"$pinned_guards")" != 2 ]; then
  fail "tensor/src/tensor.agc at ml-commit does not hold both check_window and check_window_fits"
fi
compare "check_window and check_window_fits of tensor/src/tensor.agc" "$pinned_guards" "$latest_guards"
exit "$status"
