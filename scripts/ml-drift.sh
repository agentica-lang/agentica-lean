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
compare() {
  local label=$1 pinned=$2 latest=$3
  if [ "$pinned" != "$latest" ]; then
    echo "$label changed at ml main: bump ml-commit" >&2
    status=1
  else
    echo "$label at ml main matches ml-commit"
  fi
}

for file in tensor/src/shape_rules.agc tensor/src/shapes.agc; do
  compare "$file" "$(raw "$file" "$commit")" "$(raw "$file" main)"
done

pinned_guards=$(raw tensor/src/tensor.agc "$commit" | window_guards)
latest_guards=$(raw tensor/src/tensor.agc main | window_guards)
if [ -z "$pinned_guards" ]; then
  echo "tensor/src/tensor.agc: no check_window at ml-commit" >&2
  status=1
fi
compare "check_window and check_window_fits of tensor/src/tensor.agc" "$pinned_guards" "$latest_guards"
exit "$status"
