#!/usr/bin/env bash
# Fails when a file of ml that the translator reads (tensor/src/shape_rules.agc,
# shapes.agc and tensor.agc) at ml main differs from the commit of
# `ml-commit`: then bump the pin, translate again and rerun the proofs.
# Needs gh and a token in GH_TOKEN.
set -euo pipefail
cd "$(dirname "$0")/.."

commit=$(cat ml-commit)
if [[ ! $commit =~ ^[0-9a-f]{40}$ ]]; then
  echo "ml-commit: not a full commit SHA" >&2
  exit 1
fi
files=(tensor/src/shape_rules.agc tensor/src/shapes.agc tensor/src/tensor.agc)
blob() {
  gh api "repos/agentica-lang/ml/contents/$1?ref=$2" --jq .sha
}
status=0
for file in "${files[@]}"; do
  if [ "$(blob "$file" "$commit")" != "$(blob "$file" main)" ]; then
    echo "$file changed at ml main: bump ml-commit" >&2
    status=1
  else
    echo "$file at ml main matches ml-commit"
  fi
done
exit "$status"
