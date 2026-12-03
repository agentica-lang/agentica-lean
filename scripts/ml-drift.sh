#!/usr/bin/env bash
# Fails when tensor/src/shape_rules.agc at ml main differs from the commit of
# `ml-commit`: then bump the pin, translate again and rerun the proofs.
# Needs gh and a token in GH_TOKEN.
set -euo pipefail
cd "$(dirname "$0")/.."

commit=$(cat ml-commit)
if [[ ! $commit =~ ^[0-9a-f]{40}$ ]]; then
  echo "ml-commit: not a full commit SHA" >&2
  exit 1
fi
file=tensor/src/shape_rules.agc
blob() {
  gh api "repos/agentica-lang/ml/contents/$file?ref=$1" --jq .sha
}
pinned=$(blob "$commit")
latest=$(blob main)
if [ "$pinned" != "$latest" ]; then
  echo "$file changed at ml main: bump ml-commit" >&2
  exit 1
fi
echo "$file at ml main matches ml-commit"
