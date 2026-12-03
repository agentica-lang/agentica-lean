#!/usr/bin/env bash
# Puts agentica-lang/ml at the commit of `ml-commit` in vendor/ml (not
# committed): the source of the ml translations and of their difftest cases.
set -euo pipefail
cd "$(dirname "$0")/.."

commit=$(cat ml-commit)
if [[ ! $commit =~ ^[0-9a-f]{40}$ ]]; then
  echo "ml-commit: not a full commit SHA" >&2
  exit 1
fi
dir=vendor/ml
# Kept only when it is that commit with no local change.
if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" = "$commit" ] &&
  [ -z "$(git -C "$dir" status --porcelain)" ]; then
  exit 0
fi
rm -rf "$dir"
mkdir -p "$dir"
git -C "$dir" init -q
git -C "$dir" fetch -q --depth 1 https://github.com/agentica-lang/ml "$commit"
git -C "$dir" checkout -q FETCH_HEAD
