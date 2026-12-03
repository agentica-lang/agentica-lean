#!/usr/bin/env bash
# Puts agentica-lang/ml at the commit of `ml-commit` in vendor/ml (not
# committed): the source of the ml translations and of their difftest cases.
set -euo pipefail
cd "$(dirname "$0")/.."

commit=$(cat ml-commit)
dir=vendor/ml
if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" = "$commit" ]; then
  exit 0
fi
rm -rf "$dir"
mkdir -p "$dir"
git -C "$dir" init -q
git -C "$dir" fetch -q --depth 1 https://github.com/agentica-lang/ml "$commit"
git -C "$dir" checkout -q FETCH_HEAD
