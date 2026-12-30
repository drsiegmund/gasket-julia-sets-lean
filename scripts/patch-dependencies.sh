#!/bin/sh
# Applies the patches in `patches/` to the dependencies: `patches/<package>.patch` belongs to `.lake/packages/<package>`.
# To be run once after the dependencies have been downloaded (`lake exe cache get` does this) and before `lake build`.
set -e
cd "$(dirname "$0")/.."
root=$(pwd)
for patch in "$root"/patches/*.patch; do
  package="$root/.lake/packages/$(basename "$patch" .patch)"
  if git -C "$package" apply --reverse --check "$patch" 2>/dev/null; then
    echo "already applied: $(basename "$patch")"
  else
    git -C "$package" apply "$patch"
    echo "applied: $(basename "$patch")"
  fi
done
