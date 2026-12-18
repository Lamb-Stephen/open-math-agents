#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d "$PWD/checked.XXXXXXXX")"
export LEAN_PATH="$out:${LEAN_PATH:-}"
echo "Build directory $out"
lean --version
for m in Divide Lower AllInputs Two Build Evaluate Exact Equality Span Extra Finite Solution; do
  echo "Checking $m"
  lean -j 1 -o "$out/$m.olean" "$m.lean"
done
