#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d "$PWD/checked.XXXXXXXX")"
export LEAN_PATH="$out:${LEAN_PATH:-}"
echo "Build directory $out"
lean --version
for m in Residue Avoid Family Energy Bilinear Arc Upper Solution; do
  echo "Checking $m"
  lean -j 1 -o "$out/$m.olean" "$m.lean"
done
