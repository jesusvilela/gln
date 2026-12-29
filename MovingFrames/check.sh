#!/usr/bin/env bash
# Run from the repository root with the pinned Lean and Mathlib on LEAN_PATH.
set -euo pipefail
python3 MovingFrames/phase01.py
python3 MovingFrames/examples.py
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/MovingFrames"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for phase in Phase02 Phase03 Phase04; do
  lean -DwarningAsError=true -o "$out/MovingFrames/$phase.olean" "MovingFrames/$phase.lean"
done
lean -DwarningAsError=true MovingFrames/Audit.lean | tee "$out/audit"
if grep -q 'sorryAx' "$out/audit"; then exit 1; fi
