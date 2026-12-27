#!/usr/bin/env bash
# One new output directory per run. No project object cache.
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(pwd)/.verify"
if [[ -e "$out" ]]; then
  echo "Move the previous .verify directory aside or use a fresh clone." >&2
  exit 1
fi
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
python3 scripts/integrity.py
cd lean
lake exe cache get
python3 ../scripts/integrity.py --dependencies
lake env python3 ../scripts/build.py "$out" --jobs "${JOBS:-1}"
lake env python3 ../scripts/replay.py "$out"
python3 ../scripts/integrity.py --dependencies
