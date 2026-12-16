#!/usr/bin/env bash
# Run from any location. The evidence and the supplied historical logs are read-only inputs.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -f SHA256SUMS.txt ]]; then sha256sum -c SHA256SUMS.txt; fi
base="${TMPDIR:-/tmp}"
work="$(mktemp -d "$base/U265-rebuild.XXXXXXXX")"
echo "Fresh work directory: $work"
cp -R U265 U265.lean lakefile.toml lean-toolchain lake-manifest.json verify "$work/"
if [[ -n "${U265_INPUTS:-}" ]]; then export U265_INPUTS="$(realpath "$U265_INPUTS")"; fi
cd "$work"
mkdir -p .home replay-logs
export HOME="$PWD/.home"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT MATHLIB_CACHE_DIR LAKE_HOME ELAN_HOME XDG_CACHE_HOME
export PATH="$PWD/.toolchain/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
{
  date -u
  python3 -u verify/prepare.py
  date -u
  lean --version
  lake --version
  lake build
  date -u
} 2>&1 | tee replay-logs/clean-build.log
bash verify/check.sh
echo "Logs saved in $work/replay-logs"
