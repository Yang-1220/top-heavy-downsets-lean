#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logdir="replay-logs"
mkdir -p "$logdir"
export PATH="$PWD/.toolchain/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
{
  date -u
  lean --version
  lake --version
  printf 'Checking every public definition and theorem, plus the independent reformulations.\n'
  lake env lean -DwarningAsError=true verify/Axioms.lean > "$logdir/axioms.log"
  lake env lean -DwarningAsError=true verify/Statements.lean > "$logdir/statements.log"
  lake env lean -DwarningAsError=true verify/Statement.lean > "$logdir/statement-probes.log"
  modules=(U265)
  for f in U265/*.lean; do
    name="${f%.lean}"
    modules+=("${name//\//.}")
  done
  lake env lean -DwarningAsError=true --run verify/Replay.lean "${modules[@]}" > "$logdir/kernel-replay.log"
  python3 verify/audit.py "$logdir"
  date -u
} 2>&1 | tee "$logdir/audit.log"
