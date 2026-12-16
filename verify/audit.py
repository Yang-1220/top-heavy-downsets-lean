#!/usr/bin/env python3
"""Reconcile the public axiom ledger, probe ledger, replay and project tree."""
from pathlib import Path
import hashlib
import re
import sys
from collections import Counter

root = Path(__file__).resolve().parent.parent
log = Path(sys.argv[1])
sources = [root/'U265.lean'] + sorted((root/'U265').glob('*.lean'))
counters = Counter()
for p in sources + [root/'verify/Statement.lean']:
    txt = p.read_text()
    print(hashlib.sha256(p.read_bytes()).hexdigest(), p.relative_to(root))
    # This is only a supplementary textual guard. The kernel and the
    # transitive axiom traversal are the decisive proof checks.
    bad = re.findall(r'\b(?:sorry|sorryAx|admit|axiom|axioms?Decl|unsafe|partial|native_decide|implemented_by|extern|run_tac|run_elab|opaque)\b', txt)
    if bad:
        raise SystemExit(f'Unexpected tokens {bad!r} in {p}')
    if p in sources:
        counters.update(re.findall(r'^(?:@\[simp\] )?(theorem|def) ', txt, re.M))
print("Public source declarations:", dict(counters))
expected = re.findall(r'^#print axioms (\S+)', (root/'verify/Axioms.lean').read_text(), re.M)
if len(set(expected)) != sum(counters.values()) or len(expected) != len(set(expected)):
    raise SystemExit('Mismatched or duplicate source declaration count')
permitted = {'Classical.choice', 'Quot.sound', 'propext'}
for fn, count in [('axioms.log',len(expected)), ('statement-probes.log',7)]:
    lines = (log/fn).read_text().splitlines()
    seen = set()
    for line in lines:
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        if not m:
            raise SystemExit('Unexpected diagnostic: '+line)
        axioms = set(m[2].split(', ')) if m[2] else set()
        if not axioms <= permitted:
            raise SystemExit('Unapproved axiom: '+line)
        seen.add(m[1])
    if len(seen) != count or len(lines) != count or (fn=='axioms.log' and seen != set(expected)):
        raise SystemExit(f"Incomplete axiom ledger: {fn}")
    print(f"{fn}  {count}/{count} entries checked")
replay = (log/'kernel-replay.log').read_text().splitlines()
if not replay or not replay[-1].startswith(f'PASS  modules={len(sources)} '):
    raise SystemExit('Replay did not reach a successful conclusion')
print(replay[-1])
print('PASS  all reported dependencies are within propext, Classical.choice, Quot.sound')
