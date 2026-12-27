#!/usr/bin/env bash
# Run from the repository root with the pinned Lake and Lean on PATH.
set -euo pipefail
python3 -I -S -B audit/check_v3.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -I -S -B verify.py > "$work/verify"
diff -u expected-output.txt "$work/verify"
python3 -I -S -B run_unit_checks.py
python3 -I -S -B check_optional.py > "$work/optional"
diff -u expected-optional.txt "$work/optional"
python3 -I -S -B certificate.py > "$work/table"
diff -u certificate-150.txt "$work/table"
lake build
lake env lean -DwarningAsError=true audit.lean > "$work/published-axioms"
lake env lean -DwarningAsError=true AuditUpgrade.lean | tee "$work/audit"
lake env lean -DwarningAsError=true audit/Inventory.lean > "$work/inventory"
python3 -I -S -B audit/index.py "$work/inventory"
# One thread keeps memory bounded when many modules import Mathlib.
LEAN_NUM_THREADS=1 lake env leanchecker -v LatticeFiltration Upgrade 2>&1 | tee "$work/replay"
find lean -name '*.lean' -type f | sed -e 's@^lean/@@' -e 's@\.lean$@@' -e 's@/@.@g' | LC_ALL=C sort > "$work/expected"
awk -F '\t' 'NF==2 {print $1}' "$work/audit" | LC_ALL=C sort > "$work/imported"
awk '$1=="replaying" {print $2}' "$work/replay" | LC_ALL=C sort > "$work/replayed"
diff -u "$work/expected" "$work/imported"
diff -u "$work/expected" "$work/replayed"
echo "The published evidence, tests, imports, axiom checks and local module replays passed."
