#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Verifying SHA-256 checksums ==="
shasum -a 256 -c SHA256SUMS.txt

echo "=== Regenerating the Euler counts and both tables in isolation ==="
python3 -O -E -B - <<'PYTHON'
from pathlib import Path
from subprocess import check_output
import sys
import tempfile

with tempfile.TemporaryDirectory() as tmp:
    for source in ("states.py", "rectangles.py"):
        output = check_output([sys.executable, "-O", "-E", "-B", str(Path(source).resolve())], cwd=tmp)
        if source == "states.py" and output != Path("states.txt").read_bytes():
            raise SystemExit("Euler sequence receipt mismatch")
    for table in ("widths.tsv", "rectangles.tsv"):
        if (Path(tmp) / table).read_bytes() != Path(table).read_bytes():
            raise SystemExit("regeneration mismatch in " + table)
print("Euler receipt, widths.tsv and rectangles.tsv reproduced byte for byte")
PYTHON

echo "=== 2. Running hardened triangular recurrence & width validation (PYTHONOPTIMIZE=1 safe) ==="
python3 -O -E -B recount.py

echo "=== 3. Running hardened rectangle & rational-separation verifier (PYTHONOPTIMIZE=1 safe) ==="
python3 -O -E -B verify.py

echo "=== 4. Running small-dimension numerical & analytical stress checks ==="
python3 -O -E -B stress.py

echo "=== 5. Checking Lean 4.34.1 axiom receipt ==="
N_DECL=$(grep -c "depends on axioms:" lean_check.stdout)
if [ "$N_DECL" -ne 19 ]; then
  echo "ERROR: expected 19 Lean declarations, found $N_DECL" >&2
  exit 1
fi
if grep -Ev "^'CrownJewel3[.][a-zA-Z0-9_]*' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" lean_check.stdout || [ "$(LC_ALL=C sort -u lean_check.stdout | wc -l)" -ne 19 ]; then
  echo "ERROR: unexpected axiom receipt or repeated declaration" >&2
  exit 1
fi
echo "  lean_check.stdout: $N_DECL declarations checked (0 sorryAx)"

echo "=== 6. Re-verifying checksums after replay ==="
shasum -a 256 -c SHA256SUMS.txt
echo "=== ALL CHECKS PASSED ==="
