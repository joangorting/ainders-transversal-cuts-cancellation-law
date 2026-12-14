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

echo "=== 5. Running sharpened clipped-separation & K <= 2^136 exact rational verifier ==="
python3 -O -E -B - <<'PYTHON'
from pathlib import Path
from subprocess import check_output
import sys

out = check_output([sys.executable, "-O", "-E", "-B", "harmonic.py"])
expected = Path("arithmetic.txt").read_bytes()
if out != expected:
    raise SystemExit("harmonic.py output mismatch against arithmetic.txt")
print(out.decode("ascii"), end="")
print("arithmetic.txt reproduced byte for byte")
PYTHON

echo "=== 6. Checking Lean 4.34.1 axiom receipts (41/41 theorems, 0 sorryAx) ==="
check_receipt() {
  local file="$1"
  local prefix="$2"
  local want="$3"
  local n_decl
  n_decl=$(grep -c "depends on axioms:" "$file")
  if [ "$n_decl" -ne "$want" ]; then
    echo "ERROR: $file expected $want Lean declarations, found $n_decl" >&2
    exit 1
  fi
  if grep -Ev "^'${prefix}[.][a-zA-Z0-9_]*' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$file" || [ "$(LC_ALL=C sort -u "$file" | wc -l)" -ne "$want" ]; then
    echo "ERROR: unexpected axiom receipt or repeated declaration in $file" >&2
    exit 1
  fi
  echo "  $file: $n_decl declarations checked (0 sorryAx)"
}

check_receipt lean_check.stdout CrownJewel3 19
check_receipt lean_transversal.stdout Transversal 18
check_receipt lean_premises.stdout HarmonicPremises 4

echo "=== 7. Re-verifying checksums after replay ==="
shasum -a 256 -c SHA256SUMS.txt
echo "=== ALL CHECKS PASSED ==="
