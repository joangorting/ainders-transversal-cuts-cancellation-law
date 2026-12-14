"""Check every rectangle against validated thresholds, total rank charge, and exact rational inequalities.

Hardened verifier:
- Validates widths.tsv header, 3-field schema, 1025 ordered rows (0..1024),
  0 <= a_i <= b_i <= 325000 with b_i >= 1, and binds widths.tsv via its exact
  recount-certified SHA-256 digest before any lookup.
- Enforces A + B <= 325000 on every shell row and strict A + B < b_r.
- Uses exact general integer cell count q = int(2*beta), u = max(m - q - 2, 0), J = u*(u+1)//2.
- Zero bare assert statements (PYTHONOPTIMIZE=1 / -O safe).
- Runs 8/8 explicit in-memory negative controls (6 rectangle controls + negative-index wraparound
  + forged in-range width digest rejection).
"""
from __future__ import annotations

import csv
from hashlib import sha256
from math import isqrt
from fractions import Fraction as F
from pathlib import Path

L = 325000
CERTIFIED_WIDTHS_SHA256 = "5e18a39cb421511863b0ad36e0dae86260ae65766b26c9b99d216df93f473251"


def need(v: bool, what: str) -> None:
    if not v:
        raise ArithmeticError(what)


def parse_and_validate_widths(raw_bytes: bytes, enforce_digest: bool = True) -> list[tuple[int, int, int]]:
    if enforce_digest:
        got_sha = sha256(raw_bytes).hexdigest()
        need(got_sha == CERTIFIED_WIDTHS_SHA256, "widths digest")
    text_lines = raw_bytes.decode("utf-8").splitlines()
    need(len(text_lines) >= 2 and len(text_lines[0].split("\t")) == 3, "width header")
    rows = list(csv.reader(text_lines[1:], delimiter="\t"))
    need(len(rows) == 1025, "width table length")
    parsed: list[tuple[int, int, int]] = []
    for i, r in enumerate(rows):
        need(len(r) == 3, "width schema")
        m, a, b = map(int, r)
        need(m == i, "width index")
        need(0 <= a <= b <= L and b >= 1, "width range")
        parsed.append((m, a, b))
    return parsed


def read_tsv(path: Path, expected_cols: int) -> list[list[str]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    need(len(lines) >= 2 and len(lines[0].split("\t")) == expected_cols, "tsv header")
    rows = list(csv.reader(lines[1:], delimiter="\t"))
    for r in rows:
        need(len(r) == expected_cols, "tsv schema")
    return rows


def check(m: int, rows: list[list[str]], widths: list[tuple[int, int, int]]) -> tuple[int, F, int]:
    need(len(rows) == m, "row count")
    cost = area = 0
    for i, line in enumerate(rows):
        M, x, y, mode, h, e, k = line
        a, b, A, B, r = map(int, [x, y, h, e, k])
        need(int(M) == m and i == a and 0 <= b <= m, "partition")
        area += b
        if mode == "empty":
            need(b == 0 and A == B == r == 0, "empty")
            continue
        need(b > 0, "nonempty")
        if mode == "one":
            need(A == B == r == 0, "one-cut")
            charge = 2**a * (2**b - 1)
        elif mode == "shell":
            need(A >= 2 and B >= 2 and 0 <= r <= m and A + B <= L, "energy range")
            s, t = min(a, b), max(a, b)
            # At least 2^s nonempty states within one common (energy, cardinality).
            need(any(gt <= A and 2**j >= (2**s) * A * isqrt(A) for j, ge, gt in widths), "shell coverage")
            need(widths[t][1] <= B, "other wire")
            need(A + B < widths[r][2], "intermediate state count")
            charge = 2 * A * 2**r
        else:
            raise ArithmeticError("unknown mode")
        need(charge * m <= 2**m, "row budget")
        cost += charge
    need(cost <= 2**m, "total budget")
    return area, F(area, (m + 2) ** 2), cost


def upper(m: int, beta: F | int) -> F:
    # Exact general integer cell count valid for every real/rational beta >= 0 and integer m >= 1.
    q = int(2 * beta)
    u = max(m - q - 2, 0)
    closed_J = u * (u + 1) // 2
    out = sum(1 for i in range(m) for j in range(m) if i + j > m + 2 * beta)
    need(out == closed_J, "tail")
    head = 1 - F(out, (m + 2) ** 2)
    scale = 10**14
    su = F(1 + isqrt(head.numerator * scale**2 // head.denominator), scale)
    need(su**2 > head, "strict round up")
    return min(F(1), (su + F(2, m)) ** 2)


def main() -> None:
    base = Path(__file__).resolve().parent
    widths_bytes = (base / "widths.tsv").read_bytes()
    widths = parse_and_validate_widths(widths_bytes, enforce_digest=True)

    data = read_tsv(base / "rectangles.tsv", expected_cols=7)
    need(len(data) == 1920, "file length")
    lo = F(0)
    u = F(1)
    u0 = F(1)
    rows: list[list[str]] = []
    for m in (128, 256, 512, 1024):
        rows = [row for row in data if int(row[0]) == m]
        area, lo, cost = check(m, rows, widths)
        b = m // 8
        u0, u = upper(m, 0), upper(m, b)
        print(
            f"m={m} charged/N={float(F(cost, 2**m)):.9f} cells={area} "
            f"lower={float(lo):.10f} K=1 upper={float(u0):.10f} K=2^{b} upper={float(u):.10f}"
        )
    need(lo > F(7268, 10000) and u < F(7243, 10000) and u0 < F(5062, 10000), "separation")
    # Also test fractional-beta general cell formula (m=4, beta=1/4 -> J = 3 cells)
    upper(4, F(1, 4))
    need(sum(1 for i in range(4) for j in range(4) if i + j > 4 + F(1, 2)) == 3, "fractional tail")
    q_f = int(2 * F(1, 4))
    u_f = max(4 - q_f - 2, 0)
    need(u_f * (u_f + 1) // 2 == 3, "fractional closed J")
    print("m=1024 strict rational checks: unrestricted > 0.7268, K<=2^128 < 0.7243, K=1 < 0.5062")

    # 6 rectangle tamper controls
    j = next(j for j, r in enumerate(rows) if r[3] == "shell" and int(r[1]) >= 10)

    def reject_rect(col: int, value: int, reason: str) -> None:
        bad = [line.copy() for line in rows]
        bad[j][col] = str(value)
        try:
            check(1024, bad, widths)
        except ArithmeticError as err:
            need(str(err) == reason, f"unexpected rejection: {err} != {reason}")
        else:
            raise ArithmeticError("tamper accepted")

    reject_rect(1, j - 1, "partition")
    reject_rect(4, 2, "shell coverage")
    reject_rect(5, 2, "other wire")
    reject_rect(6, 0, "intermediate state count")
    reject_rect(6, 1024, "row budget")
    reject_rect(5, widths[int(rows[j][6])][2] - int(rows[j][4]), "intermediate state count")

    # 2 width-table tamper controls (negative-index wraparound + in-range forged capacity)
    w_lines = widths_bytes.decode("utf-8").splitlines()
    # Control 7: negative-index wraparound witness rejected by range guard even with digest bypassed
    bad_w_neg = w_lines.copy()
    bad_w_neg[1004] = f"1003\t{297391 - (L + 1)}\t297391"
    try:
        parse_and_validate_widths(("\n".join(bad_w_neg) + "\n").encode("utf-8"), enforce_digest=False)
    except ArithmeticError as err:
        need(str(err) == "width range", f"unexpected width-range rejection: {err}")
    else:
        raise ArithmeticError("negative width accepted")

    # Control 8: in-range forged capacity rejected by cryptographic digest binding
    bad_w_forged = w_lines.copy()
    bad_w_forged[1004] = "1003\t2\t297391"
    try:
        parse_and_validate_widths(("\n".join(bad_w_forged) + "\n").encode("utf-8"), enforce_digest=True)
    except ArithmeticError as err:
        need(str(err) == "widths digest", f"unexpected digest rejection: {err}")
    else:
        raise ArithmeticError("forged width accepted")

    print("8/8 tamper controls rejected (6 rectangle + negative-index wraparound + forged width digest)")


if __name__ == "__main__":
    main()
