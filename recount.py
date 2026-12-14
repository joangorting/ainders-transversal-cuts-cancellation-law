"""Cross-check odd-subset counts by Gauss's triangular-number identity, using no state-table code.

Hardened reader: validates widths.tsv schema, 1025 ordered rows (i = 0..1024),
and strict integer range 0 <= a_i <= b_i <= 325000 with b_i >= 1 BEFORE any
sequence lookup (blocking negative-index wraparound), verifies widths.tsv digest,
and runs explicit in-memory negative controls for out-of-range and in-range tampering.
"""
from hashlib import sha256
from pathlib import Path
import csv

L = 325000
EXPECTED_SEQ_DIGEST = "156bf0f24e949c852e8ab4de6a3cce63af3010aed9bc5823417a6e92a3879835"
EXPECTED_WIDTHS_SHA256 = "5e18a39cb421511863b0ad36e0dae86260ae65766b26c9b99d216df93f473251"


def validate_widths(raw_lines: list[list[str]], sequence: list[int]) -> None:
    if len(raw_lines) != 1025:
        raise ArithmeticError("table length")
    for i, row in enumerate(raw_lines):
        if len(row) != 3:
            raise ArithmeticError("width schema")
        m, a, b = map(int, row)
        if m != i:
            raise ArithmeticError("width index")
        if not (0 <= a <= b <= L and b >= 1):
            raise ArithmeticError("width range")
        if not ((a == 0 or sequence[a - 1] < 2**i) and sequence[a] >= 2**i and sequence[b - 1] <= 2**i < sequence[b]):
            raise ArithmeticError("threshold")


def main() -> None:
    base = Path(__file__).resolve().parent
    # G(x) sum_{j>=0} (-x)^(j(j+1)/2) = P(x^2).
    # The generalized pentagonal exponents for P(x^2) are j*(3*j-1).
    rhs = {j * (3 * j - 1): 1 if j % 2 == 0 else -1 for j in range(-400, 401)}
    if min(j * (3 * j - 1) for j in (-401, 401)) <= L:
        raise ArithmeticError("short numerator")
    sequence: list[int] = []
    hexdigest = sha256()
    x, t = 0, 0
    plus: list[int] = []
    minus: list[int] = []
    prev = 0
    for n in range(L + 1):
        if n == t and n:
            (plus if n % 2 else minus).append(n)
        if n == t:
            x += 1
            t += x
        c = rhs.get(n, 0) + sum(sequence[n - j] for j in plus) - sum(sequence[n - j] for j in minus)
        if c < 0:
            raise ArithmeticError("negative count")
        sequence.append(c)
        prev += c
        hexdigest.update(prev.to_bytes(136, "big"))
    digest = hexdigest.hexdigest()
    if digest != EXPECTED_SEQ_DIGEST:
        raise ArithmeticError("expected sequence digest mismatch")
    if (base / "states.txt").read_text().split()[-1] != digest:
        raise ArithmeticError("sequence disagreement")
    for j in range(1, len(sequence)):
        sequence[j] += sequence[j - 1]

    widths_bytes = (base / "widths.tsv").read_bytes()
    widths_sha = sha256(widths_bytes).hexdigest()
    if widths_sha != EXPECTED_WIDTHS_SHA256:
        raise ArithmeticError("widths.tsv digest mismatch")
    text_lines = widths_bytes.decode("utf-8").splitlines()
    if not text_lines or len(text_lines[0].split("\t")) != 3:
        raise ArithmeticError("width header")
    lines = list(csv.reader(text_lines[1:], delimiter="\t"))
    validate_widths(lines, sequence)

    # Explicit negative controls (closing the negative-index wraparound and in-range forgery vectors)
    def expect_reject(bad_lines: list[list[str]], expected_err: str) -> None:
        try:
            validate_widths(bad_lines, sequence)
        except ArithmeticError as err:
            if str(err) != expected_err:
                raise ArithmeticError(f"unexpected rejection: {err} != {expected_err}")
        else:
            raise ArithmeticError("tampered widths accepted")

    # 1. Negative-index wraparound witness from independent audit: 297391 - 325001 = -27610
    bad_neg = [r.copy() for r in lines]
    bad_neg[1003][1] = str(297391 - (L + 1))
    expect_reject(bad_neg, "width range")

    # 2. In-range forged lower capacity: a_1003 = 2 instead of 297391
    bad_forged = [r.copy() for r in lines]
    bad_forged[1003][1] = "2"
    expect_reject(bad_forged, "threshold")

    # 3. Out-of-bounds upper index: b_1024 = L + 1
    bad_oob = [r.copy() for r in lines]
    bad_oob[1024][2] = str(L + 1)
    expect_reject(bad_oob, "width range")

    print("triangular recurrence agrees on full sequence:", digest)
    print("widths.tsv sha256 verified:", widths_sha)
    print("1025 pairs of thresholds OK (3/3 width-tamper controls rejected)")


if __name__ == "__main__":
    main()
