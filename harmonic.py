"""Finite two-wire comparison. Decisions use only integer and rational operations.

The tables are fixed inputs. This bundle independently certifies every
width by recurrence (`states.py`, `recount.py`, `verify.py`). Here rows are
read again and charged to both budgets.
"""
import csv
import os
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate
from math import isqrt
from pathlib import Path

M = 1024
N = 1 << M
SCALE = 10**15
G, G_UP = F(69314718, 10**8), F(69314719, 10**8)
H, U = F(710359, 1000), F(7103601, 10000)
DIR = Path(os.environ.get("TRANSVERSAL_BUNDLE_DIR", Path(__file__).resolve().parent))


def need(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def reject(call, why):
    try:
        call()
    except ArithmeticError as err:
        need(str(err) == why, "wrong control rejection " + str(err))
    else:
        raise ArithmeticError("control accepted " + why)


def enclosure(x, scale=10**12):
    a = (x.numerator * scale) // x.denominator
    return f"[{a}/{scale}, {a + 1}/{scale})"


def table(name, digest, fields):
    raw = (DIR / name).read_bytes()
    need(sha256(raw).hexdigest() == digest, "input digest")
    header, *rows = csv.reader(raw.decode('ascii').splitlines(), delimiter='\t')
    need(header == fields.split() and all(len(r) == len(header) for r in rows), "columns")
    return rows


def certify_rows(rows, widths):
    need(len(rows) == M, "length")
    prefix = []
    cost = shells = 0
    for i, (m, a, b, mode, A, B, r) in enumerate(rows):
        m, a, b, A, B, r = map(int, [m, a, b, A, B, r])
        need(m == M and a == i and 0 <= b <= M and 0 <= r <= M, "geometry")
        if mode == "shell":
            need(0 < b and min(A, B) >= 2 and A + B <= 325000, "shell range")
            small, large = sorted([a, b])
            bits = small + (A * isqrt(A) - 1).bit_length()
            need(bits <= M and widths[bits][2] <= A, "first capacity")
            need(widths[large][1] <= B, "second capacity")
            need(A + B < widths[r][2], "rank")
            cost += (2*A) << r
            shells += 1
        else:
            need(mode == ("one" if b else "empty") and A == B == r == 0, "direct")
            cost += ((1 << b) - 1) << a
        prefix.append(b)
    need(cost <= N and shells == 994 and sum(prefix) == 765108, "aggregate")
    return prefix, cost


def weights():
    # log 2 = 2 atanh(1/3). The ratio of successive terms is less than 1/9.
    partial = sum(F(2, (2*i+1)*3**(2*i+1)) for i in range(10))
    need(G < partial and partial + F(9,8)*F(2,21*3**21) < G_UP, "log")
    k = 12
    raw = [sum(SCALE // i for i in range(1 << a, 2 << a)) for a in range(k)]
    L = F(sum(raw), SCALE) + (M-k)*G
    V = F(sum(raw) + (1 << k)-1, SCALE) + (M-k)*G_UP + F(1,1 << k)
    need(H < L < V < U, "harmonic denominator")
    print("H enclosure", enclosure(L), "to", enclosure(V))
    w = [F(x,SCALE) for x in raw] + [G]*(M-k)
    return w


def mass(w, prefix):
    cumul = list(accumulate(w, initial=F(0)))
    lower = sum(weight * cumul[b] for weight,b in zip(w, prefix)) / U**2
    need(lower > F(730085,10**6), "mass")
    return lower


def integral(ell):
    B = (M - 2*ell)*G
    need(0 < B and 4*(M*G_UP + 2) < 1 << ell, "primitive correction")
    return B**2/2 + 3*B + 6


def discrete(ell):
    # Reverse log-coordinate mesh h = 1/s. For j>=1,
    # v_j / SCALE <= exp(-j*h/2) by induction from exp(-x) >= 1-x.
    s = 2048
    b = int((M - 2*ell)*G*s)
    J = 32*s
    need(b >= 2 and F(b+J, s) < (M-80)*G, "truncation")
    # r=k+l, r+2<=b gives b(b-1)/2 whole cells, each of weight 1.
    # Otherwise j=r+2-b, with b+j-1 cells of weight >= 2v-v^2.
    numerator = (b*(b-1)//2)*SCALE**2
    v = SCALE
    for j in range(1,J+1):
        v = (v*(2*s-1)) // (2*s)
        numerator += (b+j-1)*v*(2*SCALE-v)
    return (F(1,s) - F(1, 1 << 80))**2 * F(numerator, SCALE**2)


def upper(ell, D, z, threshold):
    a, d = integral(ell), discrete(ell)
    need(min(a,d) > D, "loss")
    root_bound = F(z, 10**7)
    need(root_bound**2 >= 1 - D / U**2, "root")
    small = F(140774,10**8)
    need(small >= 1/H, "cap")
    bound = (root_bound + small)**2
    need(bound < F(threshold,10**7), "sum")
    print("ell", ell, "integral", enclosure(a), "discrete", enclosure(d),
          "loss >", D, "upper", enclosure(bound))


def main():
    widths = [tuple(map(int,row)) for row in table("widths.tsv",
        "5e18a39cb421511863b0ad36e0dae86260ae65766b26c9b99d216df93f473251",
        "m first_ge_2^m first_gt_2^m")]
    need(len(widths)==1025 and all(m==i and 0<=a<=b<=325000 and b>=1
         for i,(m,a,b) in enumerate(widths)), "widths")
    rows = [r for r in table("rectangles.tsv",
        "b07d5245c93b4bf3bc7395ca939646f57f4a94b767883e388354d050c564ccf5",
        "m a b strategy A B r") if int(r[0])==M]
    prefix, cost = certify_rows(rows, widths)
    w = weights()
    print("1024 rows, 994 shells, cost/N", enclosure(F(cost,N)))
    print("lower", enclosure(mass(w,prefix)))
    upper(128,143294,8461862,7184155)
    upper(136,137418,8530391,7300795)
    reject(lambda: upper(137,137418,8530391,7300795), "loss")
    reject(lambda: upper(136,137420,8530391,7300795), "loss")
    reject(lambda: upper(136,137418,8530390,7300795), "root")
    reject(lambda: upper(136,137418,8530391,7300794), "sum")
    reject(lambda: mass([G]*M,prefix), "mass")
    reject(lambda: certify_rows(rows[::-1],widths), "geometry")
    j = next(i for i,row in enumerate(rows) if row[3]=="shell")
    for col,val,reason in [(4,2,"first capacity"),(5,2,"second capacity"),
                            (5,widths[int(rows[j][6])][2]-int(rows[j][4]),"rank")]:
        bad = [r.copy() for r in rows]
        bad[j][col] = str(val)
        reject(lambda: certify_rows(bad,widths),reason)
    print("9/9 negative controls rejected")


if __name__ == "__main__":
    main()
