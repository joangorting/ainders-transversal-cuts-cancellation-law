"""Count subsets of the positive odd integers with sum <= a.  All arithmetic is integral."""
from math import isqrt
from pathlib import Path
from itertools import accumulate
from hashlib import sha256

def require(c):
    if not c:
        raise ArithmeticError('state count check failed')

def pentagonal(n):
    k = 1
    while k*(3*k-1)//2 <= n:
        for i in [k*(3*k-1)//2,k*(3*k+1)//2]:
            if i<=n:
                yield i, (-1)**k
        k += 1

def series(n):
    # G(q) = P(-q) / P(q^2), P(q) = product_(j>=1) (1-q^j).
    # Euler's pentagonal expansion determines P. Split off the even and odd parts.
    b = [0]*(n+1)
    b[0] = 1
    for i, s in pentagonal(n):
        b[i] = s * (-1)**i
    g = []
    pos, neg = [], []
    idx = iter(pentagonal(n//2))
    t, s = next(idx,(n+1, 0))
    for j in range(n+1):
        if j==2*t:
            (pos if s==-1 else neg).append(j)
            t, s = next(idx, (n+1, 0))
        v = b[j] + sum(g[j-i] for i in pos) - sum(g[j-i] for i in neg)
        require(v>=0)
        g.append(v)
    return list(accumulate(g))

def slow(n):
    b = [1] + [0]*n
    for j in range(1,n+1,2):
        for i in range(n,j-1,-1):
            b[i] += b[i-j]
    return list(accumulate(b))

if __name__ == '__main__':
    d = series(325000)
    require(d[:4097]==slow(4096))
    print("verified 4097 counts against direct odd-part subset DP")
    print("D2(0),D2(2),D2(490),D2(980) =",*(d[i] for i in (0,2,490,980)))
    print("D2(325000) bit length =",d[-1].bit_length())
    raw = b''.join(v.to_bytes(136, 'big') for v in d)
    print("sha256 of sequence as 136-byte big endian integers",sha256(raw).hexdigest())
    # Save the first occurrence of each binary width and the last usable intermediate
    # energy for the certificates, keeping the on-disk table small.
    from bisect import bisect_left
    with Path("widths.tsv").open('w') as f:
        print("m\tfirst_ge_2^m\tfirst_gt_2^m", file=f)
        for i in range(1025):
            a=bisect_left(d, 1<<i)
            b=bisect_left(d, (1<<i)+1)
            require(b<len(d))
            print(i, a, b, file=f, sep='\t')
