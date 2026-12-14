"""Dyadic rows with a single prefix per row. Output a succinct certificate, all costs integral."""
from math import isqrt
from pathlib import Path
import csv

T = [list(map(int,l.split())) for l in Path('widths.tsv').read_text().splitlines()[1:]]
ge = [a for i,a,b in T]
gt = [b for i,a,b in T]

def shell(p):
    for i in range(p,len(gt)):
        A=gt[i]
        if A>=2 and 2**(i-p)>=isqrt(A)*A:
            return A
    return None

shells = [shell(p) for p in range(len(gt))]

def witness(a,b,q):
    # [2^a, 2^(a+1)) x [1,2^b); one rectangle has total cost <= 2^q.
    if b==0:
        return ("empty",0,0,0)
    if a+b<=q:
        return ("one",0,0,0)
    p,d=sorted((a,b))
    A=shells[p]
    if A is None:
        return None
    B=max(ge[d],2)
    r=q-1-(A-1).bit_length()
    if r>=0 and A+B<gt[r]:
        return ("shell",A,B,r)
    return None

with Path('rectangles.tsv').open('w') as f:
    writer=csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['m','a','b','strategy','A','B','r'])
    for m in (128,256,512,1024):
        q=m-(m-1).bit_length()
        total=nc=0
        for a in range(m):
            for b in range(m,-1,-1):
                w=witness(a,b,q)
                if w:
                    writer.writerow([m,a,b,*w])
                    nc+=w[0]=='shell'
                    total+=b
                    break
        print(f"m={m} q={q} shell_rows={nc} covered_cells={total} mass_lower={total}/{(m+2)**2}")
