"""Finite algebra tests and counterexamples to stronger projection and padding assertions."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, sqrt, pi
from random import Random

def require(cond):
    if not cond:
        raise ArithmeticError('algebra check failed')

def rank(mat):
    x=[list(map(F,row)) for row in mat]
    r=0
    for j in range(len(x[0])):
        p=next((i for i in range(r,len(x)) if x[i][j]),None)
        if p is None:
            continue
        x[p],x[r]=x[r],x[p]
        w=x[r][j]
        x[r]=[t/w for t in x[r]]
        for i in range(r+1,len(x)):
            z=x[i][j]
            if z:
                x[i]=[u-z*v for u,v in zip(x[i],x[r])]
        r+=1
    return r

def det(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]]) for i,x in enumerate(M[0]))

# Principal minors of the unsigned binomial compound over one shell.
groups={}
for l in (1,2,3,4):
    for I in combinations(range(10),l):
        groups.setdefault((l,sum(2*i+1 for i in I)),[]).append(I)
checked=0
for pool in groups.values():
    if len(pool)<2:
        continue
    matrix=[[det([[comb(i+j,i) for j in J] for i in I]) for J in pool] for I in pool]
    require(rank(matrix)==len(pool))
    checked+=1
print("rational shell submatrices of size >=2:",checked,"full rank")
# The singleton {1} has pairing -2, so the shell argument cannot assert universality mod 2.
require(comb(2,1)==2 and comb(2,1)%2==0)
print("shell invertibility over F_2 rejected on {1}")

# Wire order (x+,x-,y+,y-), dimensions 5 and 3. Pad incomplete bins with zeros.
P=[7,5,4,3,2,0,0]
Q=[6,3,2]
n1=sum(p*p for p in P)
n2=sum(q*q for q in Q)
def groups2(l):
    return [range(2**j-1,2**(j+1)-1) for j in range((l+1).bit_length()-1)]
def flat(M,sgn,i,j,k,l):
    return M[i,k]*M[j,l] if sgn==1 else M[i,l]*M[j,k]
def unfold(C,D,data,sgn):
    return [[data[a,b,c,d] if sgn==1 else data[a,b,d,c] for b,d in product(C,D)] for a,c in product(C,D)]
g=Random(46)
tests=0
for run in range(10):
    cols=[{(i,j):g.randint(-6,6) for i in range(5) for j in range(3)} for _ in range(2)]
    for M in cols:
        M.update({(i,j):0 for i in (5,6) for j in range(3)})
    inds=list(product(range(7),range(7),range(3),range(3)))
    X={z:flat(cols[0],1,*z)-flat(cols[1],-1,*z) for z in inds}
    sq=sum(t*t for t in X.values())
    dot=sum(X[i,i,j,j]*p*q for i,p in enumerate(P) for j,q in enumerate(Q))
    ds=ss=0
    for C,D in product(groups2(7),groups2(3)):
        block=list(product(C,C,D,D))
        u=len(C)*len(D)
        ds+=sum(P[i]*Q[j]*X[i,i,j,j] for i,j in product(C,D))
        ss+=sum(X[z]**2 for z in block)
        require(all(u*(P[i]*Q[j])**2<=n1*n2 for i,j in product(C,D)))
        for s,M in zip((1,-1),cols):
            V={(i,k,j,l):flat(M,s,i,k,j,l)*P[i]*Q[j] for i,k,j,l in block}
            require(rank(unfold(C,D,V,s))<=1)
            tests+=1
    require(ds==dot and 0<ss<sq)
print("padded non-flat rank-one blocks after moving multipliers:",tests,"OK, 10/10 inner-product sums and strict Bessel tests")

# A union of two matching bins can raise rank. Projecting the total can also raise K.
require(rank([[1,1],[1,1]])==1 and rank([[1,0],[0,1]])==2)
# V=e0+10e1, W=-9e1, P onto e1
require((sqrt(101)+9)/sqrt(2)<19)
require(2*F(9,10)>1)
print("rejected 3 shortcuts: rank after union, K after projection, unsorted multiplier")

# Ceiling checks over all integral widths in one finite box, with one extra mesh step.
n=128
mesh=4
cnt=0
for a,b,c in product(range(65),repeat=3):
    q=a*a+b*b+c*c
    if q>(n-16)**2:
        continue
    y=[((i+mesh-1)//mesh+1)*mesh for i in (a,b,c)]
    require(all(x+mesh<=v<=x+2*mesh for x,v in zip((a,b,c),y)))
    require(sum(v*v for v in y)<n*n)
    cnt+=1
require(2**n - 1 < 2**n)
print("strict 3-wire grid margin checks:",cnt,". Bare o(n) padding fails for 2^n-1 versus 2^n.")
# Explicit finite boundary example: if wire 2 is trivial, at most 2R/d overlap squared.
n=256
require(F(2*(2**(n-16)),2**n)==F(1,32768))
print("atom at threshold: R=2^240 gives <=1/32768 versus 1 at R=2^256")

# Two-dimensional intersection area inside the unit disk, beneath x+y=t.
# For 1<=t<=sqrt(2), the removed cap is acos(t/sqrt(2))-(t/2)*sqrt(2-t*t).
from math import acos
b0=(1-sqrt(2-pi/2))/2
b1=(sqrt(2)-1)/2
t=1+2*b0
cap=acos(t/sqrt(2))-t*sqrt(2-t*t)/2
require(0<b0<b1 and cap>0)
print(f"old exponent {b0:.12f}, joint upper there {pi/4-cap:.12f}, disk {pi/4:.12f}, new necessary exponent {b1:.12f}")

# N=2, both spectra (2/3,1/3). Strip the positive diagonal weights before
# rational rank checks. Weights restore by local maps, preserving both ranks.
p=(F(2,3),F(1,3))
ix=range(2)
T={(i,k,j,l):int(i==k and j==l) for i,k,j,l in product(ix,repeat=4)}
V={(i,k,j,l):int(i==l and j==k) for i,k,j,l in T}
U={z:T[z]-V[z] for z in T}
def norm2(C):
    return sum(p[i]*p[j]*v*v for (i,k,j,l),v in C.items())
require(norm2(U)==F(8,9) and norm2(V)==norm2(T)==1)
require(rank(unfold(ix,ix,U,1))==rank(unfold(ix,ix,V,-1))==1)
require(rank(unfold(ix,ix,V,1))==4)
require(sum(sorted((x*y for x in p for y in p),reverse=True)[:2])==F(2,3))
print('N=2: mixed ranks (1,1), squared fidelity 1, K=1+sqrt(8/9); single-cut rank 2 gives 2/3')
