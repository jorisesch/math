"""Finite checks of rank.tex. Standard Python 3.9+, assertions enabled."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod, isqrt, gcd
from pathlib import Path
import re

from verify import joint, least, EDGES


def check_table():
    """Read the table in the proof itself, in the specified row order."""
    source = (Path(__file__).resolve().parents[1] / "rank.tex").read_text()
    table = source.split(r"\midrule")[1].split(r"\bottomrule")[0]
    records = re.findall(r"\((-?\d+),(-?\d+),(\d+),(\d+)\)", table)
    assert len(records) == 21
    V = [(-1,1),(-1,2),(-1,3),(-3,5)]
    W = [(1,0)]
    for i,j in EDGES:
        a,b = V[i]
        c,d = V[j]
        W.append((a*c-2*b*d,a*d+b*c+b*d))
    coeff = {}
    for row,(j,k) in zip(records,combinations(range(7),2)):
        a,b,h,i = map(int,row)
        assert a*b and 1 <= h <= 4 and 1 <= i <= 4
        assert all(a*W[j][l]+b*W[k][l] == h*V[i-1][l] for l in (0,1))
        coeff[j,k],coeff[k,j] = (a,b),(b,a)
    sizes = []
    for perm in permutations(range(7)):
        order = [coeff[j,perm[-1]] for j in perm[:-1]]
        sizes.append(prod(abs(a) for a,_ in order)*max(abs(b) for _,b in order))
    assert max(sizes) <= 26**7
    print("Page 13. All 21 exact identities and",len(sizes),"orders. Largest constructed product",max(sizes))


def boxes():
    """Fourier coefficients in integer arithmetic, omitting positive normalizers."""
    p = 1009
    V = (11,23,43,97)
    W = [1]+[V[i]*V[j]%p for i,j in EDGES]
    targets = {v*h%p for v in V for h in range(1,5)}
    kernels = {}
    for m in range(6):
        n = 2**max(0,m-1)
        tri = Counter(i-j for i in range(n) for j in range(n))
        c = Counter()
        for i,j in product(tri,repeat=2):
            c[i+j] += tri[i]*tri[j]
        assert max(c)<2**m and 3*c[0]==n*(2*n*n+1)
        kernels[m] = c
    clear = hit = 0
    for seq in combinations_with_replacement(range(7),5):
        e=[seq.count(i) for i in range(7)]
        possible = {0}
        coeff = Counter({0:1})
        for j,m in enumerate(e):
            possible = {(k+r*W[j])%p for k in possible for r in range(1-2**m,2**m)}
            nxt = Counter()
            for k,r in product(coeff,kernels[m]):
                nxt[(k+r*W[j])%p] += coeff[k]*kernels[m][r]
            coeff = nxt
        if targets & possible:
            hit += 1
        else:
            clear += 1
            assert all(coeff[t]==coeff[-t%p]==0 for t in targets)
        assert coeff[0] >= prod(kernels[m][0] for m in e)
    assert hit and clear
    print("Fourier support at D=5.",clear,"clear boxes and",hit,"with representations")


def simplices():
    D=4
    n=7
    # Each simplex is a chain in one unit cube in cumulative coordinates.
    total=0
    examples=Counter()
    for origin in combinations_with_replacement(range(D),n-1):
        for order in permutations(range(n-1)):
            y=list(origin)
            chain=[]
            for j in (-1,)+order:
                if j!=-1:
                    y[j]+=1
                e=tuple(b-a for a,b in zip([0]+y,y+[D]))
                if min(e)<0:
                    break
                chain.append(e)
            if len(chain)==n:
                total+=1
                assert all(max(c)-min(c)<=1 for c in zip(*chain))
                for e in chain:
                    examples[e]+=1
    assert total==D**6
    assert len(examples)==210
    print("Triangulation at D=4.",total,"simplices and",len(examples),"vertices")


def incidence():
    # Each assignment uses three different directions. Check the parity split
    # and the exact linear implication in each 2+2 case by row reduction.
    def rank(A):
        A=[list(map(F,row)) for row in A]
        r=0
        for j in range(6):
            pivot=next((i for i in range(r,len(A)) if A[i][j]),None)
            if pivot is None:
                continue
            A[pivot],A[r]=A[r],A[pivot]
            for i in range(r+1,len(A)):
                q=A[i][j]/A[r][j]
                A[i]=[x-q*y for x,y in zip(A[i],A[r])]
            r+=1
        return r

    def standard(i,j):
        return [int(t==i)-int(t==j) for t in range(6)]

    counts=Counter()
    for perms in combinations(permutations(range(3)),4):
        parity=[sum(a[i]>a[j] for i,j in combinations(range(3),2))%2 for a in perms]
        typ=max(parity.count(0),parity.count(1))
        counts[typ]+=1
        if typ==3:
            for i,j in combinations(range(4),2):
                if parity[i]==parity[j]:
                    assert all(x!=y for x,y in zip(perms[i],perms[j]))
        else:
            A=[standard(i,k)[:3]+standard(j,k)[:3] for i,j,k in perms]
            assert any(rank(A+[standard(i,j),standard(3+i,3+j)])==rank(A)
                       for i,j in combinations(range(3),2))
    print("Incidence. Three of one parity",counts[3],"and two of each",counts[2])


def short_frequency():
    counts=Counter()
    for p in (101,1009,5003):
        for V in [(1,2,3,4),(2,3,3,4),(1,1,1,1),(2,1,1,1),
                  (1,2,2,2),(1,1,2,2),(1,1,1,2),(5,6,7,8)]:
            for a in range(1,p):
                S=max([least(a,p)]+[least(a*V[i]*V[j],p) for i,j in EDGES])
                if 2*S*S>=p:
                    continue
                Y=[least(a*v,p) for v in V]
                for i,j in EDGES:
                    if max(Y[i],Y[j])<=S:
                        assert Y[i]*Y[j]==least(a,p)*least(a*V[i]*V[j],p)
                assert joint(V,a,p)*S**4 >= p*p
                counts[sum(y<=S for y in Y)]+=1
    # Force all five branches, including a reciprocal pair 3/2, 2/3.
    for k,(p,V) in enumerate([(101,(10,10,10,10)),(101,(5,39,39,39)),
                              (5003,(6,6,2503,3336)),(101,(2,50,2,2)),
                              (101,(1,1,1,1))]):
        S=max([1]+[least(V[i]*V[j],p) for i,j in EDGES])
        assert 2*S*S<p and sum(least(v,p)<=S for v in V)==k
        assert joint(V,1,p)*S**4>=p*p
        counts[k]+=1
    assert len(counts)==5
    print("Bound (10), counts by k from 0 to 4.",[counts[i] for i in range(5)])


def determinants():
    for p in (65537,65539,65543,100003):
        assert all(p%j for j in range(2,isqrt(p)+1))
        for b,c in [(1,1),(1,256),(239,817),(0,1),(1,0),(1,2)]:
            def signed(z):
                return (z+p//2)%p-p//2
            L,a=min((max(least(a*b,p),least(a*c,p)),a) for a in range(1,p))
            x1,x2=signed(a*b),signed(a*c)
            assert L*L<p and gcd(x1,x2)==1
            if abs(x1)>=abs(x2):
                y1=(-p*pow(x2,-1,L))%L
                if 2*y1>L:y1-=L
                y2=(p+y1*x2)//x1
            else:
                y2=(p*pow(x1,-1,L))%L
                if 2*y2>L:y2-=L
                y1=(x1*y2-p)//x2
            assert x1*y2-x2*y1==p and L*max(abs(y1),abs(y2))<=2*p
            ap=(y1*pow(b,-1,p) if b else y2*pow(c,-1,p))%p
            assert (ap*b-y1)%p==(ap*c-y2)%p==0
            for v in (1,2,123,12447):
                for h in (1,256,2**16):
                    U,V=signed(h*a*v),signed(h*ap*v)
                    assert (U*y1-V*x1)%p==(U*y2-V*x2)%p==0
                    assert abs(U)*2**30>64*L or abs(V)*L*2**30>64*p
    print("Determinant. All 24 bases and 288 modular comparisons passed.")


def protect():
    # Deliberately change frequencies, including when surviving numerators shrink.
    cases=changes=shrinks=0
    for p in (101,1009):
        for x in (2,3,4):
            V=(x,7,19,31)
            W=[1]+[V[i]*V[j] for i,j in EDGES]
            # x= x*1, x*v = w. Delete any initial part of these four matches.
            for r in range(1,5):
                for start in range(1,p):
                    cur=start
                    todo=list(range(r))
                    d=1
                    while todo:
                        i=next((i for i in todo if least(cur*V[i],p)*x**len(todo)
                                <least(cur*W[i],p)),None)
                        if i is None:
                            break
                        todo.remove(i)
                        d*=1 if i else x
                        cur=start*d%p
                        changes+=1
                    assert d<=x**r
                    assert all(least(cur*V[i],p)*x>=least(cur*W[i],p)
                               for i in range(r) if i not in todo)
                    # Integer form of the left side of (14), with n-k=3.
                    left=F(p*p*prod(least(cur*v,p) for v in V[r:]),
                           prod(least(start*w,p) for w in W[r:]))
                    assert left<=x**16*joint(V,cur,p)
                    cases+=1
                    shrinks+=any(least(cur*v,p)<least(start*v,p) for v in V[r:])
    assert shrinks
    print("Protection (14).",cases,"inputs,",changes,"marks,",shrinks,"with a shrinking survivor.")


if __name__=="__main__":
    check_table()
    boxes()
    simplices()
    incidence()
    short_frequency()
    determinants()
    protect()
