"""Finite checks for the six-dimensional counting argument (III).
Run with Python 3.9+. No external packages. These checks use exact arithmetic.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from math import prod, comb
from verify import joint,least

def compositions(n,d):
    if d==1:
        yield (n,)
    else:
        for j in range(n+1):
            for tail in compositions(n-j,d-1):
                yield (j,)+tail

def data(p,V):
    D=(p-1).bit_length()-1
    w=[x*y%p for x,y in combinations(V,2)]
    # Sign symmetry makes it sufficient to use only a <= p//2.
    L={a:tuple((p//least(a*t,p)).bit_length()-1 for t in w)
       for a in range(1,1+p//2)}
    count=Counter()
    boxes=Counter()
    for e in compositions(D,6):
        a=next(a for a,l in L.items() if all(i<=j for i,j in zip(e,l)))
        ell=L[a][0]-e[0]
        count[a]+=1
        boxes[e[0]]+=1
        # Choose 4^(1-eta) = 15/4, hence 0 < eta < 1/10.
        # The geometric sum inequality is valid throughout 0 < eta < 1.
        yield a,ell,L[a],w
    assert sum(count.values())==comb(D+5,5)
    assert all(boxes[h]==comb(D-h+4,4) for h in range(D+1))
    print('p',p,'list',V,'boxes',sum(count.values()),'frequencies used',len(count),'largest reuse',max(count.values()))

def check(p,V):
    D=(p-1).bit_length()-1
    loads=Counter()
    for a,ell,L,w in data(p,V):
        loads[a]+=4**D*F(15,4)**ell
        assert loads[a]<=16**6*4**sum(L)
    for c in range(1,p):
        cv=[v*c%p for v in V]
        total=F(0)
        left=F(0)
        for a,weight in loads.items():
            aa=a*pow(c,-2,p)%p
            W=prod(F(least(a*v*pow(c,-1,p),p),p) for v in V)
            den=F(least(aa,p))*prod(F(least(a*t,p),p) for t in w)
            assert W/den == joint(cv,aa,p)
            total+=(W/den)**2
            left+=weight*W**2
        assert left <= 16**6*p*p*total

def separated():
    # Integer levels exercise the greedy skipping, both with no overshoot
    # and with a common frequency selected by many different levels.
    p=2**61-1
    D=60
    for K in (2,5,9):
        for lev in (lambda h:h,lambda h:60,lambda h:min(60,h+(7*h)%11)):
            for skip in (2,5,13):
                S=[h for h in range(K+2,D) if h%skip]
                cutoff=0
                previous=p
                logs=0
                for h in S:
                    if h<cutoff:
                        continue
                    L=lev(h)
                    n=p//(2**L)
                    assert (p//n).bit_length()-1==L
                    ell=L-h
                    assert 2*n*(2**(K+ell))<=previous
                    previous=n
                    logs+=K+ell
                    cutoff=h+ell+K+2
                assert (K+2)*logs>=K*len(S)
    print('All 27 separation and coverage checks passed.')

if __name__=='__main__':
    for p,V in ((31,(1,2,3,5)),(67,(11,12,15,20)),(127,(4,4,4,4)),
                (257,(27,80,113,239)),(509,(71,83,241,245))):
        check(p,V)
    separated()
