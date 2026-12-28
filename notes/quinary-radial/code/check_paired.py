"""Example and consistency checks for paired.tex. Python 3.9+, standard library.
Integer and rational checks use no floating point. The final diagnostic uses
ordinary complex arithmetic only to compare two independent evaluations.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod, exp, pi, sqrt, log
from cmath import exp as cexp

def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % i for i in range(3, isqrt(n)+1, 2))

def distance(x,p):
    return Q(min(x % p, (-x) % p),p)

def exact_example():
    p,q,r,s,t = P = (10000000000037,12000000000067,24000000000173,
                      50000000000941,101783597883977)
    assert all(map(prime,P))
    assert all(sum(P[:i]) < P[i] for i in range(1,5))
    assert sum(P) < p*q
    assert (q*r-s*t) % p == 0
    a=pow(q*r,-1,p)
    W=prod(distance(a*v,p) for v in P[1:])
    lower=Q(3,5)**13/64*Q(q*p,t)*W/(Q(r,s)+Q(44,7))/(Q(t,q)+Q(44,7))
    assert Q(1594497,1000) < lower < Q(1594498,1000)
    print("Five primes, superincreasing, matched products mod p =",q*r%p)
    print("Phase residues",tuple(a*v%p for v in P[1:]))
    print("Rational lower bound is between 1594.497 and 1594.498. Height >= 1595.")

def six_pair_example():
    # Mixed signs with h = 1, superincreasing, every phase is small at j = 1.
    p=10000000000037
    P=(p,12*p-1,24*p+1,76*p-1,120*p+1)
    assert all(map(prime,P))
    assert all(sum(P[:i]) < P[i] for i in range(1,5))
    _,q,r,s,t=P
    assert all(v%p in (1,p-1) for v in P[1:])
    lam=Q(t,q)
    lower=Q(3,5)**13*p/(4*lam*(lam+Q(44,7))**6)
    print('Six-factor example',P,'lower bound exceeds',int(lower))
    assert lower>1

def exact_coefficients(P):
    # Direct truncated product up to the degree, with unbounded integers.
    D=prod(v-1 for v in P)
    A=[1]+[0]*D
    for k in range(len(P)+1):
        for S in combinations(P,k):
            d=prod(S)
            if (len(P)-k)%2:
                for i in range(d,D+1):
                    A[i]+=A[i-d]
            else:
                for i in range(D,d-1,-1):
                    A[i]-=A[i-d]
    assert A[0]==A[-1]==1 and A==A[::-1] and sum(A)==1
    return A

def predecessors(p,h,K):
    M=int(p/sqrt(log(p)))
    path=[M]
    while M>=K:
        m=min(range(1,M//K+1),key=lambda j: distance(j*h,p))
        assert distance(m*h,p)*M<K
        assert M>=K*m
        path.append(m)
        M=m
    return path[::-1]

def masks():
    # Each possible h, each coordinate vector in a small field.
    p=13
    U=range(1,p)
    for h in U:
        phases=set()
        for q,r,s in product(U,repeat=3):
            t=h*q*r*pow(s,-1,p)%p
            a=pow(q*r,-1,p)
            y=tuple(a*v%p for v in (q,r,s,t))
            assert (y[2]*y[3]-h*y[0]*y[1])%p==0
            phases.add(y)
        for i in range(4):
            assert len({y[:i]+y[i+1:] for y in phases})==(p-1)**3
    print('All four projections bijective for every ratio at p =',p)
    for p in (17,101,1009):
        for h in range(1,p):
            for K in (2,3,7):
                m=predecessors(p,h,K)
                assert m[0]<K
                assert prod(Q(b,a) for a,b in zip(m,m[1:]))==Q(m[-1],m[0])
    print('All predecessor chains checked for p = 17, 101, 1009 and K = 2, 3, 7.')

def compare(P):
    # Only this diagnostic after exact expansion uses floating-point sampling.
    A=exact_coefficients(P)
    H=max(map(abs,A))
    p,q,r,s=P[:4]
    if len(P)==4:
        assert H==1
    rho=exp(-1/(p*q*s))
    energy=0
    for a in range(p):
        z=rho*cexp(2j*pi*a/p)
        v=0
        for c in reversed(A):
            v=v*z+c
        w=1
        for k in range(len(P)+1):
            for S in combinations(P,k):
                w*=(1-z**prod(S))**((-1)**(len(P)-k))
        assert abs(v-w)<1e-7*max(1,abs(w))
        U=(1-rho)*abs(v)
        energy+=U*U
        if len(P)==5 and a:
            t=P[-1]
            W=prod(float(distance(a*x,p)) for x in P[1:])
            rhs=(3/5)**13/64*q/(p*t)*W/abs(1-z**(q*r))/abs(1-z**(s*t))
            assert rhs<=U*(1+1e-8)
    assert energy<=2*H**2+1e-10
    print(P,"exact degree",len(A)-1,"exact height",H,"sampled sum U^2",format(energy,'.9g'))

if __name__=='__main__':
    exact_example()
    six_pair_example()
    masks()
    compare((3,5,31,929))
    compare((5,7,11,13,17))
    compare((7,11,13,17,19))
