from cells import *
from random import Random
import numpy as np
def mobius_product(primes):
    deg=1
    for p in primes:deg*=p-1
    A=np.zeros(deg+1,dtype=np.int64);A[0]=1
    from itertools import combinations
    from math import prod
    for j in (1,3,5,0,2,4):
        for P in combinations(primes,j):
            n=prod(P)
            if j%2:
                A[n:]-=A[:-n]
            else:
                while n<len(A):
                    A[n:]+=A[:-n]
                    n*=2
    return A
rng=Random(130)
for p,q,r,s,t in [(3,5,7,53,59),(3,5,7,97,101),(3,5,11,89,97),(3,7,11,127,131)]:
    m=p*q*r
    state=cells(m,s,t)
    rows=data(m,s,t)
    poly=mobius_product((p,q,r,s,t))
    assert (poly==poly[::-1]).all()
    for n in [0,len(poly)-1,int(np.argmax(abs(poly)))]+[rng.randrange(len(poly)) for _ in range(200)]:
        U=n*pow(t,-1,s)%s; V=n*pow(s,-1,t)%t; K=(n-U*t-V*s)//(s*t)
        P=sum(R<=U for R,L,b in rows)-1;Q=sum(L<t-V for R,L,b in rows)-1
        c=coeff(m,state,(U%m,P),(V%m,Q),K)
        assert c==poly[n],(n,c,poly[n])
    print(m,s,t,len(poly)-1,max(abs(poly)),203,flush=True)
