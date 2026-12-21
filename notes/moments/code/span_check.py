"""Direct comparison of the span identity, parity test and fourth walk moment."""
from itertools import combinations_with_replacement
from math import gcd
from moments_check import cyclotomic, inverse_period, walks

def verify(m):
    a=cyclotomic(m)
    g=inverse_period(m)
    S=[i for i,c in enumerate(a) if c]
    support=[x for x,c in enumerate(g) if c]
    count=0
    for u in range(1,m):
        if gcd(u,m)!=1:continue
        twice=0
        for i,j,k,l in combinations_with_replacement(S,4):
            if i==l:continue
            mult=24
            for t in set((i,j,k,l)):
                if (i,j,k,l).count(t)==2:mult//=2
                if (i,j,k,l).count(t)==3:mult//=6
            corr=sum(g[x]*g[(x+(i-j)*u)%m]*g[(x+(i-k)*u)%m]*g[(x+(i-l)*u)%m] for x in support)
            twice-=(l-i)*mult*a[i]*a[j]*a[k]*a[l]*corr
        q=f=o=0
        for v in walks(m,u):
            q+=sum(x*x for x in v)
            f+=sum(x**4 for x in v)
            o+=sum(x%2 for x in v)
        assert twice==2*f and f-q>=3*(q-o) and (f==q)==(q==o)
        count+=1
    return count

print(sum(verify(m) for m in (3,5,6,10,15,21,35,105)), 'unit classes verified')
