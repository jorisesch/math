"""Exact first-plateau quartic energies by factorized opposite correlations."""
from math import gcd
def coefficients(p,q,r):
    m=p*q*r
    a=[1]+[0]*(m-1)
    h=a[:]
    for d in [1,p,q,r,p*q,p*r,q*r]:
        x,y=(a,h) if d in (p,q,r) else (h,a)
        for i in range(m-1,d-1,-1):x[i]-=x[i-d]
        for i in range(d,m):y[i]+=y[i-d]
    return a,h

def check(p,q,r,s):
    a,h=coefficients(p,q,r)
    m=p*q*r; M=m*s; D=(p-1)*(q-1)*(r-1)
    assert s>D and max(map(abs,a))==max(map(abs,h))==1
    g={s*j+i:c*d for i,c in enumerate(a) if c for j,d in enumerate(h) if d}
    S=[i for i,c in enumerate(a) if c]
    T=[i for i,c in enumerate(h) if c]
    hits=[0]*M
    A={};H={}
    for seq,ids,target in [(a,S,A),(h,T,H)]:
        for i in ids:
            for j in ids:
                key=(i-j,seq[i]*seq[j])
                target[key]=target.get(key,0)+1
    for (b,sign),n in A.items():
        for (l,other),v in H.items():
            if sign==-other:hits[(s*l+b)%M]+=n*v
    units=[u for u in range(1,M) if gcd(u,M)==1]
    for u in sorted({1,2,4,7,11,464,466,928,s-2,s-1,s+1,s+2,12347}):
        if gcd(u,M)!=1:continue
        assert hits[u]==sum(c*g.get((i-u)%M,0)==-1 for i,c in g.items())
        print(u,hits[u],24*(p-1)*hits[u])
    print('M, units, certified units, max collisions',M,len(units),sum(hits[u]>0 for u in units),max(hits[u] for u in units))
if __name__=='__main__':
    check(3,5,31,929)
    check(3,5,31,1861)
