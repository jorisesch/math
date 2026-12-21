"""Exact coefficient cells and independent checks. Requires SymPy."""
from sympy import cyclotomic_poly, Symbol, primerange, totient
from math import gcd
from functools import lru_cache
from collections import Counter
X=Symbol('X')
@lru_cache(None)
def base(m):
    a=tuple(map(int,reversed(cyclotomic_poly(m,X,polys=True).all_coeffs())))
    h=[1]
    for j in range(1,m):
        h.append(-sum(a[b]*h[j-b] for b in range(1,min(j,len(a)-1)+1)))
    return a,tuple(h)

def data(m,s,t):
    a,h=base(m)
    assert t>s>=len(a) and gcd(m,s*t)==gcd(s,t)==1
    w=pow(t,-1,s)
    rows=sorted(((b*w%s),(b*w%s*t-b)//s,b) for b,A in enumerate(a) if A)
    assert rows[0]==(0,0,0)
    return rows

def cells(m,s,t):
    rows=data(m,s,t)
    points=rows+[(s,t,-1)]
    I=[];J=[]
    for k,((R,L,b),(RR,LL,_)) in enumerate(zip(points,points[1:])):
        assert R<RR and L<LL
        I.extend((i%m,k) for i in range(R,min(R+m,RR)))
        J.extend((j%m,k) for j in range(t-LL,min(t-LL+m,t-L)))
    return s%m,t%m,tuple((R%m,L%m,b) for R,L,b in rows),tuple(I),tuple(J)

def coeff(m,state,i,j,K):
    x,y,rows,I,J=state
    a,h=base(m)
    u,P=i;v,Q=j
    total=0
    for l,(R,L,b) in enumerate(rows):
        for k in range(min(K+1,len(a)-1)+1):
            for z in range(int(l>P),K-k+int(l>Q)+1):
                total+=a[b]*a[k]*h[(u-R+z*x)%m]*h[(v+L+(K-k-z)*y)%m]
    return total

def spectrum(m,state):
    return {coeff(m,state,i,j,K) for i in state[-2] for j in state[-1] for K in range(-1,len(base(m)[0]))}

def farey(D,w,s):
    a,b,c,d=0,1,1,D
    while c*s<d*w:
        k=(D+b)//d
        a,b,c,d=c,d,k*c-a,k*d-b
    assert a*s<b*w and d*w<c*s
    return a,b,c,d

def signature(m,s,t):
    w=pow(t,-1,s); D=len(base(m)[0])-1
    a,b,c,d=farey(D,w,s)
    U=b*w-a*s;V=c*s-d*w
    W=(U*t-b)//s;Z=(V*t+d)//s
    assert U*Z-V*W==1 and s==d*U+b*V and t==d*W+b*Z
    return (s%m,t%m,w%m,a,b,c,d)+tuple(min(m,j) for j in (U,V,W,Z))

def test():
    cases=entries=0
    for m,upper in [(3,23),(5,19),(15,20)]:
        for s in primerange(max(3,len(base(m)[0])),upper):
            for t in primerange(s+1,upper+5):
                if gcd(s*t,m)!=1:continue
                state=cells(m,s,t)
                expected=list(map(int,reversed(cyclotomic_poly(m*s*t,X,polys=True).all_coeffs())))
                for i,P in state[-2]:
                    I=next(v for v in range(s) if v%m==i and sum(R<=v for R,L,b in data(m,s,t))==P+1)
                    for j,Q in state[-1]:
                        J=next(v for v in range(t) if v%m==j and sum(L<t-v for R,L,b in data(m,s,t))==Q+1)
                        for K in range(-1,len(base(m)[0])):
                            n=I*t+J*s+K*s*t
                            assert coeff(m,state,(i,P),(j,Q),K)==(expected[n] if 0<=n<len(expected) else 0)
                            entries+=1
                assert spectrum(m,state)==set(expected)|{0}
                cases+=1
    print('Direct expansions:',cases,'cells:',entries,flush=True)
    for m in [3,5,15,105]:
        seen={};hits=0
        primes=list(primerange(max(len(base(m)[0]),7),175))
        for s in primes:
            for t in primes:
                if t<=s or gcd(s*t,m)>1:continue
                k=signature(m,s,t);v=cells(m,s,t)
                if k in seen:
                    hits+=1
                    assert seen[k]==v
                seen[k]=v
        print('m',m,'signatures',len(seen),'repeat checks',hits,flush=True)
if __name__=='__main__':test()
