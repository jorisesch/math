"""Python 3.9+. Run with assertions enabled. No third-party modules needed."""
from itertools import product
from math import prod, isqrt
from functools import lru_cache

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def direct(P,K):
    # Coefficient of the actual five-prime polynomial by divisor product.
    a=[0]*(K+1)
    a[0]=1
    for mask in product([0,1],repeat=len(P)):
        d=prod(p for p,v in zip(P,mask) if v)
        if (len(P)-sum(mask))%2:
            for i in range(d,K+1):a[i]+=a[i-d]
        else:
            for i in range(K,d-1,-1):a[i]-=a[i-d]
    return a[K]

def parent(p,q,r,s):
    # A coefficient of Phi_pqrs by expansion from Phi_pqr.
    n=p*q
    m=n*r
    a=[]
    for i in range((p-1)*(q-1)+1):
        a.append((i==0)-(i==1)+(a[i-p] if i>=p else 0)+(a[i-q] if i>=q else 0)-(a[i-q-p] if i>=q+p else 0))
    nz=[(i,c) for i,c in enumerate(a) if c]
    C=[1]*p+[0]*(q-p)+[-1]*p+[0]*(n-p-q)
    H=[(r*i+j,c*d) for i,c in enumerate(C) if c for j,d in nz]
    @lru_cache(None)
    def tern(z):
        return sum(c*C[(z-i*r)%n] for i,c in nz if i*r<=z)
    v=pow(s,-1,m)
    def run(k):
        j,x=divmod(k,s)
        return sum(c*tern(i) for z,c in H if (i:=(j-(z-x)*v)%m)<=j)
    return run

def verify(P,t,b,u,k,paired=True):
    p,q,r,s=P
    assert all(map(prime,(*P,t))) and p<q<r<s<t
    M=prod(P)
    E=M-prod(x-1 for x in P)
    sigma=1 if (b*t+u)%M==0 else -1
    assert (b*t+sigma*u)%M==0 and b*E+u*k<M
    c=0 if sigma==1 else E
    idx=k*t+c+(b*t+sigma*u if paired else 0)
    A=parent(*P)
    j,x=divmod(idx,t)
    # Test all terms, rather than assuming the two-term formula.
    support=[(i,(x+(j-i)*t)%M) for i in range(j+1) if (x+(j-i)*t)%M<=E]
    assert [i for i,h in support]==([k,k+b] if paired else [k])
    coeff=0
    for i,h in support:
        assert min(h,E-h)<p
        coeff+=A(i)*(1 if h<p else -1)
    assert abs(coeff)>=2
    print(P,t,'step',b,'residue',-sigma*u,'degree',idx,'value',coeff)
    if idx<=2000000:
        assert direct((*P,t),idx)==coeff
        print('  Direct five-prime expansion agrees.')

def example(P,b,u,k,paired=True):
    M=prod(P)
    for eps in (-1,1):
        t0=eps*u*pow(b,-1,M)%M
        t=next(t0+i*M for i in range(200) if t0+i*M>P[3] and prime(t0+i*M))
        verify(P,t,b,u,k,paired)

if __name__=='__main__':
    assert __debug__
    verify((7,19,29,37),71353,2,3,19)
    verify((7,19,31,41),84523,2,3,19)
    # q = +b mod p.
    example((11,13,29,37),2,9,11)
    # The flat-parent corner, both signs of s.
    p,q,r=7,13,181
    m=p*q*r
    for eps in (-1,1):
        s=next(j*m+eps for j in range(2,200,2) if prime(j*m+eps))
        P=(p,q,r,s)
        for b,u in [(1,6),(2,3)]:
            k=b*s+b*q-(b if eps==1 else 0)
            example(P,b,u,k)
    # Representative early non-flat parent rows. Find a witness directly.
    for p,q,r in [(5,7,11),(5,7,67),(5,7,71)]:
        m=p*q*r
        s=next(j*m+1 for j in range(2,200,2) if prime(j*m+1))
        # s=1 mod m. Multiplying each successive ternary prefix by
        # H_m updates a single row by sparse cyclic addition.
        H=[0]*m
        P=[0]*(p*q)
        for i in range(0,p*q,q):
            for j in range(i,p*q,p):P[j]+=1
        for j in reversed(range(1,p*q)): P[j]-=P[j-1]
        C=[1]*p+[0]*(q-p)+[-1]*p+[0]*(p*q-p-q)
        for i,c in enumerate(C):
            if c:
                for j,w in enumerate(P):
                    if w: H[i*r+j]+=c*w
        terms=[(i,h) for i,h in enumerate(H) if h]
        row=[0]*m
        for i in range(p*r+p*q):
            val=sum(w*C[(i-z*r)%(p*q)] for z,w in enumerate(P) if z*r<=i)
            for z,h in terms:row[(z+i)%m]+=val*h
            if max(row)>1 or min(row)<-1:
                k=i*s+next(j for j in range(m) if abs(row[(j+i)%m])>1)
                break
        else:raise AssertionError("No witness")
        example((p,q,r,s),1,p-1,k,False)
