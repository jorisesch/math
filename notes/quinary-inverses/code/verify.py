"""Exact checks of a residue reduction for the five-prime cyclotomic polynomial.
The symbolic argument is in descent.tex. This file tests examples only.
Run with Python 3.9+ and SymPy. Do not disable assertions.
"""
from sympy import isprime, nextprime, primerange
from math import prod
from itertools import combinations
from functools import lru_cache

def row(p,q,d):
    a=pow(d,-1,p)
    b=q*a%p
    if q%p==1:
        return d*q+1,a+1,2
    if q%p==p-1:
        return (d-1)*q+d,1,2
    if b<a:
        k,n,sign=q,b,1
    elif b<p-a:
        k,n,sign=q+1,b,-1
    else:
        assert b>max(a,p-a)
        k,n,sign=q+d*(p-b),p-b,1
    l=p-1-n
    return k+d*l,l,2*sign

def witness(p,q,r,s,t,d,u,eps,sig):
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    E=m-D
    assert 5<=p<q<r<s<t and all(isprime(z) for z in (p,q,r,s,t))
    assert 2<=d<=p-2 and q>p*d and r>q*d and s>q*u
    assert eps in (-1,1) and sig in (-1,1)
    assert u>0 and (u-eps*d)%m==0 and (u*t-sig)%(m*s)==0
    Y,l,V=row(p,q,d)
    h,b=divmod(Y,d)
    v=(u*t-sig)//s
    I=h*u+(b if eps==1 else E-b)
    J=(0 if sig*eps==1 else E)-l*v
    assert 0<=h<=q and 0<=l<=h and (h<q or l>0)
    assert h*u<=I<(h+1)*u and I<2*s and I-s<l*u
    assert J+D*v<(m-d*E)*t
    N=(D if sig==-1 else 0)+I*t+J*s
    return N,sig*V

@lru_cache(None)
def series(primes,length,reciprocal=False):
    """Divisor product, with no interval or spacing restrictions."""
    C=[1]+[0]*(length-1)
    for k in range(len(primes)+1):
        for subset in combinations(primes,k):
            j=prod(subset)
            if (len(primes)-k+int(reciprocal))%2:
                for i in range(j,length):
                    C[i]+=C[i-j]
            else:
                for i in range(length-1,j-1,-1):
                    C[i]-=C[i-j]
    return C

def literal(p,q,r,s,t,N):
    """Use the original quotient, solving it+js=N-e-kst by i mod s.
    There are no hypotheses here on the signed inverse or on the witness.
    """
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    A=series((p,q,r),D+1)
    H=series((p,q,r),m,True)
    assert 0<=N<=D*(s-1)*(t-1)
    w=pow(t,-1,s)
    total=0
    for k in range(1+N//(s*t)):
        if not A[k]: continue
        for e,a in enumerate(A):
            if not a:continue
            L=N-e-k*s*t
            i=L*w%s
            j=(L-i*t)//s
            while j>=0:
                total+=a*A[k]*H[i%m]*H[j%m]
                i+=s
                j-=t
    return total

def check(p,q,r,d,u,eps,sig,s=None,t=None):
    if not s:s=int(nextprime(max(r,q*u)))
    m=p*q*r
    if not t:
        t=(sig*pow(u,-1,m*s))%(m*s)
        while t<=s or not isprime(t): t+=m*s
    n,v=witness(p,q,r,s,t,d,u,eps,sig)
    value=literal(p,q,r,s,t,n)
    assert v==value and abs(v)==2,(p,q,r,s,t,d,u,eps,sig,n,v,value)
    print(p,q,r,s,t,d,u,eps,sig,n,value)

def run():
    print("p q r s t d u epsilon sigma index coefficient")
    check(7,29,127,4,25785,1,1,773561,119205820421)
    check(7,29,127,4,25777,-1,-1,773317,494862008909)
    for p,q,d in [(7,29,4),(7,41,4),(7,53,4),(7,37,4),(7,31,4),
                  (5,11,2),(5,19,3),(7,71,5),(7,83,5)]:
        r=int(nextprime(d*q))
        for u,eps in [(d,1),(p*q*r+d,1),(p*q*r-d,-1)]:
            for sig in (1,-1):
                check(p,q,r,d,u,eps,sig)
    count=0
    for p in list(primerange(5,44)):
        for d in range(2,p-1):
            for q in primerange(d*p,d*p+6*p):
                Y,l,V=row(p,q,d)
                h=Y//d
                C=series((p,int(q)),Y+1)
                val=sum((int(e<p)-int(e==q))*C[Y-d*e] for e in range(l,h+1))
                assert val==V,(p,q,d,Y,l,V,val)
                count+=1
                series.cache_clear()
    print("Checked 56 actual coefficients and",count,"short sums.")
if __name__=='__main__':run()
