"""Exact, finite tests for windows.tex. Run with Python 3.9+ and SymPy,
with verify.py in the same directory. Keep assertions enabled.
"""
from collections import Counter
from math import prod
from sympy import isprime, nextprime, primerange
from verify import series, literal

def classify(p,q,d):
    a=pow(d,-1,p)
    b=a*q%p
    if b<max(a,p-a) and d*b<q:
        j=int(b>=a)
        return 'back',q+j,b,(p-a if j else a)-b,j
    L=p-b
    j=int(a>p-a)
    if L<min(a,p-a) and d*L+j<q:
        return 'ahead',q+d*L+j,L,min(a,p-a),j
    return None

def early(p,q,r,s):
    if r<q+p:return r
    if s<q+2*p:return s
    return None

def data(p,q,r,s,d):
    assert 5<=p<q<r<s and 2<=d<=p-2
    M=p*q*r*s
    E=M-(p-1)*(q-1)*(r-1)*(s-1)
    hit=early(p,q,r,s)
    if hit:
        assert hit<p*q and series((p,q,r,s),hit+1,True)[hit]==-2
        return
    side,k,L,z,j=classify(p,q,d)
    y=k+d*z
    assert k<min(r,2*q) and y<d*q and 0<=z<p
    T=series((p,q,r,s),k+1)
    F=series((p,q,r),k+1,True)
    assert T==F
    a=series((p,q,r),L+1)
    H=series((p,q,r,s),y//d+1,True)
    direct=[T[i]*H[(y-i)//d] for i in range(k,-1,-d)]
    lift=[a[e]*F[k-d*e] for e in range(L+1)]
    expected=[(-1)**j]+[0]*(L-1)+[(-1)**j]
    assert direct[:L+1]==expected and not any(direct[L+1:]),(p,q,r,s,d,direct)
    assert lift==expected and k-d*L>=0
    return k,L,z,2*(-1)**j,E

def make_t(M,u,sign,s):
    t=(sign*pow(u,-1,M))%M
    while t<=s or not isprime(t):t+=M
    return int(t)

def sample(p,q,r,d,mult,eps,sig,s=None):
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    E=m-D
    u=mult*m+eps*d
    if s is None:
        factor=max(6,classify(p,q,d)[2]+1) if mult else 0
        s=int(nextprime(max(r,q+2*p,factor*u)))
    M=m*s
    t=make_t(M,u,sig,s)
    assert all(isprime(x) for x in (p,q,r,s,t)) and t>s
    assert (u*t-sig)%M==0 and u>0
    result=data(p,q,r,s,d)
    if not result:
        N=early(p,q,r,s)
        C=-2
    else:
        k,L,z,C,W=result
        C*=sig
        if mult:
            R=k-d*L
            I=L*u+(R if eps==1 else E-R)
            J=0 if eps*sig==1 else E
            v=(u*t-sig)//s
            assert u>=m-d and I<s and J+D*v<(m-d*E)*t
            N=(D if sig==-1 else 0)+I*t+J*s
        else:
            assert d*W<M and t>W and u==d
            N=k*t+(z if sig==1 else W-z)
    assert literal(p,q,r,s,t,N)==C
    print(p,q,r,s,t,d,u,sig,N,C)
    return t<M

def run():
    if not __debug__:raise RuntimeError("Enable assertions")
    probes=Counter()
    for p in primerange(7,80):
        for q in primerange(p+1,5*p):
            r=int(nextprime(q+p))
            s=int(nextprime(max(r,q+2*p)))
            for d in range(2,p//3+1):
                w=classify(p,q,d)
                c=q%p
                simple=c%d==0 or (c>1 and (p-c)%d==0)
                if simple:assert w and w[1]<q+p
                if not w or w[1]>=r:continue
                k,L,z,C,W=data(p,q,r,s,d)
                assert d*W<p*q*r*s
                assert 6*d*(p*q*r-(p-1)*(q-1)*(r-1))<5*p*q*r
                probes[(w[0],C)]+=1
            series.cache_clear()
    print('Finite tests of both short sums',sorted(probes.items()),sum(probes.values()))
    print('p q r s t d u sign index coefficient')
    small=count=0
    for p,q,r,d in EXAMPLES:
        for mult,eps in [(0,1),(1,-1),(1,1)]:
            for sig in (1,-1):
                small+=sample(p,q,r,d,mult,eps,sig)
                count+=1
    for p,q,r,s,d in [(13,17,19,23,4),(13,17,31,37,4)]:
        for sig in (1,-1):
            small+=sample(p,q,r,d,0,1,sig,s)
            count+=1
    print('Full coefficients',count,'including',small,'with t < pqrs.')

EXAMPLES=[(13,17,31,4),(13,29,43,4),(13,31,47,4),(13,37,53,4),
          (17,19,37,5),(17,31,53,5),(17,79,97,5),(23,67,97,5),
          (7,11,19,2),(19,43,67,6),(31,41,73,10)]
if __name__=='__main__':run()
