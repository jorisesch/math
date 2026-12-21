"""Exact parent and endpoint screens. Run from cuts/ with Python and NumPy."""
from math import gcd
import numpy as np
from cells import base

def screen(m):
    a,h=map(lambda v:np.array(v,dtype=np.int64),base(m))
    D=len(a)-1
    E=m-D
    ids=np.flatnonzero(a)
    # Bound every convolution and sum used below, including temporary arrays.
    assert 4*m*int(max(abs(a)))*int(max(abs(h)))<2**63
    def parent(x):
        b=np.zeros(m,dtype=np.int64)
        for i in ids:
            b+=a[i]*np.roll(h,int(i)*x)
            if np.max(abs(b))>2:return False
        return True
    def endpoint(x):
        return np.convolve(a,h[(x*np.arange(D+1))%m])[:D+1]
    X=[x for x in range(1,m) if gcd(x,m)==1 and parent(x)]
    B={x:endpoint(x) for x in X}
    assert all(m-x in X for x in X)
    def passes(x,y):
        u=B[x]
        v=B[m-y]
        return max(np.max(abs(u-v)),np.max(abs(u+v-a)))<=2
    keep=[(x,y) for x in X for y in X if passes(x,y) and passes(y,x)]
    print(m,D,E,len(ids),2*D*E,E*len(ids),len(X)**2,len(keep),flush=True)

if __name__=='__main__':
    for m in (231,435,465,885,903,1743):
        screen(m)

def direct(m):
    from sympy import nextprime
    from cells import data,coeff
    a,h=base(m)
    D=len(a)-1
    E=m-D
    s=int(nextprime(E*sum(bool(c) for c in a)))
    t=s
    for trial in range(4):
        t=int(nextprime(t))
        rows=data(m,s,t)
        gaps=[(rows[i][0]-rows[i-1][0])%s for i in range(len(rows))]
        j=gaps.index(max(gaps))
        assert gaps[j]>E
        def f(n):
            I=n*pow(t,-1,s)%s
            J=n*pow(s,-1,t)%t
            K=(n-I*t-J*s)//(s*t)
            P=sum(R<=I for R,L,e in rows)-1
            Q=sum(L<t-J for R,L,e in rows)-1
            return coeff(m,(s%m,t%m,rows,None,None),(I,P),(J,Q),K)
        for swap in (False,True):
            b=rows[j-1 if swap else j][2]
            S,T=(t,s) if swap else (s,t)
            for k in (0,1,3,7):
                n=k*s*t+E*S+b
                B=lambda x:sum(a[c]*h[((k-c)*x)%m] for c in range(k+1))
                val=f(n)
                assert val-f(n-m*S)==-a[b]*B(S)
                assert val-f(n-m*T)==-a[b]*B(-T)
                assert val-f(n-m*S-m*T)==-a[b]*(B(S)+B(-T)-a[k])
    print('32 direct corners checked',m)

if __name__=='__main__':
    for m in (105,231,465):
        direct(m)
