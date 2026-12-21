"""Check the unrestricted-angle witnesses with the original two-cut formula (C1)."""
from sympy import isprime
from cells import base, data
import numpy as np

def evaluate(m,state,I,J,K,P,Q):
    x,y,rows,_,_=state
    a,h=base(m);a=np.asarray(a);h=np.asarray(h)
    ids=np.flatnonzero(h)
    weights=h[ids]
    total=0
    for index,(R,L,e) in enumerate(rows):
        u=((ids-I+R)*x)%m
        v=((ids-J-L)*y+int(index>Q))%m-int(index>Q)
        # K+1 < m, so no exponent repeats within either allowed range.
        assert K+1 < m
        good=(u>=int(index>P)) & (u<=K+int(index>Q))
        other=(v<=K-int(index>P))
        b=K-u[good,None]-v[other]
        aa=np.where(b>=0,a[b],0)
        total+=a[e]*(weights[good] @ aa @ weights[other])
    return total

def check(p,q,r,y,swap,rev):
    m=p*q*r
    a,h=base(m)
    D=len(a)-1
    E=m-D
    x=y if swap!=rev else -y
    sig=-1 if swap!=rev else 1
    s=2*m+x
    while not isprime(s):
        s+=2*m
    # Choose the largest oriented u along the specified row, allowing the end class.
    rem=(0 if swap else (-y if rev else y))%m
    w=rem+m*((s-1-rem)//m)
    if rev:w=s-w
    t=y+m*((s-y)//m+1)
    t+=m*((1-w*t)*pow(w*m,-1,s)%s)
    while not isprime(t):t+=m*s
    v=(w*t-1)//s
    S,T,u,V,xx,yy=(t,s,v,w,y,x) if swap else (s,t,w,v,x,y)
    if rev:u,V=S-u,T-V
    assert u*T-V*S==sig and V%m==0 and (u+xx)%m==0
    if q%p==p-1 and r==q+2:
        l,j,n=0,2,2*q+2
    else:
        l,j,n=1,1,q+(q%p==p-1)
    k=D-1-j
    I=(S-1)-((S-1-((n-D if xx==-1 else -n)-k*xx))%m)
    J=T-l*V-(m if yy==1 else D)
    degree=(D if sig<0 else 0)+I*T+J*S+(k-1)*s*t
    # The original cell formula uses a different coordinate system, independent of the cancellation.
    rows=data(m,s,t)
    state=x,y,[(R%m,L%m,e) for R,L,e in rows],None,None
    U=degree*pow(t,-1,s)%s
    Z=degree*pow(s,-1,t)%t
    K=(degree-U*t-Z*s)//(s*t)
    P=sum(R<=U for R,L,e in rows)-1
    Q=sum(L<t-Z for R,L,e in rows)-1
    got=evaluate(m,state,U%m,Z%m,K,P,Q)
    assert got==-2*xx*yy,(p,q,r,s,t,xx,yy,got)
    print(p,q,r,s,t,w,I,J,degree,got,flush=True)

if __name__=='__main__':
    for triple in [(5,11,13),(5,19,23),(5,29,31)]:
        for y in [1,-1]:
            for swap in [False,True]:
                for rev in [False,True]:
                    check(*triple,y,swap,rev)
