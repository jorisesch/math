"""Check the unrestricted-angle witnesses with the original two-cut formula (C1)."""
from sympy import isprime
from cells import base, data
from bounds_fast import evaluate

def check(p,q,r,y,swap,rev,position):
    m=p*q*r
    a,h=base(m)
    D=len(a)-1
    E=m-D
    x=y if swap!=rev else -y
    sig=-1 if swap!=rev else 1
    s=2*m+x
    while s<2*p*m or not isprime(s):
        s+=2*m
    # Sample both endpoints and the transition near 1/(p-2).
    rem=(0 if swap else (-y if rev else y))%m
    w=rem+m*((s-1-rem)//m)
    if position==0:w=rem or m
    if position==1:w=rem+m*((s//(p-2)-rem)//m)
    if position==2:w=rem+m*((s//(p-2)-rem)//m+1)
    if rev:w=s-w
    t=y+m*((s-y)//m+1)
    t+=m*((1-w*t)*pow(w*m,-1,s)%s)
    while not isprime(t):t+=m*s
    v=(w*t-1)//s
    S,T,u,V,xx,yy=(t,s,v,w,y,x) if swap else (s,t,w,v,x,y)
    if rev:u,V=S-u,T-V
    assert u*T-V*S==sig and V%m==0 and (u+xx)%m==0
    rho=q%p
    J=1-m if yy==1 else -D-1
    l=(T-1-J)//V
    def choose(j,n):
        k=D-1-j
        I=(S-1)-((S-1-((n-D if xx==-1 else -n)-k*xx))%m)
        return I,k
    split=l
    if l<=p-2:
        n=p-1
        I,k=choose(p-4,n)
        I%=m
        assert I<u and l*u<2*S
        expected=2*xx*yy
    else:
        if rho==p-1:
            j=l=1
            n=q+1
        else:
            j=l=rho
            n=q
        I,k=choose(j,n)
        J+=m
        J+=((T-l*V-1-J)//m)*m
        assert J>=0 and I>=l*u
        expected=-2*xx*yy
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
    assert got==expected,(p,q,r,s,t,xx,yy,got)
    print(p,q,r,s,t,w,I,J,degree,got,split,flush=True)

if __name__=='__main__':
    for triple in [(5,7,11),(5,13,17),(5,11,13),(5,19,23),(5,29,31),(7,11,13)]:
        for y in [1,-1]:
            for swap in [False,True]:
                for rev in [False,True]:
                    for position in range(4):check(*triple,y,swap,rev,position)
