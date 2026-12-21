from outer import *
from sympy import isprime
def check(p,q,r,y,swap=False,rev=False):
    m=p*q*r;D=len(base(m)[0])-1;E=m-D
    x=y if swap!=rev else -y
    s=12*m+x
    while not isprime(s):s+=2*m
    l,j,n,value=witness(p,q,r);k=D-1-j
    w=(0 if swap else (-y if rev else y))+m
    while (w+m)*max(2,l+1)<s:w+=m
    if rev:w=s-w
    t=y+m*((s-y)//m+1)
    t+=m*((1-w*t)*pow(w*m,-1,s)%s)
    while not isprime(t):t+=m*s
    S,T,u,v,xx,yy=(t,s,(w*t-1)//s,w,y,x) if swap else (s,t,w,(w*t-1)//s,x,y)
    if rev:u,v=S-u,T-v
    f=-xx
    low=max(l*u,D*u-k*S)
    I=low+((n-D if f==1 else -n)-k*xx-low)%m
    low=max(0,T-(l+1)*v)
    J=low+((1 if yy==1 else E-1)-low)%m
    assert I<S and J<T-l*v,(S,T,u,v,I,J)
    N=(D if swap!=rev else 0)+I*T+J*S+(k-1)*s*t
    rows=__import__('cells').data(m,s,t)
    state=x,y,[(R%m,L%m,e) for R,L,e in rows],None,None
    U=N*pow(t,-1,s)%s;V=N*pow(s,-1,t)%t
    K=(N-U*t-V*s)//(s*t)
    P=sum(R<=U for R,L,b in rows)-1;Q=sum(L<t-V for R,L,b in rows)-1
    got=evaluate(m,state,U%m,V%m,K,P,Q)
    assert got==yy*f*value,(p,q,r,y,swap,got,value)
    print(p,q,r,s,t,w,N,got,flush=True)
if __name__=='__main__':
 for triple in [(3,5,7),(3,5,11),(3,5,13),(3,5,17),(3,7,11),(3,11,17),(5,7,11),(5,19,23)]:
    for y in (1,-1):
        for sw,rv in product((False,True),repeat=2):check(*triple,y,sw,rv)
