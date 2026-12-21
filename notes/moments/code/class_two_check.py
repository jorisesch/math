"""Check of the explicit coefficient +-2 of Phi_pqrs for s = 2 mod pqr (section "Four primes in
the class of 2"): the window sum for 17194 triples (p,q,r), and the coefficient of Phi_pqrs
itself for the triples with pqr < 4000.
Run: python3 class_two_check.py   (about a minute)
"""
import numpy as np
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def cyc(ps,L):
    # Phi_M mod x^(L+1) by product formula
    a=np.zeros(L+1,dtype=np.int64); a[0]=1; n=len(ps)
    mult=[];div=[]
    for msk in range(1<<n):
        d=1;b=0
        for j in range(n):
            if msk>>j&1: d*=ps[j]; b+=1
        (mult if (n-b)%2==0 else div).append(d)
    for d in mult:
        if d<=L: a[d:]-=a[:-d].copy()
    for d in div:
        for t in range(d,L+1): a[t]+=a[t-d]
    return a
def witness(p,q):
    rho=q%p
    if rho%2==0: return q, rho//2, 2
    if rho>=3: return q+p-rho, (p-rho)//2, 2
    return 2*q+1, (p+1)//2, -2
def inv_series(ps,L):
    # 1/Phi_M mod x^(L+1)
    a=np.zeros(L+1,dtype=np.int64); a[0]=1; n=len(ps)
    for msk in range(1<<n):
        d=1;b=0
        for j in range(n):
            if msk>>j&1: d*=ps[j]; b+=1
        if (n-b)%2==0:
            for t in range(d,L+1): a[t]+=a[t-d]
    for msk in range(1<<n):
        d=1;b=0
        for j in range(n):
            if msk>>j&1: d*=ps[j]; b+=1
        if (n-b)%2==1 and d<=L: a[d:]-=a[:-d].copy()
    return a
P=[n for n in range(3,400) if isprime(n)]
cnt=dir_=0
for p in P[:12]:
    for q in P:
        if q<=p or q>150: continue
        if p==3 and q%3==1: continue
        y,k,val=witness(p,q)
        for r in P:
            if r<=q or r<=y: continue
            A=cyc([p,q,r],p); h=inv_series([p,q,r],y)
            V=sum(int(A[j])*int(h[y-2*j]) for j in range(k+1))
            assert V==val,(p,q,r,V,val); cnt+=1
            M=p*q*r
            if M<4000:
                s_=2+M; N=s_*k+y-2*k
                assert cyc([p,q,r,s_],N)[N]==val; dir_+=1
print('walk-level ok',cnt,'direct ok',dir_)
