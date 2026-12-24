"""Theorem 4B.1 check. Usage: check_min_rel.py p q r check COUNT TMAX (formula vs direct series),
or check_min_rel.py p q r cov SMIN TMAX (share of prime pairs with a +-2 from the formula)."""
import numpy as np, sys
from sympy import cyclotomic_poly, Poly, symbols, primerange, isprime
X=symbols('X')
def cyc(n): return np.array(Poly(cyclotomic_poly(n,X),X).all_coeffs()[::-1],dtype=np.int64)
def inv_series(a,L):
    g=np.zeros(L,dtype=np.int64); g[0]=1
    for n in range(1,L):
        k=min(n,len(a)-1); g[n]=-np.dot(a[1:k+1],g[n-1::-1][:k])
    return g
def mul(a,b,L): return np.convolve(a[:L],b[:L])[:L]
def expand(a,k,L):
    out=np.zeros(L,dtype=np.int64); idx=np.arange(len(a))*k; ok=idx<L; out[idx[ok]]=a[ok]; return out
p,q,r=map(int,sys.argv[1:4]); m=p*q*r; a=cyc(m); D=len(a)-1
G=inv_series(a,m+1)  # g_i periodic? g_i = [Y^i] 1/Phi_m, compute directly as needed
def g(i):
    global G
    if i>=len(G): G=inv_series(a,i+1)
    return G[i]
def minrel(s,t):
    for y in range(1,s):
        x=round(y*t/s)
        for xx in (x-1,x,x+1):
            if abs(xx*s-y*t)<=D: return xx,y,xx*s-y*t
def A(b): return a[b] if 0<=b<=D else 0
mode=sys.argv[4]
if mode=="check":
    import random
    ps=[P for P in primerange(2*D+1, int(sys.argv[6])) if m%P]
    for _ in range(int(sys.argv[5])):
        s,t=sorted(random.sample(ps,2))
        x,y,e=minrel(s,t); N=x*s+D+1
        if N>=s*t: continue
        L=N
        # direct: Phi_ms = Phi_m(X^s)/Phi_m(X) exactly (as series), Phi_mst = Phi_ms(X^t) * (1/Phi_ms)
        Pms=mul(expand(a,s,L),inv_series(a,L),L)
        Pmst=mul(expand(Pms,t,L),inv_series(Pms,L),L)
        bad=[b for b in range(D+1) if Pmst[x*s+b]!=g(x)*A(b)+g(y)*A(b+e)]
        print(s,t,(x,y,e),"mismatch" if bad else "ok")
else:
    # coverage: fraction of prime pairs 2D<s<t<cap with a +-2 from the formula
    lo,hi=int(sys.argv[5]),int(sys.argv[6]); ps=[P for P in primerange(max(lo,2*D+1),hi) if m%P]
    tot=hit=0; miss=[]
    for i,s in enumerate(ps):
        for t in ps[i+1:]:
            x,y,e=minrel(s,t)
            if x*s+D>=s*t: continue
            gx,gy=g(x),g(y); tot+=1
            v=max(abs(gx*A(b)+gy*A(b+e)) for b in range(D+1))
            if v>=2: hit+=1
            else: miss.append((s,t,x,y,e,gx,gy))
    print("pairs",tot,"witness",hit, f"{hit/tot:.3f}")
    import collections
    print(collections.Counter((gx,gy) for *_,gx,gy in miss).most_common(6))
