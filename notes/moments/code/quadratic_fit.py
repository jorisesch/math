"""usage (compile: gcc -O2 -o quadratic_wd quadratic_wd.c): quadratic_fit.py base mod deg N a b [rhos]  : is W_D(base*s, a*s+b)/12 a degree-deg polynomial in s on classes s mod mod?"""
import sys, math, subprocess
from fractions import Fraction as F
from multiprocessing import Pool
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def lag(xs,ys,x):
    s=F(0)
    for i,(xi,yi) in enumerate(zip(xs,ys)):
        t=F(yi)
        for j,xj in enumerate(xs):
            if j!=i: t*=F(x-xj,xi-xj)
        s+=t
    return s
def wd(M,u): return int(subprocess.run([__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'quadratic_wd'),str(M),str(u)],capture_output=True,text=True).stdout.split()[2])
def coeffs(xs,ys,deg):
    # power basis coefficients via solving
    import numpy as np
    out=[]; ys=[F(y) for y in ys]; xs=[F(x) for x in xs[:deg+1]]; ys=ys[:deg+1]
    # Newton -> monomial by repeated Lagrange evaluation at 0.. deg and finite differences
    vals=[lag(xs,ys,i) for i in range(deg+1)]
    c=[F(0)]*(deg+1); # solve Vandermonde exactly
    n=deg+1; Mx=[[F(i)**j for j in range(n)]+[vals[i]] for i in range(n)]
    for i in range(n):
        piv=Mx[i][i]
        for j in range(i,n+1): Mx[i][j]/=piv
        for r in range(n):
            if r!=i:
                f=Mx[r][i]
                for j in range(i,n+1): Mx[r][j]-=f*Mx[i][j]
    return [str(Mx[i][n]) for i in range(n)][::-1]
def job(x):
    base,mod,rho,deg,N,a,b,lo=x
    qs=[]; s=rho; tries=0
    while len(qs)<N and tries<2000:
        tries+=1
        if s>lo and isprime(s) and base%s and math.gcd(a*s+b,base*s)==1: qs.append(s)
        s+=mod
    if len(qs)<N: return None
    v=[wd(base*s,(a*s+b)%(base*s)) for s in qs]
    ok=all(lag(qs[:deg+1],v[:deg+1],s)==vv for s,vv in zip(qs[deg+1:],v[deg+1:]))
    return rho,ok,coeffs(qs,v,deg),qs,v
if __name__=="__main__":
    base,mod,deg,N,a,b=map(int,sys.argv[1:7]); import os; LO=int(os.environ.get("LO","0"))
    lo=max(p for p in range(2,base+1) if base%p==0 and isprime(p))
    rhos=list(map(int,sys.argv[7].split(','))) if len(sys.argv)>7 else [r for r in range(mod) if math.gcd(r,mod)==1]
    with Pool(4) as P:
        for o in P.map(job,[(base,mod,r,deg,N,a,b,max(lo,abs(b),LO)) for r in rhos]):
            if o: print(*o,flush=True)
