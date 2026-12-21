"""Residue class u at four primes: is some window sum sum_{j<=k} a_pq(y-u*j), k<p, equal to +-2?
Prints, for u = 2..12, the pairs p<q<60 (coprime to u) with no such window.
Run: python3 class_u_windows.py
"""
import numpy as np
from math import gcd
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def cyc_pq(p,q):
    a=np.zeros(p*q+1,dtype=np.int64); a[0]=1
    for d,e in ((p*q,1),(1,1),(p,-1),(q,-1)):
        if e==1: a[d:]-=a[:-d].copy()
        else:
            for t in range(d,len(a)): a[t]+=a[t-d]
    return a[:(p-1)*(q-1)+1]
P=[n for n in range(3,60) if isprime(n)]
for u in range(2,13):
    tot=0; fails=[]
    for p in P:
        for q in P:
            if q<=p or gcd(u,p*q)>1: continue
            A=cyc_pq(p,q); phi=len(A)-1; tot+=1
            L=phi+u*p+2
            W=np.zeros(L,dtype=np.int64); ok=False
            for k in range(p):
                off=u*k
                W[off:off+phi+1]+=A
                if np.abs(W).max()>=2: ok=True; break
            if not ok: fails.append((p,q))
    print('u=',u,'pairs',tot,'no witness with k<p:',len(fails),fails[:12])
