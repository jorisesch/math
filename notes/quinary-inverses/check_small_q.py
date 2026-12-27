"""Windows for the variable inverse steps below q = dp/2.

For primes p < q with q mod p not +-1, 2q < dp and 2 <= d <= p-2, look for a class rho mod d,
a top k and a cut b' (k - dp <= b' < min(k, d(q-p))) with |Sigma(k) - Sigma(b')| >= 2, where
Sigma is the prefix sum of the coefficients of Phi_pq along the class. Such a window gives
|U| = 2 in the sampled sum with y = b' + d p < d q (Lean: InvVar.not_flat_of_short), so with
r > dq it rules out flat Phi_pqrst for dt = +-1 mod pqrs.

Usage: python3 check_small_q.py P0 P   (primes P0 <= p < P)
Run 2026-12-27: 5 <= p < 44, 9,851 triples (p, q, d), no triple without a window;
largest top k used is 0.909 dq.
"""
import sys
from sympy import primerange
def phipq(p,q,N):
    S=bytearray(N+1)
    for c in range(0,N//q+1):
        for a in range(0,(N-c*q)//p+1):
            S[a*p+c*q]=1
    return [S[i]-(S[i-1] if i>0 else 0) for i in range(N)]
def witness(p,q,d):
    N=d*q; f=phipq(p,q,N)
    lim=d*(q-p)  # b' < lim
    best=None
    for rho in range(d):
        # prefix sums over class, Sig[m] = sum f(rho + d*i) for i<=m ; Sig(-1)=0
        idx=list(range(rho,N,d))
        Sig=[];s=0
        for i in idx:
            s+=f[i]; Sig.append(s)
        # candidate b' values: -1 (value 0, allowed if k-dp<0) or class elements m with idx[m] < lim
        for mk,k in enumerate(idx):
            # b' range: k-d*p <= b' <= k-d, b' < lim
            lo=k-d*p
            vals=[]
            if lo<0: vals.append(0)
            # class elements b'=idx[m] with lo<=idx[m]<=k-d and idx[m]<lim
            for m in range(max(0,mk-p),mk):
                b=idx[m]
                if b>=lo and b<lim: vals.append(Sig[m])
            for v in vals:
                if abs(Sig[mk]-v)>=2:
                    if best is None or k<best: best=k
                    break
            if best is not None and k>=best: break
    return best
P0=int(sys.argv[1]);P=int(sys.argv[2]); tot=0; miss=[]; worst=0
for p in primerange(P0,P):
    for d in range(2,p-1):
        for q in primerange(p+1,(d*p+1)//2):
            if q%p in (1,p-1) or 2*q>=d*p: continue
            tot+=1
            k=witness(p,q,d)
            if k is None: miss.append((p,q,d))
            else: worst=max(worst,k/(d*q))
print(P0,P,"triples",tot,"missing",len(miss),miss[:20],"worst k/(dq)",round(worst,3))
