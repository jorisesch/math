"""Case III: share of residues tau = t mod s with no lone place of Phi_m(X) psi_m(X^t) mod s.
Usage: python3 check_case3_lone.py p q r c1 c2 ...  (s = next prime after c*pqr)."""
import numpy as np, sys
from sympy import cyclotomic_poly, Poly, symbols, primerange, totient, nextprime
X=symbols('X')
def cyc(n):
    return np.array(Poly(cyclotomic_poly(n,X),X).all_coeffs()[::-1],dtype=np.int64)
def supp(m):
    a=cyc(m); D=len(a)-1
    # psi = (X^m-1)/Phi_m
    num=np.zeros(m+1,dtype=np.int64); num[0]=-1; num[m]=1
    q=np.polydiv(num[::-1].astype(float),a[::-1].astype(float))[0][::-1]
    psi=np.rint(q).astype(np.int64)
    return np.nonzero(a)[0], np.nonzero(psi)[0], D, len(psi)-1
p,q,r=map(int,sys.argv[1:4]); m=p*q*r
I,J,D,E=supp(m)
print("m",m,"D",D,"E",E,"|suppPhi|",len(I),"|suppPsi|",len(J),"|S|",len(I)*len(J))
for c in map(float,sys.argv[4:]):
    s=int(nextprime(int(c*m)))
    fails=0; tot=0
    rng=np.random.default_rng(1); taus=range(1,s) if s<20000 else rng.integers(1,s,300)
    for tau in taus:
        vals=(I[:,None]+J[None,:]*tau)%s
        cnt=np.bincount(vals.ravel(),minlength=s)
        tot+=1
        if not (cnt==1).any(): fails+=1
    print(f"s={s} ({s/m:.1f}m) failing tau: {fails}/{tot}", flush=True)
