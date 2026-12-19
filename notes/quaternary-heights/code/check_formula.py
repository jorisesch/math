# Validate: a_{pqrs}(n) = sum_e f_e sum_{k=0}^{floor(A_e/s)} g((A_e - s k) mod pq) * sum_{t<=k} f_t g((B_e + r(k-t)) mod pq)
# with n - e = r A_e + s B_e, 0 <= B_e < r.
import sys
from sympy import cyclotomic_poly, Symbol, Poly
x=Symbol('x')
def coeffs(n):
    c=Poly(cyclotomic_poly(n,x),x).all_coeffs()[::-1]; return c
def run(p,q,r,s):
    P=p*q; f=coeffs(P); f=f+[0]*(P-len(f))
    g=[0]*(P+1)
    for i in range(p):
        g[i]+=1; g[i+q]-=1
    sinv=pow(s,-1,r)
    phi=coeffs(p*q*r*s)
    bad=0
    for n in range(len(phi)):
        tot=0
        for e in range(P):
            if f[e]==0: continue
            B=((n-e)*sinv)%r; A=(n-e-s*B)//r
            if A<0: continue
            sub=0
            for k in range(A//s+1):
                H=sum(f[t]*g[(B+r*(k-t))%P] for t in range(min(k,P-1)+1))
                sub+=g[(A-s*k)%P]*H
            tot+=f[e]*sub
        if tot!=phi[n]: bad+=1
    print(p,q,r,s,'coeffs',len(phi),'bad',bad)
for t in [(3,5,7,11),(3,5,11,13),(3,5,17,23),(3,7,11,13),(5,7,11,13),(3,5,31,929),(3,5,13,11),(3,5,23,7),(3,7,13,11),(5,7,23,13)]:
    run(*t)
