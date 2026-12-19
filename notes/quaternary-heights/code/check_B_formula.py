from sympy import cyclotomic_poly, symbols, Poly
x=symbols('x')
def coeffs(n,N):
    c=Poly(cyclotomic_poly(n,x),x).all_coeffs()[::-1]; return (c+[0]*N)[:N]
for (p,q,r,s) in [(3,5,7,11),(3,5,7,13),(3,7,11,13),(5,7,11,13)]:
    n=p*q*r*s; N=(p-1)*(q-1)*(r-1)*(s-1)+1
    a=coeffs(n,N)
    B=a[:]
    for i in range(N-1,r-1,-1): B[i]-=B[i-r]
    for i in range(p*r,N): B[i]+=B[i-p*r]
    f=coeffs(p*q,p*q); P=p*q; m=P*r
    def psi(j):
        j%=P; return 1 if j<p else (-1 if q<=j<q+p else 0)
    def inS(V):
        if V<0: return False
        w=(V*pow(m,-1,s))%s; return V>=m*w
    sinv=pow(s,-1,P)
    ok=True
    for t in range(N):
        tot=0
        for d in (0,1):
            for e in range(P):
                if not f[e]: continue
                for e2 in range(P):
                    if not f[e2]: continue
                    V=t-e-r*s*e2-r*q*d
                    if inS(V): tot+=(-1)**d*f[e]*f[e2]*psi(sinv*(t-e-r*q*d)-r*e2)
        if tot!=B[t]: ok=False; print('mismatch',p,q,r,s,t,tot,B[t]); break
    print(p,q,r,s,'ok' if ok else 'FAIL')
