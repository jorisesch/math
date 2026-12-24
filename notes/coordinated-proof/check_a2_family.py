"""Exact bound for ALL four-prime coefficients in the reciprocal family.
Only p,q and rho = r modulo pq enter this verification.
Python 3, with no external dependencies.
"""
from math import gcd, isqrt

def prime(t):
    return t >= 2 and all(t % j for j in range(2,isqrt(t)+1))

def binary(p,q):
    n = p*q
    g = (p-1)*(q-1)
    B = [0]*n
    for j in range(p):
        for k in range(q*j,n,p):
            B[k] = 1
    b = [B[i] - (B[i-1] if i else 0) for i in range(g+1)]
    h = [int(z<p)-int(q<=z<q+p) for z in range(n)]
    F = []
    last = [0]*n
    for i,x in enumerate(b):
        last = [v+x*h[(z-i)%n] for z,v in enumerate(last)]
        F.append(last)
    if any(last) or any(abs(z)>1 for row in F for z in row):
        raise ArithmeticError("Unexpected binary prefix")
    F.append([0]*n) # F[-1]
    return b,h,F

def bound(p,q,rho):
    n=p*q
    if not (prime(p) and prime(q) and 5<=p<q and gcd(rho,n)==1):
        raise ValueError("base")
    b,h,F=binary(p,q)
    g=len(b)-1
    # For a given L and B allow every I from 0 to g independently.
    # Only its two extreme F_I(B) values on either side of L are needed.
    # At L=-1 the lower case is empty.
    sides=[]
    for L in range(-1,g):
        row=[]
        for B in range(n):
            upper=[F[I][B] for I in range(max(L,0),g+1)]
            lower=[F[I][B] for I in range(L)]
            row.append(((min(upper),max(upper)), (min(lower),max(lower)) if lower else ()))
        sides.append(row)
    result=1
    # h[T-J]=0 gives a product bounded by 1. Otherwise retain all
    # distinct possible triples of signs. No restriction on T is used.
    for J in range(g+1):
        signs={(h[(T-J)%n],F[J][T],F[J-1][T]) for T in range(n) if h[(T-J)%n]}
        for L in range(-1,g):
            for B in range(n):
                before=sum(b[i]*F[L][(B+(J-i)*rho)%n] for i in range(J))
                full=before+b[J]*F[L][B]
                upper,lower=sides[L+1][B]
                for sign,u,v in signs:
                    for z in upper:
                        result=max(result,abs(u*z-sign*full))
                    for z in lower:
                        result=max(result,abs(v*z-sign*before))
    return result

if __name__=='__main__':
    for p,q in ((5,19),(7,13)):
        for rho in (1,-1):
            height=bound(p,q,rho)
            print("p,q,rho =",p,q,rho,"upper bound",height,flush=True)
            if height!=2: raise ArithmeticError("unexpected upper bound")
