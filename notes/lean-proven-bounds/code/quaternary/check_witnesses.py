from math import isqrt

# independent check of single coefficients of Phi_{pqrs} by the one-prime formula
def series(nums, dens, N):
    a=[0]*(N+1); a[0]=1
    for d in nums:
        for i in range(N, d-1, -1): a[i]-=a[i-d]
    for d in dens:
        for i in range(d, N+1): a[i]+=a[i-d]
    return a
def coeff(p,q,r,s,n):
    m=p*q*r; phi=(p-1)*(q-1)*(r-1)
    am=series([m,p,q,r],[1,p*q,p*r,q*r],phi)          # Phi_m
    psi=series([1,p*q,p*r,q*r],[p,q,r],m-1)           # (1-x^m)/Phi_m, degree m-phi < m
    assert all(v==0 for v in psi[m-phi+1:]), "psi not a polynomial of the expected degree"
    assert am[phi]==1 and am[0]==1
    tot=0
    for i in range(0, min(phi, n//s)+1):
        if am[i]: tot+=am[i]*psi[(n-s*i)%m]
    return tot
rows=[(3,11,109,8867,7742206,22),(3,13,2237,85853,2118255566,26),(3,17,2719,16183,637499657,-34),
      (3,19,2659,682327,30869888690,38),(5,7,743,26731,237912605,-44)]

def isprime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))


def check(p, q, r, s, n, expected):
    if not (all(map(isprime, (p,q,r,s))) and p < q < r < s):
        raise ValueError("Expected four increasing primes")
    if not 0 <= n <= (p-1)*(q-1)*(r-1)*(s-1):
        raise ValueError("Index outside polynomial")
    actual = coeff(p,q,r,s,n)
    if actual != expected:
        raise ArithmeticError((p,q,r,s,n,actual,expected))
    print((p,q,r,s,n), actual, "OK")


if __name__ == "__main__":
    for r, values in [(7, {-2,-1,0,1}), (17, {-1,0,1,2}), (43, {-2,-1,0,1})]:
        a = series([3,5,r], [1,15,3*r,5*r], 8*(r-1))
        if set(a) != values or (r == 7 and a[7] != -2):
            raise ArithmeticError(("Ternary sanity check failed", r))
    check(3,5,71,1039,157039,10)
    for row in rows:
        check(*row)
