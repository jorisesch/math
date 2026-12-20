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
# sanity: Phi_105 has coefficient -2 at 7 (m=15, s=7) and 3*5*71*1039 at 157039 is 10 up to sign
print('sanity', coeff(3,5,7,11,0), coeff(3,5,71,1039,157039))
import sys
rows=[(3,11,109,8867,7742206,22),(3,13,2237,85853,2118255566,26),(3,17,2719,16183,637499657,-34),
      (3,19,2659,682327,30869888690,38),(5,7,743,26731,237912605,-44)]
def isprime(x): return x>1 and all(x%d for d in range(2,int(x**.5)+1))
for p,q,r,s,n,v in rows:
    assert all(map(isprime,(p,q,r,s))) and p<q<r<s
    c=coeff(p,q,r,s,n)
    print((p,q,r,s,n), 'claimed',v,'computed',c, 'OK' if c==v else 'MISMATCH', 'degree ok' if n<=(p-1)*(q-1)*(r-1)*(s-1) else 'n>deg')
