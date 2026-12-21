"""Counts of necessary adverse events. Each r represents a congruence class."""
from functools import lru_cache

from math import gcd, isqrt
def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))
def series(P,N,inverse=False):
    # For binary prefixes use an auxiliary third index beyond the truncation.
    p,q,r=P
    L=[1,p*q,p*r,q*r]
    R=[p,q,r,p*q*r]
    if inverse:L,R=R,L
    z=[1]+[0]*(N-1)
    for k in L:
        for i in range(k,N):z[i]+=z[i-k]
    for k in R:
        for i in range(N-1,k-1,-1):z[i]-=z[i-k]
    return z

def base(p,q,r):
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    a=series((p,q,r),D+1)
    h=series((p,q,r),m,True)
    return a,h

@lru_cache(None)
def block(p,q,k):
    g=(p-1)*(q-1)
    H=series((p,q,g+k+1),g+k+1,True)
    out=[]
    for i in range(g+k+1):
        for j in range(g+k+1):
            z=sum(H[i-a]*H[j-b] for a in range(min(i,k)+1)
                  for b in range(min(j,k-a)+1) if k-a-b<p)
            if z: out.append((i,j,z))
    return out

def classes(p,q,r,x,y,K,I0,J0):
    m=p*q*r
    A,H=base(p,q,r);D=len(A)-1;E=m-D
    I=E-I0 if x==1 else I0
    J=E-J0 if y==1 else J0
    C={k:1 for k in range(p)}|{q+k:-1 for k in range(p)}
    z0=next(v for a,b,v in block(p,q,K) if (a,b)==(I0%r,J0%r))*C[I0//r]*C[J0//r]
    assert abs(z0)>=2 and r>(p-1)*(q-1)+K
    counts=[0,0,0]
    bad=[]
    for alpha,beta in [(1,0),(0,0),(1,1)]:
        k=K-alpha+beta
        for c in C:
            for d in C:
                e0=c*r+d*r-I0-J0+alpha-beta
                for i,j,z in block(p,q,k):
                    e=(x*y*(e0+i+j))%m
                    if e==0 or e>D or A[e]*C[c]*C[d]*z*z0>=0:continue
                    l=(x*(c*r+i-I0+alpha))%m
                    if alpha==0 and not 1<=l<=I:continue
                    if beta==1 and not 1<=(x-l)%m<=J:continue
                    counts[1-alpha+2*beta]+=1
                    bad.append((e,l,alpha,beta))
    return counts,bad

for eps in [1,-1]:
    r=next(95*k+eps for k in range(2,100,2) if 95*k+eps>=191 and prime(95*k+eps))
    for x,y,a,b in [(-1,-1,23,4),(-1,1,0,19),(1,-1,19,0),(1,1,23,4)]:
        (main,left,right),_=classes(5,19,r,x,y,4,38+a*r,38+b*r)
        print(eps,r,x,y,a,b,main,left,right,2*main+left+right)

# K=1 for the large example. Construct H from the disjoint binary blocks.
r = 133571
m = 95*r
s = 8*m-1
P = series((5, 19, 73), 73, True)
H = {b*r+i: sign*v for b, sign in [(j, 1) for j in range(5)] +
     [(j, -1) for j in range(19, 24)] for i, v in enumerate(P) if v}
U = {(i+k) % m for i in H for k in range(3)}
Y = {(j-i) % m for i in H for j in H if H[i] == H[j] and gcd(j-i, m) == 1}
assert len(Y) == 1482 and not Y.intersection({1, m-1})
assert len(U) == 690 and len(H) == 310
bound = len(U)*3*len(H)*((s-2)//m+1)
assert bound*10000 < 506*(s-1)
print('K=1:', len(Y), 'additional residues, at most', bound, 'classes per residue')
