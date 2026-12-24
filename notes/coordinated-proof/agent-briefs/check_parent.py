"""Exact spot checks of the paper arguments, Python 3.9+, no packages.
Run python3 check_parent.py. The proof in parent-step.tex is independent of this file.
"""
from math import prod, isqrt, gcd
from itertools import combinations
from collections import Counter

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))

def series(P, n, inv=False):
    # Divisor product for Phi or its reciprocal, coefficients through n.
    a = [1] + [0]*n
    for k in range(len(P)+1):
        for subset in combinations(P, k):
            d = prod(subset)
            if (len(P)-k+int(inv)) % 2:
                for i in range(d,n+1):
                    a[i] += a[i-d]
            else:
                for i in range(n,d-1,-1):
                    a[i] -= a[i-d]
    return a

def check_blocks(P):
    p,q,r=P
    assert 5<=p<q<r and all(map(prime,P))
    a,b,c=p*q,p*r,q*r
    g=(p-1)*(q-1)
    E=(p+q-1)*r+g
    H=series(P,E,True)
    assert H[0]==1 and H[-1]==-1 and H==[-x for x in H[::-1]]
    # Sparse identity from independently expanded series.
    U=H[:]
    for d in P:
        U += [0]*d
        for n in range(len(U)-1,d-1,-1):
            U[n] -= U[n-d]
    V=[0]*(a+b+c+2)
    for k in range(5):
        for S in combinations((1,a,b,c),k):
            V[sum(S)]+=(-1)**k
    assert U==V
    assert any(H[g:g+r])
    assert 2*E-3*(a+b)>=6 and g+r<=b-1
    padded=H+[0]*(2*c)
    for k in range(E//3, c):
        assert k >= (a+b)//2+1 and k-2>=a+1
        for sign in (1,-1):
            assert any(padded[n+k]!=sign*H[n] for n in range(k-1)), (P,k,sign)
    return E

def count_examples(P):
    p,q,r=P
    D=(p-1)*(q-1)*(r-1)
    g=(p-1)*(q-1)
    E=p*q*r-D
    H=series(P,E,True)
    A=series(P,D)
    I=[i for i,x in enumerate(A) if x]
    J=[j for j,x in enumerate(H) if x]
    bound=2*p*(2*pow(p,-1,q)*pow(q,-1,p)-1)*D
    assert len(J)*D<=bound
    old=min(2*D*E,6*D*g*(p+q-1),24*D*g*(p-1))
    print(P, 'I,J',len(I),len(J),'old',old,'support',min(E*len(I),D*len(J)),'binary',bound)
    return D,E,I,J

def gap_examples():
    # Arbitrary supports, including endpoints coinciding modulo v at
    # thresholds. Verify the chosen pair is unique in the entire product.
    count=0
    for D in range(1,6):
        for E in range(1,6):
            for di in range(1<<(D-1)):
                I=[0,D]+[h for h in range(1,D) if di>>(h-1)&1]
                for dj in range(1<<(E-1)):
                    J=[0,E]+[h for h in range(1,E) if dj>>(h-1)&1]
                    for v in (D*len(J)+1,E*len(I)+1):
                        for u in range(1,v):
                            if gcd(u,v)!=1:continue
                            cnt=Counter((i+u*j)%v for i in I for j in J)
                            if v>D*len(J) and v>E:
                                L=sorted(u*j%v for j in J)
                                assert any((x-L[h-1])%v>D and cnt[x]==1 for h,x in enumerate(L))
                                count+=1
                            if v>E*len(I) and v>D:
                                L=sorted(pow(u,-1,v)*i%v for i in I)
                                assert any((x-L[h-1])%v>E and cnt[u*x%v]==1 for h,x in enumerate(L))
                                count+=1
    print('directed gap certificates',count)

def child_check():
    # Exact extraction in the three-entry interval. No child is expanded in full.
    P=(5,7,71,1697)
    p,q,r,s=P
    t=480287
    M=prod(P)
    L=M-prod(x-1 for x in P)
    assert all(map(prime,P+(t,))) and 2*t<=L<3*t
    k=71421
    A=series(P,k)
    H=series(P,L,True)
    assert A[k]==-3
    # Find one occupied singleton and check the two child coefficients
    # directly by the quotient Phi_M(X^t)/Phi_M(X).
    def child(n):
        return sum(A[j]*H[z] for j in range(n//t+1) if (z:=(n-j*t)%M)<=L)
    for e in range(t):
        if H[e] and not H[e+t] and (e+2*t>L or not H[e+2*t]):
            N=e+k*t
            f,prev=child(N),child(N-M)
            assert f-prev==H[e]*A[k] and max(abs(f),abs(prev))>=2
            print('three-entry example',P+(t,),'e',e,'k',k,'N',N,'f_N',f,'f_(N-M)',prev)
            break
    else:
        raise AssertionError('expected an explicit singleton here')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    # Includes close primes, r = g-1, and separated binary blocks.
    for P in [(5,7,11),(5,7,17),(5,7,23),(5,7,29),(5,7,71),(5,11,13),(7,11,13),
              (11,13,17),(7,13,71),(11,19,37),(13,17,19),(17,19,23)]:
        check_blocks(P)
    print('block and sparse identities OK')
    for P in [(5,7,71),(5,19,7411)]:
        count_examples(P)
    gap_examples()
    child_check()
