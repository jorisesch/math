"""Exact checks of contact.tex. Python 3.9+, no dependencies. Run without -O."""
from itertools import combinations
from math import gcd, prod
from check_paired import prime, exact_coefficients


def first_in_class(low, residue, modulus):
    n = low + (residue-low) % modulus
    while not prime(n):
        n += modulus
    return n


def triple(P):
    m = prod(P)
    a = exact_coefficients(P)
    h = [1]
    coeff = [(i, x) for i, x in enumerate(a) if i and x]
    for j in range(1, m):
        h.append(-sum(x * h[j-i] for i, x in coeff if i <= j))
    assert all(x == 0 for x in h[m-len(a)+2:])
    return a, h


def gaps(P, h):
    p, q, r = P
    m = p*q*r
    for u in range(p):
        line = h[u::p]
        assert min(line) < 0 < max(line) and sum(line) == 0
    if r < p+q:
        return {}
    offset = int(q == 2*p-1)
    sign = 1 - 2*offset
    starts = [offset+p*k for k in range(3)]
    assert all(h[i] == sign for i in starts)
    result = {}
    width=m-(p-1)*(q-1)*(r-1)
    for u in range(1,p):
        for b in range((offset+u)%p,m,p):
            if h[b]*sign <= 0:
                continue
            j = next(i for i in starts if gcd(b-i,m) == 1)
            d = b-j
            if j >= d:
                if j == starts[1]:
                    assert offset == 0 and b == q
                    j,d = 0,q+p
                else:
                    assert j == starts[2] and b-offset == r == p+2*q
                    j,d = offset,r+p
            assert 0 <= j < d and j+d <= width and d%p == u
            assert gcd(d,m)==1 and h[j]*h[j+d] > 0
            result.setdefault(u,(j,d))
        assert u in result
    return result


def coefficient(P, s, t, a, h, N):
    """Independent expansion by the fourth-prime parent, with no gap filter."""
    m = prod(P)
    k = N//t
    result = 0
    for j in range(k+1):
        parent = sum(a[w]*h[(j-w*s)%m] for w in range(min(len(a),j//s+1)))
        block, pos = divmod((N-j*t)%(m*s),s)
        if pos < len(a):
            result += parent*h[block]*a[pos]
    return result


def lifts(P):
    p,q,r=P
    m=prod(P)
    a,h=triple(P)
    D=len(a)-1
    G=gaps(P,h)
    # Each of the p-1 target classes for t, keeping s unchanged.
    s=first_in_class((m-D)*D+1,1,m)
    for u in range(1,p):
        j,d=G[pow(u,-1,p)]
        t=first_in_class(s+1,pow(d,-1,m*s),m*s)
        assert t%p == u
        n=(d+j)*t
        f=coefficient(P,s,t,a,h,n)
        assert abs(f)>=2 and f == h[j]+h[(j+d)%m]
        if u==2:
            print("direct",P,"s,t",s,t,"j,d",j,d,"n,f",n,f)
    # Keep t = 2 (mod m) and prescribe each s (mod p).
    for u in range(1,p):
        i,l=G[-pow(u,-1,p)%p]
        s=first_in_class(m*D+2*p+1,-pow(l,-1,m),m)
        assert s%p==u
        a0=pow(m,-1,s)
        t0=a0+s*((2-a0)*pow(s,-1,m)%m)
        t=first_in_class(s+1,t0,m*s)
        L=(m*t-1)//s
        assert m*D+i*s//t<s and L%m == l%m and t%m==2
        n=i*s+m*t
        f=coefficient(P,s,t,a,h,n)
        assert abs(f)>=2 and f==h[i]+h[(i+L)%m]
        if u==2:
            print("reverse",P,"s,t",s,t,"i,L",i,L,"n,f",n,f)


def direct_expansion():
    P=(3,5,11)
    m=prod(P)
    a,h=triple(P)
    D=len(a)-1
    # A small instance of the general contact identity. Expand all five factors.
    s=first_in_class(D+2,0,1)
    t=first_in_class(s+1,1,s)
    L=(t-1)//s
    f=exact_coefficients(P+(s,t))
    count=0
    for i in range((s-D)*t//s+1):
        if D+i*s//t >= s:
            break
        count+=1
        assert f[i*s+t]==h[1]*h[i%m]+h[(i+L)%m]
    print("full expansion",P+(s,t),"degree",len(f)-1,"identities",count)


def rows():
    # Every row on a finite base. Form the permutation and cyclic product directly.
    P=(3,5,7)
    a,h=triple(P)
    m=len(h)
    s=53
    M=m*s
    b=exact_coefficients(P+(s,))
    H=[(j*s+i,x*y) for j,y in enumerate(h) if y for i,x in enumerate(a) if x]
    X=sum(map(abs,a))
    C=(len(a)-1)*X*max(map(abs,h))*(X+(len(a)-1)*X**2*max(map(abs,h)))*sum(map(abs,h))
    peaks=[]
    for d in (1,2,11):
        assert gcd(d,M)==1
        row=[0]*M
        peak=mass=0
        for k,c in enumerate(b):
            if c:
                for i,v in H:
                    j=(k+d*i)%M
                    mass-=abs(row[j])
                    row[j]+=c*v
                    mass+=abs(row[j])
            assert 0 <= mass <= C*d
            peak=max(peak,mass)
        assert not any(row)
        peaks.append(peak)
    print("cyclic row maxima",peaks,"for d = 1, 2, 11")


if __name__=='__main__':
    n=0
    for P in combinations([3,5,7,11,13,17,19,23],3):
        a,h=triple(P)
        n+=len(gaps(P,h))
    print("56 triples. Verified residue sections and",n,"unit gaps.")
    direct_expansion()
    rows()
    for P in ((3,5,11),(5,7,13),(5,7,71)):
        lifts(P)
