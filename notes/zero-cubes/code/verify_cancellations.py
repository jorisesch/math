"""Reproduce the two-window checks in cancellations.tex, with Python 3.9+.

No external modules. All polynomial values in the main tests come from
the ordinary divisor product. A separate test uses compressed block sums.
"""
from itertools import combinations
from math import gcd, isqrt, prod
from collections import Counter


def primes(lo, hi):
    return [n for n in range(max(3,lo)|1,hi,2)
            if all(n%i for i in range(3,isqrt(n)+1,2))]


def series(ps,n):
    a = [1]+[0]*n
    for k in range(len(ps)+1):
        for sub in combinations(ps,k):
            j = prod(sub)
            if (len(ps)-k)%2:
                for i in range(j,n+1):
                    a[i] += a[i-j]
            else:
                for i in range(n,j-1,-1):
                    a[i] -= a[i-j]
    return a


def norm(x,P):
    return min(x%P,(-x)%P)


def sign(p,q,r):
    P = p*q
    L = p*r%P
    if min(norm(x,P) for x in (r,L-r,L+r)) < p or norm(L,P) < 2*p:
        return 0
    for e in (1,-1):
        if norm(L-e*q,P) < p:
            continue
        A = hull(p,P,centers(p,q,r,e))
        if not any(gcd(t,P)==1 and (L-t)%P in A for t in A):
            return e
    raise AssertionError((p,q,r))


def hull(p,P,C):
    return {(a+i)%P for a in C for b in C if (b-a)%P<=p
            for i in range((b-a)%P+1)}



def centers(p,q,r,e):
    P = p*q
    return [i%P for i in (0,p*r,p*r-e*q-r,e*q-r)]


def no_lower(p,q,r):
    P = p*q
    L = p*r
    C = centers(p,q,r,1)
    return (min(norm(x,P) for x in (r,L-r,L+r,L-q,2*r,L+2*r-2*q,L-2*r-2*q,(p*p-p-1)*r)) >= p
            and all(norm(x-y,P)>p for x,y in combinations(C,2)))


def covers(p,P,C):
    """Direct intersection over every position in the block."""
    possibles = {c%P for c in C}
    for i in range(1,p):
        possibles.update((c+i)%P for c in C)
    return {t for t in possibles if all(any((c+j-t)%P < p for c in C) for j in range(p))}


def residue_test():
    tally = Counter()
    for p,q in combinations(primes(5,44),2):
        P = p*q
        clean = wide = 0
        for R in range(1,P):
            if gcd(R,P)!=1:
                continue
            tally['units'] += 1
            L = p*R%P
            e = sign(p,q,R)
            if e:
                clean += 1
                C = centers(p,q,R,e)
                assert norm(L-e*q,P) >= p
                A = covers(p,P,C)
                assert not any(gcd(t,P)==1 and (L-t)%P in A for t in A)
                for eps in (1,-1):
                    S = L-eps*q
                    H = hull(p,P,centers(p,q,R,eps))
                    if any(gcd(x,P)==1 and (L-x)%P in H for x in H):
                        assert ((q==p+2 and (R-2*eps)%p==0)
                                or (norm(2*R,P)<=p and
                                    (norm(2*S,P)<=2*p or norm(L-2*eps*q,P)<=p)))

            if no_lower(p,q,R):
                wide += 1
                C = centers(p,q,R,1)
                assert covers(p,P,C)==set(C)
                for T in C[2:]:
                    assert all(norm(T+c-L,P)>=p for c in C)
        assert clean >= max(1,(p-1)*(q-9))
        assert wide >= (p-1)*(q-1)-28*p
        tally['pairs'] += 1
        tally['first theorem'] += clean
        tally['no lower bound'] += wide
    print('Residue checks',dict(tally))


def direct_tests():
    tally = Counter()
    examples = {}
    for p,q in [(5,7),(5,11),(5,13),(7,11),(7,13),(7,17),(11,13),(11,17),(11,19)]:
        P = p*q
        for r in primes(p+q+1,350):
            for mode in ('first','second'):
                e = sign(p,q,r) if mode=='first' else int(no_lower(p,q,r))
                if not e:
                    continue
                b = p*r+(q if e==-1 else 0)
                h = b+r+p-1
                for s in range((p*r-e*q)%P,p*r-q+1,P):
                    if s<=r or not primes(s,s+1):
                        continue
                    if mode=='first' and (s<r+q+p or p*s<p*r+r+q+p):
                        continue
                    # Pick a late prime, an early one and potential cancellations.
                    cand = primes(s+1,b+p)
                    C = centers(p,q,r,e)
                    t0 = next((t for t in cand if t%P in C),None)
                    t1 = next((t for t in cand if any((t-c)%P<p for c in C)),None)
                    ts = {t0,t1,cand[0] if cand else None,primes(h+1,2*h)[0]}
                    for t in sorted(v for v in ts if v):
                        ps = (p,q,r,s,t)
                        # Above h the omitted factors have constant term one.
                        f = series(ps,h)
                        a = max(e*i for i in f[b:b+p])
                        z = max(-e*i for i in f[b+r:b+r+p])
                        assert max(a,z)>=2,(ps,e,a,z)
                        label = (mode,'second window needed' if a<2 else 'first window')
                        examples.setdefault(label,(ps,e,a,z))
                        tally[label] += 1
                        if mode=='second' and p*s<=h:
                            tally['ps enters'] += 1
                    break
    print('Exact polynomial comparisons',dict(tally))
    for label,ex in examples.items():
        print(label,ex)


def small_cases():
    rows = []
    for p in (5,7):
        for q in primes(p+2,4*p+1):
            P = p*q
            for c in range(1,p+1,2):
                R = (P-c)//2
                L = p*R%P
                if gcd(R,P)!=1 or not sign(p,q,R):
                    continue
                def possible(e):
                    return ((q==p+2 and (R-2*e)%p==0)
                            or norm(2*(L-e*q),P)<=2*p or norm(L-2*e*q,P)<=p)
                if possible(1) and possible(-1):
                    e = sign(p,q,R)
                    C = centers(p,q,R,e)
                    H = covers(p,P,C)
                    assert H & {(L-x)%P for x in H} == {0,L}
                    rows.append((p,q,R,L,e,C[2:]))
    print('Small-case table',rows)


def example():
    h = series((5,11,29,101,127),189)
    assert h[156:161]==[-1]*5 and h[185:190]==[1,1,2,2,2]
    ps = 5,7,47,53,103
    f = series(ps,312)
    a = series(ps[:3],312)
    assert max(map(abs,f[:312]))==1 and f[312]==-2
    assert max(map(abs,f[235:240]))==1
    r,s,t = ps[2:]
    for j in range(235,240):
        assert (a[j],-a[j-s],-a[j-t],a[j-s-t])==(1,1,0,-1)
        assert f[j]==1
    print(ps,'first non-flat coefficient at 312, value',f[312])


def later(ps, direct=False):
    p,q,r,s,t = ps
    P = p*q
    k = (r%P-1)//q
    assert 11<=p<q<r<s<t and 4<=k<=p-4
    assert (r%P,s%P,t%P)==(k*q+1,q+p,1)
    assert r+q+p<=p*(s-r)<p*(t-r)<=s-q-p
    assert q+r+s+t<=p*r and p*t+q+p<=min(2*p*r,q*r)
    # Interval expansion with at most one of pr, ps, pt.
    terms = [(sum(S),(-1)**m) for m in range(5) for S in combinations([q,r,s,t],m)]
    shifts = (0,p*r,p*s,p*t)
    def old(j):
        return sum(weight for a,weight in terms if a<=j and (j-a)%P<p)
    def value(j):
        return sum(old(j-d) for d in shifts)
    # At a first violation both the jump and the change over one
    # period are nonzero. Enumerate just the candidate intersections.
    starts = [a+d for a,_ in terms for d in shifts]
    cuts = {(a+b)%P for a in starts for b in (0,p)}
    B = {a+(v-a)%P for a in starts for v in cuts if (v-a)%P<p}
    assert all(abs(value(j))<=1 for j in B if j<p*s)
    v = next(i for i in (0,p-1) if (q-p*p+i)%P>=p)
    j = p*t+q+v
    assert value(j)<=-2
    if direct:
        f = series(ps,j)
        assert all(f[i]==value(i) for i in B if i<=j)
        assert max(map(abs,f[:p*s]))==1 and f[j]==value(j)
        print('Prime example',ps,'flat below',p*s,'later witness',j,f[j],
              'first large index',next(i for i,x in enumerate(f) if abs(x)>1))


def families():
    count = 0
    for p,q in combinations(primes(11,44),2):
        P = p*q
        for k in range(4,p-3):
            if gcd(k*q+1,P)!=1:
                continue
            # Synthetic shifts test the interval argument, not primality.
            r = 20*p*p*P+k*q+1
            s = r+(r+q+2*p-1)//p
            s += (q+p-s)%P
            t = s+(1-s)%P
            later((p,q,r,s,t))
            count += 1
    print('Synthetic interval checks',count)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    example()
    ps = (11,13,19813,21617,21737)
    assert all(primes(v,v+1)==[v] for v in ps)
    later(ps,True)
    small_cases()
    residue_test()
    direct_tests()
    families()
