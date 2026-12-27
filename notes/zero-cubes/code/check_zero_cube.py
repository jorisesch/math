"""Exact checks for the eight-index criterion. Python 3.9+, standard library.
Run with assertions enabled. All polynomial indices are ordinary degrees.
"""
from itertools import combinations, product
from math import prod
from collections import Counter

BITS = list(product((0, 1), repeat=3))


def series(ps, limit):
    """Cyclotomic divisor product truncated after degree limit."""
    f = [1] + [0]*limit
    for size in range(len(ps)+1):
        for sub in combinations(ps, size):
            d = prod(sub)
            if (len(ps)-size) % 2:
                for k in range(d, limit+1):
                    f[k] += f[k-d]
            else:
                for k in range(limit, d-1, -1):
                    f[k] -= f[k-d]
    return f


def score(v):
    sums = [sum((1-2*b[i])*a for a,b in zip(v,BITS)) for i in range(3)]
    return v.count(0)+sum(map(abs, sums))


def witness(ps, n, f):
    """Return (case, three signed steps) at the first large coefficient n."""
    p,q,r,s,t = ps
    D = prod(a-1 for a in ps)
    assert 2*n <= D and abs(f[n]) >= 2 and max(map(abs,f[:n])) == 1
    return select(ps,n,f)


def select(ps,n,f):
    p,q,r,s,t = ps
    D = prod(a-1 for a in ps)
    sig = 1 if f[n] > 0 else -1

    def face(label, base, u, v):
        return label, (-u, -v, -(n-base-u-v))

    if r < p+q:
        assert n == r and f[n] == -2
        u = 2 if r-p == p-1 else 1
        return face('close', 0, u, p-u)
    h = next((j for j in (1,2) if sig*f[n-j] >= 0), None)
    # A zero qualifies for either argument. Prefer reflection if both allow it.
    if max(sig*f[n-1], sig*f[n-2]) <= 0:
        x = p+1 if sig == 1 else p+2
        return 'reflection', (x-n, -1, D+2-x-n)
    b = 0 if sig == -1 else q
    if sig*f[n-p] <= 0:
        return face('split', b, h, p-h)
    if sig == -1 or f[q+p+h] >= 0 or f[n-p-h] <= 0:
        return face('long', b, h, p)
    assert r == q+p+1
    return face('second block', q+p+1-2*h, h, p+h)


def check_cube(ps, n, f, name, steps, full=False):
    D = prod(a-1 for a in ps)
    idx = [n+sum(a*b for a,b in zip(steps,bits)) for bits in BITS]
    assert len(set(idx)) == 8 and 0 <= min(idx) and max(idx) <= D, (ps,n,name,idx)
    coeff = [f[i if full else min(i,D-i)] for i in idx]
    sig = 1 if f[n] > 0 else -1
    raw = coeff.count(0)+sum(sig*(3-2*sum(bits))*v for bits,v in zip(BITS,coeff))
    assert 3*abs(f[n])+7 <= raw <= score(coeff), (ps,n,name,idx,coeff,raw)
    return idx,coeff,score(coeff)


def prefix(ps):
    """Return the exact first violation below pr, or None if there is none.
    The evaluator does not allocate or scan a list of length pr.
    """
    p,q,r,s,t = ps
    P = p*q
    assert P < p*r
    terms = [(sum(S), (-1)**k) for k in range(5)
             for S in combinations((q,r,s,t),k)]

    def value(n):
        assert 0 <= n < p*r
        return sum(sgn for a,sgn in terms if a <= n and (n-a)%P < p)

    events = {(a+h)%P for a,_ in terms for h in (0,p)}
    candidates = sorted({a+(j-a)%P for a,_ in terms for j in events
                         if (j-a)%P < p and a+(j-a)%P < p*r})
    assert len(candidates) <= 512
    for n in candidates:
        if abs(value(n)) >= 2:
            # Only a constant number of additional evaluations for the cube.
            class Values:
                def __getitem__(self, index):
                    return value(index)
            label,steps = select(ps,n,Values())
            idx,coeff,total = check_cube(ps,n,Values(),label,steps)
            return n,idx,coeff,total
    return None



def second_prefix(ps):
    """First violation below min(ps,qr) via two nonnegative summands."""
    p,q,r,s,t = ps
    cap = min(p*s,q*r)
    inv = pow(r,-1,q)
    terms = [(sum(S), (-1)**k) for k in range(5)
             for S in combinations((q,r,s,t),k)]

    def coords(u):
        B = u*inv % q
        return (u-B*r)//q,B

    first = None
    for y in {a%p for a,_ in terms}:
        lattice = [(*coords((a-y+p-1)//p),eps) for a,eps in terms]
        for b in {B for _,B,_ in lattice}:
            events = Counter()
            for A,B,eps in lattice:
                events[A+r*(b<B)] += eps
            val = 0
            for a in sorted(events):
                val += events[a]
                if abs(val) >= 2:
                    j = p*(a*q+b*r)+y
                    assert 0 <= j
                    if j < cap and (first is None or j < first):
                        first = j
                    break
    return first


def classes(p,q,R):
    """Mod pq class of s -> (sign of forced coefficient, v, i)."""
    P = p*q
    L = (p*R)%P
    I = range(p)
    V = [v for v in I if (L+v-R)%P >= p]
    W = [i for i in I if (i-R)%P >= p]
    assert V and W
    assert R in (1,P-1) or len(V)==p or len(W)==p
    out = {}
    for v in V:
        for i in W:
            for sig in (1,-1):
                if sig == 1 and (L+v-q)%P < p and (L+v-q-R)%P >= p:
                    continue
                if sig == -1 and (L+v+q)%P < p and (L+v+q-R)%P >= p:
                    continue
                u = (L+v-sig*q-i)%P
                if u%p and u%q:
                    out.setdefault(u,(sig,v,i))
    assert len(out) >= max(1,p-3), (p,q,R,out)
    return out


def class_tests():
    # Check the cyclic argument independently of the sizes of r,s,t.
    from math import gcd
    primes = [3,5,7,11,13,17,19,23,29,31]
    residues = count = 0
    for p,q in combinations(primes,2):
        P = p*q
        for R in range(1,P):
            if gcd(R,P) != 1:
                continue
            residues += 1
            out = classes(p,q,R)
            L = (p*R)%P

            def G(x):
                return sum(w for a,w in [(0,1),(q,-1),(R,-1),(q+R,1)]
                           if (x-a)%P < p)

            for u,(sig,v,i) in out.items():
                x = L+v+(q if sig < 0 else 0)
                assert gcd(u,P)==1 and sig*G(x) >= 0 and sig*G(x-u) <= -1
                count += 1
    print('Modular checks: ordered triples of p,q,R',residues,'classes of s',count)

    # Verify actual coefficients by divisor product, including t below pr.
    primes = [i for i in range(3,801,2) if all(i%d for d in range(3,int(i**0.5)+1,2))]
    checked = Counter()
    for p,q in [(3,5),(3,7),(5,7),(5,11),(7,11),(7,13),(11,13)]:
        P = p*q
        for r in primes:
            if r <= q+p or r>101:
                continue
            out = classes(p,q,r%P)
            for s in primes:
                if not (r<s<=p*r-q and p*r+q+p<=p*s and s%P in out):
                    continue
                sig,v,i = out[s%P]
                n = p*r+v+(q if sig < 0 else 0)
                excluded = (0,q+r,s+q,s+r) if sig==1 else (q,r,s,s+q+r)
                for early in (True,False):
                    t = next((t for t in primes if t>s and (t<=n)==early
                              and (not early or all((n-t-a)%P>=p for a in excluded))),None)
                    if t is None:
                        continue
                    ps = p,q,r,s,t
                    f = series(ps,n)
                    assert 2 <= sig*f[n],(ps,n,sig,v,i,f[n])
                    k = next(i for i,v0 in enumerate(f) if abs(v0)>=2)
                    assert second_prefix(ps)==k
                    check_cube(ps,k,f,*witness(ps,k,f))
                    checked[sig,early] += 1
    assert len(checked)==4
    print('Two-block polynomial tests by (sign, t <= n)',dict(checked))


def tests():
    assert max(map(score,product_list())) == 12
    print('All 6561 flat arrays pass. Maximum integer score 12.')
    tally = Counter()
    hits = hits2 = 0
    for ps in combinations([3,5,7,11,13,17,19,23,29,31],5):
        D = prod(v-1 for v in ps)
        full = D <= 60000
        f = series(ps,D if full else 3000)
        n = next(i for i,v in enumerate(f) if abs(v)>=2)
        z = prefix(ps)
        p,q,r,s,t = ps
        assert (z[0] if z else None) == (n if n < p*r else None)
        hits += int(z is not None)
        zz = second_prefix(ps)
        assert zz == (n if n < min(p*s,q*r) else None)
        hits2 += int(zz is not None)
        label,steps = witness(ps,n,f)
        res = check_cube(ps,n,f,label,steps,full)
        if not tally[label]:
            print('Example',label,ps,'n',n,'indices, values, score',res)
        tally[label] += 1
    print('Prefix comparison: hits',hits,'flat prefixes',sum(tally.values())-hits)
    for ps in [(5,7,89,229,233),(5,7,71,211,317),(5,19,191,108869,3948460871),
               (5,7,71,107,109),(5,7,71,139,157)]:
        n0 = prefix(ps)
        f = series(ps,ps[0]*ps[2]-1)
        assert next((i for i,v in enumerate(f) if abs(v)>=2),None)==(n0[0] if n0 else None)
        print('Below pr',ps,n0)
    ps = (5,7,71,139,157)
    f = series(ps,356)
    assert second_prefix(ps) == 356 and f[355:357] == [0,2]
    idx,values,T = check_cube(ps,356,f,*witness(ps,356,f))
    assert idx == [356,12,352,8,355,11,351,7] and T == 15
    print('At pr and pr+1',f[-2:],'cube',idx,values,T)
    print('Below min(ps,qr): hits',hits2,'flat prefixes',sum(tally.values())-hits2)
    class_tests()
    print('First violations',sum(tally.values()),dict(tally))
    # Force the general branches with reciprocal test sequences, including
    # branch choices that the preceding finite sample need not exercise.
    branches = Counter()
    for ps in [(3,5,11,17,19),(3,7,11,17,23),(5,7,13,19,23),(7,11,19,29,37)]:
        p,q,r,s,t = ps
        n = q+4*p+21
        initial = series(ps,q+2*p+1)
        assert max(map(abs,initial)) == 1
        for sig in (-1,1):
            for a,b,c,d,e in product((-1,0,1),repeat=5):
                f = initial + [0]*(n+1-len(initial))
                f[n] = 2*sig
                for j,v in zip([1,2,p,p+1,p+2],(a,b,c,d,e)):
                    f[n-j] = v
                label,steps = witness(ps,n,f)
                check_cube(ps,n,f,label,steps)
                branches[label] += 1
    assert set(branches) == {'reflection','long','split','second block'}
    print('Synthetic local patterns, distinct from polynomial tests',dict(branches))
    ps = (2,3,5,31,929)
    assert max(map(abs,series(ps,prod(v-1 for v in ps)))) == 1
    print('Even-prime example',ps,'has height 1.')


def product_list():
    return (list(t) for t in product((-1,0,1),repeat=8))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    tests()
