"""Exact signed histograms by grouping change points. Python 3.9+, no packages."""
from collections import Counter
from math import gcd, prod


def expand(primes, inverse=False):
    """Direct product over divisors, independent of the histogram formula."""
    m = prod(primes)
    degree = prod(p - 1 for p in primes)
    if inverse:
        degree = m - degree
    factors = [(1, 1)]
    for p in primes:
        factors = [(d, -sign) for d, sign in factors] + [(p*d, sign) for d, sign in factors]
    if inverse:
        factors = [(d, -sign) for d, sign in factors] + [(m, 1)]
    a = [1] + [0]*degree
    for d, sign in sorted(factors, key=lambda item: -item[1]):
        if sign > 0:
            for i in range(degree, d-1, -1):
                a[i] -= a[i-d]
        else:
            for i in range(d, degree+1):
                a[i] += a[i-d]
    return a


def histograms(primes, u):
    """Return base and increment for every nonzero signed value at t=u+L*M."""
    small, R = primes[:-1], primes[-1]
    n = prod(small)
    m = n*R
    assert n > 1 and 0 < u < m and gcd(u, m) == 1
    v = pow(u, -1, m)
    P = expand(small)
    C = expand(small, inverse=True)
    # H_M = P(X) C(X^R). Allow overlapping copies of P.
    H = Counter()
    for c, h in enumerate(C):
        if h:
            for d, a in enumerate(P):
                if a:
                    H[c*R+d] += h*a
    H = {i: h for i, h in H.items() if h}
    # a_M(b) depends only on floor(b/R) and b mod n.
    C += [0]*(n-len(C))
    rows = []
    row = [0]*n
    for j in range(n):
        if j < len(P) and P[j]:
            row = [row[w] + P[j]*C[(w-j*R) % n] for w in range(n)]
        rows.append(row)
    cuts = sorted({0, R} | {(i*v) % R for i in H})
    base, step = Counter(), Counter()
    for block in range(n):
        for low, high in zip(cuts, cuts[1:]):
            start = block*R + low
            width = high-low
            events = sorted(((start-i*v) % m, i) for i in H)
            values = [0]*min(n, width)
            mult = [1+(width-1-w)//n for w in range(len(values))]
            for j, (b, i) in enumerate(events):
                gap = events[j+1][0]-b if j+1 < len(events) else 0
                next_i = events[j+1][1] if gap else i
                extra, rem = divmod(u*gap-i+next_i, m)
                assert rem == 0 and extra >= 0
                coeff = rows[b//R]
                for w in range(len(values)):
                    values[w] += H[i]*coeff[(b+w) % n]
                    h = values[w]
                    if h:
                        step[h] += mult[w]*gap
                        base[h] += mult[w]*extra
            assert not any(values)
    return +base, +step


def magnitude(counts, h):
    return counts[h] + counts[-h]


def check(primes, u):
    m = prod(primes)
    base, step = histograms(primes, u)
    for L in (0, 2):
        t = u + L*m
        direct = Counter(expand(primes + [t]))
        direct.pop(0, None)
        assert direct == base + Counter({h: L*z for h, z in step.items()})
    height = max(map(abs, step))
    print(m, u, [(h, magnitude(base, h), magnitude(step, h))
                 for h in (2, height)])


def direct_walk(primes, u):
    """Independent increment using the ordinary walk, without cell compression."""
    m = prod(primes)
    H = [(j, h) for j, h in enumerate(expand(primes, True)) if h]
    active = [0]*m
    start = [0]*m
    totals = Counter()
    for k, a in enumerate(expand(primes)):
        if a:
            for j, h in H:
                x = (j + k*u) % m
                totals[active[x]] += k-start[x]
                active[x] += a*h
                start[x] = k
    assert not any(active)
    totals.pop(0, None)
    return +totals


if __name__ == '__main__':
    for factors, residue in [([5, 7, 11], 17), ([3, 5, 7, 11], 23)]:
        check(factors, residue)
    for R in [71, 211, 281, 421]:
        B, W = histograms([5, 7, R], 2)
        assert B == Counter(v for j, a in enumerate(expand([5, 7, R]))
                            if (v := (-1)**j*a))
        assert W == direct_walk([5, 7, R], 2)
        n = (R-1)//70
        assert max(map(abs, B)) == 1 and max(map(abs, W)) == 4
        counts = [magnitude(W, h) for h in (2, 3, 4)]
        assert counts == [13160*n*n + 7824*n, 280*n*n + 242*n, 6*n]
        print(R, counts)
