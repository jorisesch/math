"""Integer certificate for an even n <= 10^6 with e_n > 100.

See the paper. All rounding is outward. Run with Python 3 and assertions on.
"""
from math import gcd, isqrt, prod

N = 1_000_000
X, Y = 2000, 3600
L = 20 * Y
K = 10**120
SMALL = (3, 5, 7, 11, 13)


def up(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def powers(x):
    """Lower and upper bounds in units 1/K for (1-1/x)^j."""
    lo, hi = [K], [K]
    for j in range(L + 1):
        lo.append(lo[-1] * (x - 1) // x)
        hi.append(up(hi[-1] * (x - 1), x))
    return lo, hi


def prime_sieve(n):
    a = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if a[p]:
            a[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n + 1) if a[p]]


def terms(ps, limit):
    """(j,mu(j)) for divisors up to limit of the squarefree product."""
    v = [(1, 1)]
    for p in ps:
        v += [(p*j, -s) for j, s in v if p*j <= limit]
    return v


def lower(primes):
    c = K
    for p in primes:
        c = c * p // (p+1)
    assert 15*c > K
    ps = [p for p in primes if 5 <= p <= 83]
    d = prod(ps)
    lo, hi = powers(X)
    # Z = product (1-r^j)^(-mu(j)) for j|d. Ignore large
    # denominator factors. All large numerator factors together cost
    # at most sum_{j>L} r^j = X*r^(L+1).
    z = K - X * hi[L+1]
    assert z > 0 and hi[1] < K
    for j, s in terms(ps, L):
        if s == 1:
            z = z*K // (K-lo[j])
        else:
            z = z*(K-hi[j]) // K
    print("d =", d)
    print("floor of lower bound on (Z-2)/d =", (z-2*K)//(d*K))
    assert z - 2*K > 6_400_000 * d * K
    assert c * (z-2*K) > 4 * d * K**2 * 105_000


def rough(L, primes):
    """Squarefree m coprime to 30030, paired with largest prime factor."""
    largest = [1]*(L+1)
    for p in primes:
        if p > L:
            break
        for i in range(p, L+1, p):
            largest[i] = p
    for p in primes:
        if p*p > L:
            break
        for i in range(p*p, L+1, p*p):
            largest[i] = 0
    return [(m, largest[m]) for m in range(1, L+1)
            if largest[m] and gcd(m, 2*prod(SMALL)) == 1]


def block(ps, orientation):
    """First h absolute coefficients of one of C_h, 1/C_h, h=prod(ps)."""
    h = prod(ps)
    a = [1] + [0]*(h-1)
    for j, mu in terms(ps, h):
        if mu * orientation == 1:
            for i in range(h-1, j-1, -1):
                a[i] -= a[i-j]
        else:
            for i in range(j, h):
                a[i] += a[i-j]
    return list(map(abs, a))


def majorant(a, height, m, hi):
    """Ceiling bound (scale K) for the repeating block evaluated at y^m."""
    h = len(a)
    k = min(h, L//m)
    z = sum(a[j]*hi[j*m] for j in range(k))
    if k < h:
        # The entire remaining periodic sequence is bounded by height.
        return z + up(height*hi[k*m]*K, K-hi[m])
    return up(z*K, K-hi[h*m])


def weighted(ps, factors, hi):
    """Upper bound for the expectation over the large primes, scale K."""
    a, b = block(ps, 1), block(ps, -1)
    u, v = max(a), max(b)
    groups = {}
    for m, p in factors:
        z = max(majorant(a, u, m, hi), majorant(b, v, m, hi))
        groups[p] = up(groups.get(p, K)*z, K)
    w = groups.pop(1)
    for p, z in groups.items():
        w = up(w*((p-1)*K + z), p*K)
    return w


def upper(primes):
    factors = rough(L, primes)
    _, hi = powers(Y)
    assert hi[1] < K
    # At m>L use the unrestricted partition product P(y^m).
    # Sum log P(y^m) <= Y*y^(L+1)/(1-y^(L+1))^2 < 1/2.
    assert 2*Y*hi[L+1]*K < (K-hi[L+1])**2
    total = 0
    for mask in range(1 << len(SMALL)):
        ps = [p for i, p in enumerate(SMALL) if mask >> i & 1]
        weight = prod(p-1 for p in SMALL if p not in ps)
        total += weight * weighted(ps, factors, hi)
    # The reciprocal divisor mass is <2. Large omitted factors cost <2.
    norm = 4 * up(total, prod(SMALL))
    assert norm < 218 * 10**93 * K
    print("upper bound for absolute series at y, rounded up =", up(norm, K))
    # Bound (r/y)^N by fixed-point repeated squaring.
    b = up((X-1)*Y*K, X*(Y-1))
    q = K
    n = N
    while n:
        if n % 2:
            q = up(q*b, K)
        b = up(b*b, K)
        n //= 2
    assert q * 10**97 < 3*K
    assert norm*q < K*K
    assert (X-1)**2 < 1000 * (X*X - (X-1)**2)
    print("tail below 1, even part above 105000, even weight below 1000")
    print("Conclusion: some even n <= 1000000 satisfies e_n > 100.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions")
    assert N >= L and 1 < X < Y
    primes = prime_sieve(N)
    lower(primes)
    upper(primes)
