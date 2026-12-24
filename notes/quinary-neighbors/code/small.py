"""Complete the small-r range using only the Python standard library."""
from itertools import product
from math import gcd, isqrt, prod

PAIRS = [(5, 7), (5, 11), (5, 13), (5, 17), (5, 19), (7, 11), (7, 13)]


def prime(x):
    return x > 1 and all(x % i for i in range(2, isqrt(x) + 1))


def series(base, size, inverse=False):
    # Coefficients below the product of the primes.
    assert 0 < size <= prod(base)
    a = [1] + [0]*(size-1)
    for bits in product((0, 1), repeat=len(base)):
        d = prod(v for v, b in zip(base, bits) if b)
        if (len(base)-sum(bits)+inverse) % 2:
            for j in range(d, size):
                a[j] += a[j-d]
        else:
            for j in range(size-1, d-1, -1):
                a[j] -= a[j-d]
    return a


def lag(A, m, d, sign):
    return next((i for i in range(len(A)-d) if A[i]*A[i+d] == sign), None)


def certificate(A, m, H, v, cache):
    # For I fixed the nonzero h entries have indices I*v - v*z mod m.
    # Translate the earlier endpoint of a consecutive pair to i.
    events = sorted(((-v*z) % m, z) for z in H)
    for (a, z), (b, w) in zip(events, events[1:]+events[:1]):
        d = (b-a) % m
        sign = H[z]*H[w]
        if (d, sign) not in cache:
            cache[d, sign] = lag(A, m, d, sign)
        i = cache[d, sign]
        if i is not None:
            assert (z-d*pow(v, -1, m)) % m == w
            return (i, i+d, z)
    return None


def check(p, q):
    count = peaks = directions = 0
    for r in range(q+2, 2*p*q-1, 2):
        if not prime(r):
            continue
        count += 1
        m = p*q*r
        D = (p-1)*(q-1)*(r-1)
        A = series([p,q,r], D+1)
        h = series([p,q,r], m-D+1, True)
        if max(map(abs, A+h)) > 1:
            peaks += 1
            continue
        H = {z: w for z,w in enumerate(h) if w}
        cache = {}
        for v in range(1, m):
            if gcd(v, m) == 1:
                directions += 1
                cert = certificate(A, m, H, v, cache)
                assert cert is not None, (p,q,r,v)
                i,j,z = cert
                U = pow(v, -1, m)
                assert abs(sum(A[e]*H.get((z-(e-i)*U) % m, 0) for e in range(i,j+1))) == 2
    print(f"p={p} q={q} small_r={count} singleton={peaks} directions={directions} unresolved=0")


if __name__ == '__main__':
    assert __debug__
    for pair in PAIRS:
        check(*pair)
