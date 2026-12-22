"""Exact checks for the quinary inverse-class note."""

from collections import Counter
from math import gcd, isqrt, prod
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def prime(x):
    return x > 1 and all(x % j for j in range(2, isqrt(x) + 1))


def series(primes, top, inverse=False):
    """Return the cyclotomic series or its reciprocal through degree top."""
    v = [1] + [0] * top
    for size in range(len(primes) + 1):
        for sub in combinations(primes, size):
            d = prod(sub)
            if ((len(primes) - size) % 2) ^ inverse:
                for i in range(d, top + 1):
                    v[i] += v[i - d]
            else:
                for i in range(top, d - 1, -1):
                    v[i] -= v[i - d]
    return v


def cut(p, q, a):
    h = pow(a, -1, p)
    d = q * h % p
    if d < h:
        return q, d, 2
    if d < p - h:
        return q + 1, d, -2
    assert d > max(h, p - h)
    return q + a * (p - d), p - d, 2


def test(p, q, r, s, a, b, full=False):
    k, d, v = cut(p, q, a)
    l = p - 1 - b * d
    assert l >= 0 and l + b * (k // a) < q
    base = [p, q, r, s]
    A = series(base, k)
    H = series(base, l + b * (k // a), True)
    assert sum(A[k - i * a] * H[l + i * b] for i in range(k // a + 1)) == v, (
        p,
        q,
        r,
        s,
        a,
        b,
        k,
        d,
    )
    if full:
        M = prod(base)
        E = M - prod(j - 1 for j in base)
        H = series(base, M - 1, True)
        for sign in (1, -1):
            t = next(
                (j * M + sign * b) // a
                for j in range(1, 2000)
                if (j * M + sign * b) % a == 0 and prime((j * M + sign * b) // a)
            )
            y = l if sign == 1 else E - l
            assert y < t
            V = sum(A[i] * H[(y + (k - i) * t) % M] for i in range(k + 1))
            assert V == sign * v
            print(p, q, r, s, a, b, t, k * t + y, V)
    return (k == q, k == q + 1)


def separated_checks():
    C = Counter()
    seen = set()
    for p in (5, 7, 11, 13, 17, 19, 23, 29):
        for a in range(2, p - 1):
            for q in range(a * p + 1, a * p + 6 * p):
                if not prime(q):
                    continue
                h = pow(a, -1, p)
                if q * h % p == max(h, p - h):
                    continue
                r = next(i for i in range(2 * q + 1, 3 * q) if prime(i))
                s = next(i for i in range(r + 1, 2 * r) if prime(i))
                k, d, v = cut(p, q, a)
                for b in range(1, min(a, (p - 1) // d + 1)):
                    if gcd(a, b) > 1:
                        continue
                    tag = (k == q, k == q + 1, b > 1)
                    full = tag not in seen and p * q * r * s < 5000000
                    C[test(p, q, r, s, a, b, full)] += 1
                    if full:
                        seen.add(tag)
    assert len(seen) == 6 and sum(C.values()) == 5314
    print(C, sum(C.values()))


def close_checks():
    # Extra witnesses when r,s can enter the progression.
    counts = Counter()
    for p in (5, 7, 11, 13, 17, 19):
        for a in range(2, p - 2):
            h = pow(a, -1, p)
            for q in range(a * p + 1, a * p + 7 * p):
                if not prime(q) or q * h % p == max(h, p - h):
                    continue
                k, D, v = cut(p, q, a)
                near = [x for x in range(q+1, 2*q) if prime(x)][:6]
                for r, s in combinations(near, 2):
                    M = p*q*r*s
                    E = M - (p-1)*(q-1)*(r-1)*(s-1)
                    assert M > a*(E+q)
                    A = series([p,q,r,s], k+1)
                    V = sum(A[k-a*i] for i in range(D+1))
                    if a % 2 == 0 and (p % a in (1, a - 1)):
                        assert abs(V) >= 2
                    if k <= q+1:
                        assert V == v
                        counts["early"] += 1
                        continue
                    W = sum(A[k+1-a*i] for i in range(D+1))
                    bad0 = {q+a*u-1 -p*n for u in range(1,D+1) for n in range(a)}
                    bad1 = {q+a*u+1 -p*n for u in range(1,D+1) for n in range(a)}
                    if not {r,s} & bad0:
                        assert V >= 2, (p,q,r,s,a,h,D,k,V,W)
                    if not {r,s} & bad1:
                        assert W <= -2
                    assert a%2 or r <= k+1-p or (V >= 2 and W <= -2)
                    if V < 2 and W > -2:
                        assert {r,s} & bad0 and {r,s} & bad1
                        counts["both blocked"] += 1
                    else:
                        counts["late"] += 1
    assert sum(counts.values()) == 13212
    print(counts, sum(counts.values()))


def cancellation_example():
    A = series([11, 97, 101, 103], 122)
    assert [A[97 + 8*j] for j in range(4)] == [1, 0, -1, 1]
    assert [A[98 + 8*j] for j in range(4)] == [-1, 0, 1, -1]


if __name__ == "__main__":
    separated_checks()
    close_checks()
    cancellation_example()
