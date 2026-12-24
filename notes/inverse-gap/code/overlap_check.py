"""Exact coefficient tests for Beyond the first inverse gap.

Run with Python 3.8 or later. No external packages are needed.
The tests use divisor products of the ternary base and its reciprocal,
then recheck lower degrees directly by a four-prime divisor product.
"""

from math import prod, isqrt
from itertools import combinations
from random import Random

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


def prime_s(p, q, r, u, sign):
    n = p * q
    for j in range(1, 50000):
        s, t = divmod(n * j * r + sign, u)
        if not t and s > r and prime(s):
            return s
    raise ValueError("progression search exhausted")


def direct(p, q, r, s):
    m = p * q * r
    A = series([p, q, r], (p - 1) * (q - 1) * (r - 1))
    H = series([p, q, r], m - 1, True)

    def coefficient(N):
        return sum(A[i] * H[(N - i * s) % m] for i in range(min(N // s + 1, len(A))))

    return coefficient


def witness(p, q, r, u, sign):
    n = p * q
    g = (p - 1) * (q - 1)
    B = p + q - 1
    s = prime_s(p, q, r, u, sign)
    f = direct(p, q, r, s)
    if p == 3 and (q % 3 == 1 or q == 5):
        assert u == 2 and r <= g
        if (q, r) == (5, 7):
            k, y, expected = 1, 0 if sign == 1 else 53, 2
        elif (q, r) == (7, 11):
            k, y, expected = 9, 111 if sign == 1 else 0, 2 * sign
        elif r % 3 == 1:
            k, y, expected = 0, r + 1, -2
        else:
            if r == q + 4:
                k, y, expected = q + r, 2 * q, 2
            else:
                k, y, expected = r, q + 1, 2
            if sign == 1:
                y, expected = (q + 2) * r + g - y, -expected
        N = k * s + y
    else:
        assert u * (B + p - 1) <= n
        a = q % (p * u)
        if p * u - a <= p:
            h = (q // (p * u) + 1) * p
            l = 1
            t = u - 1
        elif a == 1:
            l = q - (q - 1) // u
            h = q
            t = 1
        else:
            assert u == 2 and 3 <= a < p
            l = q // 2 // p * p + 1
            h = q
            t = int((p - 1) // 2 == a - 1)
        D = (h - l) * u + t
        assert l % p == 1 and q <= D <= B and h <= q
        j = 0 if sign == 1 else B
        N = (0 if sign == 1 else g) + D * s + l * sign + j * r
        expected = sign * (2 + int(D >= r))
    assert f(N) == expected, (p, q, r, s, u, sign, N, expected, f(N))
    if N < 100000:
        assert series([p, q, r, s], N)[-1] == expected
    return N, expected


def check_band(p, q, r, u, sign):
    n = p * q
    g = (p - 1) * (q - 1)
    B = p + q - 1
    assert r > g * (u - 1) or r > (g - 1) * u + B
    s = prime_s(p, q, r, u, sign)
    v = (u * s - sign) // r
    delta = g if sign == -1 else 0
    f = direct(p, q, r, s)
    P = series([p, q], g)
    C = series([p, q], n - 1, True)

    def V(h, x):
        return sum(P[e] * C[(x - e * u) % n] for e in range(h + 1))

    def T(k, a, x):
        return sum(P[b] * C[(x + (k - b) * a) % n] for b in range(k + 1))

    rng = Random(n * r * s)
    for trial in range(24):
        h = rng.choice([0, 1, g - 1, g - 2, rng.randrange(g)])
        lo = max(h * u, g * u - r - g + 1)
        hi = min((h + 1) * u, r)
        if hi <= lo:
            continue
        I = rng.randrange(lo, hi)
        l = rng.choice([0, 1, g, g // 2, g // 2 + 1, rng.randint(1, g)])
        a = -s if l <= g // 2 else s
        j = next(j for j in range(B + 1) if C[j] and not C[(j + a) % n])
        J = -l * v + j
        k = rng.choice([0, g, 1, rng.randrange(g + 1)]) if l else 0
        expected = V(h, I) * T(k, s, J) - C[j] * sum(
            P[b] * V(l - 1, I + (k - b) * r) for b in range(k + 1) if P[b]
        )
        if h < l:
            expected += P[k] * C[j] * (V(l - 1, I) - V(h, I))
        N = delta + I * s + J * r + k * r * s
        assert f(N) == expected, (p, q, r, s, u, h, l, I, J, k, N, expected, f(N))
        if u >= 3:
            x = rng.randrange(n)
            I = g * u + (x if x <= B else x - n)
            l = rng.randint(g // 2 + 1, g)
            j = next(j for j in range(B + 1) if C[j] and not C[(j + s) % n])
            J = -l * v + j
            assert f(delta + I * s + J * r) == -C[j] * V(l - 1, I)
    if (q - 1) % (p * (p - 1)) == 0 and u % n in (p - 1, n - p + 1):
        k = q - (p - 1) * (p - 2)
        w = q + (q - 1) // (p - 1)
        for c in [0, q + 1]:
            j = c if s % n == w else B - c
            assert C[(j + s) % n] == C[(j - s) % n] == 0
            I = 0
            for l in [1, g // 2, g]:
                J = -l * v + j
                assert f(delta + J * r + k * r * s) == T(k, s, j) - C[j] * sum(
                    P[b] * V(l - 1, (k - b) * r) for b in range(k + 1) if P[b]
                )


if __name__ == "__main__":
    assert series([5, 17, 19, 2423], 46038)[-1] == 3
    print("Example (5,17,19,2423) at exponent 46038 verified directly")
    counts = {}
    for p in [5, 7, 11, 13]:
        for q in range(p + 1, 6 * p):
            if not prime(q):
                continue
            for u in range(2, p - 1):
                if u * (q + 2 * p - 2) > p * q:
                    continue
                if u > 2 and q % (p * u) != 1 and p * u - q % (p * u) > p:
                    continue
                for r in [
                    next(k for k in range(a, a + 200) if prime(k))
                    for a in [q + 1, p + q + 1]
                ]:
                    for sign in [1, -1]:
                        N, c = witness(p, q, r, u, sign)
                        key = (u, abs(c))
                        counts[key] = counts.get(key, 0) + 1
    print("By (inverse, absolute coefficient)", counts, flush=True)
    print("Total endpoint checks for p >= 5", sum(counts.values()))
    for q in [11, 17, 23]:
        for sign in [-1, 1]:
            witness(3, q, next(r for r in range(q + 1, 2 * q) if prime(r)), 2, sign)
    print("Additional endpoint checks for p = 3", 6)
    t = 0
    for q in [5, 7, 13, 19, 31, 37, 43]:
        for r in range(q + 1, 2 * q - 1):
            if not prime(r):
                continue
            for sign in [1, -1]:
                witness(3, q, r, 2, sign)
                t += 1
    print("Small third-prime cases for p=3", t, flush=True)
    t = 0
    for p, q, u in [
        (3, 5, 2),
        (3, 7, 2),
        (3, 13, 2),
        (3, 7, 19),
        (5, 7, 3),
        (5, 7, 4),
        (5, 7, 6),
        (5, 7, 9),
        (5, 7, 74),
        (5, 41, 4),
        (7, 43, 6),
        (7, 11, 5),
    ]:
        g = (p - 1) * (q - 1)
        B = p + q - 1
        first = min(g * (u - 1), (g - 1) * u + B) + 1
        for r in [
            next(k for k in range(first, first + 100) if prime(k)),
            max(k for k in range(first, g * u) if prime(k)),
        ]:
            for sign in [1, -1]:
                check_band(p, q, r, u, sign)
                t += 1
    print("Two-cut tests in the extended range, including both signs", t)
