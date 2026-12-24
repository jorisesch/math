"""Exact checks for the inverse-gap note. Run with Python 3.8+.

The printed exponents are witnesses. The finite checks supplement the proof.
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


def example(p, q, u, sign, reverse=False):
    """Find primes satisfying the signed relation for a test case."""
    n = p * q
    g = (p - 1) * (q - 1)
    for R in range(g * u + 1, g * u + 100000):
        if not prime(R):
            continue
        for w in range(1, 2 * u + 5):
            v = n * w
            if (v * R + sign) % u:
                continue
            S = (v * R + sign) // u
            if (R > S) == reverse and S > q and prime(S):
                return R, S, v
    raise ValueError("no pair found")


def check(p, q, u, sign, reverse=False):
    n, g = p * q, (p - 1) * (q - 1)
    R, S, v = example(p, q, u, sign, reverse)
    assert u * S - v * R == sign and v % n == 0 and g * u < R and g * v < S
    inv = pow(S, -1, n * R)
    assert min(inv, n * R - inv) == u
    delta = (1 - sign) * g // 2
    P = series([p, q], g)
    C = series([p, q], n - 1, True)

    def T(k, a, y):
        return sum(P[b] * C[(y + (k - b) * a) % n] for b in range(k + 1))

    # Independent expansion of the smaller ternary base and its reciprocal.
    base = [p, q, min(R, S)]
    t = max(R, S)
    m = prod(base)
    A = series(base, g * (min(R, S) - 1))
    H = series(base, m - 1, True)

    def audit(N, expected, report=True):
        got = sum(A[i] * H[(N - t * i) % m] for i in range(min(N // t + 1, len(A))))
        assert got == expected, (N, got, expected)
        if report and abs(got) >= 2:
            if N <= 300000:
                assert series(base + [t], N)[N] == got
            print(p, q, R, S, u, sign, N, got, flush=True)
            return True

    if (p, q, R, S) == (5, 7, 73, 3407):
        # Section 4, with I=gu+x. The z=-1, w=0 term contributes -1.
        assert series([p, q, R, S], 265755)[-1] == -3
    # Deterministic tests of the two-cut identity, with nonzero corner terms too.
    rng = Random(n * R * S)

    def prefix(h, y):
        return sum(P[e] * C[(y - e * u) % n] for e in range(h + 1))

    for trial in range(18):
        h = rng.randrange(g)
        l = rng.randint(1, g)
        k = [0, 1, rng.randrange(g), g][trial % 4]
        I = h * u + rng.randrange(u)
        J = -l * v + rng.choice([0, q, q + 1, rng.randrange(v)])
        a = prefix(h, I)
        W = sum(P[b] * prefix(l - 1, I + (k - b) * R) for b in range(k + 1) if P[b])
        d = a * T(k, S, J) - C[J % n] * W
        if h < l:
            d += P[k] * C[J % n] * (prefix(l - 1, I) - a)
        audit(delta + I * S + J * R + k * R * S, d, False)
        assert prefix(l - 1, I) == prefix(g - l, n - g + g * u - I)
    exceptional = (q - 1) % (p * (p - 1)) == 0 and u % n in (p - 1, n - p + 1)
    if exceptional:
        k = q - (p - 1) * (p - 2)
        w = q + (q - 1) // (p - 1)
        assert P[k] == 0 and T(k, w, 0) == T(k, w, q + 1) == -1
        assert S % n in (w, n - w)
        tests = [0, q + 1] if S % n == w else [p + q - 1, p - 2]
    for x in range(n):
        V = [0]
        for e, b in enumerate(P):
            V.append(V[-1] + b * C[(x - e * u) % n])
        assert V[-1] == 0
        if not exceptional and max(map(abs, V)) > 1:
            for l in range(1, g + 1):
                if abs(V[l]) <= 1:
                    continue
                I = g * u + (x - g * u) % n
                J = -l * v + next(j for j in range(n) if C[j] and not C[(j + S) % n])
                extra = sum(
                    P[e] * C[(I - R - e * u) % n]
                    for e in range(l, min(g, (I - R) // u) + 1)
                )
                val = -C[J % n] * (V[l] + extra)
                if I < R + l * u:
                    assert extra == 0
                # Check the correction even outside the sufficient range.
                if audit(delta + I * S + J * R, val, I < R + l * u):
                    return
        for h in range(g):
            if (x - h * u) % n >= u:
                continue
            I = h * u + (x - h * u) % n
            val = V[h + 1]
            if not val:
                continue
            if not exceptional:
                for l in range(1, g + 1):
                    d = val - V[l]
                    if abs(d) < 2:
                        continue
                    k = 0 if h >= l else g
                    if audit(
                        delta + I * S - l * v * R + k * R * S, d if k == 0 else -d
                    ):
                        return
            else:
                W = 0
                for l in range(1, g + 1):
                    W += P[l - 1] * T(k, R, I - (l - 1) * u)
                    if not W:
                        continue
                    for j in tests:
                        J = -l * v + j
                        if audit(
                            delta + I * S + J * R + k * R * S,
                            val * T(k, S, j) - C[j] * W,
                        ):
                            return
    raise AssertionError((p, q, R, S))


if __name__ == "__main__":
    print("p q R S u sign exponent coefficient")
    for p, q, u in [
        (3, 5, 2),
        (3, 5, 4),
        (3, 7, 2),
        (3, 7, 19),
        (5, 7, 2),
        (5, 7, 3),
        (5, 7, 4),
        (5, 7, 6),
        (5, 7, 9),
        (5, 7, 19),
        (5, 7, 36),
        (5, 41, 4),
        (7, 13, 5),
        (7, 13, 11),
        (7, 43, 6),
        (11, 17, 8),
        (11, 17, 13),
    ]:
        for sign in (-1, 1):
            check(p, q, u, sign)
    for sign in (-1, 1):
        check(3, 5, 61, sign, True)
