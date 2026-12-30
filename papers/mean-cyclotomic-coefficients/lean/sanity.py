"""Small exact checks of the mean, plus numerical checks of the complex identities."""
from cmath import exp
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, log, pi, prod, sqrt


def subsets(s):
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(sorted(s), k))


def primes(n):
    return frozenset(p for p in range(2, n + 1)
                     if all(p % i for i in range(2, isqrt(p) + 1)))


@lru_cache(None)
def row(s, n):
    """Coefficient at positive degree n of the pair, by truncated multiplication."""
    value = 0
    for sign in (1, -1):
        coeff = [1] + [0] * n
        for u in subsets(s):
            j = prod(u)
            if sign * (-1) ** len(u) == 1:
                for i in range(n, j - 1, -1):
                    coeff[i] -= coeff[i - j]
            else:
                for i in range(j, n + 1):
                    coeff[i] += coeff[i - j]
        value += coeff[n]
    return value


def weight(P, t, s):
    if any(t % p == 0 for p in P - s):
        return Fraction(0)
    return Fraction(prod(P - s), 2 * t * prod(p + 1 for p in P))


def section(n, N):
    P = primes(N)
    return sum(weight(P, t, s) * row(s, n // t)
               for t in range(1, N + 1) if n % t == 0 for s in subsets(P))


def divisors(factors):
    ds = [1]
    for p, a in factors:
        ds = [d * p**b for d in ds for b in range(a + 1)]
    return ds


def valuation(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def divisor_mean(n):
    """Enumerate divisors of n times the primorial, independently of the cutoff."""
    P = primes(n)
    total = Fraction(0)
    for d in divisors((p, 1 + valuation(n, p)) for p in P):
        s = frozenset(p for p in P if d % p == 0)
        t = d // prod(s)
        if n % t == 0:
            total += Fraction(row(s, n // t), 2 * d)
    return total * Fraction(prod(P), prod(p + 1 for p in P))


def pair(s, z):
    f = prod((1 - z**prod(u)) ** ((-1) ** len(u)) for u in subsets(s))
    return f + 1 / f - 2


def split_error(N, z):
    P = primes(N)

    def odd(w):
        return sum(float(weight(P, 1, s)) * pair(s, w) for s in subsets(P - {2}))

    rows = [sum(float(weight(P, t, s)) * pair(s, z**t) for s in subsets(P))
            for t in range(1, N + 1)]
    return abs(sum(rows) - (odd(z) + odd(-z) / 2 + sum(rows[1:])))


def main():
    for n in range(1, 21):
        expected = divisor_mean(n)
        for N in range(n, 21):
            assert section(n, N) == expected
    assert section(2, 1) == divisor_mean(2) == Fraction(1, 2)
    assert section(3, 1) == Fraction(1, 2) and divisor_mean(3) == Fraction(1, 6)
    print("210 cutoff coefficients matched exact divisor sums.")
    for z in (0, 0.1, 0.6, -0.4, 0.5j, 0.99 * exp(1j * pi / 4), 0.8 - 0.4j):
        for N in range(2, 16):
            assert split_error(N, z) < 1e-9
    assert split_error(1, 0.5) > 1e-6
    print("98 odd-order decompositions passed. The cutoff N = 1 fails as expected.")
    for i in range(10001):
        b = i / 10000
        K = log((1 + sqrt(2)*b + b*b)/(1 - sqrt(2)*b + b*b)) / 4
        k = -log(1 + b**4) / 4
        assert K - abs(k) + 1e-13 >= b / 5
    print("Both eighth-root kernel inequalities passed at 10001 points.")
    assert 42 * 41 // 2 - 9 * 42 - 9 * 30 - 4 * 42 == 45
    for R in (2, 3, 13, 39, 840, 10000):
        for k in (0, 1, 30, 100):
            h = int(1000 * (k + 50) * log(R)) + 1
            assert (h + k + 50) * log(R) < h * (h - 1) / 20
            assert 2 * ((8 * R**2)**6 + 1) * R**k + 3 < R**(k + 50)
        for V in (0, 1, 10, 100000):
            assert 2 * (8 * R**2)**6 * (2 * V + R) <= R**32 * (1 + V)
    print("Upper exponent and single-term scale inequalities passed.")


if __name__ == "__main__":
    main()
