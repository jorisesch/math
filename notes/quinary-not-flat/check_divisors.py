"""Exact checks for 'Cuts at divisors of the four-prime base'.

Run python3 check_divisors.py. Standard library only. The coefficient arrays
come from the divisor product, independently of the block calculation.
"""

from itertools import combinations
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def polynomials(primes):
    """Return Phi_n and (1-X^n)/Phi_n, padded to n terms."""
    n = prod(primes)
    a = [1] + [0] * (n - 1)
    h = a.copy()
    for k in range(len(primes)):
        for factors in combinations(primes, k):
            d = prod(factors)
            num, den = (a, h) if (len(primes) - k) % 2 == 0 else (h, a)
            for j in range(n - 1, d - 1, -1):
                num[j] -= num[j - d]
            for j in range(d, n):
                den[j] += den[j - d]
    return a, h


def check_parent(s):
    base = (3, 5, 29)
    m = prod(base)
    D = prod(p - 1 for p in base)
    assert prime(s) and s % m in (1, m - 1)
    factors = base + (s,)
    M = m * s
    a, h = polynomials(factors)
    assert max(map(abs, a)) == 1
    divisors = [prod(I) for j in range(4) for I in combinations(factors, j)]
    assert len(set(divisors)) == 15
    for y in divisors:
        total = 0
        for i in range(y):
            total += a[i] * h[y - i]
            assert abs(total) <= 1, (s, y, i + 1, total)
        assert total + a[y] == 0
    y, c = (5 * s + 10, 7) if s % m == 1 else (5 * s + m - 10, D + 1 - 7)
    assert M % y and y % s and y > m
    F = sum(h[i] * a[y - i] for i in range(c))
    L = sum(a[i] * h[y - i] for i in range(y + 1 - c))
    assert F == -2 and L == 2
    if s == 1741:
        t = 2 * M + 1
        assert t == 1514671 and prime(t)
        n = 8708 * t + 7
        # Extract only the requested coefficient of Phi_M(X^t)/Phi_M(X).
        assert sum(a[j] * h[(n - j * t) % M] for j in range(n // t + 1)) == 2
        print(f"Coefficient at {n} for t={t} is 2.")
    print(f"s={s}: {len(divisors)} proper divisors pass, F({y},{c})={F}.")


def run():
    a, h = polynomials((3, 5, 29))
    column = [sum(a[i] * h[x - i] for i in range(7)) for x in (15, 14, 13, 10)]
    assert column == [0, -1, 0, 1]
    print("Row 7 at 15, 14, 13 and 10:", column)
    for s in (1741, 2609):
        check_parent(s)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    run()
