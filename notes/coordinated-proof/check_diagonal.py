#!/usr/bin/env python3
"""Test of Theorem 1 of flat-parents-a4.md (diagonal positions) against the
definition of the coefficient.

For primes p < q < r, m = pqr, and primes s = x, t = y (mod m), x, y = +-1,
the script draws pairs (s, t) with inverse residue lambda = -k, and for every
integer a that satisfies the hypotheses of the theorem it evaluates

    [X^N] Phi_{mst},   N = B + I t + J s + K s t,

directly from Phi_mst = A(X) A(X^{st}) / (A(X^s) A(X^t)), A = Phi_m, and
compares it with 2xy.  It also reports how often some a is admissible.

This is a test of a statement proved with the primes as letters.  It is not
part of the proof.  Run:  python3 check_diagonal.py
"""
from fractions import Fraction as Fr
from math import gcd
import random


def isprime(n):
    if n < 2:
        return False
    for f in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % f == 0:
            return n == f
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mobius(d):
    mu, f = 1, 2
    while f * f <= d:
        if d % f == 0:
            d //= f
            if d % f == 0:
                return 0
            mu = -mu
        f += 1
    return -mu if d > 1 else mu


def product(m, sign, top):
    """prod over d | m of (1 - X^d)^(sign * mu(m/d)), truncated at degree top."""
    c = [0] * (top + 1)
    c[0] = 1
    for d in range(1, m + 1):
        if m % d:
            continue
        w = sign * mobius(m // d)
        if w == 1:                       # times (1 - X^d)
            for i in range(top, d - 1, -1):
                c[i] -= c[i - d]
        elif w == -1:                    # divided by (1 - X^d)
            for i in range(d, top + 1):
                c[i] += c[i - d]
    return c


class Base:
    def __init__(self, p, q, r):
        self.p, self.q, self.r = p, q, r
        self.m = m = p * q * r
        self.g = (p - 1) * (q - 1)
        self.D = D = self.g * (r - 1)
        self.E = E = m - D
        self.a = product(m, 1, D)                 # A = Phi_m
        h = product(m, -1, m - 1)                 # 1/A = H/(1 - X^m): periodic
        self.h = h
        assert all(v == 0 for v in h[E + 1:]) and h[0] == 1 and h[1] == -1
        assert self.a[D] == 1 and self.a[0] == 1


def coefficient(base, s, t, N):
    """[X^N] A(X) A(X^{st}) / (A(X^s) A(X^t)), from the definition."""
    a, h, m, D = base.a, base.h, base.m, base.D
    st = s * t
    tinv = pow(t, -1, s)
    total = 0
    for c in range(0, min(D, N // st) + 1):
        if a[c] == 0:
            continue
        for e in range(0, D + 1):
            if a[e] == 0:
                continue
            M = N - c * st - e
            if M < 0:
                break
            P = (M % s) * tinv % s            # M = P t + Q s
            Q = (M - P * t) // s
            while Q >= 0:
                total += a[c] * a[e] * h[P % m] * h[Q % m]
                P += s
                Q -= t
    return total


def admissible(base, k, a, theta):
    """Hypotheses (i), (iii), (iv) of Theorem 1; (ii) is the case of (iv)
    that needs no lower bound on r and is tested separately for a = 0."""
    p, q, r, m, g, E = base.p, base.q, base.r, base.m, base.g, base.E
    G = (p - 1) * q
    if a == 0 and (k + 1 + theta) * (E + p - 1) <= m:
        return True
    if (k + 2) * G > r:
        return False
    if a * r + p - 1 > (k + 1 + theta) * (r - g):
        return False
    X = (k + 1 + theta) * (p + q - 1) - p * q - a
    eta1 = Fr(2 * (k + 1) * g + 1, 2 * r)
    eta2 = Fr(2 * (k + 2) * G - 2 * k - 3, 2 * r)
    for j in range(p):
        for rho in range(p):
            v = X - (k + 1 + theta) * j - (k + theta) * rho
            if -eta2 < v < eta1:
                return False
    return True


def draw(base, k, rng):
    """primes s = x, t = y (mod m) and 0 < U < s, U t = xy (mod s), xU = -k (mod m)."""
    m = base.m
    while True:
        x, y = rng.choice([1, -1]), rng.choice([1, -1])
        L = rng.randrange(2, 20, 2)
        s = L * m + x
        if not isprime(s):
            continue
        U = (-k * x) % m + rng.randrange(0, L + 1) * m
        if not 1 < U < s or gcd(U, s) != 1:
            continue
        tres = pow(U, -1, s) * (x * y) % s
        t = (tres + s * ((y - tres) * pow(s, -1, m) % m)) % (m * s)
        if not isprime(t) or t == s:
            continue                           # keeps t < ms, either order
        V = (U * t - x * y) // s
        return x, y, s, t, U, V


def every_angle(base, k):
    """Sufficient conditions of Corollaries 2 and 3 for every angle."""
    p, q, r, m, E = base.p, base.q, base.r, base.m, base.E
    if (k + 2) * (E + p - 1) <= m:
        return True
    return (3 <= k and (k + 2) * (p - 1) * q <= r
            and (k + 2) * (p + q - 1) <= p * q + k * k - 3)


def run(p, q, r, ks, trials, seed=1):
    base = Base(p, q, r)
    m, D, E = base.m, base.D, base.E
    rng = random.Random(seed)
    for k in ks:
        tested = failed = uncovered = 0
        for _ in range(trials):
            x, y, s, t, U, V = draw(base, k, rng)
            theta = Fr(U, s)
            beta = 1 if (y == 1 and t - V == k + 2) else 0
            K, b = p - 3 - beta, k + 2 + beta
            B = D if x * y == -1 else 0
            good = [a for a in range(p) if admissible(base, k, a, theta)]
            if not good:
                uncovered += 1
            for a in good:
                I = U + (E - a * r if x == 1 else a * r)
                J = a * r + b if y == 1 else E - a * r - b
                N = B + I * t + J * s + K * s * t
                tested += 1
                if coefficient(base, s, t, N) != 2 * x * y:
                    failed += 1
                    print("  FAIL", (p, q, r), "k", k, "a", a, "s", s, "t", t)
        print("base (%d,%d,%d) k=%d: %d pairs, %d without an admissible a, "
              "%d coefficients tested, %d failures"
              % (p, q, r, k, trials, uncovered, tested, failed))
        assert failed == 0
        if every_angle(base, k):
            assert uncovered == 0
            print("    (the corollaries cover every angle here)")


if __name__ == "__main__":
    run(5, 19, 191, [1, 2], 40)
    run(7, 13, 181, [2, 3, 4], 40)
    run(7, 13, 547, [3, 4], 40)
    run(7, 13, 911, [3, 4], 40)
    run(7, 23, 829, [3, 4], 15)
