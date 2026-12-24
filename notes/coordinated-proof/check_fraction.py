#!/usr/bin/env python3
"""Tests for a4-outside-interval.md against the definition of the coefficient.

Part 1 (Theorem 5, a second term at e1 >= 2).  For primes p < q < r, m = pqr,
and primes s = x, t = y (mod m), x, y = +-1, the script draws pairs (s, t)
whose inverse residue lambda satisfies e1 * lambda = -kappa (mod m), for
coprime e1 >= 2 and kappa >= 1, computes z1 = floor(e1 U / s),
U1 = e1 U - z1 s, V1 = e1 V - z1 t, k = kappa + z1, and when
(k + e1 + U1/s)(E + p - 1) <= m evaluates

    [X^N] Phi_{mst},   N = B + I t + J s + K s t,

with K = p - 2 - e1 - beta, b = k + e1 + 1 + beta, I = U1 + E (x = 1) or U1,
J = b (y = 1) or E - b, directly from the definition, and compares it with
2xy.

Part 2 (Theorem 8, the one-index position).  For q = -1 (mod p) and random
U it evaluates the coefficient at N0 = B + I t + J s + (p - 1) s t with
I, J = q - p + 1 or E - (q - p + 1), decides from the explicit congruences of
the theorem whether U is exceptional, and checks that the coefficient is 2xy
whenever U is not exceptional.

Part 3 (evidence only, no assertion on the outcome).  For random U it looks
for a translated one-index position whose coefficient has absolute value at
least 2.

These are tests of statements proved with the primes as letters; they are not
part of any proof.  Run:  python3 check_fraction.py   (about one minute)
"""
from math import gcd
import random

from check_diagonal import Base, coefficient, isprime


def draw(base, e1, kappa, rng):
    m = base.m
    lam = (-kappa * pow(e1, -1, m)) % m
    while True:
        x, y = rng.choice([1, -1]), rng.choice([1, -1])
        L = rng.randrange(2, 20, 2)
        s = L * m + x
        if not isprime(s):
            continue
        U = (lam * x) % m + rng.randrange(0, L + 1) * m
        if not 1 < U < s or gcd(U, s) != 1:
            continue
        tres = pow(U, -1, s) * (x * y) % s
        t = (tres + s * ((y - tres) * pow(s, -1, m) % m)) % (m * s)
        if not isprime(t) or t == s:
            continue
        return x, y, s, t, U, (U * t - x * y) // s


def run(p, q, r, pairs, trials, seed=2):
    base = Base(p, q, r)
    m, D, E = base.m, base.D, base.E
    rng = random.Random(seed)
    for e1, kappa in pairs:
        assert gcd(e1, kappa) == 1 and e1 >= 2 and kappa >= 1
        every = (kappa + 2 * e1) * (E + p - 1) <= m
        tested = failed = skipped = 0
        for _ in range(trials):
            x, y, s, t, U, V = draw(base, e1, kappa, rng)
            z1 = e1 * U // s
            U1, V1 = e1 * U - z1 * s, e1 * V - z1 * t
            k = kappa + z1
            assert (x * U1 + k) % m == 0 and 0 < U1 < s and 0 < V1 < t
            if (k * s + e1 * s + U1) * (E + p - 1) > m * s:
                skipped += 1
                continue
            beta = 1 if (y == 1 and t - V1 == k + e1 + 1) else 0
            K, b = p - 2 - e1 - beta, k + e1 + 1 + beta
            B = D if x * y == -1 else 0
            I = U1 + (E if x == 1 else 0)
            J = b if y == 1 else E - b
            N = B + I * t + J * s + K * s * t
            tested += 1
            if coefficient(base, s, t, N) != 2 * x * y:
                failed += 1
                print("  FAIL", (p, q, r), "e1", e1, "kappa", kappa, "s", s, "t", t)
        print("base (%d,%d,%d) e1=%d kappa=%d: %d pairs, %d outside the size "
              "condition, %d coefficients tested, %d failures%s"
              % (p, q, r, e1, kappa, trials, skipped, tested, failed,
                 "  (every angle)" if every else ""))
        assert failed == 0 and (skipped == 0 or not every)


def random_pair(base, rng):
    """Primes s = x, t = y (mod m) with a uniformly random U, t < ms."""
    m = base.m
    while True:
        x, y = rng.choice([1, -1]), rng.choice([1, -1])
        s = rng.randrange(2, 40, 2) * m + x
        if not isprime(s):
            continue
        U = rng.randrange(2, s - 1)
        tres = pow(U, -1, s) * (x * y) % s
        t = (tres + s * ((y - tres) * pow(s, -1, m) % m)) % (m * s)
        if not isprime(t) or t == s:
            continue
        return x, y, s, t, U


def exceptional(base, support, x, s, U, I, tau):
    """Membership of U in the set of Theorem 8(b); tau = I0 + J0 + K."""
    p, m, D, E, a = base.p, base.m, base.D, base.E, base.a
    for c in range(p):
        for u in support:
            for v in support:
                e = (tau - c - u - v) % m
                if e < 1 or e > D or a[e] == 0:
                    continue
                rho = (I - e * U) % s
                target = u if x == 1 else E - u
                for zeta in range(p - c):
                    if (rho - (target - x * zeta)) % m == 0:
                        return True
    return False


def one_index(p, q, r, trials, seed=3):
    assert (q + 1) % p == 0
    base = Base(p, q, r)
    m, D, E = base.m, base.D, base.E
    support = [i for i in range(E + 1) if base.h[i]]
    assert len(support) < 4 * p * q or r <= base.g
    rng = random.Random(seed)
    I0, K = q - p + 1, p - 1
    clear = hit = wrong = 0
    for _ in range(trials):
        x, y, s, t, U = random_pair(base, rng)
        I = I0 if x == 1 else E - I0
        J = I0 if y == 1 else E - I0
        B = D if x * y == -1 else 0
        value = coefficient(base, s, t, B + I * t + J * s + K * s * t)
        if exceptional(base, support, x, s, U, I, 2 * I0 + K):
            hit += 1
        else:
            clear += 1
            wrong += value != 2 * x * y
    print("one index, base (%d,%d,%d): %d pairs, %d not exceptional (all must "
          "give 2xy), %d exceptional, %d failures"
          % (p, q, r, trials, clear, hit, wrong))
    assert wrong == 0


def translated(p, q, r, trials, seed=4):
    base = Base(p, q, r)
    m, D, E = base.m, base.D, base.E
    rng = random.Random(seed)
    I0, K = q - p + 1, p - 1
    blocks = list(range(p)) + list(range(q, q + p))
    missing, tried = 0, 0
    for _ in range(trials):
        x, y, s, t, U = random_pair(base, rng)
        B = D if x * y == -1 else 0
        found = False
        for R in blocks:
            for R2 in blocks:
                i0, j0 = I0 + R * r, I0 + R2 * r
                I = i0 if x == 1 else E - i0
                J = j0 if y == 1 else E - j0
                tried += 1
                if abs(coefficient(base, s, t, B + I * t + J * s + K * s * t)) >= 2:
                    found = True
                    break
            if found:
                break
        missing += not found
    print("translated positions, base (%d,%d,%d): %d pairs, %d without a "
          "coefficient of size 2 among the %d positions, %.1f positions tried "
          "on average" % (p, q, r, trials, missing, len(blocks) ** 2, tried / trials))


if __name__ == "__main__":
    run(5, 19, 191, [(2, 1)], 30)
    run(7, 13, 181, [(2, 1)], 30)
    run(7, 43, 601, [(2, 1), (3, 1)], 30)
    run(11, 113, 127, [(2, 1), (2, 3), (3, 1), (3, 2), (4, 1), (2, 5), (3, 4)], 12)
    one_index(5, 19, 191, 40)
    one_index(7, 13, 181, 25)
    one_index(5, 19, 1709, 25)
    translated(5, 19, 191, 40)
    translated(7, 13, 181, 30)
