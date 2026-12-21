#!/usr/bin/env python3
"""Checks for the section "Elder's Theorem 47: the necessity of q = -1 mod p"
(Lean: Quinary/FortySeven.lean).

For primes p < q put n = pq, g = (p-1)(q-1), b_j = coefficients of Phi_pq,
  kappa(z, j) = coefficient of (1 + ... + x^(p-1))(1 - x^q) at z - j (0 if j > z),
  W_z(d) = - sum_{j<d} b_j kappa(z, j),
  E(delta, c) = W_{delta+p}(c) - W_{delta+p-1}(c) + W_delta(c).
For a prime r > q, m = pqr, the short sum that ends at y with a prefix of length c is
  S(y, c) = sum_{i<c} psi_m(i) a_m(y - i).

Checked here, with exact integers:
  1. the pair (delta, c) of the note has E(delta, c) = -2 (first family) or 2 (second family),
     for every pair p < q below the bound with q != -1 mod p; and for q = -1 mod p no pair
     1 <= c <= delta <= g has |E| >= 2;
  2. S(pr + delta, c) = E(delta, c) for r = 1 mod pq, and
     S(pr + pq - delta, g + 1 - c) = E(delta, c) for r = -1 mod pq, for two primes r each;
  3. the coefficient of Phi_pqrs at the predicted index, for s = +-1 mod pqr;
  4. the coefficient of Phi_pqrst at the predicted index, for s >= pr + pq in an arbitrary
     class and t = 1 mod pqrs.
Usage: forty_seven_check.py [bound on q, default 40]
"""
import sys

sys.dont_write_bytecode = True
from small_four_check import isprime, primes_in, series  # noqa: E402


def setup(p, q):
    n, g = p * q, (p - 1) * (q - 1)
    b = series([p, q], g) + [0] * (2 * n)

    def kappa(z, j):
        return int(j <= z and z - j < p) - int(q + j <= z and z - q - j < p)

    def W(z, d):
        return -sum(b[j] * kappa(z, j) for j in range(d))

    def E(delta, c):
        return W(delta + p, c) - W(delta + p - 1, c) + W(delta, c)

    return n, g, E


def pair(p, q):
    """(delta, c, value) as in the note; q != -1 mod p."""
    d = q - p
    if q > 2 * p:                      # first family, v = 0
        return q - p + 1, p * (q // p - 1) + 1, -2
    if (p - 1) % d == 0:               # second family
        nu = (p - 1) // d
        return nu * q + 1, nu * p + 2, 2
    h = p // d                         # first family, v = h
    return (h + 1) * q - p + 1, p * (h + 1) + 1, -2


def short(a, psi, y, c):
    return sum(psi[i] * a[y - i] for i in range(c))


def base(p, q, r, L):
    a = series([p, q, r], L)
    psi = [-x for x in series([p, q, r], L, inverse=True)]
    return a, psi


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    n_pairs = n_flat = n_short = 0
    for p in primes_in(3, bound):
        for q in primes_in(p + 2, bound):
            n, g, E = setup(p, q)
            if q % p == p - 1:
                if q < 24:
                    assert all(abs(E(dl, c)) <= 1 for dl in range(1, g + 1)
                               for c in range(1, dl + 1)), (p, q)
                    n_flat += 1
                continue
            dl, c, val = pair(p, q)
            assert 2 <= c <= dl <= g and dl + 1 <= c + p, (p, q)
            assert E(dl, c) == val, (p, q)
            n_pairs += 1
            for eps in (1, -1):
                found, r = 0, n + eps
                while found < 2:
                    if r > q and isprime(r):
                        y, cc = (p * r + dl, c) if eps == 1 else (p * r + n - dl, g + 1 - c)
                        a, psi = base(p, q, r, y + 1)
                        assert short(a, psi, y, cc) == val, (p, q, r)
                        assert y < p * r + p * q
                        found += 1
                        n_short += 1
                    r += n
    print(f"E(delta, c) = -2 or 2: {n_pairs} pairs (p, q) ok; "
          f"no |E| >= 2 for q = -1 mod p: {n_flat} pairs ok")
    print(f"short sums of the base pqr, r = +-1 mod pq: {n_short} cases ok")

    # the coefficient of Phi_pqrs, s = +-1 mod pqr
    n4 = 0
    for (p, q, r) in [(3, 7, 43), (3, 7, 41), (5, 7, 71), (5, 7, 139), (3, 13, 79)]:
        n, g, E = setup(p, q)
        m = n * r
        dl, c, val = pair(p, q)
        y, cc = (p * r + dl, c) if r % n == 1 else (p * r + n - dl, g + 1 - c)
        k = y - cc
        deg_psi = m - g * (r - 1)
        done = set()
        for s in [m * j + e for j in range(1, 40) for e in (-1, 1)]:
            if len(done) == 2:
                break
            if isprime(s) and s % m not in done:
                done.add(s % m)
                idx = s * k + cc if s % m == 1 else s * k + deg_psi - cc
                F = series([p, q, r, s], idx)
                assert F[idx] == (val if s % m == 1 else -val), (p, q, r, s)
                n4 += 1
        assert len(done) == 2
    print(f"coefficient of absolute value 2 in Phi_pqrs: {n4} polynomials ok")

    # the coefficient of Phi_pqrst, t = 1 mod pqrs, s >= pr + pq in any class
    n5 = 0
    for (p, q, r, s) in [(3, 7, 43, 151), (3, 7, 41, 149), (3, 7, 43, 157)]:
        n, g, E = setup(p, q)
        dl, c, val = pair(p, q)
        y, cc = (p * r + dl, c) if r % n == 1 else (p * r + n - dl, g + 1 - c)
        assert p * r + p * q <= s and isprime(s)
        M = n * r * s
        t = M + 1
        while not isprime(t):
            t += M
        # duality: S_M(cc - 1, y - cc + 1) = -S_m(y - cc, cc), a coefficient of Phi_Mt
        idx = t * (cc - 1) + (y - cc + 1)
        F = series([p, q, r, s, t], idx)
        assert F[idx] == -val, (p, q, r, s, t)
        n5 += 1
    print(f"coefficient of absolute value 2 in Phi_pqrst: {n5} polynomials ok")


if __name__ == "__main__":
    main()
