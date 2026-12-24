#!/usr/bin/env python3
"""Checks for the section "Five primes: the fourth prime between pr and qr"
(Lean: Quinary/Column.lean).

Notation: m = pqr, a_m the coefficients of Phi_m, psi_m = (x^m - 1)/Phi_m, g = (p-1)(q-1),
    R_z(c) = sum_{n < c} a_m(n) psi_m(z - n),
    W_z(d) = sum_{d <= j <= z} b_j c_{z-j}   (b: Phi_pq, c: 1/Phi_pq),
    Lam(z) = -(1 - p[p | z])(1 - q[q | z]) for z > 0, Lam(0) = 0,
    sigma(c) = sum of Lam(z - k r) over c <= k <= z/r, k = c mod p.

Checked here, with exact integers:
  1. Phi_pqr at every degree (Lean: apqr_all):  a_m(i) = sum_{l <= i/r} b_l c_{i - l r};
  2. the column at the centers (Lean: R_eq'): for g < r, pr <= z < qr, z prime to pqr,
     x = z - c0 r, c0 < p, 1 <= d <= g:   R_z(x + 1 - d) = - sum_l b_l W_{x - l r}(d);
  3. the chain (Lean: sig_step, sig_p): sum_l b_l Lam(x - l r) = sigma(c0) - sigma(c0 + 1)
     for c0 < p, and sigma(p) = sigma(0) + 1;
  4. the theorem (Lean: no_column): for every z prime to pqr with pr <= z < qr some R_z(c)
     is negative (from the power series), and the chain sigma(0) <= ... <= sigma(p) fails
     (arithmetic only, a larger range).
Usage: column_check.py
"""
import sys
from math import gcd

sys.dont_write_bytecode = True
from small_four_check import Ctx, primes_in, series  # noqa: E402


def lam(p, q, z):
    if z <= 0:
        return 0
    return -(1 - (p if z % p == 0 else 0)) * (1 - (q if z % q == 0 else 0))


def sigma(p, q, r, z, c):
    return sum(lam(p, q, z - k * r) for k in range(c, z // r + 1, p))


def check_all_degrees():
    count = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 17), (3, 7, 43), (5, 7, 11), (5, 7, 37), (3, 11, 23)]:
        m = p * q * r
        a3 = series([p, q, r], m)
        C = Ctx(p, q, r, r + 2)
        b = C.b + [0] * m
        for i in range(m):
            assert a3[i] == sum(b[l] * C.c[(i - l * r) % C.n] for l in range(i // r + 1)), \
                (p, q, r, i)
            count += 1
    return count


def columns(p, q, r, step):
    """All (z, R_z) with pr <= z < qr, z prime to pqr, every step-th one."""
    m = p * q * r
    L = q * r
    a3 = series([p, q, r], L)
    psi3 = [-h for h in series([p, q, r], L, inverse=True)]
    zs = [z for z in range(p * r, L) if gcd(z, m) == 1]
    for z in zs[::step]:
        R, acc = [0], 0
        for n in range(z):
            acc += a3[n] * psi3[z - n]
            R.append(acc)
        yield z, R


def check_centers():
    count = 0
    for p in [3, 5]:
        for q in primes_in(p + 1, 3 * p + 6)[:3]:
            g = (p - 1) * (q - 1)
            for r in primes_in(g + 1, g + 60)[::2]:
                C = Ctx(p, q, r, r + 2)
                b = C.b + [0] * (q + 1)
                for z, R in columns(p, q, r, 9):
                    for c0 in range(p):
                        x = z - c0 * r
                        for d in range(1, g + 1):
                            rhs = -sum(b[l] * C.W(x - l * r, d) for l in range(x // r + 1))
                            assert R[x + 1 - d] == rhs, (p, q, r, z, c0, d)
                            count += 1
    return count


def check_chain_identity():
    count = 0
    for p in [3, 5, 7]:
        for q in primes_in(p + 1, 30):
            g = (p - 1) * (q - 1)
            b = series([p, q], g) + [0] * (q + 1)
            for r in primes_in(g + 1, g + 80)[:4]:
                for z in range(p * r, q * r):
                    if gcd(z, p * q * r) != 1:
                        continue
                    for c0 in range(p):
                        x = z - c0 * r
                        lhs = sum(b[l] * lam(p, q, x - l * r) for l in range(x // r + 1))
                        assert lhs == sigma(p, q, r, z, c0) - sigma(p, q, r, z, c0 + 1), \
                            (p, q, r, z, c0)
                        count += 1
                    assert sigma(p, q, r, z, p) == sigma(p, q, r, z, 0) + 1
    return count


def check_theorem_series():
    count = 0
    for p in [3, 5]:
        for q in primes_in(p + 1, 3 * p + 6)[:3]:
            g = (p - 1) * (q - 1)
            for r in primes_in(g + 1, g + 60)[::2]:
                for z, R in columns(p, q, r, 1):
                    assert min(R) < 0, (p, q, r, z)
                    count += 1
    return count


def check_theorem_chain():
    count = 0
    for p in [3, 5, 7, 11]:
        for q in primes_in(p + 1, 60):
            g = (p - 1) * (q - 1)
            for r in primes_in(g + 1, g + 400)[:12]:
                for s in primes_in(p * r + 1, q * r):
                    sig = [sigma(p, q, r, s, c) for c in range(p + 1)]
                    assert any(sig[c] > sig[c + 1] for c in range(p)), (p, q, r, s)
                    count += 1
    return count


if __name__ == "__main__":
    print("Phi_pqr at every degree: %d coefficients agree" % check_all_degrees())
    print("column at the centers: %d values agree" % check_centers())
    print("chain identity: %d sums agree" % check_chain_identity())
    print("theorem, from the power series: %d columns z (prime to pqr, pr <= z < qr), "
          "each with a negative R_z(c)" % check_theorem_series())
    print("theorem, the chain fails: %d quadruples (p = 3, 5, 7, 11; q < 60; pr < s < qr)"
          % check_theorem_chain())
