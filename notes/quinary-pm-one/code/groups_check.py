#!/usr/bin/env python3
"""Checks for the section "Five primes: the fourth prime between qr and (p-1)qr"
(Lean: Quinary/Groups.lean).

Notation: m = pqr, a_m the coefficients of Phi_m, psi_m = (x^m - 1)/Phi_m, g = (p-1)(q-1),
    R_z(c) = sum_{n < c} a_m(n) psi_m(z - n),
    W_z(d) = sum_{d <= j <= z} b_j c_{z-j}   (b: Phi_pq, c: 1/Phi_pq),
    Lam(z) = -(1 - p[p | z])(1 - q[q | z]) for z > 0, Lam(0) = 0,
    T(alpha) = sum_{l <= z/r - alpha} b_l Lam(z - (alpha + l) r).

Checked here, with exact integers:
  1. psi_pqr = Phi_pq(x) psi_pq(x^r), coefficient by coefficient (Lean: psi_pqr_all);
  2. the column at every center (Lean: R_eq_all): for g < r, z prime to pqr, alpha0 r <= z
     with psi_pq(alpha0) != 0, x = z - alpha0 r, 1 <= d <= min(g, x):
        R_z(x + 1 - d) = psi_pq(alpha0) sum_l b_l W_{x - l r}(d);
  3. the group sums (Lean: group_sum): for a = 0 and a = q,
        sum_{i < p, a + i <= z/r} T(a + i) = sum of Lam(z - k r) over k = a + j q <= z/r, j < p;
  4. the theorem (Lean: lt_qr_of_column): for every z prime to pqr with qr <= z < (p-1)qr,
     G = sum_{j >= 1, jq <= z/r} Lam(z - j q r) is neither 0 nor 1 (arithmetic only), and some
     R_z(c) is negative (from the power series, small cases).
Usage: groups_check.py
"""
import sys
from math import gcd

sys.dont_write_bytecode = True
from small_four_check import Ctx, primes_in, series  # noqa: E402


def lam(p, q, z):
    if z <= 0:
        return 0
    return -(1 - (p if z % p == 0 else 0)) * (1 - (q if z % q == 0 else 0))


def psi_pq(p, q, a):
    return (1 if q <= a < q + p else 0) - (1 if a < p else 0)


def check_psi():
    count = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 17), (3, 7, 43), (5, 7, 11), (5, 7, 37), (3, 11, 23)]:
        m = p * q * r
        g = (p - 1) * (q - 1)
        psi3 = [-h for h in series([p, q, r], m, inverse=True)]
        b = series([p, q], g) + [0] * m
        for y in range(m - g * (r - 1) + 1):
            assert psi3[y] == sum(psi_pq(p, q, a) * b[y - a * r] for a in range(y // r + 1)), \
                (p, q, r, y)
            count += 1
    return count


def columns(p, q, r, lo, hi, step):
    m = p * q * r
    a3 = series([p, q, r], hi)
    psi3 = [-h for h in series([p, q, r], hi, inverse=True)]
    zs = [z for z in range(lo, hi) if gcd(z, m) == 1]
    for z in zs[::step]:
        R, acc = [0], 0
        for n in range(z):
            acc += a3[n] * psi3[z - n]
            R.append(acc)
        yield z, R


def check_centers():
    count = 0
    for (p, q) in [(3, 5), (3, 7), (5, 7)]:
        g = (p - 1) * (q - 1)
        for r in primes_in(g + 1, g + 40)[:2]:
            C = Ctx(p, q, r, r + 2)
            b = C.b + [0] * (p * q)
            for z, R in columns(p, q, r, r, (p - 1) * q * r, 13):
                for al in range(z // r + 1):
                    sgn = psi_pq(p, q, al)
                    if sgn == 0:
                        continue
                    x = z - al * r
                    for d in range(1, min(g, x) + 1):
                        rhs = sgn * sum(b[l] * C.W(x - l * r, d) for l in range(x // r + 1))
                        assert R[x + 1 - d] == rhs, (p, q, r, z, al, d)
                        count += 1
    return count


def check_groups_and_theorem():
    sums = cases = 0
    for p in [3, 5, 7]:
        for q in primes_in(p + 1, 30):
            g = (p - 1) * (q - 1)
            b = series([p, q], g) + [0] * (p * q + 5)
            for r in primes_in(g + 1, g + 200)[:3]:
                m = p * q * r
                for z in range(q * r, (p - 1) * q * r):
                    if gcd(z, m) != 1:
                        continue
                    h = z // r
                    L = [lam(p, q, z - k * r) for k in range(h + 1)]

                    def T(al):
                        return sum(b[l] * L[al + l] for l in range(h - al + 1))

                    G = sum(L[k] for k in range(q, h + 1, q))
                    assert sum(T(al) for al in range(p)) == G - 1, (p, q, r, z)
                    assert sum(T(al) for al in range(q, q + p) if al <= h) == G, (p, q, r, z)
                    sums += 2
                    assert G < 0 or G > 1, (p, q, r, z)
                    cases += 1
    return sums, cases


def check_theorem_series():
    count = 0
    for (p, q) in [(3, 5), (3, 7), (5, 7)]:
        g = (p - 1) * (q - 1)
        for r in primes_in(g + 1, g + 40)[:2]:
            for z, R in columns(p, q, r, q * r, (p - 1) * q * r, 1):
                assert min(R) < 0, (p, q, r, z)
                count += 1
    return count


if __name__ == "__main__":
    print("psi_pqr = Phi_pq(x) psi_pq(x^r): %d coefficients agree" % check_psi())
    print("column at every center: %d values agree" % check_centers())
    print("group sums: %d sums agree; G is not 0 or 1 in all %d cases "
          "(p = 3, 5, 7; q < 30; qr <= z < (p-1)qr)" % check_groups_and_theorem())
    print("theorem, from the power series: %d columns z, each with a negative R_z(c)"
          % check_theorem_series())
