#!/usr/bin/env python3
"""Checks for the section "Five primes: the fourth prime away from the multiples of pqr"
(Lean: Quinary/Reflect.lean).

Notation: m = pqr, D = phi(m), a_m the coefficients of Phi_m, psi_m = (x^m - 1)/Phi_m,
    R_z(c) = sum_{n < c} a_m(n) psi_m(z - n)   (0 < z < m, 0 <= c <= z + 1).

Checked here, with exact integers:
  1. duality at degree s for every prime s not dividing m, also s > m (Lean: short_at_mod):
        sum_{n<c} psi_ms(n) a_ms(s - n) = sum_{n<c} a_m(n) psi_m((s - n) mod m) - a_m(1),
     and (s - n) mod m = z - n for n < c <= z = s mod m;
  2. reflection (Lean: column_reflect_eq): for 0 < z < m and 0 < c <= m - z,
        R_{m-z}(c) = R_z(min(D + 1 - c, z + 1)),   and R_z(z + 1) = 0;
  3. the theorem (Lean: near_of_column): for g = (p-1)(q-1) < r and z prime to pqr, if the
     columns of z and of m - z have no negative entry, then w = min(z, m - z) is below (p-1)r
     and every w - kr > 0 is prime to pq.  The script lists how many z pass this test.
Usage: reflect_check.py
"""
import sys
from math import gcd

sys.dont_write_bytecode = True
from small_four_check import isprime, primes_in, series  # noqa: E402


def base(p, q, r):
    m = p * q * r
    a = series([p, q, r], m)
    psi = [-h for h in series([p, q, r], m, inverse=True)]
    psi[m] = 0  # the series of -1/Phi_m is psi_m repeated with period m
    D = (p - 1) * (q - 1) * (r - 1)
    assert all(v == 0 for v in a[D + 1:]) and all(v == 0 for v in psi[m - D + 1:])
    return m, D, a, psi


def column(a, psi, z):
    """[R_z(0), ..., R_z(z + 1)]"""
    R, acc = [0], 0
    for n in range(z + 1):
        acc += a[n] * psi[z - n]
        R.append(acc)
    return R


def check_duality():
    count = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 7, 13), (5, 7, 11)]:
        m, D, a, psi = base(p, q, r)
        cands = [s for s in range(r + 1, 4 * m) if isprime(s) and m % s != 0]
        for s in cands[::7][:14]:
            A4 = series([p, q, r, s], s)
            P4 = [-h for h in series([p, q, r, s], s, inverse=True)]
            z = s % m
            lhs = rhs = 0
            for c in range(1, min(s, D + 2) + 1):
                n = c - 1
                lhs += P4[n] * A4[s - n]
                rhs += a[n] * psi[(s - n) % m] if n <= D else 0
                if c <= z:
                    assert (s - n) % m == z - n
                assert lhs == rhs - a[1], (p, q, r, s, c)
                count += 1
    return count


def check_reflection():
    count = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 7, 13), (5, 7, 11), (3, 5, 31)]:
        m, D, a, psi = base(p, q, r)
        for z in range(1, m):
            R = column(a, psi, z)
            assert R[z + 1] == 0
            if z > m - z:
                continue
            R2 = column(a, psi, m - z)
            for c in range(1, m - z + 1):
                assert R2[c] == R[min(max(D + 1 - c, 0), z + 1)], (p, q, r, z, c)
                count += 1
            for c in range(1, z + 1):
                assert R[c] == R2[min(max(D + 1 - c, 0), m - z + 1)], (p, q, r, z, c)
                count += 1
    return count


def check_theorem():
    cols = passed = 0
    for (p, q) in [(3, 5), (3, 7), (3, 11), (5, 7), (5, 11), (5, 19), (7, 11)]:
        g = (p - 1) * (q - 1)
        for r in primes_in(g + 1, g + 60)[:3]:
            m, D, a, psi = base(p, q, r)
            for z in range(1, m // 2 + 1):
                if gcd(z, m) != 1:
                    continue
                cols += 1
                ok = min(column(a, psi, z)[1:z + 1]) >= 0 and \
                    min(column(a, psi, m - z)[1:m - z + 1]) >= 0
                if ok:
                    passed += 1
                    assert z < (p - 1) * r, (p, q, r, z)
                    assert all(gcd(z - k * r, p * q) == 1 for k in range(z // r + 1)), (p, q, r, z)
    return cols, passed


if __name__ == "__main__":
    print("duality at degree s, also s > m: %d sums agree" % check_duality())
    print("reflection: %d values agree" % check_reflection())
    print("theorem: %d pairs of columns z, m - z; %d have no negative entry, "
          "all with z < (p-1)r and every z - kr prime to pq" % check_theorem())
