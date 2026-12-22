#!/usr/bin/env python3
"""Checks for the section "Five primes: sums of several shifted entries of a row"
(Lean: Quinary/Multi.lean and Quinary/Tall.lean).

Notation: m = pqr, n = pq, g = (p-1)(q-1), a_m the coefficients of Phi_m,
psi_m = (x^m - 1)/Phi_m, and the cyclic array
    Q_c(Y) = sum_{n < c} a_m(n) psi_m((Y - n) mod m)          (0 < c <= phi(m)).

Checked here, with exact integers:
  1. sums of several shifted entries (Lean: short_multi): for a prime s not dividing m,
     k >= 1, y0 < s and 0 < c <= min(s, phi(m)),
        sum_{n<c} psi_ms(n) a_ms(ks + y0 - n) = sum_{j<=k} a_m(j) Q_c((k - j)s + y0);
  2. columns with one nonzero entry (Lean: col_small): for r = +-1 mod pq, g < r and
     z = t0 r - N > 0 with t0 < p, pq | N: Q_c(z) = 1 for c = (z mod r) + 1 - d(1) and 0 for
     every other c, where d(e) = e for r = 1 mod pq and g + 1 - e for r = -1 mod pq;
  3. the column of kz (Lean: col_top): for x = pr - M with pq | M, r < x < pr, c0 < p:
     Q_c(x + c0 r) = -1 for c = x + 1 - d(e), 1 <= e <= p;
  4. the theorem (Lean: no_tall): for r = +-1 mod pq, g < r, z = hr + v with 1 <= h <= p - 2,
     0 < v < r, pq | r - v, and k = ceil(p / (h + 1)): some row c = pr - k(r - v) + 1 - d(e),
     1 <= e <= p, has Q_c(0) + Q_c(z) + ... + Q_c(kz) = -2.
Usage: multi_check.py
"""
import random
import sys

sys.dont_write_bytecode = True
from small_four_check import isprime, series  # noqa: E402
from chain_check import base  # noqa: E402


def cyc_column(m, a, psi, Y, cmax):
    """[Q_0(Y), ..., Q_cmax(Y)]"""
    out, acc = [0], 0
    for n in range(cmax):
        acc += a[n] * psi[(Y - n) % m]
        out.append(acc)
    return out


def check_multi():
    random.seed(2)
    cnt = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 7, 13), (5, 7, 11)]:
        m, a, psi = base(p, q, r)
        D = (p - 1) * (q - 1) * (r - 1)
        ss = [s for s in range(r + 1, 2 * m) if isprime(s) and m % s]
        for s in random.sample(ss, 8):
            kmax = 4
            top = s * (kmax + 1)
            A4 = series([p, q, r, s], top)
            P4 = [-h for h in series([p, q, r, s], s, inverse=True)]
            cols = {}
            for _ in range(250):
                k = random.randrange(1, kmax + 1)
                y0 = random.randrange(0, s)
                c = random.randrange(1, min(s, D) + 1)
                lhs = sum(P4[n] * A4[s * k + y0 - n] for n in range(c) if n <= s * k + y0)
                rhs = 0
                for j in range(k + 1):
                    Y = (s * (k - j) + y0) % m
                    if Y not in cols:
                        cols[Y] = cyc_column(m, a, psi, Y, min(s, D))
                    rhs += a[j] * cols[Y][c]
                assert lhs == rhs, (p, q, r, s, k, y0, c)
                cnt += 1
    print("1. sums of several shifted entries: %d sums agree" % cnt)


BASES = [(3, 5, 29), (3, 5, 31), (3, 5, 59), (3, 5, 61), (3, 11, 67), (3, 11, 131),
         (5, 19, 191), (5, 19, 379), (5, 7, 71), (5, 7, 139), (7, 13, 181), (7, 13, 547)]


def dfun(p, q, r):
    n, g = p * q, (p - 1) * (q - 1)
    return (lambda e: e) if r % n == 1 else (lambda e: g + 1 - e)


def check_columns():
    one = top = 0
    for (p, q, r) in BASES:
        n, g = p * q, (p - 1) * (q - 1)
        assert r % n in (1, n - 1) and g < r
        m, a, psi = base(p, q, r)
        d = dfun(p, q, r)
        for t0 in range(1, p):
            for N in range(0, t0 * r, n):
                z = t0 * r - N
                if z % r == 0:
                    continue
                col = cyc_column(m, a, psi, z, p * r)
                for c in range(1, p * r + 1):
                    assert col[c] == (1 if c + d(1) == z % r + 1 else 0), (p, q, r, z, c)
                    one += 1
        for M in range(n, (p - 1) * r, n):
            x = p * r - M
            for c0 in range(p):
                y = x + c0 * r
                if y % r == 0:
                    continue
                col = cyc_column(m, a, psi, y, x + 1)
                for e in range(1, p + 1):
                    assert col[x + 1 - d(e)] == -1, (p, q, r, M, c0, e)
                    top += 1
    print("2. columns with one nonzero entry: %d entries agree" % one)
    print("3. column of kz: %d entries equal -1" % top)


def check_theorem():
    classes = 0
    for (p, q, r) in BASES:
        n, g = p * q, (p - 1) * (q - 1)
        m, a, psi = base(p, q, r)
        d = dfun(p, q, r)
        for h in range(1, p - 1):
            k = -(-p // (h + 1))
            assert 2 <= k < p
            for v in range(1, r):
                if (r - v) % n:
                    continue
                z = h * r + v
                x = p * r - k * (r - v)
                cols = [cyc_column(m, a, psi, j * z, x + 1) for j in range(k + 1)]
                rows = [x + 1 - d(e) for e in range(1, p + 1)]
                sums = [sum(col[c] for col in cols) for c in rows]
                assert -2 in sums, (p, q, r, h, v)
                assert sum(1 for t in sums if t == -2) >= p - (k - 1), (p, q, r, h, v)
                classes += 1
    print("4. theorem: %d classes z = hr + v with h >= 1 and pq | r - v; each has a row with "
          "sum -2" % classes)


if __name__ == "__main__":
    check_multi()
    check_columns()
    check_theorem()
