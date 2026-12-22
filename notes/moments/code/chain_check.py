#!/usr/bin/env python3
"""Checks for the section "Five primes: the classes near a multiple of pqr"
(Lean: Quinary/Pair.lean and Quinary/Chain.lean).

Notation: m = pqr, n = pq, g = (p-1)(q-1), a_m the coefficients of Phi_m,
psi_m = (x^m - 1)/Phi_m, b the coefficients of Phi_pq,
    R_x(c) = sum_{n < c} a_m(n) psi_m(x - n)          (0 <= c <= x + 1),
    K(x, c) = sum_{n < min(c, x+1)} a_m(n) b(x - n).

Checked here, with exact integers:
  1. sums of two shifted rows (Lean: short_pair): for a prime s not dividing m, y0 < min(s, m),
     x1 = (s + y0) mod m and 0 < c <= min(y0, x1) + 1, c <= s,
        sum_{n<c} psi_ms(n) a_ms(s + y0 - n) = R_{x1}(c) + a_m(1) R_{y0}(c);
  2. the column of pr (Lean: spike_pr, K_mid): for g < r, 2 <= k <= p, (k-1)r < c <= kr,
        R_{pr}(c) = 1 - K(kr, c),   and K(kr, c) = 0 when k < p and r = +-1 mod pq;
  3. the binary values used (Lean: W_mul_self, W_succ_self, W_pred_self, W_top_self,
     W_top_succ), from the tails W_z(d) = sum_{j >= d} b_j c(z - j), c the coefficients of
     1/Phi_pq;
  4. the theorem (Lean: classes_of_flat), from the columns alone: for r = +-1 mod pq,
     q = -1 mod p, g < r and w = hr + v prime to pqr with h <= p - 2, 0 < v < r: if the column
     of w has no negative entry and |R_{pr}(c) + R_{pr-w}(c)| <= 1 for 0 < c <= pr - w + 1,
     then pq | r - v, or r = -1 mod pq and v = r - 1, or r = -1 mod pq, h = 0, v < q and
     v = 1 mod p.
Usage: chain_check.py
"""
import random
import sys
from itertools import accumulate
from math import gcd

sys.dont_write_bytecode = True
from small_four_check import isprime, series  # noqa: E402


def base(p, q, r):
    m = p * q * r
    a = series([p, q, r], m)
    psi = [-h for h in series([p, q, r], m, inverse=True)]
    psi[m] = 0
    return m, a, psi


def column(a, psi, x):
    """[R_x(0), ..., R_x(x + 1)]"""
    return [0] + list(accumulate(a[n] * psi[x - n] for n in range(x + 1)))


def check_pairs():
    random.seed(1)
    cnt = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 7, 13), (5, 7, 11), (3, 5, 29)]:
        m, a, psi = base(p, q, r)
        cols = {}
        ss = [s for s in range(r + 1, 3 * m) if isprime(s) and m % s]
        for s in random.sample(ss, 10):
            A4 = series([p, q, r, s], 2 * s)
            P4 = [-h for h in series([p, q, r, s], 2 * s, inverse=True)]
            for _ in range(300):
                y0 = random.randrange(0, min(s, m))
                x1 = (s + y0) % m
                c = random.randrange(1, min(y0, x1, s - 1) + 2)
                for x in (x1, y0):
                    if x not in cols:
                        cols[x] = column(a, psi, x)
                lhs = sum(P4[n] * A4[s + y0 - n] for n in range(c))
                assert lhs == cols[x1][c] + a[1] * cols[y0][c], (p, q, r, s, y0, c)
                cnt += 1
    print("1. sums of two shifted rows: %d sums agree" % cnt)


def phi_pq(p, q):
    g = (p - 1) * (q - 1)
    return series([p, q], g)[: g + 1]


def check_spike():
    cnt = zero = 0
    for (p, q, r) in [(3, 5, 11), (3, 5, 29), (3, 5, 31), (3, 7, 13), (3, 7, 41), (3, 7, 43),
                      (5, 7, 29), (5, 7, 71), (5, 7, 139), (3, 11, 67), (5, 19, 191)]:
        g = (p - 1) * (q - 1)
        assert g < r
        m, a, psi = base(p, q, r)
        b = phi_pq(p, q)
        R = column(a, psi, p * r)
        near = r % (p * q) in (1, p * q - 1)
        for k in range(2, p + 1):
            x = k * r
            Kx = [0] + list(accumulate(a[n] * (b[x - n] if x - n <= g else 0)
                                       for n in range(x + 1)))
            for c in range((k - 1) * r + 1, k * r + 1):
                assert R[c] == 1 - Kx[c], (p, q, r, k, c)
                cnt += 1
                if k < p and near:
                    assert Kx[c] == 0, (p, q, r, k, c)
                    zero += 1
    print("2. column of pr: %d entries agree; K(kr, c) = 0 in %d entries (k < p, r = +-1)"
          % (cnt, zero))


def check_binary():
    cnt = 0
    for (p, q) in [(3, 5), (3, 11), (3, 17), (3, 23), (5, 19), (5, 29), (7, 13), (7, 41),
                   (11, 43), (13, 103)]:
        assert q % p == p - 1
        n, g = p * q, (p - 1) * (q - 1)
        b = phi_pq(p, q)

        def cz(z):
            z %= n
            return (1 if z < p else 0) - (1 if q <= z < q + p else 0)

        def W(z, d):
            return sum(b[j] * cz(z - j) for j in range(d, min(z, g) + 1))

        for u in range(p, q, p):
            assert W(u, u) == 1 and W(u + 1, u) == 0 and W(u - 1, u) == 0, (p, q, u)
            cnt += 3
        assert W(q + 1, q + 1) == 0 and W(q + 2, q + 1) == -1, (p, q)
        cnt += 2
        for z in range(1, p):
            assert all(W(z, d) == (-1 if d == 1 else 0) for d in range(1, g + 1)), (p, q, z)
            cnt += g
    print("3. binary values: %d values agree" % cnt)


def check_theorem():
    tested = passed = 0
    fam = {"A": 0, "B": 0, "C": 0}
    size = {"A": 0, "B": 0, "C": 0}
    for (p, q, r) in [(3, 5, 29), (3, 5, 31), (3, 5, 59), (3, 5, 61), (3, 11, 67),
                      (3, 11, 131), (3, 17, 101), (3, 17, 103), (3, 23, 137), (3, 23, 139),
                      (5, 19, 191), (5, 19, 379), (7, 13, 181), (7, 13, 547)]:
        n, g = p * q, (p - 1) * (q - 1)
        assert r % n in (1, n - 1) and q % p == p - 1 and g < r
        neg = r % n == n - 1
        m, a, psi = base(p, q, r)
        Rpr = column(a, psi, p * r)
        for h in range(p - 1):
            for v in range(1, r):
                w = h * r + v
                if gcd(w, m) != 1:
                    continue
                tested += 1
                kinds = [name for name, ok in (
                    ("A", (r - v) % n == 0),
                    ("B", neg and v == r - 1),
                    ("C", neg and h == 0 and v < q and v % p == 1)) if ok]
                for name in kinds:
                    size[name] += 1
                if min(column(a, psi, w)[: w + 1]) < 0:
                    continue
                Ry = column(a, psi, p * r - w)
                if any(abs(Rpr[c] + Ry[c]) > 1 for c in range(1, p * r - w + 2)):
                    continue
                passed += 1
                assert kinds, (p, q, r, h, v)
                for name in kinds:
                    fam[name] += 1
    print("4. theorem, from the columns: %d classes w = hr + v prime to pqr; %d pass both "
          "tests, all in the three families (pq | r - v: %d of %d, v = r - 1: %d of %d, "
          "h = 0 and v = 1 mod p below q: %d of %d)"
          % (tested, passed, fam["A"], size["A"], fam["B"], size["B"], fam["C"], size["C"]))


if __name__ == "__main__":
    check_pairs()
    check_spike()
    check_binary()
    check_theorem()
