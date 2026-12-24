#!/usr/bin/env python3
"""Checks for the section "Five primes: no flat polynomial for t = +-1 mod pqrs"
(Lean: Quinary/Mirror.lean, Quinary/Top.lean and Quinary/PmOne.lean).

Notation: m = pqr, n = pq, g = (p-1)(q-1), D = phi(m), a_m the coefficients of Phi_m,
psi_m = (x^m - 1)/Phi_m, the cyclic array
    Q_c(Y) = sum_{n < c} a_m(n) psi_m((Y - n) mod m)          (0 < c <= D),
r = eps mod pq with eps = +-1, and d(e) = e for eps = 1, g + 1 - e for eps = -1.

Checked here, with exact integers:
  1. half turn (Lean: Qc_mirror, Qc_full): Q_c(m - Y) = Q_{D+1-c}(Y) and Q_{D+1}(Y) = 0;
  2. rows of a base (Lean: row_of_flat, pair_row): for a prime s = +-z mod m, the sum
     sum_{j<=k} a_m(j) Q_c(jz) is a short sum of Phi_ms and psi_ms, computed from their
     coefficients: it ends at ks + kz in the row c for s = -z, and at ks + m - kz in the row
     D + 1 - c for s = z;
  3. family A (Lean: no_top): for q = -1 mod p, 0 < v < r, N = r - v a multiple of pq and
     2N <= r + 1: in the row c = x + 1 - d(q - p + 2), x = (q - p + 2)r - qN, the columns jv
     hold -1 for j = 0, 0 for 0 < j < p and 1 for j = q, and a_m(j) = 1, 0, -1 for j < p,
     p <= j < q, j = q;
  4. families B and C (Lean: no_B5, no_C5, no_B3, no_C3), eps = -1, q = -1 mod p:
     p >= 5, row 2: the columns q + 1, jr + q (1 <= j < p) and q, q + v (1 < v < q,
     v = 1 mod p) hold -1;  p = 3: in the row 2r + 2 the columns pr and pr + v hold 1; in the
     row r + 1 - g the columns 0, r - 1, 2r - 2 hold -1, 0, -1;
  5. the three families with the fourth prime: for the least primes s > m in each class
     s = +-z mod m of 3. and 4., the short sum of 2., computed from the coefficients of
     Phi_pqrs and psi_pqrs, is 2 or -2.
Usage: pmone_check.py
"""
import random
import sys

sys.dont_write_bytecode = True
from small_four_check import isprime, series  # noqa: E402
from chain_check import base  # noqa: E402
from multi_check import cyc_column, dfun  # noqa: E402


def check_mirror():
    cnt = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 7, 13), (5, 7, 11)]:
        m, a, psi = base(p, q, r)
        D = (p - 1) * (q - 1) * (r - 1)
        cols = [cyc_column(m, a, psi, Y, D + 1) for Y in range(m)]
        for Y in range(m):
            assert cols[Y][D + 1] == 0, (p, q, r, Y)
            for c in range(D + 2):
                assert cols[(m - Y) % m][c] == cols[Y][D + 1 - c], (p, q, r, Y, c)
                cnt += 1
    print("1. half turn: %d entries agree" % cnt)


def short_sum(A4, P4, end, c):
    return sum(P4[n] * A4[end - n] for n in range(c) if n <= end)


def row_sum(m, a, psi, z, k, c):
    return sum(a[j] * cyc_column(m, a, psi, (j * z) % m, c)[c] for j in range(k + 1) if a[j])


def both_signs(m, D, z, k):
    """(sign, s) for the least primes s > m with s = z and s = -z mod m"""
    out = []
    for sign in (1, -1):
        s = m + (z if sign == 1 else m - z)
        while not (isprime(s) and s > k * z):
            s += m
        out.append((sign, s))
    return out


def short_of_row(p, q, r, m, D, s, sign, z, k, c):
    """the short sum of Phi_ms, psi_ms that equals sum_{j<=k} a_m(j) Q_c(jz)"""
    if sign == -1:
        end, row = k * s + k * z, c
    else:
        end, row = k * s + m - k * z, D + 1 - c
    assert 0 < row <= min(s, D) and end < (k + 1) * s
    A4 = series([p, q, r, s], end)
    P4 = [-h for h in series([p, q, r, s], row, inverse=True)]
    return short_sum(A4, P4, end, row)


def check_rows():
    random.seed(3)
    cnt = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 7, 13), (5, 7, 11)]:
        m, a, psi = base(p, q, r)
        D = (p - 1) * (q - 1) * (r - 1)
        units = [z for z in range(1, m // 4) if all(z % x for x in (p, q, r))]
        for z in random.sample(units, 8):
            k = random.randrange(1, min(7, m // z - 1) + 1)
            for sign, s in both_signs(m, D, z, k):
                for c in random.sample(range(1, D + 1), 12):
                    lhs = short_of_row(p, q, r, m, D, s, sign, z, k, c)
                    assert lhs == row_sum(m, a, psi, z, k, c), (p, q, r, s, z, k, c)
                    cnt += 1
    print("2. rows of a base: %d sums agree with the coefficients of Phi_pqrs" % cnt)


TRIPLES = [(3, 5, 29), (3, 5, 31), (3, 5, 59), (3, 5, 61), (3, 5, 89), (3, 5, 151),
           (3, 11, 67), (3, 11, 131), (3, 11, 197), (3, 11, 199), (3, 17, 101), (3, 17, 103),
           (5, 19, 191), (5, 19, 379), (5, 19, 569), (5, 19, 571), (7, 13, 181), (7, 13, 547),
           (11, 43, 2837)]


def top_row(p, q, r, v):
    d = dfun(p, q, r)
    theta = q - p + 2
    x = theta * r - q * (r - v)
    return x + 1 - d(theta)


def check_top():
    """returns the witnesses (p, q, r, z, k, c, value)"""
    wit = []
    for (p, q, r) in TRIPLES:
        n, g = p * q, (p - 1) * (q - 1)
        assert r % n in (1, n - 1) and q % p == p - 1 and (p - 1) * q < r
        m, a, psi = base(p, q, r)
        D = (p - 1) * (q - 1) * (r - 1)
        assert [a[j] for j in range(q + 1)] == [1] * p + [0] * (q - p) + [-1]
        for N in range(n, r, n):
            v = r - N
            if 2 * N > r + 1:
                continue
            c = top_row(p, q, r, v)
            assert 0 < c <= D
            ent = [cyc_column(m, a, psi, (j * v) % m, c)[c] for j in list(range(p)) + [q]]
            assert ent == [-1] + [0] * (p - 1) + [1], (p, q, r, v, ent)
            wit.append((p, q, r, v, q, c, -2))
    print("3. family A: %d classes v with pq | r - v and 2(r - v) <= r + 1 of %d triples; "
          "the row has the entries -1, 0, ..., 0, 1" % (len(wit), len(TRIPLES)))
    return wit


def check_bc():
    """returns the witnesses (p, q, r, z, y, c, value): the pair y, y + z, or y = None for
    the three columns 0, z, 2z"""
    wit = []
    nb = nc = 0
    for (p, q, r) in TRIPLES:
        n, g = p * q, (p - 1) * (q - 1)
        if r % n != n - 1:
            continue
        m, a, psi = base(p, q, r)

        def Q(c, Y):
            return cyc_column(m, a, psi, Y % m, c)[c]

        for j in range(1, p):
            z = j * r - 1
            if p == 3:
                if j == 2:
                    assert z % 3 == 0
                    continue
                c = r + 1 - g
                assert [Q(c, i * z) for i in range(3)] == [-1, 0, -1], (p, q, r)
                wit.append((p, q, r, z, None, c, -2))
            else:
                assert Q(2, q + 1) == -1 and Q(2, j * r + q) == -1, (p, q, r, j)
                wit.append((p, q, r, z, q + 1, 2, -2))
            nb += 1
        for v in range(p + 1, q, p):
            if p == 3:
                c = 2 * r + 2
                assert Q(c, p * r) == 1 and Q(c, p * r + v) == 1, (p, q, r, v)
                wit.append((p, q, r, v, p * r, c, 2))
            else:
                assert Q(2, q) == -1 and Q(2, q + v) == -1, (p, q, r, v)
                wit.append((p, q, r, v, q, 2, -2))
            nc += 1
    print("4. families B and C: %d classes of B and %d of C; the rows have the stated entries"
          % (nb, nc))
    return wit


def check_fourth(top, bc):
    cnt = 0
    for (p, q, r, v, k, c, val) in top:
        m = p * q * r
        if m > 2000:
            continue
        D = (p - 1) * (q - 1) * (r - 1)
        for sign, s in both_signs(m, D, v, k):
            assert short_of_row(p, q, r, m, D, s, sign, v, k, c) == val, (p, q, r, s, v)
            cnt += 1
    for (p, q, r, z, y, c, val) in bc:
        m = p * q * r
        if m > 40000 or not all(z % x for x in (p, q, r)):
            continue  # j = p - 1 in family B is a multiple of p: no prime s in that class
        D = (p - 1) * (q - 1) * (r - 1)
        if y is None:
            for sign, s in both_signs(m, D, z, 2):
                assert short_of_row(p, q, r, m, D, s, sign, z, 2, c) == val, (p, q, r, s, z)
                cnt += 1
            continue
        for sign, s in both_signs(m, D, z, 1):
            # the pair y, y + z in the row c: a short sum that ends at s + y0
            y0 = y if sign == 1 else y + z
            A4 = series([p, q, r, s], s + y0)
            P4 = [-h for h in series([p, q, r, s], c, inverse=True)]
            assert short_sum(A4, P4, s + y0, c) == val, (p, q, r, s, z)
            cnt += 1
    print("5. with the fourth prime: %d short sums of Phi_pqrs and psi_pqrs equal 2 or -2"
          % cnt)


if __name__ == "__main__":
    check_mirror()
    check_rows()
    top = check_top()
    bc = check_bc()
    check_fourth(top, bc)
