#!/usr/bin/env python3
"""Checks for the section "Five primes: the smallest prime 3"
(Lean: Quinary/SmallFourThree.lean).

Notation as in small_four_check.py: B = Phi_pqrs, J = (1 - x^pqrs)/B,
    U_i(y) = [x^y] B * J_{<= i},     W_z(d) = sum_{d <= j <= z} b_j c_{z-j},
with b the coefficients of Phi_pq and c those of 1/Phi_pq.

Checked here, with exact integers, from the two power series:
  1. U_{r-d}(r) = 1 + W_r(d) for 1 <= d <= r                       (Lean: U_at_r);
  2. for (p-1)(q-1) < r < s < 2r and x = 2r - s: U_{x-d}(2r) = 1 + W_x(d) + W_r(s - r + d), 1 <= d <= x
                                                                    (Lean: U_at_two_r);
  3. for s < 2r, every p: if no prefix coefficient at the degrees r and 2r has absolute
     value >= 2, then lambda(2r - s) <= 1                           (Lean: Lam_two_r_le);
  4. p = 3, s < 2r, 3 | 2r - s: a prefix coefficient of absolute value >= 2 at degree r,
     or at degree 2r, or (when 3q | 2r - s) at degree 3r            (Lean: three_contra);
  5. p = 3: for every r < s < 3r some |U_i(y)| is at least 2, y <= 3r.
Usage: small_three_check.py [rmax]     (default 150)
"""
import sys

sys.dont_write_bytecode = True
from small_four_check import Ctx, primes_in, prefix_table, series  # noqa: E402


def row(B, J, y):
    """U_i(y) for i = 0 .. y - 1."""
    out, acc = [], 0
    for i in range(y):
        acc += J[i] * B[y - i]
        out.append(acc)
    return out


def quadruples(ps, rmax, qmax):
    for p in ps:
        for q in primes_in(p + 1, qmax):
            for r in primes_in(q + 1, rmax):
                for s in primes_in(r + 1, 2 * r):
                    yield p, q, r, s


def check_formulas(rmax):
    at_r = at_2r = 0
    for (p, q, r, s) in quadruples([3, 5, 7], rmax, 14):
        if (r + s) % 5:
            continue
        L = 2 * r
        B = series([p, q, r, s], L)
        J = series([p, q, r, s], L, inverse=True)
        C = Ctx(p, q, r, s)
        u = row(B, J, r)
        for d in range(1, r + 1):
            assert u[r - d] == 1 + C.W(r, d), (p, q, r, s, d)
            at_r += 1
        if r <= C.g:
            continue
        x = 2 * r - s
        u = row(B, J, 2 * r)
        for d in range(1, x + 1):
            assert u[x - d] == 1 + C.W(x, d) + C.W(r, s - r + d), (p, q, r, s, d)
            at_2r += 1
    return at_r, at_2r


def check_lambda(rmax):
    flat = total = 0
    for (p, q, r, s) in quadruples([3, 5, 7], rmax, 20):
        total += 1
        L = 2 * r
        B = series([p, q, r, s], L)
        J = series([p, q, r, s], L, inverse=True)
        if any(abs(v) >= 2 for v in row(B, J, r)):
            continue
        x = 2 * r - s
        if any(abs(v) >= 2 for v in row(B, J, 2 * r)[:x]):
            continue
        flat += 1
        assert Ctx(p, q, r, s).lam(x) <= 1, (p, q, r, s)
    return total, flat


def check_three(rmax):
    p = 3
    n1 = n2 = n3 = 0
    for (_, q, r, s) in quadruples([3], rmax, 24):
        x = 2 * r - s
        if x % 3:
            continue
        L = 3 * r
        B = series([p, q, r, s], L)
        J = series([p, q, r, s], L, inverse=True)
        if any(abs(v) >= 2 for v in row(B, J, r)):
            n1 += 1
        elif any(abs(v) >= 2 for v in row(B, J, 2 * r)[:x]):
            n2 += 1
        else:
            g = 2 * (q - 1)
            assert x % (3 * q) == 0, (q, r, s)
            assert any(v <= -2 for v in row(B, J, 3 * r)[3 * r - g:]), (q, r, s)
            n3 += 1
    return n1, n2, n3


def check_theorem(rmax):
    count = 0
    for q in primes_in(4, 24):
        for r in primes_in(q + 1, rmax):
            for s in primes_in(r + 1, 3 * r):
                assert any(abs(u) >= 2 for _, _, u in prefix_table(3, q, r, s)), (q, r, s)
                count += 1
    return count


if __name__ == "__main__":
    rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    print("degree r: %d coefficients agree; degree 2r: %d coefficients agree"
          % check_formulas(min(rmax, 100)))
    print("lambda(2r - s) <= 1: %d quadruples (p = 3, 5, 7), %d with flat prefixes at r and "
          "2r, all ok" % check_lambda(rmax))
    print("p = 3, 3 | 2r - s: witness at degree r in %d, at 2r in %d, at 3r in %d quadruples"
          % check_three(2 * rmax))
    print("theorem: a prefix coefficient of absolute value >= 2 in all %d quadruples "
          "(p = 3; q < 24; r < %d; s < 3r)" % (check_theorem(rmax), rmax))
