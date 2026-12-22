#!/usr/bin/env python3
"""Checks for the section "Five primes: the fourth prime between pr and (p+1)r"
(Lean: Quinary/Strip.lean).

Notation: m = pqr, a_n the coefficients of Phi_n, psi_n = (x^n - 1)/Phi_n,
    R(c) = sum_{n < c} a_m(n) psi_m(s - n),
    W_z(d) = sum_{d <= j <= z} b_j c_{z-j}   (b: Phi_pq, c: 1/Phi_pq).

Checked here, with exact integers, from the power series:
  1. duality at degree s (Lean: short_at): for a prime s < m not dividing m and 0 < c <= s,
       sum_{n<c} psi_ms(n) a_ms(s - n) = R(c) - a_m(1),   and a_m(1) = 1;
  2. the sums R at the centers (Lean: R_eq): for (p-1)(q-1) < r, pr < s < (p+1)r,
     x = s - c0 r, c0 < p, 1 <= d <= (p-1)(q-1):
       R(x + 1 - d) = -(W_x(d) - W_{x-r}(d) + W_{x-pr}(d));
  3. the theorem: for pr < s < (p+1)r either a short sum of the base pqr that ends below s
     has absolute value >= 2, or some R(c) is negative (Lean: exists_coeff_two_of_strip).
Usage: strip_check.py [rmax]     (default 200)
"""
import sys

sys.dont_write_bytecode = True
from small_four_check import Ctx, primes_in, series  # noqa: E402


def check_duality():
    count = 0
    for (p, q, r, s) in [(3, 5, 17, 53), (3, 7, 43, 131), (5, 7, 37, 191), (3, 5, 7, 23),
                         (3, 5, 7, 11), (5, 7, 11, 59)]:
        a3 = series([p, q, r], s)
        psi3 = [-h for h in series([p, q, r], s, inverse=True)]
        a4 = series([p, q, r, s], s)
        psi4 = [-h for h in series([p, q, r, s], s, inverse=True)]
        assert a3[1] == 1
        lhs = rhs = 0
        for c in range(1, s + 1):
            lhs += psi4[c - 1] * a4[s - (c - 1)]
            rhs += a3[c - 1] * psi3[s - (c - 1)]
            assert lhs == rhs - a3[1], (p, q, r, s, c)
            count += 1
    return count


def check_centers():
    count = 0
    for p in [3, 5, 7]:
        for q in primes_in(p + 1, 3 * p + 6)[:3]:
            g = (p - 1) * (q - 1)
            for r in primes_in(g + 1, g + 120)[::3]:
                for s in primes_in(p * r + 1, (p + 1) * r)[::2]:
                    a3 = series([p, q, r], s)
                    psi3 = [-h for h in series([p, q, r], s, inverse=True)]
                    C = Ctx(p, q, r, s)
                    R, acc = [0], 0
                    for n in range(s):
                        acc += a3[n] * psi3[s - n]
                        R.append(acc)
                    for c0 in range(p):
                        x = s - c0 * r
                        for d in range(1, g + 1):
                            assert R[x + 1 - d] == -(C.W(x, d) - C.W(x - r, d)
                                                     + C.W(x - p * r, d)), (p, q, r, s, c0, d)
                            count += 1
    return count


def check_theorem(rmax):
    below = at = 0
    for p in [3, 5, 7]:
        for q in primes_in(p + 1, 4 * p + 2):
            for r in primes_in(q + 1, rmax):
                L = (p + 1) * r
                a3 = series([p, q, r], L)
                psi3 = [-h for h in series([p, q, r], L, inverse=True)]
                first = None  # least y with a short sum of absolute value >= 2 ending at y
                for y in range(1, L + 1):
                    acc = 0
                    for n in range(y):
                        acc += psi3[n] * a3[y - n]
                        if abs(acc) >= 2:
                            first = y
                            break
                    if first:
                        break
                for s in primes_in(p * r + 1, L):
                    if first is not None and first < s:
                        below += 1
                        continue
                    acc, neg = 0, False
                    for n in range(s):
                        acc += a3[n] * psi3[s - n]
                        neg = neg or acc < 0
                    assert neg, (p, q, r, s)
                    at += 1
    return below, at


if __name__ == "__main__":
    rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    print("duality at degree s: %d sums agree" % check_duality())
    print("sums R at the centers: %d values agree" % check_centers())
    print("theorem: %d quadruples with a short sum >= 2 below s, %d with a negative R(c) "
          "(p = 3, 5, 7; r < %d; pr < s < (p+1)r)" % (check_theorem(rmax) + (rmax,)))
