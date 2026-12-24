#!/usr/bin/env python3
"""What a bound for one column at a time can give at best, for one triple (p, q, r).

In the pairing formula for Phi_pqrs a column is a set of W pairs whose lower
indices agree modulo p and are distinct modulo q; a split pair in the lower half
scores S(lo) + S(lo + d q r) with 2 lo <= phi(pqr), where S = T or S = -T and T is
the coefficient function of Phi_pqr. A bound that treats each column separately
and uses only these facts is at least the sum, over the W best classes modulo q,
of the largest such score in the class. This program computes that sum from the
actual coefficients of Phi_pqr, weights the columns as in the reduction theorem
(p u columns of width a, p (p - u) of width q - a), and prints the result divided
by 2 p^3 q, for each d from 1 to B = ||r^-1 mod p||. Pairs that are not split are
left out, so the true ceiling of such an argument is at least the value printed.

    python3 column_ceiling.py 11 13 127      # 0.1866 at d = 1
"""
import sys

import numpy as np


def ternary(p, q, r):
    """Coefficients of Phi_pqr, by multiplying and dividing by 1 - x^k."""
    D = (p - 1) * (q - 1) * (r - 1)
    c = np.zeros(D + 1, dtype=np.int64)
    c[0] = 1
    for k in (p * q * r, p, q, r):
        if k <= D:
            c[k:] -= c[:-k].copy()
    for k in (p * q, p * r, q * r, 1):
        for s in range(k):
            c[s::k] = np.cumsum(c[s::k])
    return c, D


def ceiling(p, q, r):
    T, D = ternary(p, q, r)
    Q = q * r
    u = pow(q, -1, p)
    a = (p * q + 1 - u * q) // p
    rho = pow(r, -1, p)
    B = min(rho, p - rho)
    Tpad = np.zeros(D // 2 + 1 + B * Q, dtype=np.int64)
    n = min(len(Tpad), D + 1)
    Tpad[:n] = T[:n]
    k = np.arange(D // 2 + 1)
    out = {}
    for d in range(1, B + 1):
        pair = Tpad[k] + Tpad[k + d * Q]
        best = 0
        for sign in (1, -1):
            total = 0
            for S, W, columns in ((sign, a, u), (-sign, q - a, p - u)):
                score = np.zeros((p, q), dtype=np.int64)
                np.maximum.at(score, (k % p, k % q), S * pair)
                top = -np.sort(-score, axis=1)[:, :W].sum(axis=1)
                total += columns * int(top.max())
            best = max(best, p * total)
        out[d] = best / (2 * p**3 * q)
    return B, out


if __name__ == "__main__":
    p, q, r = (int(x) for x in sys.argv[1:4])
    B, out = ceiling(p, q, r)
    print(f"p={p} q={q} r={r} B={B}: " + ", ".join(f"d={d}: {v:.4f}" for d, v in out.items()))
