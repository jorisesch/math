"""Check the grid formula (Theorem "grid formula") for every class u and every k.

    python3 grid_check.py            # default pairs
    python3 grid_check.py 5 19       # one pair p q
"""
import sys
from math import gcd
import numpy as np


def check(p, q):
    M, d = p * q, (p - 1) * (q - 1)
    mu, lam = pow(p, -1, q), pow(q, -1, p)
    sgrp = {a * p + b * q for a in range(q) for b in range(p)}
    c = np.array([1 if j in sgrp else 0 for j in range(d + 1)])
    A = np.diff(np.r_[0, c])                      # coefficients of Phi_pq
    g = np.zeros(M, dtype=np.int64)
    g[:p] = 1
    g[q:q + p] -= 1                               # period of 1/Phi_pq
    al = np.array([(x * mu) % q for x in range(M)])
    be = np.array([(x * lam) % p for x in range(M)])
    for u in range(1, M):
        if gcd(u, M) > 1:
            continue
        uq, up = pow(u, -1, q), pow(u, -1, p)
        T = {(e, f): ((al - e) * uq % q) * p + ((be - f) * up % p) * q
             for e in (0, 1) for f in (0, 1)}
        V = np.zeros(M, dtype=np.int64)
        for k in range(d):
            V += A[k] * np.roll(g, (u * k) % M)
            E = sum((-1) ** (e + f) * (T[e, f] <= k).astype(int)
                    for e in (0, 1) for f in (0, 1))
            W = sum(np.roll(E, i) for i in range(u)) + c[k] * np.roll(g, (u * (k + 1)) % M)
            assert (W == V).all(), (p, q, u, k)
    print(p, q, "grid formula holds for every class and every k")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        check(int(sys.argv[1]), int(sys.argv[2]))
    else:
        for p, q in ((3, 5), (3, 7), (5, 7), (5, 19), (7, 13)):
            check(p, q)


def check_reflection(p, q):
    """Corollary "no boundary term": reflection symmetry and W_f = 2 * (sum over k outside <p,q>)."""
    M, d = p * q, (p - 1) * (q - 1)
    mu, lam = pow(p, -1, q), pow(q, -1, p)
    sgrp = {a * p + b * q for a in range(q) for b in range(p)}
    c = np.array([1 if j in sgrp else 0 for j in range(d + 1)])
    assert all(c[j] + c[d - 1 - j] == 1 for j in range(d))
    A = np.diff(np.r_[0, c])
    g = np.zeros(M, dtype=np.int64)
    g[:p] = 1
    g[q:q + p] -= 1
    al = np.array([(x * mu) % q for x in range(M)])
    be = np.array([(x * lam) % p for x in range(M)])
    for u in range(1, M):
        if gcd(u, M) > 1:
            continue
        uq, up = pow(u, -1, q), pow(u, -1, p)
        T = {(e, f): ((al - e) * uq % q) * p + ((be - f) * up % p) * q
             for e in (0, 1) for f in (0, 1)}
        V = np.zeros(M, dtype=np.int64)
        Vs = []
        w2 = w4 = m2 = m4 = 0
        for k in range(d):
            V = V + A[k] * np.roll(g, (u * k) % M)
            Vs.append(V)
            w2 += int((V ** 2).sum())
            w4 += int((V ** 4).sum())
            if not c[k]:
                E = sum((-1) ** (e + f) * (T[e, f] <= k).astype(int)
                        for e in (0, 1) for f in (0, 1))
                W = sum(np.roll(E, i) for i in range(u))
                assert (W == V).all()
                m2 += int((W ** 2).sum())
                m4 += int((W ** 4).sum())
        idx = (u * d + p + q - 1 - np.arange(M)) % M
        for k in range(d):
            assert (Vs[k] == Vs[d - 1 - k][idx]).all(), (p, q, u, k)
        assert w2 == 2 * m2 and w4 == 2 * m4
    print(p, q, "reflection and the formula without boundary term hold for every class")


if __name__ == "__main__" and len(sys.argv) != 3:
    for p, q in ((3, 5), (3, 7), (5, 7), (5, 19), (7, 13), (7, 11)):
        check_reflection(p, q)
