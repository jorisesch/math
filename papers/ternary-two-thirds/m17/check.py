"""Cross-checks for the M(17) section of ternary-two-thirds.tex.

1. The examples of Table 1: coefficients of Phi_pqr computed from
   Phi_pqr = prod_{d | pqr} (1 - x^d)^mu(pqr/d), independently of Kaplan's lemma.
2. Formula (*) of the section (Kaplan's lemma in the variables t, j, j') agrees with
   these coefficients for every k, on a few triples.
Run: python3 check.py   (needs numpy; under a minute)
"""
from fractions import Fraction
import numpy as np


def phi_pqr(p, q, r):
    """Coefficients of Phi_{pqr} (p, q, r distinct primes) as an int64 array."""
    n = (p - 1) * (q - 1) * (r - 1) + 1
    c = np.zeros(n, dtype=np.int64)
    c[0] = 1
    for d in (p * q * r, p, q, r):          # times (1 - x^d)
        if d < n:
            c[d:] -= c[:n - d].copy()
    for d in (p * q, p * r, q * r, 1):      # divided by (1 - x^d)
        m = -(-n // d) * d
        e = np.zeros(m, dtype=np.int64)
        e[:n] = c
        c = np.cumsum(e.reshape(-1, d), axis=0).reshape(-1)[:n]
    return c


def kaplan(p, q, r, k):
    """a_pqr(k) by formula (*)."""
    b = pow(r, -1, p * q)
    u, v = pow(q, -1, p), pow(r, -1, p)
    alpha = k * b % (p * q)
    total = 0
    for h in (0, 1):
        for i in range(p):
            t = Fraction((alpha - i * b - h * q * v) % (p * q), q)
            if t * q * r > k:
                continue
            j = (u * (alpha - i * v) - h * v) % p
            jp = (j - u) % p
            total += (-1) ** h * (int(t >= j) - int(t > jp))
    return total


TABLE = [(3, 5, 7, 7, -2), (5, 7, 11, 119, -3), (7, 17, 23, 875, 4),
         (11, 19, 601, 34884, 7), (13, 73, 307, 89647, 8),
         (17, 29, 41, 4801, -10), (19, 53, 859, 318742, -12)]

for p, q, r, k, val in TABLE:
    c = phi_pqr(p, q, r)
    assert c[k] == val and abs(c).max() == abs(val), (p, q, r)
    print(f"Phi_{p}*{q}*{r}: a({k}) = {c[k]}, height {abs(c).max()}")

for p, q, r in [(3, 5, 7), (5, 7, 11), (7, 11, 13), (11, 13, 149), (17, 19, 23), (17, 29, 41)]:
    c = phi_pqr(p, q, r)
    for k in range(len(c) + p * q):
        assert kaplan(p, q, r, k) == (c[k] if k < len(c) else 0), (p, q, r, k)
    print(f"formula (*) matches Phi_{p}*{q}*{r} for all k")
