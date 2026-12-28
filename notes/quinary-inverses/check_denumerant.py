"""Short windows as denumerant differences, and a check that they cover 2q < dp.

For coprime p, q, d with d < p < q and K < pq, the class sum of Phi_pq coefficients
    S(K) = sum_{j >= 0, dj <= K} f(K - dj)
is the coefficient D(K) of X^K in (1 - X) / ((1 - X^p)(1 - X^q)(1 - X^d)), because
Phi_pq = (1 - X)(1 - X^pq) / ((1 - X^p)(1 - X^q)).  So D(K) = N(K) - N(K - 1), where
N is the number of ways to write K as ap + bq + ed with a, b, e >= 0, and the short window
of `not_flat_of_short` is a difference of two values of D:
    W(k, n) = sum_{j < n, dj <= k} f(k - dj) = D(k) - D(k - dn).
`not_flat_of_short` needs k + d(p - n) < dq, that is m = k - dn < d(q - p), with n <= p.

The script checks, for 5 <= p < P, every prime q with p < q, q not = +-1 mod p and
2q < dp, and every 2 <= d <= p - 2, that some allowed window has |W| >= 2.
(Classes q = +-1 mod p are `not_flat_inv_row_one` in Lean.)

Usage: python3 check_denumerant.py [P]   (default 48)
"""
import sys

import numpy as np
from sympy import primerange


def class_sums(p, q, d, length):
    """D(0), ..., D(length - 1)."""
    n = np.zeros(length, dtype=np.int64)
    n[0] = 1
    for g in (p, q, d):
        for i in range(g, length):
            n[i] += n[i - g]
    dk = n.copy()
    dk[1:] -= n[:-1]
    return dk


def has_window(p, q, d):
    top = d * q
    dk = class_sums(p, q, d, top)
    # n large enough to reach the start of the class: m < 0, so W = D(k), k < dp
    if np.any(np.abs(dk[: d * p]) >= 2):
        return True
    m_limit = d * (q - p)
    for c in range(d):
        along = dk[c:top:d]
        m_count = len(range(c, m_limit, d))
        for n in range(1, p + 1):
            span = min(m_count, len(along) - n)
            if span > 0 and np.any(np.abs(along[n : n + span] - along[:span]) >= 2):
                return True
    return False


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    total, misses = 0, []
    for p in primerange(5, bound):
        for q in primerange(p + 1, p * p // 2 + 1):
            if q % p in (1, p - 1):
                continue
            for d in range(2, p - 1):
                if 2 * q >= d * p:
                    continue
                total += 1
                if not has_window(p, q, d):
                    misses.append((p, q, d))
    print(f"triples {total}, misses {len(misses)}", misses[:20])


if __name__ == "__main__":
    main()
