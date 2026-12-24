"""The class u = 2 for a base pq: phases, main-term count and the count of entries +-2.

    python3 grid_two.py              # all checks used in the note
"""
import numpy as np


def isprime(n):
    return n > 1 and all(n % i for i in range(2, int(n ** 0.5) + 1))


def walk_counts(p, q, u=2):
    """Number of walk entries of each absolute value, for base pq and class u."""
    M, d = p * q, (p - 1) * (q - 1)
    sgrp = {a * p + b * q for a in range(q) for b in range(p)}
    c = np.array([1 if j in sgrp else 0 for j in range(d + 1)])
    A = np.diff(np.r_[0, c])
    g = np.zeros(M, dtype=np.int64)
    g[:p] = 1
    g[q:q + p] -= 1
    V = np.zeros(M, dtype=np.int64)
    out = {}
    for k in range(d):
        V += A[k] * np.roll(g, (u * k) % M)
        vals, cnt = np.unique(np.abs(V), return_counts=True)
        for v, n in zip(vals, cnt):
            out[int(v)] = out.get(int(v), 0) + int(n)
    out.pop(0, None)
    return out


def main_term_count(p, q):
    """Pairs (k, P) with E_k(P) + E_k(P') = +-2, from the phases (u = 2)."""
    M, d = p * q, (p - 1) * (q - 1)
    mu, lam = pow(p, -1, q), pow(q, -1, p)

    def phases(al, be):
        t0 = (al // 2) * p + (be // 2) * q
        t1 = t0 + p * ((q - 1) // 2 + al % 2)
        t2 = t0 + q * ((p - 1) // 2 + be % 2)
        s = 1 if (al + be) % 2 == 0 else -1
        lo, hi = sorted((t1, t2))
        return [(t0, min(lo, d), s), (hi, d, -s)]

    total = 0
    for al in range(q):
        for be in range(p):
            for x, y, v in phases(al, be):
                for x2, y2, v2 in phases((al - mu) % q, (be - lam) % p):
                    if v == v2:
                        total += max(0, min(y, y2) - max(x, x2))
    return total


def cyclotomic3(p, q, r):
    d = (p - 1) * (q - 1) * (r - 1)
    a = np.zeros(d + 1, dtype=np.int64)
    a[0] = 1
    for e in (p, q, r):
        b = a.copy()
        b[e:] -= a[:-e]
        a = b
    for e in (1, p * q, p * r, q * r):
        for st in range(e):
            a[st::e] = np.cumsum(a[st::e])
    return a


if __name__ == "__main__":
    ok = 0
    for p in [x for x in range(3, 30) if isprime(x)]:
        for q in [x for x in range(p + 1, 260) if isprime(x) and x % p == p - 1]:
            if p * q > 4000:
                continue
            pred = (p * p - 1) * (q + 1) // (8 * p)
            cnt = walk_counts(p, q)
            assert max(cnt) == 2 and cnt[2] == pred, (p, q, cnt, pred)
            assert main_term_count(p, q) == pred, (p, q)
            ok += 1
    print("q = -1 mod p, pq < 4000:", ok, "pairs, walk count and main-term count equal (p^2-1)(q+1)/(8p)")
    for p, q, r in ((3, 5, 17), (3, 5, 47), (5, 19, 97)):
        a = cyclotomic3(p, q, r)
        n2 = int((abs(a) == 2).sum())
        assert abs(a).max() == 2 and 8 * p * p * q * n2 == (p * p - 1) * (q + 1) * (r - 2)
        print("Phi_%d: height 2, %d coefficients +-2" % (p * q * r, n2))
    print("other residues of q mod p (p, q, counts by height):")
    for p, q in ((5, 7), (5, 13), (5, 19), (7, 23), (7, 17), (5, 11), (7, 29)):
        print("  ", p, q, q % p, walk_counts(p, q))
