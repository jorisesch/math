"""Checks for the section "Several parents" (ancestors.tex).

1. The whole-row formula: for t prime, t = 1 mod N = M n and 0 < c <= N,
     a_{Nt}(tk + c) = sum_{n j < c} psi_M(j) S_k(c - n j),
     S_k(c') = sum_{i < c'} D_i a_N(k + c' - i),
   with D = Phi_M(x^n) / Phi_N, which is also checked to be the product of the proper
   ancestors Phi_{Md} (d | n, d < n).
2. The symmetric identities, all primes free: below rs, rt, st the coefficients of
   Phi_{Mrst} are those of Phi_{Mr} Phi_{Ms} Phi_{Mt} Phi_M^2, and for four primes q, r, s, t
   over M the product Phi_{Mqrst} Phi_{Mq} Phi_{Mr} Phi_{Ms} Phi_{Mt} Phi_M^3 is 1 + O(x^L),
   L the smallest product of two of them.
3. Every row of the base M in the class of 1 is killed by Phi_M: V_K * Phi_M = 0 (cyclic).

Run: python3 ancestors_check.py      (numpy, a few seconds)
"""
from itertools import combinations
import numpy as np


def cyclo(primes):
    a = np.array([-1, 1], dtype=np.int64)
    for p in primes:
        up = np.zeros((len(a) - 1) * p + 1, dtype=np.int64)
        up[::p] = a
        q = np.zeros(len(up) - len(a) + 1, dtype=np.int64)
        for i in range(len(q) - 1, -1, -1):
            c = up[i + len(a) - 1]
            q[i] = c
            if c:
                up[i:i + len(a)] -= c * a
        a = q
    return a


def pdiv(n, d):
    n = n.copy()
    q = np.zeros(len(n) - len(d) + 1, dtype=np.int64)
    for i in range(len(q) - 1, -1, -1):
        c = n[i + len(d) - 1] // d[-1]
        q[i] = c
        n[i:i + len(d)] -= c * d
    assert not n.any()
    return q


def dil(a, m):
    r = np.zeros((len(a) - 1) * m + 1, dtype=np.int64)
    r[::m] = a
    return r


def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def whole_row(Mp, ns):
    M, n = int(np.prod(Mp)), int(np.prod(ns))
    N = M * n
    A, PN = cyclo(Mp), cyclo(Mp + ns)
    D = pdiv(dil(A, n), PN)
    prod = np.array([1], dtype=np.int64)
    for r in range(len(ns)):
        for S in combinations(ns, r):
            prod = np.convolve(prod, cyclo(Mp + list(S)))
    assert (prod == D).all()
    xm1 = np.zeros(M + 1, dtype=np.int64)
    xm1[0], xm1[M] = -1, 1
    psiM = pdiv(xm1, A)
    t = next(N * m + 1 for m in range(1, 1000) if isprime(N * m + 1))
    child = cyclo(Mp + ns + [t])
    a = lambda i: int(PN[i]) if 0 <= i < len(PN) else 0
    d = lambda i: int(D[i]) if 0 <= i < len(D) else 0
    S = lambda k, c: sum(d(i) * a(k + c - i) for i in range(min(c, len(D))))
    count = 0
    for idx in range(len(child)):
        k, c = divmod(idx, t)
        if c == 0:
            continue
        c = (c - 1) % N + 1          # the value depends on c only modulo N
        pred = sum(int(psiM[j]) * S(k, c - j * n) for j in range(len(psiM)) if j * n < c)
        assert pred == child[idx], (Mp, ns, idx)
        count += 1
    print(f"whole row  M={M:<3} n={n:<4} t={t:<5} {count} coefficients ok")


def series(primes, L):
    """Phi_n mod x^L as a product of (1 - x^d)^mu(n/d)."""
    c = np.zeros(L, dtype=object)
    c[0] = 1
    k = len(primes)
    for r in range(k + 1):
        for S in combinations(primes, r):
            d = int(np.prod(S)) if S else 1
            if d >= L:
                continue
            if (k - r) % 2 == 0:
                c[d:] = c[d:] - c[:L - d].copy()
            else:
                for i in range(d, L):
                    c[i] += c[i - d]
    return c


def smul(a, b, L):
    r = np.zeros(L, dtype=object)
    for i in np.nonzero(a[:L])[0]:
        r[i:] += a[i] * b[:L - i]
    return r


def windows():
    for Mp, (r, s, t) in [((3, 5), (7, 11, 13)), ((3, 7), (11, 13, 17)), ((5, 7), (3, 11, 13)),
                          ((3,), (5, 7, 11)), ((3, 5), (17, 19, 23))]:
        L = min(r * s, r * t, s * t)
        lhs = series(list(Mp) + [r, s, t], L)
        A = series(list(Mp), L)
        rhs = smul(A, A, L)
        for x in (r, s, t):
            rhs = smul(rhs, series(list(Mp) + [x], L), L)
        assert (lhs == rhs).all()
        print(f"three parents  M={int(np.prod(Mp)):<3} r,s,t={r},{s},{t}: first {L} coefficients ok")
    for Mp, qs in [((3,), (5, 7, 11, 13)), ((5,), (7, 11, 13, 17)), ((3,), (7, 11, 13, 17))]:
        L = min(x * y for x, y in combinations(qs, 2))
        A = series(list(Mp), L)
        m = smul(smul(A, A, L), A, L)
        for x in qs:
            m = smul(m, series(list(Mp) + [x], L), L)
        m = smul(m, series(list(Mp) + list(qs), L), L)
        assert m[0] == 1 and not any(m[1:])
        print(f"four parents   M={int(np.prod(Mp)):<3} {qs}: product is 1 below {L}")


def rows_killed():
    for Mp in ([3, 5], [3, 7], [3, 5, 7]):
        M = int(np.prod(Mp))
        A = cyclo(Mp)
        xm = np.zeros(M + 1, dtype=np.int64)
        xm[0], xm[M] = 1, -1
        G = pdiv(xm, A)
        for K in range(len(A) - 1):
            V = np.zeros(M, dtype=np.int64)
            np.add.at(V, np.arange(K + 1 + len(G) - 1) % M, np.convolve(A[:K + 1], G))
            W = np.zeros(M, dtype=np.int64)
            np.add.at(W, np.arange(M + len(A) - 1) % M, np.convolve(V, A))
            assert not W.any()
        print(f"rows of M={M} killed by Phi_M: ok")


if __name__ == "__main__":
    for Mp, ns in [([3], [5]), ([3, 5], [7]), ([3], [5, 7]), ([5], [3, 7]), ([7], [3, 5]),
                   ([3, 5], [2, 7])]:
        whole_row(Mp, ns)
    windows()
    rows_killed()
