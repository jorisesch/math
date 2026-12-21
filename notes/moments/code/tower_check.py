"""Check of the two-step theorem (section "Two steps in the class of 1").

For a base M, s = 1 + M*m, the walk of the base M*s in the class of 1 is compared with
the prediction: row k = K*s + rho (rho < s - phi) holds the row V_K of the base M on the
multiples of s and the products -g(j) * B_{K,e}(k+1+e) at the positions k+1+j*s+e, and the
histogram of all rows is m times a constant H(M).

Run: python3 tower_check.py        (pure Python + numpy, about a minute)
"""
import numpy as np
from collections import Counter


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


def period(A, M):
    """g(0..M-1): the period of the coefficients of 1/A."""
    phi = len(A) - 1
    r = np.zeros(M + 1, dtype=np.int64)
    r[0], r[M] = -1, 1
    g = np.zeros(M, dtype=np.int64)
    for i in range(M - phi, -1, -1):
        c = r[i + phi]
        g[i] = -c
        if c:
            r[i:i + phi + 1] -= c * A
    return g


def cmul(a, b, M):
    c = np.zeros(M, dtype=np.int64)
    for i in np.nonzero(a)[0]:
        c += a[i] * np.roll(b, i)
    return c


def check(primes, ms):
    M = int(np.prod(primes))
    A = cyclo(primes)
    phi = len(A) - 1
    g = period(A, M)

    def trunc(K):
        t = np.zeros(M, dtype=np.int64)
        t[:K + 1] = A[:K + 1]
        return t

    V = [cmul(trunc(K), g, M) for K in range(phi)]            # rows of the base M, class 1
    B = [[cmul(trunc(K), V[e], M) for e in range(phi)] for K in range(phi)]

    # the three boundary identities used in the proof
    a = lambda n: int(A[n]) if 0 <= n <= phi else 0
    for K in range(phi):
        for e in range(phi):
            assert B[K][e][(K + 1) % M] == -a(K + 1) * (e <= K)
            assert B[K][e][(K + e + 1) % M] == -a(K + e + 1)
    for e in range(phi):
        for d in range(e - phi + 1, e):
            assert B[phi - 1][e][(phi + d) % M] == -V[e][d % M]

    # the constant H(M) as a histogram of absolute values
    H = Counter()
    gabs = Counter(int(abs(v)) for v in g if v)
    for K in range(phi):
        for v in V[K]:
            if v:
                H[abs(int(v))] += M
        for e in range(phi):
            for b in B[K][e]:
                if b:
                    for gv, c in gabs.items():
                        H[abs(int(b)) * gv] += c

    for m in ms:
        s = 1 + M * m
        Ms = M * s
        A2 = cyclo(list(primes) + [s]) if all(s % d for d in range(2, int(s ** .5) + 1)) else None
        if A2 is None:  # s need not be prime: Phi_M(x^s)/Phi_M(x) by series division
            up = np.zeros(phi * s + 1, dtype=np.int64)
            up[::s] = A
            A2 = np.zeros(phi * (s - 1) + 1, dtype=np.int64)
            for i in range(len(A2) - 1, -1, -1):
                c = up[i + phi]
                A2[i] = c
                if c:
                    up[i:i + phi + 1] -= c * A
        g2 = np.zeros(Ms, dtype=np.int64)       # period of 1/Phi_{Ms} = Phi_M(x) g(x^s)
        for j in np.nonzero(g)[0]:
            g2[j * s:j * s + phi + 1] += g[j] * A
        gg = np.concatenate([g2, g2])
        W = np.zeros(Ms, dtype=np.int64)
        tot = Counter()
        for k in range(phi * (s - 1)):
            if A2[k]:
                W += A2[k] * gg[Ms - k:2 * Ms - k]
            K, rho = divmod(k, s)
            if rho < s - phi and k % 7 == 0:   # row structure, on every seventh row
                pred = np.zeros(Ms, dtype=np.int64)
                pred[::s] = V[K]
                for e in range(phi):
                    b = B[K][e][(k + 1 + e) % M]
                    if b:
                        pos = (k + 1 + e + s * np.arange(M)) % Ms
                        pred[pos] -= g * b
                assert (pred == W).all(), (primes, m, k)
            vals, cnt = np.unique(np.abs(W), return_counts=True)
            for v, c in zip(vals, cnt):
                if v:
                    tot[int(v)] += int(c)
        assert all(tot[v] == m * H[v] for v in set(tot) | set(H)), (primes, m, tot, H)
        print(primes, 'm =', m, 'ok;  H =', dict(sorted(H.items())))


if __name__ == '__main__':
    check([3, 5], [1, 2, 3, 5])
    check([3, 7], [1, 2, 4])
    check([5, 7], [1, 2])
    check([3, 11], [1, 2])
    check([3, 5, 7], [1, 2])
    print('all checks passed')
