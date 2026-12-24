#!/usr/bin/env python3
"""Checks for notes/coordinated-proof/two-parents.md (evidence, not proof).

Notation as in the note: m = pqr, c_k = [X^k]Phi_m, psi = (X^m - 1)/Phi_m, S = supp psi,
and for a class u mod m the walk
    B_u(k, x) = - sum_{j<=k} c_j psi~(x - j u),   psi~ periodic mod m,
so that [X^(kv+i)] Phi_{mv} = B_u(k, kv + i) for a prime v = u mod m and 0 <= i < v.
For a row k and y in S put a_y = psi_y B_u(k-1, ku+y), b_y = psi_y B_u(k, ku+y) = a_y - c_k and
    L_u(k) = max_{y in S} |a_y + b_y|   (= max |2 psi_y P_v(k,y) + c_k| of the brief).

1. The walk equals the direct coefficients of Phi_{mv} for actual primes v > m.
2. L_{-u} = L_u for every class (Kaplan's reflection).
3. Transition bound: whenever the window of row k meets a value +-2 (before or after the
   row), L_u(k) >= 4 - |c_k|; with equality pattern as in Lemma 2.
4. Every class of height 2 over the bases below has a row whose window meets a 2 with
   |c_k| <= 1 (so Theorem 3 applies to the reflection pairs), and every pair of
   height-<=2 classes found has a common transition row with |c_k| <= 1.
Pure Python + numpy, under a minute.
"""
import numpy as np
from math import gcd


def polydiv(a, b):
    a = list(a)
    out = [0] * (len(a) - len(b) + 1)
    for i in range(len(out) - 1, -1, -1):
        q = a[i + len(b) - 1] // b[-1]
        out[i] = q
        if q:
            for j, bj in enumerate(b):
                a[i + j] -= q * bj
    assert all(x == 0 for x in a[:len(b) - 1])
    return out


def cyclo_squarefree(primes):
    P = [-1, 1]
    for p in primes:
        up = [0] * ((len(P) - 1) * p + 1)
        for i, c in enumerate(P):
            up[i * p] = c
        P = polydiv(up, P)
    return P


def base(p, q, r):
    m = p * q * r
    c = cyclo_squarefree([p, q, r])
    D = len(c) - 1
    psi = polydiv([-1] + [0] * (m - 1) + [1], c)
    return m, np.array(c, dtype=np.int64), np.array(psi, dtype=np.int64), D, m - D


def rows(B, u):
    """Yield (k, c_k, a, b) for k = 0..D, a, b on the window ku + S."""
    m, c, psi, D, E = B
    S = np.nonzero(psi)[0]
    pS = psi[S]
    W = np.zeros(m, dtype=np.int64)
    for k in range(D + 1):
        idx = (k * u + S) % m
        a = pS * W[idx]
        ck = int(c[k])
        W[idx] -= ck * pS
        yield k, ck, a, a - ck


def profile(B, u):
    H, L, T, C = 0, [], [], []
    for k, ck, a, b in rows(B, u):
        L.append(int(np.max(np.abs(a + b))))
        T.append(max(int(np.max(np.abs(a))), int(np.max(np.abs(b)))))
        C.append(ck)
        H = max(H, int(np.max(np.abs(b))))
    return H, np.array(L), np.array(T), np.array(C)


def isprime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def check_walk(p, q, r, nprimes=6):
    B = base(p, q, r)
    m, c, psi, D, E = B
    v, done = m + 1, 0
    while done < nprimes:
        if isprime(v):
            full = cyclo_squarefree([p, q, r, v])
            u = v % m
            W = np.zeros(m, dtype=np.int64)
            S = np.nonzero(psi)[0]
            for k in range(D):
                W[(k * u + S) % m] -= c[k] * psi[S]
                for i in range(v):
                    N = k * v + i
                    direct = full[N] if N < len(full) else 0
                    assert direct == W[(k * u + i) % m], (p, q, r, v, k, i)
            done += 1
        v += 1
    print(f"1. walk = direct coefficients of Phi_(m v) for {nprimes} primes v > m = {m}")


def main():
    check_walk(3, 5, 7)
    check_walk(5, 7, 11, nprimes=2)

    bases = [(3, 5, 7), (3, 7, 11), (3, 5, 29), (3, 13, 17), (5, 7, 13), (5, 7, 23),
             (5, 11, 23), (5, 19, 37)]
    for (p, q, r) in bases:
        B = base(p, q, r)
        m = B[0]
        Am = int(np.max(np.abs(B[1])))
        prof = {}
        for u in range(1, m):
            if gcd(u, m) != 1:
                continue
            prof[u] = profile(B, u)
        # 2. reflection
        for u in prof:
            assert np.array_equal(prof[u][1], prof[m - u][1]), (m, u)
        # 3. transition bound
        for u, (H, L, T, C) in prof.items():
            meet2 = T >= 2
            assert np.all(L[meet2] >= 4 - np.abs(C[meet2])), (m, u)
        low = sorted(u for u in prof if prof[u][0] <= 2 and u <= m - u)
        heights = {u: prof[u][0] for u in low}
        # 4. light 2-rows and common light transition rows
        for u in low:
            H, L, T, C = prof[u]
            if H == 2:
                assert np.any((T >= 2) & (np.abs(C) <= 1)), (m, u)
        pairs = []
        for i, u in enumerate(low):
            for w in low[i:]:
                if prof[u][0] < 2 or prof[w][0] < 2:
                    continue
                Tu, Tw, C = prof[u][2] >= 2, prof[w][2] >= 2, prof[u][3]
                common = np.nonzero(Tu & Tw & (np.abs(C) <= 1))[0]
                viol = np.nonzero(prof[u][1] + prof[w][1] >= 5)[0]
                assert len(common) > 0 and len(viol) > 0
                pairs.append((u, w, int(common[0]), int(viol[0])))
        print(f"base {p}*{q}*{r}: A(m)={Am}, classes of height <=2 (u, up to sign): {heights}; "
              f"pairs (u, w, first common light transition row, first row with L_u+L_w >= 5): {pairs}")
    print("2.-4. all assertions passed")


if __name__ == "__main__":
    main()
