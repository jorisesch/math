"""Checks for binary-obstruction-699.md (evidence; the proofs are in the note).

1. Formula (1): below st, [X^N] Phi_mst = sum over is + jt + u = N of a_u H_i H_j with H periodic
   mod m, compared with the full cyclotomic polynomial on three small prime tuples.
2. The concrete tuple of the brief: the coefficient at N = 117 r s + 3 is -2, and exactly two of the
   ~3.6 million solutions contribute, at z = 0 and z = -3r (Lemma 3).
3. Theorem 6 against the chi-line search (Theorem 4) on (5,19) and (7,13): the directions of the
   #699 range in which some chi-line reaches 2 are exactly those predicted by Theorem 6.
   (The complete window search, which also allows row cuts, gave the same sets; pass --full.)
"""
import sys
import numpy as np
from math import gcd

def base(p, q):
    n, g = p * q, (p - 1) * (q - 1)
    sg = {a * p + c * q for a in range(q + 1) for c in range(p + 1)}
    B = lambda e: 1 if e >= 0 and e in sg else 0
    b = [B(e) - B(e - 1) for e in range(g + 1)]
    chi = lambda x: (1 if x % n < p else 0) - (1 if q <= x % n < q + p else 0)
    return n, g, b, chi

# ---------- 1. formula (1) on small tuples ----------
def check_formula():
    from sympy import cyclotomic_poly, symbols, Poly
    X = symbols('X')
    co = lambda k: [int(c) for c in reversed(Poly(cyclotomic_poly(k, X), X).all_coeffs())]
    bad = 0
    for (p, q, r, s, t) in [(3, 5, 7, 11, 13), (3, 5, 7, 17, 19), (3, 7, 11, 13, 17)]:
        m = p * q * r; F = co(m * s * t); A = co(m); D = len(A) - 1
        inv = [1] + [0] * (m - 1)
        for k in range(1, m):
            inv[k] = -sum(A[i] * inv[k - i] for i in range(1, min(k, D) + 1))
        for N in range(s * t):
            c = sum(A[N - i * s - j * t] * inv[i % m] * inv[j % m]
                    for i in range(N // s + 1) for j in range((N - i * s) // t + 1)
                    if N - i * s - j * t <= D)
            bad += c != (F[N] if N < len(F) else 0)
        print(f"formula (1) on {(p, q, r, s, t)}: {'agrees' if bad == 0 else 'MISMATCH'} below st")
    return bad

# ---------- 2. the concrete tuple ----------
def coefficient(p, q, r, s, t, l, d, N):
    n, g, b, chi = base(p, q); m = n * r; D = g * (r - 1)
    def a(x):
        return 0 if x < 0 or x > D else sum(b[i] * chi(x - i * r) for i in range(min(g, x // r) + 1))
    def H(i):
        R, ip = divmod(i % m, r); return chi(R) * (b[ip] if ip <= g else 0)
    delta = l * s - d * t
    sols = set()
    for j0 in range(d):
        c = (N - j0 * t) % s
        for off in (0, s, -s):
            lo, hi = off - c, D + off - c
            zl, zh = (-(-lo // delta), hi // delta) if delta > 0 else (-(-hi // delta), lo // delta)
            for z in range(zl, zh + 1):
                j = j0 + z * d
                if j < 0 or j * t > N:
                    continue
                i, u = divmod(N - j * t, s)
                if u <= D:
                    sols.add((i, j, u))
    terms = [(i, j, u, a(u) * H(i) * H(j)) for i, j, u in sorted(sols)]
    terms = [x for x in terms if x[3]]
    return sum(x[3] for x in terms), len(sols), terms

def check_tuple():
    p, q, r, s, t = 5, 19, 1199851, 4768539749289601, 5811657819446701
    N = 117 * r * s + 3
    tot, ns, terms = coefficient(p, q, r, s, t, 39, 32, N)
    zs = [(i // 39) for i, j, u, v in terms]
    print(f"concrete tuple: coefficient {tot} from {len(terms)} of {ns} solutions; i of the two terms "
          f"{[x[0] for x in terms]} = z*39 with z in {zs} (r = {r})")
    return (tot != -2) + (len(terms) != 2)

# ---------- 3. Theorem 6 against the chi-line search ----------
def Zclass(x, p, q):
    Rr = (-x) % p
    return Rr != 0 and (x - Rr * q) // p >= (q + 1) // p

def near(x, p, q):
    n = p * q; x %= n
    return any(min((x - c) % n, (c - x) % n) < p for c in (0, q, n - q))

def tables(p, q, rho):
    n, g, b, chi = base(p, q)
    G = np.array([[sum(b[i] * chi(c + (U - i) * rho) for i in range(U + 1)) for c in range(n)]
                  for U in range(g)])
    chiv = np.array([chi(x) for x in range(n)])
    return n, g, chiv, G

def chi_line_witness(T, l, d, delta, full=False):
    n, g, chiv, G = T; e = abs(delta)
    for L in range(1, (g - 1) // e + 1):
        for a0 in range(n + l if full else l):
            for bL in range(n + d if full else d):
                cs = [chiv[(a0 + k * l) % n] * chiv[(bL + (L - k) * d) % n] for k in range(L + 1)]
                if sum(1 for x in cs if x) < 2:
                    continue
                for U0 in range(g):
                    Us = [U0 - k * delta for k in range(L + 1)]
                    if min(Us) < 0 or max(Us) >= g:
                        continue
                    if a0 >= l and 0 <= U0 + delta < g:
                        continue
                    if bL >= d and 0 <= Us[-1] - delta < g:
                        continue
                    tot = sum(cs[k] * G[Us[k]] for k in range(L + 1) if cs[k])
                    if np.abs(tot).max() >= 2:
                        return True
    return False

def theorem6(T, p, q, l, d, e):
    n, g, chiv, G = T
    Ks = [K for K in range(1, (g - 1) // e + 1) if near(K * l, p, q) and near(K * d, p, q)]
    if not Ks:
        return False
    K = Ks[0]
    W = [x for x in range(n) if chiv[x]]
    for al in [x for x in W if x < l and chiv[(x + K * l) % n]]:
        for be in [x for x in W if x < d and chiv[(x + K * d) % n]]:
            tau = chiv[al] * chiv[(al + K * l) % n] * chiv[be] * chiv[(be + K * d) % n]
            for U in range(K * e, g):
                if (G[U] * G[U - K * e] == tau).any():
                    return True
    return False

def check_theorem6(full):
    bad = 0
    for p, q in [(5, 19), (7, 13)]:
        T = tables(p, q, 1)
        dirs = [(l, d) for l in range(q, (p - 2) * q) for d in range(1, l)
                if p < l - d < q and gcd(l, d) == 1 and (l * d * (l - d)) % p
                and (Zclass(l, p, q) or Zclass(d, p, q))]
        pred = {x for x in dirs if theorem6(T, p, q, x[0], x[1], x[0] - x[1])}
        found = {x for x in dirs if chi_line_witness(T, x[0], x[1], x[0] - x[1], full)}
        ret = sum(1 for l, d in dirs if any(near(K * l, p, q) and near(K * d, p, q)
                                            for K in range(1, ((p - 1) * (q - 1) - 1) // (l - d) + 1)))
        print(f"({p},{q}): {len(dirs)} directions of the #699 range with Z, {ret} with a return, "
              f"Theorem 6 predicts {len(pred)}, chi-line search finds {len(found)}, "
              f"{'same set' if pred == found else 'DIFFERENT'}")
        bad += pred != found
    return bad

if __name__ == "__main__":
    full = "--full" in sys.argv
    bad = check_formula() + check_tuple() + check_theorem6(full)
    print("OK" if bad == 0 else f"{bad} FAILURES")
