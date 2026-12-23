#!/usr/bin/env python3
"""Checks for the section "The classes of +-1 over a tower base" of the moments note.

Notation: m odd squarefree, g = phi(m), a_e the coefficients of Phi_m, h_z (0 <= z < m)
the periodic coefficients of 1/Phi_m, P(nu) = sum_z h_z c_m(nu - z), and
Gamma_nu(y) = sum_{z < y} (h_z c_m(nu - z) - P(nu)/m) for 0 <= y < m.

1. The progression formula (thm:progression): for s = eps mod m, u = 1 mod m, d = u^-1
   mod s, every J with c = J mod s, mu = J mod m:
     C(J)/s = - sum_e a_e ( (rho_e/s) P(mu-e)/m + eps*Gamma_{mu-e}(rho_e + (1-eps)/2) ),
   rho_e = (c - d e) mod s, against the direct convolution sum_i b_i c_ms(J - i)
   (exact rational arithmetic; six bases, both signs).
2. The table W(c0, mu; d0) = sum_e a_e Gamma_{mu-e}(c0 - e d0) is integer valued, and it
   vanishes identically exactly when d0 is 0 or 1 modulo every prime of m (thm:idempotent),
   for m = 105, 165, 195, 231; the least max|W| over the other residues is printed.
3. The windows (cor:windows): for m = 15, 21 the columns of M = ms are computed as traces
   of the unit over the primitive roots (no formula used) and compared, column by column,
   with the window formula in the windows j = 0, 1 and g (both signs eps).
4. Theorem thm:idemcols on 3*5*11 and s = 15511: at the seven idempotent residues
   used, the column at J = y (mod s and mod m) is g s + d, by the direct convolution.
5. The aligned pairs (prop:pairs) for eps = 1 on m = 105, 165: the weighted sums of N
   vanish, and the mean square exceeds g^2/4 at every residue that is not idempotent.
Needs numpy; a few seconds.
"""
import math, random, sys, os
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tower_columns import primes_of, phi_poly, psi_poly, Columns

random.seed(5)

def base(m):
    a = phi_poly(m); g = len(a) - 1
    h = [-x for x in psi_poly(m, a)]; h += [0] * (m - len(h))
    ps = primes_of(m)
    def cm(n):
        r = 1
        for p in ps:
            r *= (p - 1) if n % p == 0 else -1
        return r
    P = [sum(h[z] * cm(nu - z) for z in range(m)) for nu in range(m)]
    Gam = []
    for nu in range(m):
        row, acc = [], Fr(0)
        for y in range(m):
            row.append(acc); acc += h[y] * cm(nu - y) - Fr(P[nu], m)
        assert acc == 0
        Gam.append(row)
    return a, g, h, cm, P, Gam

def progression(m, s, d, J, B):
    a, g, h, cm, P, Gam = B
    eps = 1 if s % m == 1 else -1
    c, mu, tot = J % s, J % m, Fr(0)
    for e in range(g + 1):
        if a[e]:
            rho = (c - d * e) % s; nu = (mu - e) % m
            tot -= a[e] * (Fr(rho, s) * Fr(P[nu], m)
                           + eps * Gam[nu][(rho + (1 - eps) // 2) % m])
    return tot * s

print("1. progression formula against the direct convolution")
for (m, s, w) in [(15, 31, 46), (15, 29, 76), (21, 43, 64), (21, 41, 106),
                  (105, 211, 106), (105, 419, 316)]:
    B = base(m); a, g, h, cm, P, Gam = B; M = m * s; G = g * (w - 1)
    b = [sum(a[e] * h[(i - e) % m] for e in range(g + 1) if w * e <= i)
         for i in range(G + 1)]
    cM = lambda n: cm(n) * ((s - 1) if n % s == 0 else -1)
    Js = range(M) if M < 700 else random.sample(range(M), 40)
    bad = sum(1 for J in Js
              if sum(b[i] * cM(J - i) for i in range(G + 1)) != progression(m, s, w % s, J, B))
    print(f"   m={m} s={s} w={w}: {len(Js)} columns, mismatches {bad}")
    assert bad == 0

print("2. the table W: integer values, zero exactly at the idempotent residues")
for m in [105, 165, 195, 231]:
    a, g, h, cm, P, Gam = base(m)
    Gf = np.array([[float(x) for x in row] for row in Gam])
    c0 = np.arange(m)[:, None]; mu = np.arange(m)[None, :]
    ps = primes_of(m)
    idem = {d for d in range(m) if all(d % p in (0, 1) for p in ps)}
    zero, least = set(), (10**9, None)
    for d0 in range(m):
        W = np.zeros((m, m))
        for e in range(g + 1):
            if a[e]:
                W += a[e] * Gf[(mu - e) % m, (c0 - e * d0) % m]
        Wr = np.round(W)
        assert np.max(np.abs(W - Wr)) < 1e-6
        mx = int(np.max(np.abs(Wr)))
        if mx == 0:
            zero.add(d0)
        elif mx < least[0]:
            least = (mx, d0)
    assert zero == idem
    print(f"   m={m} g={g}: W = 0 exactly for the {len(idem)} idempotents {sorted(idem)}; "
          f"least max|W| otherwise {least[0]} (= {least[0]/g:.3f} g) at d0={least[1]}")
    assert least[0] >= g + 1

print("3. windows at a small angle, on columns computed as traces")
def tables(m, d0, B):
    a, g, h, cm, P, Gam = B
    W = [[sum(a[e] * Gam[(mu - e) % m][(c0 - e * d0) % m] for e in range(g + 1) if a[e])
          for mu in range(m)] for c0 in range(m)]
    def R(j, c0, mu):
        return sum(a[e] * h[(c0 - e * d0) % m] * cm(mu - c0 + (d0 - 1) * e)
                   for e in range(j + 1, g + 1) if a[e])
    return W, R
for (m, s) in [(15, 331), (21, 421), (15, 449)]:
    eps = 1 if s % m == 1 else -1
    B = base(m); a, g, h, cm, P, Gam = B; M = m * s
    cols = Columns(M)
    for d in [2, 3, 6, 7, 10, 11, 13]:
        if g * d + m > s or math.gcd(d, s) != 1:
            continue
        w = next(x for x in range(1, M) if x % m == 1 and x % s == d)
        u = pow(w, -1, M)
        C = cols(u)
        cJ = np.zeros(M, dtype=np.int64); cJ[(w * np.arange(M)) % M] = C
        d0 = d % m; W, R = tables(m, d0, B)
        checked = 0
        for J in range(M):
            c, mu = J % s, J % m; c0 = c % m
            j = min(c // d, g)
            if j not in (0, 1, g):
                continue
            bare = -W[c0][mu] if eps == 1 else W[(c0 + 1) % m][mu]
            pred = -d * cm(mu) + s * (bare - R(j, c0, mu))
            assert cJ[J] == pred, (m, s, d, J)
            checked += 1
        sel = (np.arange(M) % s) >= g * d
        print(f"   m={m} s={s} d={d}: {checked} columns in the windows 0, 1, g agree; "
              f"max ratio in window g {np.max(np.abs(cJ[sel]))/(g*(s-1)):.3f}, "
              f"overall {np.max(np.abs(C))/(g*(s-1)):.3f}")

print("4. the idempotent residues: Theorem thm:idemcols on 3*5*11 (r > (p-1)(q-1))")
m, s = 165, 15511            # 15511 = 94*165 + 1 is prime
assert all(s % k for k in range(2, int(s**0.5) + 1))
B = base(m); a, g, h, cm, P, Gam = B; M = m * s
p, q, r = 3, 5, 11
k = 1 if (r + p) % q else 2
y = k * r + p
assert h[y] == 1 and cm(y) == -1
for d in [45, 55, 66, 100, 111, 121, 166]:
    assert g * d < s and y < d
    w = next(x for x in range(1, M, m) if x % s == d)      # w = 1 mod m
    # column at J = y mod s, y mod m, by the direct convolution sum_i b_i c_M(J - i)
    J = next(x for x in range(y, M, s) if x % m == y)
    G = g * (w - 1); tot = 0
    for i in range(J % s, G + 1, s):          # c_M(J-i) = c_m(J-i)(s-1) on i = J mod s
        bi = sum(a[e] * h[(i - e) % m] for e in range(g + 1) if w * e <= i)
        tot += bi * cm(J - i) * (s - 1)
    # C(J) = s * sum_{i = J mod s} b_i c_m(J-i) - w c_m(J); the loop above has the factor s-1
    CJ = tot // (s - 1) * s - w * cm(J)
    assert CJ == g * s + d, (d, CJ)
    print(f"   d={d}: C(J) = g s + d = {CJ} > phi(M) = {g*(s-1)}")

print("5. aligned pairs (prop:pairs), eps = 1: mean of N^2 / (g^2/4) at the residues that are not idempotent")
for m in [105, 165]:
    a, g, h, cm, P, Gam = base(m)
    Gf = np.array([[float(x) for x in row] for row in Gam]); hv = np.array(h, float)
    cmv = np.array([cm(x) for x in range(m)], float)
    c0 = np.arange(m); C0 = c0[:, None]; MU = c0[None, :]
    ps = primes_of(m); least = (1e9, None)
    for d0 in range(m):
        W = np.zeros((m, m))
        for e in range(g + 1):
            if a[e]:
                W += a[e] * Gf[(MU - e) % m, (C0 - e * d0) % m]
        T = [a[e] * hv[(C0 - e * d0) % m] * cmv[(MU - C0 + (d0 - 1) * e) % m] for e in range(g + 1)]
        R = np.zeros((m, m)); Rj = {}
        for j in range(g, -1, -1):
            Rj[j] = R.copy(); R = R + T[j]
        sq = n = bal = 0
        for j in range(g + 1):
            mu = (c0 - (d0 - 1) * j) % m; wj = a[j] * hv[(c0 - j * d0) % m]
            N = W[c0, mu] + Rj[j][c0, mu] + wj * g / 2
            sel = wj != 0
            sq += np.sum(N[sel] ** 2); n += np.sum(sel); bal += np.sum(wj * N)
        assert abs(bal) < 1e-6
        if not all(d0 % p in (0, 1) for p in ps):
            least = min(least, (sq / n / (g * g / 4), d0))
    assert least[0] > 1
    print(f"   m={m}: weighted sums of N vanish for every d0; least ratio {least[0]:.3f} at d0={least[1]}")
print("all checks passed")
