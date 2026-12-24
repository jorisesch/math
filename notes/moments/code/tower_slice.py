#!/usr/bin/env python3
"""Checks for the section "The classes of +-1 over any fourth prime" of the moments note.

Notation: m odd squarefree, g = phi(m), s a prime not dividing m, sigma = s mod m, a_e the
coefficients of Phi_m, h_z (0 <= z < m) the periodic coefficients of 1/Phi_m,
P(nu) = sum_z h_z c_m(nu - z), and the table (it depends on sigma)
  Gamma_nu(y) = sum_{k < n} (h_{sigma k} c_m(nu - sigma k) - P(nu)/m),  n = y/sigma mod m.

0. Proposition prop:anys: the column identity for every prime s, with the last term
   -w D_j, D_j the column of kappa = psi(a) psi(a^{ws}) / (psi(a^w) psi(a^s)); columns of
   ms and m computed as traces (no formula), sigma = 2, 8, 10.
1. The progression formula (thm:progression), for u = 1 mod m, d = u^-1 mod s:
     C(J)/s = - sum_e a_e ( (rho_e/s) P(mu-e)/m + Gamma_{mu-e}(rho_e) ),  rho_e = (c - d e) mod s,
   against the direct convolution sum_i b_i c_ms(J - i) (exact; sigma = +-1 and others).
2. The bare table W(c0, mu; d0) = sum_e a_e Gamma_{mu-e}(c0 - e d0) (sigma = 1) is integer
   valued and vanishes identically exactly at the idempotent d0 (thm:idempotent), m = 105, 165,
   195, 231; the least max|W| over the other residues is printed.  For sigma != 1 the table
   vanishes at the same d0 (checked on m = 105).
3. The windows (cor:windows): columns of M = ms computed as traces, compared column by column
   with -d c_m(mu) - s (W + R_j) in the windows j = 0, 1, g, for several sigma.
4. Theorem thm:idemcols on 3*5*11 with a tower prime and a prime with sigma != +-1: the column
   at J = y (mod s and mod m) is g s + d, by the direct convolution.
5. The aligned pairs (prop:pairs) for sigma = 1 on m = 105, 165: the weighted sums of N
   vanish, and the mean square exceeds g^2/4 at every residue that is not idempotent.
6. Lemma lem:Dbound (b), (c) on 3*5*151 with sigma = +-1/16: the bounds on |psi_m|, and
   |kappa| = |f(a)/f(a^sigma)|; the sizes max|D_j|/g are printed.
7. Lemma lem:signwitness (b) on 32 bases, and Theorem thm:idemcols on 5*7*13 (r < (p-1)(q-1)).
8. Lemma lem:signwitness, all cases, against the coefficients of 1/Phi_pqr computed directly:
   p among the first 12 primes, q < 400, the six primes r after q and r = p+q-1, and every
   r < min((p-1)(q-1), 1500) when q = 1 mod p; and Theorem thm:idemcols on 3*7*11 (q = 1 mod p, r < (p-1)(q-1)).
9. Lemma lem:Dbound (d): kappa = eta_sigma / eta_sigma(a^w), Parseval S(v) = sum_j C_j^2 / m,
   and max_j |D_j| <= sqrt(S(sigma) S(1/sigma)) for every w < 200, on 3*5*151 with sigma = 1/16.
10. Proposition prop:Wfourier: the closed form of W against the table, m = 105, d0 = 2, 35, 46.
Needs numpy; about 35 seconds.
"""
import math, random, sys, os
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tower_columns import primes_of, phi_poly, psi_poly, Columns

random.seed(5)

def base(m, sigma=1):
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
        row, acc = [Fr(0)] * m, Fr(0)
        for k in range(m):
            row[(sigma * k) % m] = acc
            acc += h[(sigma * k) % m] * cm(nu - sigma * k) - Fr(P[nu], m)
        assert acc == 0
        Gam.append(row)
    return a, g, h, cm, P, Gam

def progression(m, s, d, J, B):
    a, g, h, cm, P, Gam = B
    c, mu, tot = J % s, J % m, Fr(0)
    for e in range(g + 1):
        if a[e]:
            rho = (c - d * e) % s; nu = (mu - e) % m
            tot -= a[e] * (Fr(rho, s) * Fr(P[nu], m) + Gam[nu][rho % m])
    return tot * s

def B_coeffs(m, w):
    a = phi_poly(m); num = [0] * ((len(a) - 1) * w + 1)
    for e, x in enumerate(a):
        num[e * w] += x
    q = [0] * (len(num) - len(a) + 1)
    for i in range(len(q)):
        c = num[i]; q[i] = c
        if c:
            for k, x in enumerate(a):
                num[i + k] -= c * x
    assert not any(num)
    return q

print("0. the column identity for every fourth prime (prop:anys)")
for (m, s) in [(15, 17), (15, 23), (21, 31)]:
    M = m * s; CM = Columns(M); Cm = Columns(m)
    a = phi_poly(m); psi = psi_poly(m, a)
    z = np.exp(2j * np.pi * np.arange(m) / m)
    psv = np.array([sum(c * zz ** k for k, c in enumerate(psi)) for zz in z])
    prim = [k for k in range(m) if math.gcd(k, m) == 1]
    bad = 0
    for u in [2, 7, 11, 13]:
        if math.gcd(u, M) != 1:
            continue
        w = pow(u, -1, M); b = B_coeffs(m, w); cmu = Cm(u % m); cMu = CM(u)
        kap = {k: psv[k] * psv[(k * w * s) % m] / (psv[(k * w) % m] * psv[(k * s) % m]) for k in prim}
        for j in range(0, M, max(1, M // 40)):
            J = (w * j) % M
            first = s * sum(b[i] * cmu[((J - i) * pow(w * s, -1, m)) % m]
                            for i in range(J % s, len(b), s))
            D = sum(kap[k] * z[k] ** (-J % m) for k in prim)
            bad += abs(cMu[j] - (first - w * D)) > 1e-6
    print(f"   m={m} s={s} sigma={s % m}: mismatches {bad}")
    assert bad == 0

print("1. progression formula against the direct convolution")
for (m, s, w) in [(15, 31, 46), (15, 29, 76), (21, 43, 64), (21, 41, 106),
                  (105, 211, 106), (105, 419, 316), (15, 17, 16), (15, 23, 46),
                  (21, 31, 22), (15, 37, 16)]:
    sigma = s % m
    B = base(m, sigma); a, g, h, cm, P, Gam = B; M = m * s; G = g * (w - 1)
    b = [sum(a[e] * h[(i - e) % m] for e in range(g + 1) if w * e <= i)
         for i in range(G + 1)]
    cM = lambda n: cm(n) * ((s - 1) if n % s == 0 else -1)
    Js = range(M) if M < 700 else random.sample(range(M), 40)
    bad = sum(1 for J in Js
              if sum(b[i] * cM(J - i) for i in range(G + 1)) != progression(m, s, w % s, J, B))
    print(f"   m={m} s={s} sigma={sigma} w={w}: {len(Js)} columns, mismatches {bad}")
    assert bad == 0

def Wtable(m, d0, B):
    a, g, h, cm, P, Gam = B
    Gf = np.array([[float(x) for x in row] for row in Gam])
    c0 = np.arange(m)[:, None]; mu = np.arange(m)[None, :]
    W = np.zeros((m, m))
    for e in range(g + 1):
        if a[e]:
            W += a[e] * Gf[(mu - e) % m, (c0 - e * d0) % m]
    Wr = np.round(W); assert np.max(np.abs(W - Wr)) < 1e-6
    return Wr

print("2. the bare table W: integer values, zero exactly at the idempotent residues")
for m in [105, 165, 195, 231]:
    B = base(m); g = B[1]
    ps = primes_of(m)
    idem = {d for d in range(m) if all(d % p in (0, 1) for p in ps)}
    zero, least = set(), (10**9, None)
    for d0 in range(m):
        mx = int(np.max(np.abs(Wtable(m, d0, B))))
        if mx == 0:
            zero.add(d0)
        elif mx < least[0]:
            least = (mx, d0)
    assert zero == idem
    print(f"   m={m} g={g}: W = 0 exactly for the {len(idem)} idempotents {sorted(idem)}; "
          f"least max|W| otherwise {least[0]} (= {least[0]/g:.3f} g) at d0={least[1]}")
    assert least[0] >= g + 1
for sigma in [2, 13, 104]:
    m = 105; B = base(m, sigma); ps = primes_of(m)
    zero = {d0 for d0 in range(m) if np.max(np.abs(Wtable(m, d0, B))) == 0}
    assert zero == {d for d in range(m) if all(d % p in (0, 1) for p in ps)}
    print(f"   m=105 sigma={sigma}: the table is 0 exactly at the 8 idempotents")

print("3. windows at a small angle, on columns computed as traces")
def tables(m, d0, B):
    a, g, h, cm, P, Gam = B
    W = [[sum(a[e] * Gam[(mu - e) % m][(c0 - e * d0) % m] for e in range(g + 1) if a[e])
          for mu in range(m)] for c0 in range(m)]
    def R(j, c0, mu):
        return sum(a[e] * h[(c0 - e * d0) % m] * cm(mu - c0 + (d0 - 1) * e)
                   for e in range(j + 1, g + 1) if a[e])
    return W, R
for (m, s) in [(15, 331), (21, 421), (15, 449), (15, 337), (21, 433)]:
    sigma = s % m
    B = base(m, sigma); a, g, h, cm, P, Gam = B; M = m * s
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
            pred = -d * cm(mu) - s * (W[c0][mu] + R(j, c0, mu))
            assert cJ[J] == pred, (m, s, d, J)
            checked += 1
        print(f"   m={m} s={s} sigma={sigma} d={d}: {checked} columns in the windows 0, 1, g agree; "
              f"overall max ratio {np.max(np.abs(C))/(g*(s-1)):.3f}")

print("4. the idempotent residues: Theorem thm:idemcols on 3*5*11 (r > (p-1)(q-1))")
m = 165; p, q, r = 3, 5, 11
for s in [15511, 15527]:               # sigma = 1 and sigma = 17
    assert all(s % k for k in range(2, int(s**0.5) + 1))
    B = base(m, s % m); a, g, h, cm, P, Gam = B; M = m * s
    k = 1 if (r + p) % q else 2
    y = k * r + p
    assert h[y] == 1 and cm(y) == -1
    for d in [45, 55, 66, 100, 111, 121, 166]:
        assert g * d < s and y < d
        w = next(x for x in range(1, M, m) if x % s == d)      # w = 1 mod m
        J = next(x for x in range(y, M, s) if x % m == y)
        G = g * (w - 1); tot = 0
        for i in range(J % s, G + 1, s):
            bi = sum(a[e] * h[(i - e) % m] for e in range(g + 1) if w * e <= i)
            tot += bi * cm(J - i)
        CJ = s * tot - w * cm(J)        # C(J) = s sum_{i = J mod s} b_i c_m(J-i) - w c_m(J)
        assert CJ == g * s + d, (s, d, CJ)
    print(f"   s={s} (sigma={s % m}): C(J) = g s + d > phi(M) at d = 45, 55, 66, 100, 111, 121, 166")
print("5. aligned pairs (prop:pairs), sigma = 1: mean of N^2 / (g^2/4) at the residues that are not idempotent")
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

print("6. Lemma lem:Dbound (b), (c) on 3*5*151 with sigma = 1/16 mod m")
p, q, r = 3, 5, 151; m = p * q * r
a = phi_poly(m); psi = psi_poly(m, a)
cc = np.zeros(m, complex); cc[:len(psi)] = psi
psv = np.fft.fft(cc).conj()                       # psi_m(zeta^k), zeta = exp(2 pi i/m)
K = np.array([k for k in range(m) if math.gcd(k, m) == 1]); g = len(K)
mag = np.abs(psv[K])
assert 32 / m**2 <= mag.min() and mag.max() <= m**2 / 4
z = np.exp(2j * np.pi / m)
Ppq = lambda x: (x**(p * q) - 1) * (x - 1) / ((x**p - 1) * (x**q - 1))
for sigma in [pow(16, -1, m), (-pow(16, -1, m)) % m]:
    for w in [2, 7, 17, 61]:
        kap = psv[K] * psv[(K * w * sigma) % m] / (psv[(K * w) % m] * psv[(K * sigma) % m])
        f = lambda kk: Ppq(z ** (kk % m)) / Ppq(z ** ((kk * w) % m))
        ratio = np.abs(kap / (f(K) / f(K * sigma)))
        assert np.max(np.abs(ratio - 1)) < 1e-8 and np.max(np.abs(kap)) <= m**8 / 2**14
        full = np.zeros(m, complex); full[K] = kap
        print(f"   sigma={sigma} w={w}: |kappa| = |f/f(sigma)| on all {g} roots; "
              f"max|D_j|/g = {np.max(np.abs(np.fft.fft(full)))/g:.2f}")

print("7. Lemma lem:signwitness (b): q != 1 mod p, p+q < r gives h_{p+q} = 1, c_m(p+q) = -1")
cnt = 0
for (p, q) in [(3, 5), (3, 11), (5, 7), (5, 13), (7, 11), (5, 19), (7, 13), (3, 17)]:
    assert q % p != 1
    for r in [x for x in range(p + q + 1, (p - 1) * (q - 1) + 40)
              if all(x % k for k in range(2, int(x**0.5) + 1)) and x > q][:4]:
        m = p * q * r; h = [-x for x in psi_poly(m, phi_poly(m))]
        y = p + q
        assert h[y] == 1 and all(y % x for x in (p, q, r)), (p, q, r)
        cnt += 1
print(f"   {cnt} bases, all with h_(p+q) = 1 and p+q prime to pqr")
m, s = 5 * 7 * 13, None
B = base(m); a, g, h, cm, P, Gam = B
y = 12; assert h[y] == 1 and cm(y) == -1
d = 91                                   # 91 = 1 mod 5, 0 mod 7, 0 mod 13: idempotent
s = next(x for x in range(g * d + m, 10**6) if all(x % k for k in range(2, int(x**0.5) + 1)))
M = m * s
w = next(x for x in range(1, M, m) if x % s == d)
J = next(x for x in range(y, M, s) if x % m == y)
tot = 0
for i in range(J % s, g * (w - 1) + 1, s):
    tot += sum(a[e] * h[(i - e) % m] for e in range(g + 1) if w * e <= i) * cm(J - i)
CJ = s * tot - w * cm(J)
assert CJ == g * s + d
print(f"   5*7*13 (r < (p-1)(q-1)), s={s}, d={d}: C(J) = g s + d = {CJ} > phi(M)")
print("8. Lemma lem:signwitness on every base: a witness y < 3r with h_y = 1, c_m(y) = -1")
def isprime(x):
    return x > 1 and all(x % k for k in range(2, int(x**0.5) + 1))
def witness(p, q, r):
    if q % p == 1:
        rho = r % p
        if rho * q <= r:
            ks = [1, 2]
        elif r + p <= (rho - 1) * q:
            ks = [1]
        else:
            ks = [(rho * q + p - r) // p]
        return next(r + k * p for k in ks if (r + k * p) % q)
    if r != p + q - 1:
        return p + q
    if p == 3:
        return p * q + 2
    if (p, q, r) == (5, 7, 11):
        return 32
    if q % p == 2:
        return 2 * r + p
    if q == 2 * p - 1:
        return r + q
    return r + p
def inv_phi_head(p, q, r, L):
    """First L coefficients of 1/Phi_pqr, from Phi_pqr = prod_{d | pqr} (1 - x^d)^mu(pqr/d)."""
    c = [1] + [0] * (L - 1)
    for d, e in [(1, -1), (p, 1), (q, 1), (r, 1), (p * q, -1), (p * r, -1), (q * r, -1), (p * q * r, 1)]:
        if d >= L:
            continue
        if -e == 1:                      # multiply by (1 - x^d)
            for n in range(L - 1, d - 1, -1):
                c[n] -= c[n - d]
        else:                            # divide by (1 - x^d)
            for n in range(d, L):
                c[n] += c[n - d]
    return c
hh = [-x for x in psi_poly(105, phi_poly(105))]
assert inv_phi_head(3, 5, 7, 21) == hh[:21]
P = [x for x in range(3, 2000) if isprime(x)]
bases = set()
for p in P[:12]:
    for q in P:
        if q <= p or q > 400:
            continue
        for r in [x for x in P if x > q][:6] + ([p + q - 1] if isprime(p + q - 1) else []):
            bases.add((p, q, r))
        if q % p == 1:
            for r in P:
                if q < r < (p - 1) * (q - 1) and r < 1500:
                    bases.add((p, q, r))
cnt = 0
for (p, q, r) in sorted(bases):
    h8 = inv_phi_head(p, q, r, 3 * r)
    y = witness(p, q, r)
    cy = 1
    for x in (p, q, r):
        cy *= (x - 1) if y % x == 0 else -1
    assert y < 3 * r and h8[y] == 1 and cy == -1, (p, q, r, y)
    cnt += 1
print(f"   {cnt} bases, every one with h_y = 1 and c_m(y) = -1 at the y of the lemma")
m = 3 * 7 * 11
B = base(m); a, g, h, cm, P8, Gam = B
y = witness(3, 7, 11); assert h[y] == 1 and cm(y) == -1
d = 154                                  # 154 = 1 mod 3, 0 mod 7, 0 mod 11: idempotent, 3r <= d
s = next(x for x in range(g * d + m, 10**6) if isprime(x))
M = m * s
w = next(x for x in range(1, M, m) if x % s == d)
J = next(x for x in range(y, M, s) if x % m == y)
tot = 0
for i in range(J % s, g * (w - 1) + 1, s):
    tot += sum(a[e] * h[(i - e) % m] for e in range(g + 1) if w * e <= i) * cm(J - i)
CJ = s * tot - w * cm(J)
assert CJ == g * s + d
print(f"   3*7*11 (q = 1 mod p, r < (p-1)(q-1)), y={y}, s={s}, d={d}: C(J) = g s + d = {CJ} > phi(M)")
print("9. Lemma lem:Dbound (d): Delta <= sqrt(S(sigma) S(1/sigma)), uniform in w")
m = 3 * 5 * 151; sg = pow(16, -1, m)
kk = np.arange(m); U9 = kk[np.array([math.gcd(int(x), m) == 1 for x in kk])]; z9 = np.exp(2j * np.pi * kk / m)
def psi9(idx):
    x = z9[idx % m]
    return -(x - 1) * (x**15 - 1) * (x**453 - 1) * (x**755 - 1) / ((x**3 - 1) * (x**5 - 1) * (x**151 - 1))
def eta9(v):
    return psi9(U9) / psi9(U9 * v)
def S9(v):
    return float(np.sum(np.abs(eta9(v))**2))
C9 = Columns(m)(sg)
assert abs(np.sum(C9.astype(float)**2) / m - S9(sg)) < 1e-6 * S9(sg)
bound = math.sqrt(S9(sg) * S9(pow(sg, -1, m)))
worst = 0.0
for w in range(2, 200):
    if math.gcd(w, m) != 1:
        continue
    kap = psi9(U9) * psi9(U9 * w * sg) / (psi9(U9 * w) * psi9(U9 * sg))
    assert np.allclose(kap, eta9(sg) / (psi9(U9 * w) / psi9(U9 * w * sg)))
    arr = np.zeros(m, complex); arr[U9] = kap
    D = float(np.abs(np.fft.fft(arr)).max())
    assert D <= bound * (1 + 1e-9)
    worst = max(worst, D)
g9 = len(U9)
print(f"   3*5*151, sigma=1/16: max_j|D_j| <= {worst/g9:.1f} g for w < 200, bound sqrt(S S') = {bound/g9:.1f} g")
print("10. Proposition prop:Wfourier: W in closed form")
m = 105; kk = np.arange(m); z10 = np.exp(2j * np.pi * kk / m)
U10 = [int(x) for x in kk if math.gcd(int(x), m) == 1]
a10 = phi_poly(m); B10 = base(m)
def psi10(x):
    return -(x - 1) * (x**15 - 1) * (x**21 - 1) * (x**35 - 1) / ((x**3 - 1) * (x**5 - 1) * (x**7 - 1))
for d0 in [2, 35, 46]:
    Wt = Wtable(m, d0, B10)
    Wc = np.zeros((m, m), complex); c0 = kk[:, None]; mu = kk[None, :]
    for al in U10:
        for ze in U10:
            b = ((d0 - 1) * al + d0 * ze) % m
            if math.gcd(b, m) == 1:
                continue
            th = (-(al + ze)) % m
            A = psi10(z10[ze]) * np.polyval(a10[::-1], z10[b]) / (z10[th] - 1) / m
            Wc += A * z10[(al * mu) % m] * z10[(th * c0) % m]
    assert np.max(np.abs(Wt - Wc)) < 1e-8
print("   m=105, d0 = 2, 35, 46: the closed form equals the table W")
print("11. Proposition prop:sawtooth: r = 1 mod pq, one bad prime r")
def saw_setup(pp, qq):
    n = pp * qq; ph = phi_poly(n)
    hh = [-x for x in psi_poly(n, ph)]; hh += [0] * (n - len(hh))
    cn = [((pp - 1) if t % pp == 0 else -1) * ((qq - 1) if t % qq == 0 else -1) for t in range(n)]
    return n, ph, np.array(hh), np.array(cn), [i for i, f in enumerate(ph) if f]
def saw_W(r, x, c0, mu, S):
    n, ph, hh, cn, I = S; inv = pow(n, -1, r); tot = 0
    for i in I:
        for k in range(n):
            u = ((c0 + k - x * mu - (1 - x) * i) * inv) % r or r
            tot += ph[i] * cn[(mu - c0 - k) % n] * hh[(c0 + k - i) % n] * u
    return -int(tot)
def saw_max(r, x, S):
    n, ph, hh, cn, I = S; nu = pow(n, -1, r); kk = np.arange(n); Ia = np.array(I)
    T = ((nu * (kk[None, :] - (1 - x) * Ia[:, None])) % r).ravel()
    PH = np.array([ph[i] for i in I])[:, None]; vals = np.arange(r); vals[0] = r; best = 0
    for c0 in range(n):
        H = hh[(c0 + kk[None, :] - Ia[:, None]) % n] * PH
        for A in range(n):
            w = (-(H * cn[(A - kk) % n][None, :])).ravel()
            N = np.bincount(T, weights=w, minlength=r).astype(np.int64)
            steps = N.sum() - r * N[(-np.arange(r)) % r]
            Wy = int(N @ vals) + np.concatenate(([0], np.cumsum(steps)[:-1]))
            best = max(best, int(np.abs(Wy).max()))
    return best
S11 = saw_setup(3, 5); m = 465; B11 = base(m); rng = random.Random(11)
for x in [2, 16, 30]:
    for eps in [0, 1]:
        d0 = next(d for d in range(m) if d % 15 == eps and d % 31 == x)
        Wt = Wtable(m, d0, B11)
        for _ in range(60):
            c0, mu = rng.randrange(m), rng.randrange(m)
            assert saw_W(31, x, c0, mu, S11) == Wt[c0, mu]
        assert saw_max(31, x, S11) == int(np.max(np.abs(Wt)))
print("   3*5*31, d0 = 0 and 1 mod 15, d0 = 2, 16, 30 mod 31: the sawtooth sum equals the table W")
for (pp, qq, r) in [(3, 5, 151), (3, 11, 661), (5, 7, 911), (5, 11, 2311)]:
    S = saw_setup(pp, qq); n = pp * qq; gq = (pp - 1) * (qq - 1); g = gq * (r - 1)
    assert saw_max(r, 1 + n, S) == g + n + gq
print("   x = 1 + pq: max|W| = g + pq + phi(pq) on 3*5*151, 3*11*661, 5*7*911, 5*11*2311")
for (qq, r) in [(5, 151), (11, 67)]:
    S = saw_setup(3, qq); assert saw_max(r, (r + 1) // 2, S) == 2 * (qq - 1) * (r - 1) + 2 * qq - 1
print("   p = 3, x = 1/2: max|W| = g + 2q - 1 on 3*5*151, 3*11*67")
print("12. Theorem thm:sawnear: W = na + sign(a) rG when (v+1)|a| <= L")
def saw_at(r, x, c0n, A, y, S):
    n, ph, hh, cn, I = S; nu = pow(n, -1, r); tot = 0
    for i in I:
        for k in range(n):
            u = (y + nu * (k - (1 - x) * i)) % r or r
            tot += -ph[i] * cn[(A - k) % n] * hh[(c0n + k - i) % n] * u
    return int(tot)
from sympy import isprime
cases = 0
for (pp, qq) in [(3, 5), (3, 7), (3, 11), (5, 7), (5, 11), (5, 13), (7, 11), (7, 13)]:
    S = saw_setup(pp, qq); n = pp * qq; G = (pp - 1) * (qq - 1)
    vs = [v for v in range(qq, pp + qq) if math.gcd(v, n) == 1][:2]
    for r in [r for r in range(4 * n * qq + 1, 10**6, n) if isprime(r)][:2]:
        L = (r - 1) // n
        for v in vs:
            for a in range(1, L // (v + 1) + 1):
                for sg in (1, -1):
                    x = (1 + n * sg * a) % r
                    assert saw_at(r, x, v % n, 0, 1 if sg < 0 else 0, S) == n * sg * a + sg * r * G
                    cases += 1
print(f"   {cases} cases on 8 pairs (p, q), two primes r each: the value is exact")
print("all checks passed")
