#!/usr/bin/env python3
"""Checks for the section "Column sums over a tower base" of the moments note.

1. The identity (eq:lift) for C_j(ms, u) from the columns of m, on every column j,
   for m = 15 (s = 29, 31) and m = 105 (s = 211), a few classes u each.
2. The closed form on the classes u = +-1 mod m (Corollary cor:slice): the column
   values equal sum_i b_i c_ms(J - i), as a multiset up to sign, for every such class
   of 15*31 and a few of 105*211.
3. The least value of max_j |C_j| / phi(ms) over the classes u = 1 mod m, u != 1,
   for 105*211 (Remark rem:slicedata).
Columns are computed directly as traces over the primitive roots (floating point FFT,
rounded; the rounding error is asserted below 1e-4). Needs numpy; about one minute.
"""
import math, random
import numpy as np

def primes_of(N):
    ps, x, d = [], N, 2
    while d * d <= x:
        if x % d == 0:
            ps.append(d); x //= d
        else:
            d += 1
    if x > 1:
        ps.append(x)
    return ps

def phi_poly(N):
    """Coefficients of Phi_N for squarefree N, from prod (1 - x^d)^mu(N/d)."""
    from itertools import combinations
    ps = primes_of(N)
    f = [0] * (N + 1); f[0] = 1
    for k in range(len(ps) + 1):
        for c in combinations(ps, k):
            d = N // math.prod(c)
            if k % 2 == 0:              # multiply by (1 - x^d)
                for i in range(N, d - 1, -1):
                    f[i] -= f[i - d]
            else:                       # divide by (1 - x^d)
                for i in range(d, N + 1):
                    f[i] += f[i - d]
    deg = math.prod(p - 1 for p in ps)
    a = f[:deg + 1]
    return [-x for x in a] if a[0] < 0 else a

def psi_poly(N, a):
    """(x^N - 1) / Phi_N."""
    D = len(a) - 1; E = N - D
    r = [0] * (N + 1); r[0] = -1; r[N] = 1
    q = [0] * (E + 1)
    for i in range(E + 1):
        c = r[i]; q[i] = c
        if c:
            for k in range(D + 1):
                r[i + k] -= c * a[k]
    return q

def ram(N):
    ar = np.arange(N); c = np.ones(N, dtype=np.int64)
    for p in primes_of(N):
        c *= np.where(ar % p == 0, p - 1, -1)
    return c

class Columns:
    def __init__(self, N):
        a = phi_poly(N); psi = psi_poly(N, a)
        c = np.zeros(N, dtype=complex); c[:len(psi)] = psi
        self.N = N; self.phi = len(a) - 1
        self.val = np.fft.fft(c).conj()           # psi_N(omega^k)
        self.k = np.arange(N)
        self.units = np.array([math.gcd(int(k), N) == 1 for k in self.k])
    def __call__(self, u):
        N = self.N; eta = np.zeros(N, dtype=complex); U = self.units
        eta[U] = self.val[U] / self.val[(u * self.k[U]) % N]
        C = np.fft.fft(eta)                        # C_j = sum eta(omega) omega^-j
        Cr = np.round(C.real).astype(np.int64)
        assert np.max(np.abs(C - Cr)) < 1e-4
        return Cr

def B_poly(m, w):
    """b_i: Phi_m(x^w) / Phi_m(x), exact."""
    a = phi_poly(m); g = len(a) - 1
    num = [0] * (g * w + 1)
    for e, x in enumerate(a):
        num[e * w] = x
    G = g * (w - 1); b = [0] * (G + 1)
    for i in range(G + 1):
        c = num[i]; b[i] = c
        if c:
            for k in range(g + 1):
                num[i + k] -= c * a[k]
    assert all(x == 0 for x in num[G + 1:])
    return b

def check_identity(m, s, us):
    N = m * s; g = len(phi_poly(m)) - 1
    CN, Cm = Columns(N), Columns(m)
    cm = ram(m)
    for u in us:
        w = pow(u, -1, N); up, low = CN(u), Cm(u % m)
        b = B_poly(m, w)
        tau = 0 if s % m == 1 else (1 - w) * (m - g)
        k0 = pow(w * s, -1, m)
        for j in range(N):
            J = w * j
            tot = sum(b[i] * int(low[((J - i) * k0) % m]) for i in range(J % s, len(b), s) if b[i])
            assert s * tot - w * int(cm[(J - tau) % m]) == up[j], (m, s, u, j)
    print(f"identity (eq:lift): m={m}, s={s}, {len(us)} classes, all {N} columns each: ok")

def slice_closed(m, s, us):
    N = m * s; CN = Columns(N); cN = np.fft.fft(ram(N))
    for u in us:
        w = pow(u if u % m == 1 else -u, -1, N)
        b = np.array(B_poly(m, w), dtype=np.int64)
        beta = np.zeros(N, dtype=np.int64); np.add.at(beta, np.arange(len(b)) % N, b)
        C = np.round(np.fft.ifft(np.fft.fft(beta) * cN).real).astype(np.int64)
        assert sorted(np.abs(C).tolist()) == sorted(np.abs(CN(u)).tolist()), (m, s, u)
    print(f"closed form (cor:slice): m={m}, s={s}, {len(us)} classes u = +-1 mod m: ok")

def slice_min(m, s):
    N = m * s; a = np.array(phi_poly(m), dtype=np.int64); g = len(a) - 1
    h = -np.array(psi_poly(m, phi_poly(m)), dtype=np.int64)
    hp = np.zeros(m, dtype=np.int64); hp[:len(h)] = h
    ar = np.arange(N); cN = np.fft.fft(ram(N)); F = g * (s - 1)
    best = []
    for w in range(m + 1, N, m):
        if math.gcd(w, N) != 1:
            continue
        G = g * (w - 1); beta = np.zeros(N, dtype=np.int64)
        for e in range(g + 1):          # b_i = sum_{we <= i} a_e h_{(i - e) mod m}
            if a[e] == 0 or G < w * e:
                continue
            L = G - w * e; r = (ar - w * e) % N
            beta += a[e] * hp[(ar - w * e) % m] * np.where(r <= L, (L - r) // N + 1, 0)
        C = np.fft.ifft(np.fft.fft(beta) * cN).real
        best.append((float(np.max(np.abs(C))) / F, w))
    best.sort()
    print(f"slice m={m}, s={s}: {len(best)} classes u = 1 mod m, u != 1; least ratio "
          f"{best[0][0]:.3f} at w = {best[0][1]} (w = u^-1 mod ms); next {best[1][0]:.3f}")

if __name__ == "__main__":
    random.seed(1)
    def units(N, k, cond=lambda u: True):
        out = []
        while len(out) < k:
            u = random.randrange(2, N)
            if math.gcd(u, N) == 1 and cond(u):
                out.append(u)
        return out
    check_identity(15, 31, units(465, 6))
    check_identity(15, 29, units(435, 6))
    check_identity(105, 211, units(22155, 2))
    slice_closed(15, 31, [u for u in range(2, 465) if math.gcd(u, 465) == 1 and u % 15 in (1, 14)])
    slice_closed(105, 211, units(22155, 4, lambda u: u % 105 in (1, 104)))
    slice_min(105, 211)
