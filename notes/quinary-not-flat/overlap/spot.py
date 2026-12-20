#!/usr/bin/env python3
"""Independent spot check of the four-corner (overlap) argument on REAL prime pairs.

For m = pqr and primes s < t with s > 2*D*E: find the primitive relation
l*s - d*t = delta (if any), search for (k,i,j,b) where the predicted
U, V, W violate max(|U|,|V|,|U-V|,|U+V-W|) <= 2, then compute the four
actual coefficients of Phi_{mst} at n, n-ms, n-mt, n-ms-mt by the class
formula (a different route) and compare.
usage: spot.py p q r s t
"""
import sys
from math import gcd

def series(n, num, den):
    a = [0]*(n+1); a[0] = 1
    for d in num:
        for i in range(n, d-1, -1): a[i] -= a[i-d]
    for d in den:
        for i in range(d, n+1): a[i] += a[i-d]
    return a

def main(p, q, r, s, t):
    m = p*q*r; D = (p-1)*(q-1)*(r-1); E = m-D
    assert s > 2*D*E and t > s
    a = series(D, [p, q, r], [1, p*q, p*r, q*r])          # Phi_m
    h = series(m-1, [1, p*q, p*r, q*r], [p, q, r])        # (1-X^m)/Phi_m, degree E
    assert all(h[i] == 0 for i in range(E+1, m))
    I = [i for i in range(E+1) if h[i]]; B = [b for b in range(D+1) if a[b]]

    def Bu(u, e):        # coefficient of Phi_{mu} at e, straight from A(X^u) * h_periodic
        if e < 0: return 0
        return sum(a[w]*h[(e-w*u) % m] for w in range(min(D, e//u)+1))

    M = m*s
    G = {}               # (1-X^M)/Phi_M = A(X) H(X^s)
    for i in I:
        for b in B: G[i*s+b] = G.get(i*s+b, 0) + a[b]*h[i]
    tinv = pow(t, -1, M); degM = D*(s-1)
    def f(n):            # coefficient of Phi_{Mt} at n: sum_j a_M(j) Gper(n - t j)
        if n < 0: return 0
        tot = 0
        for e, g in G.items():
            j = (n-e)*tinv % M
            if j <= degM and t*j <= n: tot += g*Bu(s, j)
        return tot

    rel = None
    for d in range(1, E+1):
        l = (d*t + s//2)//s
        delta = l*s - d*t
        if 0 < abs(delta) <= D and gcd(l, d) == 1:
            rel = (l, d, delta); break
    zs = [0]
    if rel:
        l, d, delta = rel
        zm = min(E//d, D//abs(delta)); zs = range(-zm, zm+1)
    else:
        l = d = delta = 0
    def uvw(k, i, j, b):
        U = V = W = 0
        for z in zs:
            c = b - z*delta
            if c < 0 or c > D or not a[c]: continue
            J = j + z*l; N = i - z*d
            g = h[J] if 0 <= J <= E else 0
            ff = h[N] if 0 <= N <= E else 0
            if g: U += a[c]*g*Bu(s, k*s+N)
            if ff: V += a[c]*ff*Bu(t, k*t+J)
            W += a[c]*g*ff*a[k]
        return U, V, W
    found = None
    for k in range(D+1):
        for i in I:
            for j in I:
                for b in (0, D):
                    U, V, W = uvw(k, i, j, b)
                    if max(abs(U), abs(V), abs(U-V), abs(U+V-W)) > 2:
                        found = (k, i, j, b, U, V, W); break
                if found: break
            if found: break
        if found: break
    if not found:
        print(p, q, r, s, t, "rel", rel, "NO WITNESS with b in {0,D}"); return
    k, i, j, b, U, V, W = found
    n = k*s*t + i*t + j*s + b
    c = [f(n), f(n-m*s), f(n-m*t), f(n-m*s-m*t)]
    pred = [c[0], c[0]-U, c[0]-V, c[0]-U-V+W]
    ok = (c == pred) and max(map(abs, c)) >= 2
    print(p, q, r, s, t, "rel", rel, "kijb", (k, i, j, b), "UVW", (U, V, W),
          "corners", c, "OK" if ok else "MISMATCH")

if __name__ == "__main__":
    main(*map(int, sys.argv[1:6]))
