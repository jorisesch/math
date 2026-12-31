"""Checks for the section 'A quadratic law along the last prime' (notes/moments/quadratic.tex).
(1) Block formula: for M = m s, u = a s + b,
    V_k(x) = sum over kappa, (c, e) with i = (eta - e + c s)/b an integer in [0, s), s kappa + i <= k, of
             c_kappa(i mod m) * A_e * h(xi - a s kappa - a i - b kappa - c),   x = s xi + eta, k = s K + I,
    checked against the walk computed directly.
(2) Key lemma: V_k(x) is a function of the key (xi, K, eta mod m|b|, R, J), where R is the set of (c,e) with
    i in [0, s) an integer and J the subset with i <= I (when kappa = K); checked across two primes s in
    the same class mod m|b| (key -> value must agree).
usage: python3 quadratic_check.py   (prints one line per case)"""
import itertools, math
import numpy as np

def primes_of(n): return [p for p in range(2, n+1) if n % p == 0 and all(p % r for r in range(2, int(p**.5)+1))]
def cyc(M, n, inv=False):
    """Phi_M (inv: 1/Phi_M) mod x^n, M squarefree."""
    ps = primes_of(M); a = [0]*n; a[0] = 1
    for r in range(len(ps)+1):
        for U in itertools.combinations(ps, r):
            d = M // math.prod(U); e = (-1)**r * (-1 if inv else 1)
            if d >= n: continue
            if e == 1:
                for i in range(n-1, d-1, -1): a[i] -= a[i-d]
            else:
                for i in range(d, n): a[i] += a[i-d]
    return a

def walk(M, u):
    phi = math.prod(p-1 for p in primes_of(M))
    A = cyc(M, phi+1); g = np.array(cyc(M, M, True), dtype=np.int64)
    V = np.zeros(M, dtype=np.int64); out = []
    for k in range(phi):
        if A[k]: V += A[k]*np.roll(g, (k*u) % M)   # V(y) += A_k g(y - k u)
        out.append(V.copy())
    return out

def block(m, s, a, b):
    D = math.prod(p-1 for p in primes_of(m)); A = cyc(m, D+1); h = cyc(m, m, True)
    cK = [[sum(A[k2]*h[(s*(kap-k2)+y) % m] for k2 in range(kap+1)) for y in range(m)] for kap in range(D)]
    M = m*s; phi = D*(s-1); V = np.zeros((phi, M), dtype=np.int64); keyval = {}
    cs = range(min(0, b), max(0, b)+1)
    for xi in range(m):
        for eta in range(s):
            x = s*xi+eta
            hits = []
            for c in cs:
                for e in range(D+1):
                    num = eta-e+c*s
                    if num % b == 0 and 0 <= num//b < s: hits.append((c, e, num//b))
            hits.sort(key=lambda t: t[2])
            R = tuple(sorted((c, e) for c, e, i in hits))
            term = lambda kap, c, e, i: cK[kap][i % m]*A[e]*h[(xi-a*s*kap-a*i-b*kap-c) % m]
            base = 0
            for K in range(D):
                v = base; ptr = 0; J = []
                for I in range(s):
                    k = K*s+I
                    if k >= phi: break
                    while ptr < len(hits) and hits[ptr][2] <= I:
                        c, e, i = hits[ptr]; v += term(K, c, e, i); J.append((c, e)); ptr += 1
                    V[k, x] = v
                    keyval[(xi, K, eta % (m*abs(b)), R, tuple(sorted(J)))] = v
                base += sum(term(K, c, e, i) for c, e, i in hits)
    return V, keyval

def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5)+1))
cases = [(15, 0, 2), (15, 1, 2), (15, 4, -1), (15, 7, 3), (21, 1, 2)]
big = [(15, 37, 3, 13), (15, 41, 7, -17), (21, 43, 5, 29), (15, 31, 0, 11)]   # b of the size of s: block formula only
for m, a, b in cases:
    per = m*abs(b)*(2 if b % 2 == 0 else 1)
    ss = []
    s = 2*m*abs(b)+1
    while len(ss) < 2:
        s += 1
        if isprime(s) and m % s and math.gcd(a*s+b, m*s) == 1 and (not ss or (s-ss[0]) % per == 0): ss.append(s)
    kvs = []
    for s in ss:
        V, kv = block(m, s, a, b); W = walk(m*s, (a*s+b) % (m*s))
        assert all((V[k] == W[k]).all() for k in range(len(W))), ("block formula fails", m, s, a, b)
        kvs.append(kv)
    common = set(kvs[0]) & set(kvs[1])
    bad = [k for k in common if kvs[0][k] != kvs[1][k]]
    print(f"m={m} u={a}s+{b} s={ss}: block formula ok; keys {len(kvs[0])},{len(kvs[1])}, shared {len(common)}, "
          f"same set {set(kvs[0]) == set(kvs[1])}, value clashes {len(bad)}", flush=True)
for m, s, a, b in big:
    V, _ = block(m, s, a, b); W = walk(m*s, (a*s+b) % (m*s))
    print(f"m={m} s={s} u={a}s+{b}: block formula", "ok" if all((V[k] == W[k]).all() for k in range(len(W))) else "FAILS", flush=True)
