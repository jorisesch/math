#!/usr/bin/env python3
"""Independent checker for the witnesses printed by `W=1 q5 p q r s`.

Reads q5's output on stdin. For the base m = p*q*r*s it recomputes a_m (Phi_m) and
psi_m = (1 - x^m)/Phi_m itself, checks both against the product formula at random points
modulo a large prime, and then checks:
  * every witness "C u k c v" or "T t k c v" is a coefficient of Phi_{mt}:
      v = sum_{j<=k} a_m(k-j) psi_m((u*j + c) mod m),  |v| >= 2,
    with u = t mod m, and c < t for the explicit primes t;
  * every prime t with s < t < m has a T witness;
  * every unit u mod m has a C witness, unless psi_m itself has a coefficient of size >= 2
    (then a_{mt}(c) = psi_m(c) for c < m already gives |a| >= 2 for every prime t > m).
Prints one line "OK ..." or raises.
"""
import sys, random
from math import gcd, prod
import numpy as np

def isprime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def series(primes, N, inverse):
    """Phi_m (inverse=False) or psi_m (inverse=True) as a power series of length N."""
    a = np.zeros(N, dtype=np.int64); a[0] = 1
    k = len(primes)
    facs = []
    for S in range(1 << k):
        sub = [primes[i] for i in range(k) if S >> i & 1]
        if len(sub) == k: continue
        d = prod(sub); mu = 1 if (k - len(sub)) % 2 == 0 else -1
        facs.append((d, -mu if inverse else mu))
    for d, e in facs:                      # multiply by (1 - x^d)
        if e == 1 and d < N: a[d:] = a[d:] - a[:-d].copy()
    for d, e in facs:                      # divide by (1 - x^d)
        if e == -1 and d < N:
            for i in range(d): a[i::d] = np.cumsum(a[i::d])
    return a

P = (1 << 61) - 1
def ev(coeffs, x):
    r = 0
    for c in coeffs[::-1].tolist(): r = (r * x + c) % P
    return r

def main():
    pr = [int(x) for x in sys.argv[1:]]
    m = prod(pr); ph = prod(x - 1 for x in pr); s = max(pr)
    a = series(pr, ph + 1, False)
    psi = series(pr, m, True)
    # Phi_m * prod_{mu=-1}(x^d - 1) == prod_{mu=+1}(x^d - 1), and Phi_m * psi_m == 1 - x^m
    k = len(pr)
    for _ in range(3):
        x = random.randrange(2, P - 1)
        lhs, rhs = ev(a, x), 1
        for S in range(1 << k):
            sub = [pr[i] for i in range(k) if S >> i & 1]
            d = prod(sub); mu = 1 if (k - len(sub)) % 2 == 0 else -1
            f = (pow(x, d, P) - 1) % P
            if mu == 1: rhs = rhs * f % P
            else: lhs = lhs * f % P
        assert lhs == rhs, "Phi_m wrong"
        assert ev(a, x) * ev(psi, x) % P == (1 - pow(x, m, P)) % P, "psi_m wrong"
    psiH = int(np.abs(psi).max())
    rows = {"C": [], "T": []}
    for line in sys.stdin:
        f = line.split()
        if f and f[0] in rows: rows[f[0]].append([int(z) for z in f[1:]])
    covered = set(); tprimes = set()
    for kind in ("C", "T"):
        R = np.array(rows[kind], dtype=np.int64).reshape(-1, 4)
        if kind == "C":
            assert all(gcd(int(u), m) == 1 for u in R[:, 0])
            U = R[:, 0]
        else:
            assert all(isprime(int(t)) and s < t < m for t in R[:, 0])
            assert (R[:, 2] < R[:, 0]).all()
            U = R[:, 0] % m
        assert ((R[:, 1] >= 0) & (R[:, 1] <= ph) & (R[:, 2] >= 0) & (R[:, 2] < m)).all()
        assert (np.abs(R[:, 3]) >= 2).all()
        for kk in np.unique(R[:, 1]):
            sel = R[:, 1] == kk
            J = np.arange(kk + 1, dtype=np.int64)
            idx = (U[sel][:, None] * J[None, :] + R[sel, 2][:, None]) % m
            v = psi[idx] @ a[kk::-1]
            assert (v == R[sel, 3]).all(), "witness value wrong"
        if kind == "C": covered = set(R[:, 0].tolist())
        else: tprimes = set(R[:, 0].tolist())
    sv = np.ones(m, dtype=bool); sv[:2] = False
    for i in range(2, int(m ** 0.5) + 1):
        if sv[i]: sv[i * i::i] = False
    need_t = [t for t in np.nonzero(sv)[0].tolist() if t > s]
    assert set(need_t) <= tprimes, "a prime s < t < m has no witness"
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    # Order four (three-prime base): when q = -1 mod p and r = +-1 mod pq, Elder proved
    # Phi_pqrs flat for s = +-1 mod pqr; those two classes are the only ones allowed to
    # lack a witness.
    allowed = set()
    if len(pr) == 3:
        p, q, r = sorted(pr)
        if (q + 1) % p == 0 and r % (p * q) in (1, p * q - 1): allowed = {1, m - 1}
    if psiH < 2:
        missing = set(units) - covered
        assert missing <= allowed, "a class has no witness"
    print(f"OK {' '.join(map(str, pr))} m={m} psiH={psiH} classes={len(units)} "
          f"class_witnesses={len(covered)} primes_below_m={len(need_t)} unwitnessed={sorted(set(units) - covered) if psiH < 2 else []}")

main()
