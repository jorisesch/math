#!/usr/bin/env python3
"""Checks for the section "Four primes in the classes of +-1" (Lean: Quinary/ElderSix.lean).

For primes p < q < r:
  b_j   coefficients of Phi_pq,  V(N) = sum_{j<N} b_j,
  kappa(z, j) = coefficient of (1 + ... + x^(p-1))(1 - x^q) at z - j (0 if j > z),
  W_z(d) = - sum_{j<d} b_j kappa(z, j).
Checked here:
  1. the closed form of W_z(d) by prefix sums V, and the reflection W_{pq-z}(g+1-d) = W_z(d);
  2. the two row coefficients of the class of 1 over pqr:
       sum_{i<d} psi(i) a(r-i)                     = 1 + W_R(d),
       sum_{i<(p-h)r+d} psi(i) a(pr-i)             = -1 + W_{hR}(d) - W_{(h-1)R}(d)   (r > g);
  3. the witness of the theorem: a value 2 or -2 exists exactly when r is not +-1 mod pq;
  4. for a few primes s = +-1 mod pqr, the coefficient of Phi_pqrs at the predicted index.
Usage: elder_six_check.py [bound on r, default 80]
"""
import sys


def isprime(n):
    return n > 1 and all(n % i for i in range(2, int(n ** 0.5) + 1))


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return r


def polydiv(a, b):
    a = a[:]
    out = [0] * (len(a) - len(b) + 1)
    for i in range(len(out) - 1, -1, -1):
        c = a[i + len(b) - 1] // b[-1]
        out[i] = c
        if c:
            for j, y in enumerate(b):
                a[i + j] -= c * y
    assert not any(a)
    return out


def cyclo(primes):
    """Phi_n for squarefree n given by its primes."""
    f = [-1, 1]
    for p in primes:
        g = [0] * ((len(f) - 1) * p + 1)
        for i, c in enumerate(f):
            g[i * p] = c
        f = polydiv(g, f)
    if f[0] < 0:
        f = [-c for c in f]
    return f


def setup(p, q):
    n, g = p * q, (p - 1) * (q - 1)
    b = cyclo([p, q]) + [0] * n
    V = [0]
    for j in range(n + 2):
        V.append(V[-1] + b[j])

    def kappa(z, j):
        return int(j <= z and z - j < p) - int(q + j <= z and z - q - j < p)

    def W(z, d):
        return -sum(b[j] * kappa(z, j) for j in range(d))

    def Vt(N):
        return V[max(N, 0)]

    def Wclosed(z, d):
        return (-Vt(min(z + 1, d)) + Vt(min(z + 1 - p, d)) + Vt(min(z + 1 - q, d))
                - Vt(min(z + 1 - q - p, d)))

    return n, g, b, V, W, Wclosed


def witness(p, q, r):
    """(k, c, T) with |T| = 2 as in the proof, or None."""
    n, g, b, V, W, _ = setup(p, q)
    R = r % n
    for d in range(1, min(r, g + 1) + 1):
        if 1 + W(R, d) >= 2:
            return (r - d, d, 1 + W(R, d))
    if r > g:
        for h in range(2, p):
            for d in range(1, g + 1):
                T = -1 + W(h * r % n, d) - W((h - 1) * r % n, d)
                if T <= -2:
                    return (h * r - d, (p - h) * r + d, T)
    return None


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    n_closed = n_coeff = n_trip = 0
    for p in [3, 5, 7]:
        for q in [x for x in range(p + 2, 20) if isprime(x)]:
            n, g, b, V, W, Wclosed = setup(p, q)
            for z in range(n):
                for d in range(g + 2):
                    assert W(z, d) == Wclosed(z, d)
                    if 0 < z:
                        assert W(n - z, g + 1 - d) == W(z, d)
                    n_closed += 1
            for r in [x for x in range(q + 2, bound) if isprime(x)]:
                m = n * r
                a = cyclo([p, q, r])
                psi = polydiv([-1] + [0] * (m - 1) + [1], a)
                a = a + [0] * m
                R = r % n
                for d in range(1, min(r, g + 1) + 1):
                    lhs = sum(psi[i] * a[r - i] for i in range(d))
                    assert lhs == 1 + W(R, d), (p, q, r, d)
                    n_coeff += 1
                if r > g:
                    for h in range(2, p):
                        for d in range(1, g + 1):
                            c = (p - h) * r + d
                            lhs = sum(psi[i] * a[p * r - i] for i in range(c))
                            assert lhs == -1 + W(h * r % n, d) - W((h - 1) * r % n, d)
                            n_coeff += 1
                wit = witness(p, q, r)
                assert (wit is None) == (R in (1, n - 1)), (p, q, r)
                if wit:
                    assert abs(wit[2]) == 2
                n_trip += 1
    print(f"closed form and reflection: {n_closed} pairs (z, d) ok")
    print(f"row coefficients: {n_coeff} cases ok; witness iff r != +-1 mod pq: {n_trip} triples ok")
    # direct check on Phi_pqrs
    n_direct = 0
    for (p, q, r) in [(3, 5, 7), (3, 5, 11), (3, 5, 13), (3, 5, 17), (3, 7, 11), (3, 7, 13),
                      (5, 7, 11)]:
        m = p * q * r
        k, c, T = witness(p, q, r)
        deg_psi = m - (p - 1) * (q - 1) * (r - 1)
        done = set()
        s = m + 1
        while len(done) < 2 and s < 8 * m:
            if isprime(s) and s % m in (1, m - 1) and s % m not in done:
                done.add(s % m)
                F = cyclo([p, q, r, s])
                if s % m == 1:
                    assert F[s * k + c] == T, (p, q, r, s)
                else:
                    assert F[s * k + deg_psi - c] == -T, (p, q, r, s)
                n_direct += 1
            s += 1
    print(f"direct: predicted coefficient +-2 of Phi_pqrs found in {n_direct} polynomials")


if __name__ == "__main__":
    main()
