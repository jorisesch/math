"""Checks for the section "Column sums of the walk: a linear test for a residue class".

Part 1 (exact integers, every unit u of each small base M):
  1. the column sums C_j = sum_{k<phi} V_k(j) of the walk equal  -sum_l l a_M(l) g(j - l u);
  2. C_j = Tr(eta zeta^(-j)) with eta = psi_M(zeta)/psi_M(zeta^u)   (FFT, rounded);
  3. the symmetry C_j = C_{(u-1) phi - j};
  4. sum_j C_j^2 = M sum over conjugates of |eta|^2, and max_j |C_j| >= largest |conjugate of eta|;
  5. for u = 1 and u = -1 the largest |C_j| is exactly phi (Ramanujan sums);
  6. u * eta = product over e | u, e > 1 of Phi_{Me}(zeta), checked for u = 2;
  7. for some primes t > M the column sums are sums of phi coefficients of Phi_{Mt}, one from
     each row, read from the true coefficients;
  8. the real form: eta(zeta^a) = (-1)^N |eta(zeta^a)| zeta^(a (u-1) phi / 2), N the number of
     integers in (a, ua] prime to M, for the representatives u and u + M of the class, the sine
     product for |eta|, and the centre column C_{j0} = sum_a (-1)^N |eta(zeta^a)|;
  9. the sum of the moduli of the conjugates of eta exceeds phi for u other than 1, -1, and
     (function characters) the character components of log|psi_M| vanish exactly for the even
     characters with conductor prime to 3 and chi(3) = -1.
Part 2 (observation, not a theorem): for which classes some |C_j| exceeds phi.
  Every class other than 1 and -1 for the four-prime bases listed; with --long also a sample of
  the classes of the flat base 3*5*31*929 and the classes 2 and 1/2 of other tower bases.
Needs NumPy.  Run:  python3 column_check.py [--long]
"""
import random
import sys
from math import gcd, pi
import numpy as np
from spectral_check import cyclotomic


def mobius(n):
    mu, q = 1, 2
    while q * q <= n:
        if n % q == 0:
            n //= q; mu = -mu
            if n % q == 0: return 0
        q += 1
    return -mu if n > 1 else mu


def psi_values(M):
    """psi_M at zeta^a for every unit a (0 elsewhere), from the product over proper divisors"""
    a = np.arange(M)
    unit = np.array([gcd(int(x), M) == 1 for x in a])
    z = np.exp(2j * pi * a / M)
    val = np.ones(M, dtype=complex)
    for d in range(1, M):
        if M % d: continue
        f = z[(a * d) % M] - 1
        f[~unit] = 1
        val *= f ** (-mobius(M // d))
    val[~unit] = 0
    return a, unit, val


def traces(M, a, unit, val, u):
    """C_j = Tr(eta zeta^(-j)), j mod M, and the conjugates of eta"""
    eta = np.zeros(M, dtype=complex)
    eta[unit] = val[unit] / val[(a[unit] * u) % M]
    C = np.fft.fft(eta)
    assert np.abs(C.imag).max() < 1e-6 * max(1.0, np.abs(C.real).max())
    return np.rint(C.real).astype(np.int64), eta


def phi_coefficients(N, deg):
    """coefficients of Phi_N up to degree deg"""
    c = np.zeros(deg + 1, dtype=np.int64); c[0] = 1
    for d in range(1, N + 1):
        if N % d == 0 and mobius(N // d) == 1 and d <= deg:
            b = c.copy(); b[d:] -= c[:-d]; c = b
    for d in range(1, N + 1):
        if N % d == 0 and mobius(N // d) == -1:
            for r in range(min(d, deg + 1)): c[r::d] = np.cumsum(c[r::d])
    return c


def exact(M, primes=()):
    Phi, psi, phi = cyclotomic(M)
    g = np.zeros(M, dtype=np.int64); g[:len(psi)] = -psi
    a, unit, val = psi_values(M)
    idx = np.arange(M)
    coprime = np.cumsum([gcd(y, M) == 1 for y in range(M)])
    count = lambda x: (x // M) * phi + int(coprime[x % M])     # integers in [1, x] prime to M
    missed = []; centre_wins = 0; least_l1 = float('inf')
    for u in [j for j in range(1, M) if gcd(j, M) == 1]:
        V = np.zeros(M, dtype=np.int64); C = np.zeros(M, dtype=np.int64)
        L = np.zeros(M, dtype=np.int64)
        for k in range(phi + 1):
            if Phi[k]:
                V += Phi[k] * g[(idx - k * u) % M]
                L -= k * Phi[k] * g[(idx - k * u) % M]
            if k < phi: C += V
        assert not V.any()                                   # V_phi = 0
        assert np.array_equal(C, L)                          # 1
        T, eta = traces(M, a, unit, val, u)
        assert np.array_equal(C, T)                          # 2
        assert np.array_equal(C, C[((u - 1) * phi - idx) % M])   # 3
        e2 = float((np.abs(eta) ** 2).sum())
        assert abs(int((C * C).sum()) - M * e2) < 1e-6 * M * e2  # 4
        assert np.abs(C).max() > np.abs(eta).max() - 1e-6
        if u in (1, M - 1):
            assert np.abs(C).max() == phi                    # 5
        elif np.abs(C).max() <= phi and u < M - u:
            missed.append(u)
        if u == 2:                                           # 6
            z = np.exp(2j * pi * a[unit] / M)
            assert np.allclose(2 * eta[unit], np.polyval(Phi[::-1].astype(float), -z), atol=1e-7)
        A = a[unit]; mod = np.abs(eta[unit])                 # 8
        if u not in (1, M - 1):                              # 9
            assert mod.sum() > phi * (1 + 1e-6)
            least_l1 = min(least_l1, mod.sum() / phi)
        sines = np.ones(len(A))
        for n in range(2, M + 1):
            if M % n == 0 and mobius(n):
                sines *= np.abs(np.sin(pi * u * A / n) / np.sin(pi * A / n)) ** mobius(n)
        assert np.allclose(sines, mod, rtol=1e-7)
        for rep in (u, u + M):
            N = np.array([count(rep * int(x)) - count(int(x)) for x in A])
            sign = 1 - 2 * (N % 2)
            z = np.exp(2j * pi * ((A * ((rep - 1) * phi // 2)) % M) / M)
            assert np.allclose(eta[unit], sign * mod * z, atol=1e-7 * max(1.0, mod.max()))
            j0 = ((rep - 1) * phi // 2) % M
            centre = float((sign * mod).sum())
            assert abs(centre - C[j0]) < 1e-6 * max(1.0, abs(centre))
        if u not in (1, M - 1) and abs(C[j0]) > phi: centre_wins += 1
        for t in primes:                                     # 7
            if t % M != u: continue
            c = phi_coefficients(M * t, phi * (t - 1))
            for j in range(M):
                s = 0
                for k in range(phi):
                    m = t * k + (j - t * k) % M              # the place of residue j in row k
                    if m < len(c): s += int(c[m])
                assert s == C[j], (M, t, j)
    print(f"M = {M:5d}  phi = {phi:4d}  identities hold for every unit"
          f"  classes up to sign with every |C_j| <= phi, other than 1: {missed}"
          f"  centre column above phi for {centre_wins} of {phi - 2} units"
          f"  least sum of moduli / phi {least_l1:.3f}")


def characters(primes):
    """Lambda(chi) = sum_a conj(chi(a)) log|psi_M(zeta^a)| for every even character chi != 1"""
    M = int(np.prod(primes))
    a, unit, val = psi_values(M)
    A = a[unit]; lam = np.log(np.abs(val[unit]))
    def root(p):
        return next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p - 1)
    logs = []
    for p in primes:
        g = root(p); d = {pow(g, k, p): k for k in range(p - 1)}
        logs.append((d, np.array([d[int(x) % p] for x in A])))
    count = zero = 0
    ranges = [range(p - 1) for p in primes]
    for e in np.ndindex(*[len(r) for r in ranges]):
        if not any(e): continue
        odd = sum(ep % 2 for ep in e) % 2          # chi(-1) = (-1)^(sum of e_p)
        if odd: continue
        count += 1
        chi = np.exp(2j * pi * sum(ep * dl / (p - 1) for ep, (_, dl), p in zip(e, logs, primes)))
        vanishes = abs((np.conj(chi) * lam).sum()) < 1e-7
        predicted = False
        if 3 in primes and e[primes.index(3)] == 0:
            chi3 = np.prod([np.exp(2j * pi * ep * d[3 % p] / (p - 1))
                            for ep, (d, _), p in zip(e, logs, primes) if p != 3])
            predicted = abs(chi3 + 1) < 1e-9
        assert vanishes == predicted, (primes, e)
        zero += vanishes
    print(f"M = {M:5d}  even characters other than 1: {count:4d}  with vanishing component: {zero:3d}"
          f"  (exactly those with conductor prime to 3 and chi(3) = -1)")


def reach(M, classes=None, label=""):
    a, unit, val = psi_values(M)
    phi = int(unit.sum())
    us = classes if classes is not None else [u for u in range(2, M // 2 + 1) if gcd(u, M) == 1]
    ratios = {}
    for u in us:
        C, _ = traces(M, a, unit, val, u)
        ratios[u] = np.abs(C).max() / phi
    low = sorted(ratios.items(), key=lambda kv: kv[1])[:3]
    caught = sum(1 for r in ratios.values() if r > 1)
    print(f"M = {M:8d}  phi = {phi:7d}  {label}classes {len(us):5d}  caught {caught:5d}"
          f"  least ratios " + ", ".join(f"u={u}: {r:.3f}" for u, r in low))
    return ratios


if __name__ == "__main__":
    exact(15, primes=(17, 19, 23, 29, 31, 37))
    exact(21, primes=(23, 29, 31))
    exact(35, primes=(37, 41))
    exact(105, primes=(107, 109, 113))
    for M in (165, 231, 385, 435, 465, 1155, 1365):
        exact(M)
    for primes in ((3, 5), (3, 7), (5, 7), (3, 5, 7), (5, 7, 11), (3, 5, 29), (3, 5, 7, 11), (3, 7, 11, 13)):
        characters(primes)
    print("-- observation: every class other than 1, -1")
    for M in (1155, 1365, 1785, 2145, 3003, 3045, 5005, 5115):
        r = reach(M)
        assert min(r.values()) > 1
    if "--long" in sys.argv:
        r = reach(7 * 11 * 13 * 17)
        assert min(r.values()) > 1
        M = 3 * 5 * 31 * 929
        random.seed(7)
        sample = []
        while len(sample) < 300:
            u = random.randrange(2, M - 1)
            if gcd(u, M) == 1: sample.append(u)
        r = reach(M, sample, "random ")
        assert min(r.values()) > 1
        for (p, q, rr, s) in ((3, 5, 31, 929), (3, 5, 29, 1741), (3, 5, 59, 3539), (3, 11, 67, 4421)):
            M = p * q * rr * s
            reach(M, [2, pow(2, -1, M)], f"{p}*{q}*{rr}*{s}: 2 and 1/2, ")
    print("all checks passed")
