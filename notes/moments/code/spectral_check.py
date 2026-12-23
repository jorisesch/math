"""Checks for the section "A spectral form of the slope of the sum of squares".

For each base M below:
  1. the walk energy W_2(M,u) computed from the walk vectors (exact integers), every unit u;
  2. the spectral form  W_2(M,u) = sum over primitive M-th roots w of K(w) P(w^(1/u)),
     P(w) = |psi_M(w)|^2 as a product of sines,
     K(w) = 1/P(w) + (1/M^2) sum over non-primitive M-th roots w' of |Phi_M(w')|^2 / |w - w'|^2;
  3. the lower bound tau(w) = K(w) P(w) >= 1 and sum of tau = W_2(M,1);
  4. (observation, not a theorem) W_2(M,1) < W_2(M,u) for every unit u other than 1 and -1.
Needs NumPy.  Run:  python3 spectral_check.py
"""
from math import gcd, pi
import numpy as np

def cyclotomic(M):
    """coefficients of Phi_M (length phi+1) and of psi_M = (x^M-1)/Phi_M (length M-phi+1)"""
    a = np.zeros(M + 1, dtype=np.int64); a[0] = 1
    h = a.copy()
    for d in range(1, M):
        if M % d: continue
        n, mu, q = M // d, 1, 2
        while q * q <= n:
            if n % q == 0:
                n //= q; mu = -mu
                if n % q == 0: mu = 0
            q += 1
        if n > 1: mu = -mu
        if mu == 0: continue
        num, den = (a, h) if mu == 1 else (h, a)        # Phi_M = prod (x^d - 1)^mu(M/d), d = M handled below
        num[d:] = num[d:] - num[:-d].copy()
        for r in range(d): den[r::d] = np.cumsum(den[r::d])
    # a = Phi_M * (sign) / (1 - x^M) truncated, h = 1/Phi_M truncated: fix signs by a[0] = 1
    phi = sum(1 for j in range(1, M + 1) if gcd(j, M) == 1)
    Phi = a[:phi + 1].copy()
    psi = -h[:M - phi + 1].copy()
    full = np.convolve(Phi, psi)
    assert full[0] == -1 and full[M] == 1 and not full[1:M].any()
    return Phi, psi, phi

def check(M):
    Phi, psi, phi = cyclotomic(M)
    g = np.zeros(M, dtype=np.int64); g[:len(psi)] = -psi          # period of 1/Phi_M
    units = [j for j in range(1, M) if gcd(j, M) == 1]
    idx = np.arange(M)
    W2 = {}
    for u in units:
        if u > M - u: W2[u] = W2[M - u]; continue
        V = np.zeros(M, dtype=np.int64); tot = 0
        for k in range(phi):
            if Phi[k]: V += Phi[k] * g[(idx - k * u) % M]
            tot += int((V * V).sum())
        W2[u] = tot
    # spectral side
    U = np.array(units); zeta = np.exp(2j * pi * U / M)
    P = np.ones(len(U))
    for d in range(1, M):
        if M % d: continue
        n, mu, q = M // d, 1, 2
        while q * q <= n:
            if n % q == 0:
                n //= q; mu = -mu
                if n % q == 0: mu = 0
            q += 1
        if n > 1: mu = -mu
        if mu: P *= (2 * np.abs(np.sin(pi * U * d / M))) ** (-2 * mu)
    Pdirect = np.abs(np.polyval(psi[::-1].astype(float), zeta)) ** 2
    assert np.allclose(P, Pdirect, rtol=1e-8)
    non = np.array([j for j in range(M) if gcd(j, M) != 1]); zn = np.exp(2j * pi * non / M)
    Phin = np.abs(np.polyval(Phi[::-1].astype(float), zn)) ** 2
    K = 1 / P + np.array([np.sum(Phin / np.abs(z - zn) ** 2) for z in zeta]) / M ** 2
    tau = K * P
    assert tau.min() > 1 - 1e-9
    pos = {int(j): i for i, j in enumerate(U)}
    worst = 0.0
    for u in units:
        w = pow(u, -1, M)
        spec = float(np.sum(K * P[[pos[(int(j) * w) % M] for j in U]]))
        worst = max(worst, abs(spec - W2[u]) / W2[u])
    assert worst < 1e-8
    assert abs(tau.sum() - W2[1]) < 1e-6 * W2[1]
    others = [W2[u] for u in units if u not in (1, M - 1)]
    least = min(others)
    assert W2[1] < least
    print(f"M = {M:5d}  units {len(units):4d}  W_2(M,1) = {W2[1]:9d}  least other W_2 = {least:9d}"
          f"  ratio {least / W2[1]:5.2f}  spectral form: relative error {worst:.1e}"
          f"  tau in [{tau.min():.2f}, {tau.max():.1f}]")

if __name__ == "__main__":
    for M in (15, 21, 35, 105, 165, 231, 385, 435, 465, 1155, 1365):
        check(M)
    print("all checks passed")
