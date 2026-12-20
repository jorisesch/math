"""Checks for the note "Moments of cyclotomic coefficients".

For each base M (a product of distinct odd primes) and primes t not dividing M:
  1. moment_shift: for f(a) = a^2, a^4, a^4 - a^2, |a|, a^6 the moment of Phi_{Mt} minus the
     moment of Phi_{Mt'} (t = t' mod M) equals ((t - t')/M) * W_f(M, t mod M), where W_f is the
     walk energy sum_{k < phi(M)} sum_{x < M} f(V_k(x)).
  2. base term: the moment of Phi_{Mt} equals the moment of P_{M,u} = Phi_M(x^u)/Phi_M(x)
     (u = t mod M) plus ((t - u)/M) * W_f(M, u).
  3. coefficient formula: sum a^2 = sum_{j : tj <= N} [x^j]Phi_M^2 * [x^(N - tj)]Phi_M^(-2).
  4. slope formula: W_2(M, u) = sum_{j < phi} (phi - j) [x^j]Phi_M^2 h((u (phi - j) - phi) mod M),
     h the cyclic self-convolution of the coefficients of 1/Phi_M over one period.
Prints a table of W_2 and W_4 for small M. Pure Python, exact integers.
"""
from math import gcd


def isprime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def pdiv(a, b):  # exact division, b monic up to sign of leading coefficient 1
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = a[i + len(b) - 1] // b[-1]
        q[i] = c
        if c:
            for j, y in enumerate(b):
                a[i + j] -= c * y
    assert not any(a), "inexact division"
    return q


def expand(a, t):
    out = [0] * ((len(a) - 1) * t + 1)
    for i, x in enumerate(a):
        out[i * t] = x
    return out


_cyc = {}


def cyclotomic(n):
    if n not in _cyc:
        p = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                p = pdiv(p, cyclotomic(d))
        _cyc[n] = p
    return _cyc[n]


def inverse_period(M):
    """Coefficients g_0..g_{M-1} of 1/Phi_M (a series of period M)."""
    b = cyclotomic(M)
    g = [0] * M
    g[0] = 1
    for m in range(1, M):
        g[m] = -sum(b[i] * g[m - i] for i in range(1, min(m, len(b) - 1) + 1))
    return g


def walks(M, u):
    b = cyclotomic(M)
    phi = len(b) - 1
    g = inverse_period(M)
    V = [0] * M
    out = []
    for k in range(phi):
        if b[k]:
            for x in range(M):
                V[x] += b[k] * g[(x - k * u) % M]
        out.append(V[:])
    return out


FS = {
    "a^2": lambda a: a * a,
    "a^4": lambda a: a ** 4,
    "D": lambda a: a ** 4 - a * a,
    "|a|": abs,
    "a^6": lambda a: a ** 6,
}


def moment(coeffs, f):
    return sum(f(a) for a in coeffs)


def W(M, u, f):
    return sum(f(v) for V in walks(M, u) for v in V)


def check(M, tmax):
    b = cyclotomic(M)
    phi = len(b) - 1
    E = pmul(b, b)
    g = inverse_period(M)
    h = [sum(g[x] * g[(y - x) % M] for x in range(M)) for y in range(M)]

    def c(m):
        r = m % M
        return (m // M) * h[r] + sum(g[i] * g[r - i] for i in range(r + 1))

    bad = 0
    primes = [t for t in range(2, tmax) if isprime(t) and M % t]
    Wcache = {}
    for t in primes:
        u = t % M
        a = cyclotomic(M * t)
        N = len(a) - 1
        P = pdiv(expand(b, u), b)
        for name, f in FS.items():
            key = (u, name)
            if key not in Wcache:
                Wcache[key] = W(M, u, f)
            if moment(a, f) != moment(P, f) + (t - u) // M * Wcache[key]:
                bad += 1
        Q = moment(a, FS["a^2"])
        if Q != sum(E[j] * c(N - t * j) for j in range(phi + 1) if t * j <= N):
            bad += 1
        slope = sum((phi - j) * E[j] * h[(u * (phi - j) - phi) % M] for j in range(phi))
        if slope != Wcache[(u, "a^2")]:
            bad += 1
    return len(primes), bad


if __name__ == "__main__":
    for M, tmax in [(15, 200), (21, 200), (33, 200), (35, 200), (105, 230)]:
        n, bad = check(M, tmax)
        print(f"M = {M}: {n} primes t, failures {bad}")
    for M in (15, 21, 35):
        print(f"\nM = {M}: u, W_2, W_4, W_D")
        for u in range(1, M // 2 + 1):
            if gcd(u, M) == 1:
                w2, w4 = W(M, u, FS["a^2"]), W(M, u, FS["a^4"])
                print(f"  {u:3d} {w2:6d} {w4:7d} {w4 - w2:7d}")
