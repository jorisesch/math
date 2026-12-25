"""Prime-length lines in cyclotomic coefficient blocks. Standard Python 3.9+.
Run python3 code/check_prime_lines.py from notes/moments with assertions enabled.
The affine plane calculation is checked by independent four-factor extraction.
"""

from itertools import combinations, product
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def expand(primes, sign):
    """Phi_m (sign 1) or 1/Phi_m (sign -1), through degree m-1."""
    m = prod(primes)
    v = [1] + [0] * (m - 1)
    for size in range(len(primes)):
        for sub in combinations(primes, size):
            d = prod(sub)
            if sign * (-1) ** (len(primes) - size) == 1:
                for i in range(m - 1, d - 1, -1):
                    v[i] -= v[i - d]
            else:
                for i in range(d, m):
                    v[i] += v[i - d]
    return v


def differences(f, step):
    """Coefficients of (1-X^step) F, retaining both ends."""
    pad = (0,) * step
    f = tuple(f)
    return [x - y for x, y in zip(f + pad, pad + f)]


def check_residues():
    """Test (4) on all 4-tuples in [-6,6] and the first five steps."""
    checks = 0
    for f in product(range(-6, 7), repeat=4):
        flat = all(abs(x) <= 1 for x in f)
        nonsquares = sum(x % 5 in (2, 3) for x in f)
        assert sum(x**4 - x**2 for x in f) % 5 == 2 * nonsquares % 5
        if not flat and not nonsquares:
            first = next(i for i, x in enumerate(f) if abs(x) >= 2)
        for step in range(1, 6):
            delta = differences(f, step)
            assert flat == (not nonsquares and max(map(abs, delta)) <= 2)
            if not flat and not nonsquares:
                assert abs(delta[first]) >= 3
            checks += 1
    print("Residue and step checks:", checks)


def check_parents(primes):
    """Compare the two sides of (3) by independent finite products."""
    f = expand(primes, 1)
    for ell in primes:
        parent = tuple(q for q in primes if q != ell)
        M = prod(parent)
        a = expand(parent, 1)
        kernel = [(j, x) for j, x in enumerate(expand(parent, -1)) if x]
        delta = differences(f, M)
        rhs = [0] * len(delta)
        for i, ai in enumerate(a):
            if ai:
                offset = i * ell
                for j, kj in kernel:
                    rhs[offset + j] += ai * kj
        assert rhs == delta
    print("All parent products agree for", primes)


def sparse_det(z, b):
    # Coefficients of exp(-sum_j m_j X^j/j), truncated strictly below p.
    p = len(z)
    d = 2 * b + 1
    assert d < p
    mu = [sum(v * pow(y, j, p) for y, v in enumerate(z)) % p for j in range(d + 1)]
    C = [1]
    for j in range(1, d + 1):
        C.append(-pow(j, -1, p) * sum(mu[i] * C[j - i] for i in range(1, j + 1)) % p)
    mat = [[C[i + j + 1] for j in range(b + 1)] for i in range(b + 1)]
    det = 1
    for i in range(b + 1):
        k = next((j for j in range(i, b + 1) if mat[j][i] % p), None)
        if k is None:
            return 0
        if k != i:
            mat[i], mat[k] = mat[k], mat[i]
            det = -det
        det = det * mat[i][i] % p
        for j in range(i + 1, b + 1):
            scale = mat[j][i] * pow(mat[i][i], -1, p) % p
            mat[j] = [(v - scale * w) % p for v, w in zip(mat[j], mat[i])]
    return det


def check_character(p):
    """Exhaustively check the character lemma on balanced ternary lists."""
    h = (p - 1) // 2
    positions = range(p)

    def chi(x):
        val = pow(x, h, p)
        return -1 if val == p - 1 else val

    predicted = {(0,) * p}
    for a in positions:
        for sign in (-1, 1):
            predicted.add(tuple(sign * chi(y - a) for y in positions))
    found = set()
    powers = [tuple(pow(y, j, p) for y in positions) for j in range(1, h + 1)]

    def dot(z, v):
        return sum(x * y for x, y in zip(z, v)) % p

    for z in product((-1, 0, 1), repeat=p):
        if sum(z):
            continue

        if p <= 7:
            b = max(1, z.count(1))
            if 2 * b + 1 < p:
                assert sparse_det(z, b) == 0
        if any(dot(z, v) for v in powers[:-1]):
            continue
        assert dot(z, powers[-1]) in (0, 1, p - 1)
        found.add(z)
    assert found == predicted and len(found) == 1 + 2 * p
    print(
        "Character lemma, p =", p, "balanced lists with vanishing moments:", len(found)
    )


def verify(p, q, r, s, t0, k, tests):
    assert p < q < r < s
    assert all(prime(x) for x in (p, q, r, s))
    m = p * q * r
    M = m * s
    B = M // p
    D = (p - 1) * (q - 1) * (r - 1)
    E = M - D * (s - 1)
    assert D < s and 0 <= k < D * (s - 1) and 0 < t0 < B and gcd(t0, B) == 1
    a = expand((p, q, r), 1)
    h = expand((p, q, r), -1)
    terms = [(j, x) for j, x in enumerate(a) if x]
    assert terms[-1] == (D, 1)
    lifts = [i for i in range(p) if (t0 + i * B) % p]
    print("Primes", p, q, r, s, "modulus", B, "residues", t0, B - t0)
    print("Admissible directions", lifts)

    def plane(c):
        # For i<=k, write c+(k-i)t0=e+s*l with 0<=e<s.
        # H_M=A_m H_m(X^s) requires a_e != 0, so enumerate e first.
        P = [[0] * p for _ in range(p)]
        inv = pow(t0, -1, s)
        for e, ae in terms:
            for i in range((k + (c - e) * inv) % s, k + 1, s):
                quotient, rem = divmod(c + (k - i) * t0 - e, s)
                assert rem == 0
                ai = sum(a[b] * h[(i - b * s) % m] for b in range(min(D, i // s) + 1))
                if ai:
                    for y in range(p):
                        P[(k - i) % p][y] += ai * ae * h[(quotient + y * q * r) % m]
        assert all(sum(row) == 0 for row in P)
        return P

    def extract(t, N):
        # Extract directly from A_m(X)A_m(X^st)/(A_m(X^s)A_m(X^t)).
        # Valid as a formal series even for a composite representative t.
        acc = 0
        inv = pow(t, -1, s)
        for b, ab in terms:
            if b * s * t > N:
                break
            for e, ae in terms:
                rem = N - b * s * t - e
                if rem < 0:
                    break
                R = rem * inv % s
                Q = (rem - R * t) // s
                while Q >= 0:
                    acc += ab * ae * h[R % m] * h[Q % m]
                    R += s
                    Q -= t
        return acc

    for c, expected, kind in tests:
        assert 0 <= c < B
        P = plane(c)
        print("c =", c, "plane =", P)
        moment = sum(y * sum(row[y] for row in P) for y in range(p)) % p
        V = [
            [sum(P[i][(y + i * lam) % p] for i in range(p)) for y in range(p)]
            for lam in range(p)
        ]
        assert all(
            sum(z) == 0 and sum(i * v for i, v in enumerate(z)) % p == moment for z in V
        )
        assert sum(x * x for z in V for x in z) == p * sum(x * x for z in P for x in z)
        print("moment", moment, "all first entries", [z[0] for z in V])
        if kind in ("parity", "both"):
            Q = []
            for lam, z in enumerate(V):
                ma, b, d = [
                    sum(pow(y, j, p) * v for y, v in enumerate(z)) % p
                    for j in (1, 2, 3)
                ]
                assert (ma, b, d) == ((1, (1 - lam) % 7, 4) if p == 7 else (0, 2, 0))
                if p == 5:
                    assert ma == 0 and b not in (0, 1, p - 1)
                obstruction = (4 * ma * d - 3 * b * b - ma**4) % p
                assert obstruction and obstruction == 12 * sparse_det(z, 1) % p
                Q.append(obstruction)
            print("Quadratic obstruction at all slopes", Q)
        for idx, lam in enumerate(lifts):
            z = V[lam]
            u = t0 + lam * B
            # Use a full representative t>M to check every entry.
            t = u + M
            assert z == [extract(t, k * t + c + y * B) for y in range(p)]
            odds = [i for i, v in enumerate(z) if v % 2]
            print(" ", lam, z, "odd positions", odds)
            if kind in ("parity", "both"):
                assert moment == (1 if p == 7 else 0)
                assert (not odds and moment != 0) or (
                    len(odds) == 2
                    and moment not in ((odds[0] - odds[1]) % p, (odds[1] - odds[0]) % p)
                )
            if kind in ("entry", "both"):
                assert z[0] == expected[idx] and z[0] % 5 in (2, 3)
                assert c < t0 and 0 <= E - c < M
                # t=u or t=-u modulo M. Check both reflected offsets.
                assert extract(u, k * u + c) == z[0]
                tneg = 2 * M - u
                assert extract(tneg, k * tneg + E - c) == -z[0]
        if kind in ("entry", "both"):
            # Eliminate small representatives where E-c would be outside the block.
            small = list(range(B - t0, E - c + 1, B))
            assert all(not prime(t) for t in small)
            print(
                "reflected offset", E - c, "smaller candidates (all composite)", small
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    check_residues()
    check_parents((5, 7, 11, 13, 17))
    for p in (5, 7, 11):
        check_character(p)
    verify(
        7,
        13,
        181,
        197651,
        339655551,
        1368238,
        [(18196851, None, "parity"), (6535442, [2, 3, 2, 2, 3, 2], "entry")],
    )
    verify(5, 19, 379, 792109, 4583623727, 3926114, [(12700959, [-2] * 4, "both")])
    print("All checks passed.")
