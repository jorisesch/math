"""Exact diagnostics for final-sign.tex, Python 3.10+, no packages.
Run with python3 code/check.py.
These finite tests do not certify a general theorem. Indices for L and V
start at one in the note. Vectors here are Python lists starting at zero.
"""

from itertools import combinations
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def series(primes, cap):
    """Compute Phi and 1/Phi through cap from the divisor product."""
    assert all(prime(p) for p in primes) and len(set(primes)) == len(primes)
    A = [1] + [0] * cap
    H = A.copy()
    for count in range(len(primes) + 1):
        for S in combinations(primes, count):
            d = prod(S)
            if d > cap:
                continue
            plus, minus = (A, H) if (len(primes) - count) % 2 == 0 else (H, A)
            for j in range(cap, d - 1, -1):
                plus[j] -= plus[j - d]
            for j in range(d, cap + 1):
                minus[j] += minus[j - d]
    return A, H


def cuts(F, G, y):
    acc, out = 0, []
    for i in range(y):
        acc += F[i] * G[y - i]
        out.append(acc)
    assert acc + F[y] * G[0] == 0
    return out


def check_signs():
    P = (3, 5, 7, 11)
    n = prod(P)
    E = n - prod(p - 1 for p in P)
    A, H = series(P, 60)
    for sig in (-1, 1):
        t = next(k * n + sig for k in range(2, 100, 2) if prime(k * n + sig))
        B, _ = series(P + (t,), 59 * t + E)
        for y in range(1, 61):
            for i, val in enumerate(cuts(A, H, y)):
                b = y - i if sig == 1 else E - (y - i)
                assert B[i * t + b] == sig * val
    print("Direct final-sign coefficient identities, both signs: OK")


def check_small():
    tested = [0, 0]
    for p, q, r in [(3, 5, 29), (5, 11, 53), (7, 13, 89), (11, 13, 139)]:
        H = (p - 1) * q
        g = (p - 1) * (q - 1)
        assert r > H
        for s in range(r + 2, 3 * r, 2):
            if not prime(s):
                continue
            A, G = series((p, q, r, s), p * r)
            for v in range(s + 2, p * r, 2):
                if not prime(v):
                    continue
                L = cuts(A, G, v)
                if -L[v - p] != 0:
                    assert -L[v - p] > 0
                    continue
                pairs = [
                    (a, b)
                    for a in range(1, v // r + 1)
                    for b in range(1, v // s + 1)
                    if abs(a * r - b * s) <= H
                ]
                l, b = min(pairs, default=(v // r, v // s))
                rect = [
                    a * r + j * s
                    for a in range(l)
                    for j in range(b)
                    if a * r + j * s < v
                ]
                total = sum(sum(L[z : z + g]) for z in rect)

                def lam(x):
                    return (
                        (1 - p * (x % p == 0)) * (1 - q * (x % q == 0)) if x > 0 else 0
                    )

                assert total == 1 - lam(v - l * r) - lam(v - b * s) + lam(
                    v - l * r - b * s
                )
                tested[0] += 1
                if v < l * r + b * s:
                    assert total not in (0, 1)
                    continue
                if p == 3 and (r + s) % 3 == 0:
                    assert total % q == 3
                d = abs(l * r - b * s)
                if p >= 5 and d < q and (2 * d - q) % p == 0:
                    y = 2 * min(l * r, b * s) + max(q, 2 * d)
                    if v >= y:
                        assert -cuts(A, G, y)[y - (2 * q % p)] == 2
                    else:
                        assert -sum(L[-p:]) % p in (p - 2, p - 3)
                    tested[1] += 1
    assert all(tested)
    print("Rectangles and doubled-center cases:", *tested)


def check_columns():
    for p, q, r, s in [
        (3, 5, 29, 1741),
        (3, 5, 31, 929),
        (3, 11, 67, 4421),
        (5, 19, 191, 13829),
    ]:
        B = (p, q, r, s)
        D = (p - 1) * (q - 1) * (r - 1)
        m = p * q * r
        assert s > D and prime(s)
        A, H = series(B[:3], m - 1)

        def V(y):
            acc, col = 0, []
            for i in range(D):
                acc += A[i] * H[(y - i) % m]
                col.append(acc)
            assert sum(col) == -prod(1 - l for l in B[:3] if y % l == 0)
            return col

        if p == 3:
            for t in [0, 1, 2, q, 3 * r, 2 * r - 1, m - 1]:
                assert V(t) == V(-t)[::-1]
            for l in (1, 2):
                W = [sum(t) for t in zip(V(l), V(l - 1), V(l - 2))]
                expect = [1] * D
                expect[0] = expect[-1 if l == 1 else 1] = 0
                assert W == expect
            for b in range(3, q, 3):
                for k in [0, 1]:
                    assert V(q + k * r + b - 2)[1] == 1
            if q == 5:
                for k in [6, 7]:
                    t = k * r + 3
                    x = 0 if r % 15 == 14 else 2
                    col = V(t)
                    assert col[r + x] != col[r + x - 1]
        F, G = series(B, (q + 1) * s)
        for w in sorted({1, p - 1, p, q - 1, q}):
            y = w * s + 17
            U = cuts(G, F, y) + [0] * D
            for h in range(w + 1):
                got = U[h * s : h * s + D]
                columns = [V(y - (h + j) * s) for j in range(w - h + 1) if A[j]]
                coeff = [A[j] * H[h] for j in range(w - h + 1) if A[j]]
                expect = [
                    sum(x * y for x, y in zip(row, coeff)) for row in zip(*columns)
                ]
                assert got == expect
        print("Column formulas and endpoint checks:", B, "OK")


def check_changes():
    P = (3, 11, 131, 17293, 51913, 51941)
    B = P[:4]
    v, u = P[4:]
    cap = u + 500
    A, H = series(B, cap)
    A1, H1 = series(P[:5], cap)
    A2, H2 = series(P, cap)
    assert cuts(A, H, v) == [1] + [0] * (v - 1)
    assert cuts(A1, H1, u) == [0] * 11 + [-1] + [0] * (u - 12)
    for y in [v + 1, u, u + 1, u + 5, u + 90, cap]:
        direct = cuts(A1, H1, y) if y <= u else cuts(H2, A2, y)
        F = cuts(H, A, y)
        for l in [v, u]:
            if l < y:
                for j, t in enumerate(cuts(H, A, y - l)):
                    F[j] += t
                    F[l + j] -= t
        assert direct == F
    assert cuts(A2, H2, u + 5)[3] == -2
    print("Two prime tests pass. Modified cuts (6) agree. L(51946,4) = -2.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use python3 without -O to enable assertions.")
    check_signs()
    check_small()
    check_columns()
    check_changes()
