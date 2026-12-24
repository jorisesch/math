"""Independent arithmetic checks for Only the last prime has a prescribed sign.
Python 3.9+, standard library. Run with python3 code/check.py.
"""

from itertools import combinations
from math import prod, isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def series(P, n, inverse=False):
    # Divisor products for Phi_M or H_M, through degree n.
    a = [1] + [0] * n
    for k in range(len(P) + 1):
        for S in combinations(P, k):
            d = prod(S)
            if d > n:
                continue
            if d == prod(P) and inverse:
                continue
            if (len(P) - k + int(inverse)) % 2:
                for i in range(d, n + 1):
                    a[i] += a[i - d]
            else:
                for i in range(n, d - 1, -1):
                    a[i] -= a[i - d]
    return a


def diagonal(A, H, y):
    s = 0
    out = []
    for i in range(y):
        s += A[i] * H[y - i]
        out.append(s)
    return out


def test(P, v):
    # P includes v. Larger primes are allowed.
    A, H = series(P, v), series(P, v, True)
    L = diagonal(A, H, v)
    e = (-1) ** (len(P) - 1)
    assert sum(L) == e * (v - 1)
    W = [0] + [prod(1 - p for p in P if p < v and i % p == 0) for i in range(1, v)]
    W2 = [sum(W[i] * W[n - i] for i in range(1, n)) for n in range(v + 1)]
    B = W2[v]
    C = sum(W[i] * W2[v - i] for i in range(1, v))
    moment = lambda k: sum(i**k * A[i] * H[v - i] for i in range(v + 1))
    assert moment(1) == -e * (v - 1)
    assert moment(2) == -v * e * (v - 1) + B
    assert 2 * moment(3) == -2 * v * v * e * (v - 1) + 3 * v * B + 2 * e * C
    if max(map(abs, L)) <= 1:
        assert L.count(0) == 1 and L.count(e) == v - 1
        assert 2 * (L.index(0) + 1) == v + 1 + e * B
        assert 3 * B * B - 4 * C == v * v - 1
    return L, B, C


def run():
    count = good = 0
    for length in range(2, 6):
        for P in combinations(
            [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53], length
        ):
            for v in P:
                L, _, _ = test(P, v)
                count += 1
                good += int(max(map(abs, L)) == 1)
    print("Prime diagonals checked:", count, "with the required pattern:", good)
    for P in [(5, 7, 13), (5, 7, 31), (5, 7, 43)]:
        v = P[-1]
        L, B, C = test(P, v)
        print(P, "B, C, 3B^2-4C, v^2-1:", B, C, 3 * B * B - 4 * C, v * v - 1)
        if v == 13:
            assert L == [0, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1]
            for a in [17, 31, 47]:
                assert test(P + (a,), v)[0] == [-x for x in reversed(L)]
    examples = 0
    for P in [(3, 5), (5, 7), (3, 5, 7), (5, 7, 13), (3, 5, 7, 11)]:
        m = prod(P)
        D = prod(p - 1 for p in P)
        E = m - D
        A, H = series(P, m - 1), series(P, m - 1, True)
        for y in range(1, m):
            L = diagonal(A, H, y)
            val = (-1) ** len(P) * prod(1 - r for r in P if y % r == 0)
            assert sum(L) == val
            if all(abs(x) <= 1 for x in L):
                sign = 1 if val > 0 else -1
                assert L.count(0) + 2 * L.count(-sign) == y - abs(val)
        for z in [-1, 1]:
            t = next(i * m + z for i in range(2, 1000, 2) if prime(i * m + z))
            # Independent expansion up to row 15, or full polynomial for smaller M.
            rows = D if m < 500 else 16
            F = series(P + (t,), rows * t - 1)
            assert F[: E + 1] == H[: E + 1]
            assert all(
                F[j * t + (E if z == 1 else 0)] == -z * A[j] for j in range(rows)
            )
            for y in range(1, m):
                for c, w in enumerate(diagonal(A, H, y)[:rows], 1):
                    x = y + 1 - c
                    if x > E:
                        assert w == 0
                    else:
                        assert F[(c - 1) * t + (x if z == 1 else E - x)] == z * w
            examples += 1
            if P == (5, 7, 13):
                N = 7 * t + (6 if z == 1 else E - 6)
                assert F[N] == 2 * z
                print("M=455, t, index, actual coefficient:", t, N, F[N])
    print("Direct signed expansions checked:", examples)
    # The indicator is necessary only. The triple passes its prime tests
    # but is not the parent of a flat signed extension.
    assert all(max(map(abs, test((5, 7, 31), v)[0])) == 1 for v in (5, 7, 31))
    P = (5, 7, 31)
    a, h = series(P, 155), series(P, 155, True)
    L = diagonal(a, h, 155)
    assert L[43] == -2 and prime(8681) and 8681 == 8 * prod(P) + 1
    assert 43 * 8681 + 112 == 373395
    assert series(P + (8681,), 373395)[373395] == -2
    assert prime(1741) and 1741 == 4 * 435 + 1
    assert max(map(abs, series((3, 5, 29, 1741), 2 * 4 * 28 * 1740))) == 1
    for v, wanted in [(3, 3), (5, 2), (29, 22)]:
        L0, _, _ = test((3, 5, 29), v)
        assert L0.index(0) + 1 == wanted and L0.count(1) == v - 1
    print("Direct coefficient at 373395 is -2. Full height for 435*1741 is 1.")
    print(
        "5,7,31 passes the prime tests but fails at degree 155, maximum:",
        max(map(abs, L)),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    run()
