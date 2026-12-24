"""Finite checks for mixed-parents.md. Python 3.10+, standard library only."""

from functools import lru_cache
from math import isqrt


def prime(x):
    return x >= 2 and all(x % i for i in range(2, isqrt(x) + 1))


def check(p, q, r, v):
    n = p * q
    m = n * r
    g = (p - 1) * (q - 1)
    D = g * (r - 1)
    E = m - D
    C = p + q - 1
    eps = 1 if r % n == 1 else -1
    assert all(map(prime, (p, q, r))) and 5 <= p < q < r
    assert q % p == p - 1 and (r - eps) % n == 0
    assert v > 1 and v % n == 1 and g * v < r

    # Expand (1-X)/((1-X^p)(1-X^q)) through degree g.
    b = [1, -1] + [0] * (g - 1)
    for step in (p, q):
        for i in range(step, g + 1):
            b[i] += b[i - step]
    assert b == [int((i + i // q) % p == 0) - int(i % p == 1)
                 for i in range(g + 1)]

    def chi(x):
        return int(x % n < p) - int(q <= x % n < q + p)

    # A = B(X^r)/B(X). Tabulate the ternary prefix sums by row.
    prev = [0] * n
    rows = []
    for d, value in enumerate(b):
        prev = [z + value * chi(i - d * r) for i, z in enumerate(prev)]
        rows.append(prev)
    assert not any(prev)

    def a(i):
        return rows[i // r][i % n] if 0 <= i <= D else 0

    H = {R * r + f: chi(R) * bf for R in range(n) if chi(R)
         for f, bf in enumerate(b) if bf}
    assert max(H) == E and all(H[E - z] == -hz for z, hz in H.items())

    @lru_cache(None)
    def parent(k, x, w, sign):
        # Use the actual column, enumerating the support of H in
        # A(X^u)/A(X). Only u mod m matters when |column| < u.
        actual = x if sign == 1 else E - x
        total = 0
        for z, hz in H.items():
            lag = ((z - actual) * sign * w) % m
            if lag <= k and (lag or actual >= 0):
                total += hz * a(k - lag)
        return sign * total

    K, j, c = (g - p, p, p - 1) if eps == 1 else (q + p, q + 2, C)
    high = K * r - j * v + c
    assert E < high < D and a(high) == 0 and a(high + 1) == -1
    assert H[j] == eps and H[1] == -1
    A0 = p * v - p + 1
    k = (g - p if eps == 1 else q) * r - A0
    assert g < A0 < r - g and g * (v - 1) < k < D and a(k) == 0
    assert (p - 1) * (A0 - q) > p * g and p * A0 + p * g < r
    flat = [0] * (g + 1)
    if eps == 1:
        flat[1], flat[p], flat[p + 1] = 1, -1, 1
        ends = (1, p + 1)
    else:
        for i in range(p - 1, q + 1, p):
            flat[i], flat[i + 1] = 1, -1
        ends = (p, q)
    assert all(abs(H[y] * flat[y]) == 1 for y in ends)
    assert all(not (0 <= ends[0] + u <= g and flat[ends[0] + u] and
                    0 <= ends[1] + u <= g and flat[ends[1] + u])
               for u in range(-g, g + 1) if u)
    for u in range(-g, g + 1):
        if u:
            assert not all(any(0 <= y + z * u <= g and flat[y + z * u]
                               for z in (p - 1, p)) for y in ends)
    for sign in (-1, 1):
        assert parent(high, 1, 1, sign) == 1
        assert parent(high, j, v, sign) == -2 * eps
        inv = pow(v, -1, m)
        assert parent(high, j + inv + 1, v, sign) == 0
        for e in (*range(2, p), q):
            u = q if e == q else p - e
            assert a(u) and not a(u + e)
            for z in range(1, u // e + 1):
                assert 1 + z not in H
                for shift in (inv - e, inv + e):
                    assert (j - z * shift) % m not in H
        for x in (0, -1, -E, 1 - high):
            assert parent(high, x, 1, sign) == 0
        assert parent(k, p, v, sign) == -2
        assert [parent(k, y, 1, sign) for y in range(g + 1)] == flat
        # Sample the block boundaries, either side of the exceptional
        # column, wraparound, and the two endpoints of (8).
        for R in (0, 1, p - 1, p, q, C, C + 1, n - 1):
            for y in (0, *ends, g, g + 1, A0 - 1, A0 + 1, r - 1):
                expected = chi(R) * flat[y] if y <= g else 0
                assert parent(k, R * r + y, 1, sign) == expected

    # At the surviving signed unit offset, evaluate the entire
    # difference from the actual parent sums, with both reflections.
    if eps == 1:
        J, c, u = 2, q + 2 * p - 1, q + p
        theta = int(q == 2 * p - 1)
        table = [(1, 1, 0), (p, -1, -2), (q + 2, -1, -theta),
                 (q + p, 1, 1 - theta)]
    else:
        J, c, u = p - 1, q + 2, q
        cut = q - p + 1
        table = [(0, -1, -1), (cut, 1, 1), (cut + 1, -1, 0), (q, 1, 1)]
    row = r - J * v + c
    assert 0 < row < r and a(row) == 0
    for sign in (-1, 1):
        terms = [(y, b[y] * a(u - y), parent(row, J - y * (inv - 1), v, sign))
                 for y in range(u + 1) if b[y] and a(u - y)]
        assert terms == table
        assert sum(weight * value for _, weight, value in terms) == 3

    assert all(not (chi((p - 1) * u) and chi(p * u))
               for u in range(2 - q, q - 1) if u)
    if eps == 1 and q > 2 * p:
        # Check the extra row of the corollary, and compare (11)
        # with the direct parent along the critical residue classes.
        K, gap = p + 1, p * v - p + 1
        row = K * r - gap
        assert a(row) == 0
        inv = pow(v, -1, m)

        def prefix(cut, x):
            return sum(b[f] * chi(x - f) for f in range(min(g, cut) + 1))

        def block(R, Y):
            y = Y - gap
            I, J, L = y // v, (r + y) // v, (Y - 1) // v
            val = (prefix(p, K + R) * prefix(I, y)
                   + prefix(p, K + R - 1) * prefix(J, y + 1))
            if chi(R):
                val -= chi(R) * sum(b[f] * prefix(p, K + y - f)
                                    for f in range(min(g, L) + 1) if b[f])
            return val

        for sign in (-1, 1):
            assert [parent(row, i, 1, sign) for i in range(p + 1)] == (
                [0, -1] + [0] * (p - 2) + [1])
            for R in (*range(p - 1), *range(q, q + p - 1)):
                assert parent(row, R * r + p, v, sign) == 2 * chi(R)
        for R in range(-K, 2):
            for Y in range((p + 1 - R) % n, r, n):
                if R < 0:
                    B = max(0, 1 - p - R)
                else:
                    B = 0
                x = ((R + B) * r + Y) * inv % m
                direct = parent(row, x, v, 1)
                assert direct == block(R + B, Y)
                if direct > 0:
                    assert R == 1 and Y <= 2 * p * v
                    for z in (p - 1, p):
                        X = (2 + z) * r + p * v + z * (Y - p * v)
                        assert p <= X // r <= p + 2
                        assert not parent(row, X * inv % m, v, 1)
                        assert (X * inv) % m not in H

    print(f"p={p} q={q} r={r} v={v} epsilon={eps:+d} passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    for base in ((5, 19, 7411, 96), (5, 19, 7219, 96),
                 (7, 13, 6917, 92), (7, 13, 6733, 92),
                 (11, 43, 201499, 474), (11, 43, 201497, 474)):
        check(*base)
