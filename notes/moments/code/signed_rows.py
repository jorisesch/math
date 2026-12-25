"""Exact certificate for the signed-row theorem. Python 3.9+, standard library.
Run python3 signed_rows.py with assertions on. See signed-rows.pdf for proof.
"""

from collections import Counter
from itertools import combinations
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def phi(primes, n, inverse=False):
    """Truncate the Mobius product (or its reciprocal) at n."""
    c = [1] + [0] * n
    for size in range(len(primes) + 1):
        for subset in combinations(primes, size):
            d = 1
            for l in subset:
                d *= l
            if ((len(primes) - size) % 2 == 0) != inverse:
                for j in range(n, d - 1, -1):
                    c[j] -= c[j - d]
            else:
                for j in range(d, n + 1):
                    c[j] += c[j - d]
    return c


def kernel(r):
    # Terms a_e and h_{g-u} use only indices through 37 and 31.
    a = phi((5, 7, r), 37)
    h = phi((5, 7, r), 31, True)
    out = Counter()
    for u in range(-7, 25):
        for k in range(5):
            d = u + k
            for e in range(38):
                if 4 * (e - 4) >= 5 * d - 2 and 4 * (e - 7) <= 5 * u:
                    out[e, d] -= a[e] * a[k] * h[24 - u]
    return {key: c for key, c in out.items() if c}


def small_r(r):
    # Compute the signed convolution directly on Z/(35r).
    m = 35 * r
    h = phi((5, 7, r), m - 1, True)
    supp = [(i, c) for i, c in enumerate(h) if c]
    K = kernel(r)
    checked = 0
    for y in range(1, m):
        if gcd(y, m) != 1:
            continue
        total = [0] * m
        for (e, d), c in K.items():
            for i, value in supp:
                total[(i + e + d * y) % m] += c * value
        assert max(map(abs, total)) >= 2, (r, y)
        checked += 1
    assert checked == 24 * (r - 1)
    return checked


# For all r > 37 the inputs to kernel(r) are the same.
K = kernel(41)
assert K == {
    (4, 0): -1,
    (7, 0): 1,
    (8, 1): -1,
    (8, 2): -1,
    (8, 3): -1,
    (10, 5): 1,
    (11, 5): 1,
    (35, 23): 1,
    (36, 24): -1,
    (37, 24): -1,
    (36, 25): -1,
    (37, 25): -1,
    (36, 26): -1,
    (37, 26): -1,
}
P = phi((5, 7), 24)
terms = Counter()
for (e, d), c in K.items():
    for i, value in enumerate(P):
        terms[e + i, d] += c * value
C = [(e, d, c) for (e, d), c in terms.items() if c]
assert len(C) == 130
doubles = {e: c for e, d, c in C if abs(c) >= 2 and d == 0}
assert doubles == {12: 2, 17: 2, 18: -2, 23: -2}
copies = [(i, 1) for i in range(5)] + [(7 + i, -1) for i in range(5)]


def columns_flat(y, r, selected=None):
    # First collect P*K in each residue modulo r. Then apply V on Z/35.
    by_residue = {}
    for e, d, c in C:
        layer, z = divmod(e + d * y, r)
        if selected is not None and z not in selected:
            continue
        row = by_residue.setdefault(z, {})
        j = layer % 35
        row[j] = row.get(j, 0) + c
    for row in by_residue.values():
        result = [0] * 35
        for j, c in row.items():
            for i, sign in copies:
                result[(i + j) % 35] += c * sign
        if max(map(abs, result)) > 1:
            return False
    return True


def medium_r(r):
    # A double must meet another term in its residue modulo r.
    allowed = set.intersection(
        *({(z - e) * pow(d, -1, r) % r for e, d, c in C if d} for z in doubles)
    )
    for a in allowed - {0}:
        for y in range(a, 35 * r, r):
            if gcd(y, 35) == 1:
                assert not columns_flat(y, r), (y, r)


def separated():
    # Any flat row has a second term at index 12. Its slope equation
    # is D*y = 12-E + L*r, with L = -i mod 35 for one of the ten copies.
    max_spread = 0
    tested = 0
    for E, D, _ in C:
        if D == 0:
            continue
        intercepts = [D * e + (12 - E) * d for e, d, c in C]
        max_spread = max(max_spread, max(intercepts) - min(intercepts))
        grouped = {}
        for A, (_, d, c) in zip(intercepts, C):
            grouped.setdefault(A, []).append((d, c))
        for idx, _ in copies:
            for k in range(D):
                L = -idx + 35 * k
                # Multiplying exponents by D embeds the group in Z/(35Dr).
                # Distinct intercepts cannot meet when r exceeds their spread.
                # Accumulate one intercept at a time to find a witness quickly.
                for pool in grouped.values():
                    coeff = {}
                    for d, c in pool:
                        for i, sign in copies:
                            j = (d * L + D * i) % (35 * D)
                            coeff[j] = coeff.get(j, 0) + c * sign
                    if max(map(abs, coeff.values())) >= 2:
                        break
                else:
                    raise AssertionError((E, D, L))
                tested += 1
    assert (max_spread, tested) == (1154, 12930)
    print("Largest intercept spread and lifted cases:", max_spread, tested)
    return max_spread


def concrete():
    # Independent coefficient extraction directly from A(X)A(X^st)/(A(X^s)A(X^t)).
    primes = (5, 7, 1013)
    m, s, t, w = 35455, 354551, 571963711867, 283640
    assert all(map(prime, (*primes, s, t))) and t % m == 2 and pow(t, -1, s) == w
    i, j = 11143, 228830044615
    n = 4 + (3 * w + i) * t + j * s
    assert n == 574200674491494490 and (4 + j) % m == 29
    a = phi(primes, 24288)
    h = phi(primes, m - 1, True)
    total = 0
    for k in range(n // (s * t) + 1):
        for e, c in enumerate(a):
            offset = n - k * s * t - e
            I = offset * w % s
            J, rem = divmod(offset - I * t, s)
            assert rem == 0
            while J >= 0:
                total += c * a[k] * h[I % m] * h[J % m]
                I += s
                J -= t
    assert total == -3
    print("Direct coefficient at", n, "is", total)


def heatmap():
    r, s, w = 1013, 354551, 283640
    m = 35 * r
    assert prime(r) and prime(s) and s % m == 1 and w % m == 0
    assert w - 35 * abs(4 * s - 5 * w) >= 4 * m
    support = {i for i, sign in copies}
    count = [0] * 5
    for y in range(1, m):
        if gcd(y, m) != 1:
            continue
        count[0] += 1
        # Reproduce condition (20) of projection.tex, PR 165.
        shifts = []
        for d in range(1, 29):
            L, rem = divmod(d * (y * w + s) + 20 * w, r * w)
            if rem < 29 * w:
                shifts.append(L)
        if not all(any((a - L) % 35 in support for L in shifts) for a in support):
            continue
        count[1] += 1
        if not columns_flat(y, r, {12}):
            continue
        count[2] += 1
        if not columns_flat(y, r, doubles):
            continue
        count[3] += 1
        if columns_flat(y, r):
            count[4] += 1
    assert count == [24288, 494, 27, 10, 0]
    print("Units, graph, column 12, four columns, all:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    concrete()
    heatmap()
    limit = separated()
    small = [r for r in range(11, 38) if prime(r)]
    print("Small primes and units:", len(small), sum(small_r(r) for r in small))
    medium = [r for r in range(38, limit + 1) if prime(r)]
    for r in medium:
        medium_r(r)
    print("Intermediate primes:", len(medium))
    print("Certificate passed.")
