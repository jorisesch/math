"""Exact checks for reflection, projection, and the two coefficient grids. Python 3.9+, no packages.
Run python3 check_projection.py with assertions enabled.
The general proof is in projection.tex. This script tests individual constructions.
"""

from itertools import combinations, product
from math import gcd, prod


def prime(n):
    # Trial division for a fully elementary check, including the large example.
    if n < 2 or n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_in_class(bound, value, step):
    z = bound + 1 + (value - bound - 1) % step
    assert gcd(z, step) == 1
    while not prime(z):
        z += step
    return z


def phi(P, n, inverse=False):
    """Full Mobius product truncated at n. Inverse uses the reciprocal series."""
    a = [1] + [0] * n
    for size in range(len(P) + 1):
        for sub in combinations(P, size):
            d = prod(sub)
            if ((len(P) - size) % 2 == 0) != inverse:
                for j in range(n, d - 1, -1):
                    a[j] -= a[j - d]
            else:
                for j in range(d, n + 1):
                    a[j] += a[j - d]
    return a


def check(P, x, y, make_primes=True):
    p, q, r = P
    assert 5 <= p < q < r and all(map(prime, P))
    N, m = p * q, p * q * r
    assert gcd(x * y, m) == 1
    D = (p - 1) * (q - 1) * (r - 1)
    a, h = phi(P, D), phi(P, m - 1, True)
    # Verify A H = 1-X^m without computing the quinary polynomial.
    S = [e for e, v in enumerate(a) if v]
    T = [j for j, v in enumerate(h) if v]
    out = [0] * (m + 1)
    for e in S:
        for j in T:
            out[e + j] += a[e] * h[j]
    assert out == [1] + [0] * (m - 1) + [-1]

    by_r = [[j for j in T if j % r == u] for u in range(r)]
    by_N = [[i for i in T if i % N == c] for c in range(N)]
    C = [c for c in range(N) if by_N[c]]
    assert all(sum(h[i] for i in row) == 0 for row in by_N)
    diff = {(u - v) % N for u in C for v in C}
    assert all(d in diff for d in range(N) if gcd(d, N) == 1)

    # Only the N initial values are needed per slice, by periodicity.
    def av(e):
        return a[e] if e <= D else 0

    def B(u, z):
        return sum(h[j] * av((z - x * j) % m) for j in by_r[u])

    rows = [[B(u, z) for z in range(N)] for u in range(r)]
    assert all(sum(col) == 0 for col in zip(*rows))
    row = rows[0]
    assert any(row)
    for w in (p, q):
        assert all(sum(row[v::w]) == 0 for v in range(w))
    z, zz = next(
        (i, j)
        for i, j in combinations(range(N), 2)
        if row[i] * row[j] and gcd(i - j, N) == 1
    )
    c, cc = next((i, j) for i in C for j in C if (z + y * i - zz - y * j) % N == 0)
    W = (z + y * c) % N

    def choices(c, z):
        for i in by_N[c]:
            for u in range(r):
                bval = rows[u][z]
                if not bval:
                    continue
                target = (W - y * i) % m
                assert B(u, target) == bval
                j = next(
                    j for j in by_r[u] if h[j] * av((target - x * j) % m) * bval > 0
                )
                e = (target - x * j) % m
                yield (e, i, j, a[e] * h[i] * h[j])

    L, R = list(choices(c, z)), list(choices(cc, zz))
    l, rr = next(
        (l, b) for l, b in product(L, R) if l[3] * b[3] > 0 and (l[0] - b[0]) % r
    )
    e, i, j, term = l
    ee, ii, jj, term2 = rr
    delta, v = ee - e, (i - ii) % m
    assert (delta - y * v + x * (jj - j)) % m == 0
    assert gcd(gcd(v, m), delta) == 1
    d = m + v
    while gcd(d, delta) != 1:
        d += m
    assert d <= m * (D + 1)
    print(
        "P, x, y:",
        P,
        x,
        y,
        "projected support:",
        len(C),
        "/",
        N,
        "heights:",
        max(map(abs, a)),
        max(map(abs, h)),
    )
    print("triples (e,i,j,value):", l, rr, "d:", d, "delta:", delta)
    if not make_primes:
        return
    s = next_in_class(d * D + (d + ii) * abs(delta), x, m)
    tclass = y + m * ((delta * pow(d, -1, s) - y) * pow(m, -1, s) % s)
    t = next_in_class(s, tclass, m * s)
    assert (s % m, t % m) == (x % m, y % m)
    ell, rem = divmod(d * t - delta, s)
    assert not rem and (j + ell) % m == jj
    n = (d + ii) * t + j * s + e
    assert n == ii * t + (j + ell) * s + ee and 0 <= n < s * t

    # Independent enumeration, using no short-return or projection criterion.
    # In the range n < st the possible coefficient of t is unique for each b.
    hits = []
    w = pow(t, -1, s)
    for b in range(D + 1):
        I = (n - b) * w % s
        J, rem = divmod(n - b - I * t, s)
        assert not rem
        if J >= 0 and a[b] * h[I % m] * h[J % m]:
            hits.append((b, I, J, a[b] * h[I % m] * h[J % m]))
    assert sorted(hits) == sorted([(e, d + ii, j, term), (ee, ii, j + ell, term2)])
    assert abs(sum(hh[-1] for hh in hits)) >= 2
    print("s, t, n:", s, t, n, "coefficient:", term + term2)
    print("all nonzero terms (b,I,J,value):", hits)


def reflection_check():
    p, q, r, s, t = 7, 13, 181, 8400211, 1147666339
    assert all(prime(v) for v in (p, q, r, s, t))
    P = (p, q, r)
    m, D = p * q * r, (p - 1) * (q - 1) * (r - 1)
    E = m - D
    a, h = phi(P, D), phi(P, m - 1, True)
    assert s % m == t % m == 1
    # For v = s or t, these are the coefficients at kv + j as j varies.
    # Every residue z = (j+k) mod m occurs. Each nonzero update is tested.
    parent = [0] * m
    supp = [b for b, val in enumerate(h) if val]
    for k, value in enumerate(a):
        if value:
            for b in supp:
                z = (b + k) % m
                parent[z] += value * h[b]
                assert abs(parent[z]) <= 1
    assert not any(parent) and a[0] * h[0] == 1
    e = 4178
    w = pow(t, -1, s)
    d = (D - 2 * e) * w % s
    ell, rem = divmod(d * t - D + 2 * e, s)
    assert rem == 0
    i, j = ((E - offset) * pow(2, -1, m) % m for offset in (d, ell))
    assert (d, ell, i, j) == (3692911, 504538475, 52, 2354)
    pts = sorted(((b - e) * w % s, b) for b, val in enumerate(a) if val)
    assert pts[0] == (0, e)
    gaps = [y[0] - x[0] for x, y in zip(pts, pts[1:] + [(s, e)])]
    assert min(gaps) == 672 and min(gaps[0], gaps[-1]) == 16731 >= m
    n = (d + i) * t + j * s + e
    nn = n - m * (s + t)
    assert 0 <= nn < n < s * t
    assert n == 4238309100373329 and nn == 4219267528228279

    def enumerate_plane(z):
        terms = []
        for b, a_b in enumerate(a):
            I = (z - b) * w % s
            J, rem = divmod(z - b - I * t, s)
            assert rem == 0
            val = a_b * h[I % m] * h[J % m]
            if J >= 0 and val:
                terms.append((b, I, J, val))
        return sorted(terms, key=lambda rec: -rec[1])

    outer, inner = enumerate_plane(n), enumerate_plane(nn)
    assert [tup[-1] for tup in outer] == [-1, 1, 1, -1]
    assert inner == [(b, I - m, J - m, val) for b, I, J, val in outer[1:-1]]
    assert (
        sum(k[-1] for k in outer) - sum(k[-1] for k in inner) == -2 * a[e] * h[i] * h[j]
    )
    print(
        "Both parent heights = 1. Smallest local and global gaps:",
        min(gaps[0], gaps[-1]),
        min(gaps),
    )
    for z, terms in [(n, outer), (nn, inner)]:
        print(z, "coefficient:", sum(k[-1] for k in terms), "terms:", terms)


def pair_sign_check(P):
    """Check the weighted-slice identity and construct (7) on each of the three axes."""
    m, D = prod(P), prod(w - 1 for w in P)
    E = m - D
    a, h = phi(P, D), phi(P, m - 1, True)
    S = [e for e in range(D + 1) if a[e]]
    T = [j for j in range(m) if h[j]]
    deriv = [0] * m
    for j in T:
        for e in S:
            deriv[(e + j) % m] += j * h[j] * a[e]
    assert all(
        d == prod(w * (z % w == 0) - 1 for w in P) - m * (z == 0)
        for z, d in enumerate(deriv)
    )

    for v in P:
        M = m // v
        for sigma in (1, -1):
            # Ensure x is a sign modulo M but not modulo the full base.
            x = next(
                (k * M + sigma) % m
                for k in range(1, v)
                if (k * M + sigma) % v not in (0, 1, v - 1)
            )
            y = 2
            W = ((D - E * (y - x)) * pow(2, -1, m)) % m
            c = next(
                c
                for c in (0, 1, P[0])
                if all((W + y * c + (E if sigma < 0 else 0)) % w for w in P if w > v)
            )
            assert h[c]
            Z = (W + y * c) % m
            b = [0] * v
            for j in T:
                e = (Z - x * j) % m
                if e <= D:
                    b[j % v] += h[j] * a[e]
            ref = deriv[(Z + (E if sigma < 0 else 0)) % m]
            # Reflection negates the coefficients and reverses the slice labels.
            assert (
                sum(b) == 0
                and sum(i * val for i, val in enumerate(b)) % v == ref % v != 0
            )
            u = next(idx for idx, val in enumerate(b) if val)
            found = False
            for i in range(c, m, M):
                if not h[i]:
                    continue
                for j in range(u, m, v):
                    e = (W + y * i - x * j) % m
                    if e <= D and a[e] * h[j] and 2 * e != D:
                        assert (2 * (e - y * i + x * j) - D + E * (y - x)) % m == 0
                        assert (2 * (D - e - x * j + y * i) - D + E * (x - y)) % m == 0
                        found = True
                        break
            assert found
    print("Weighted slices and both signs on all three prime pairs verified for", P)


def first_entries(a, h, s, t, parity):
    """Signed increments of the two prefix sums on page 10. No primality assumption here."""
    D, m = len(a) - 1, len(h)
    B0 = m - D + parity * m
    inv = pow(t, -1, s)
    left, right = {}, {}
    for b, val in enumerate(a):
        if not val:
            continue
        U = ((D - 2 * b) * inv) % s
        if U % 2 != B0 % 2:
            U += s
        if not U:
            continue
        V, rem = divmod(D - 2 * b - U * t, s)
        assert not rem and (B0 + V) % 2 == 0
        wt = val * h[((B0 + U) // 2) % m] * h[((B0 + V) // 2) % m]
        if not wt:
            continue
        k = max(0, -((B0 - U) // (2 * m)))
        l_idx = max(0, -((B0 + V) // (2 * m)))
        left[k] = left.get(k, 0) + wt
        right[l_idx] = right.get(l_idx, 0) + wt
    return left, right


def grid_check(P, s, t, parity, rows, cols, direct=False):
    """Compare the orbit formula with independent enumeration on the original plane."""
    assert all(prime(v) for v in (*P, s, t)) and P[-1] < s < t
    m = prod(P)
    D = prod(v - 1 for v in P)
    B0 = m - D + parity * m
    a, h = phi(P, D), phi(P, m - 1, True)
    left, right = first_entries(a, h, s, t, parity)
    inv = pow(t, -1, s)

    def plane(n):
        if n < 0:
            return 0
        assert n < s * t
        total = 0
        for b, val in enumerate(a):
            I = (n - b) * inv % s
            J, rem = divmod(n - b - I * t, s)
            assert not rem
            if J >= 0:
                total += val * h[I % m] * h[J % m]
        return total

    if s % m == t % m == 1 and s > m:
        pts = sorted(b * inv % s for b, val in enumerate(a) if val)
        gaps = [v - u for u, v in zip(pts, pts[1:] + [s])]
        assert max(gaps) == 7685 < m
        parent = [0] * m
        nonzero = [j for j, value in enumerate(h) if value]
        for b, val in enumerate(a):
            if val:
                for j in nonzero:
                    pos = (j + b) % m
                    parent[pos] += val * h[j]
                    assert abs(parent[pos]) <= 1
        assert not any(parent)

    table = []
    for k in rows:
        B = B0 + 2 * m * k
        pk = sum(v for idx, v in left.items() if idx <= k)
        row = []
        for col in cols:
            C = B0 + 2 * m * col
            n = (D + B * t + C * s) // 2
            assert n < s * t
            ql = sum(v for idx, v in right.items() if idx <= col)
            f, fs, ft = map(plane, (n, n - (C + D) * s, n - (B + D) * t))
            assert f == pk + ql and fs - ft == pk - ql
            assert max(abs(f), abs(ft), abs(fs)) == abs(pk) + abs(ql)
            if direct:
                # Third method for the short boundary case s <= D.
                assert phi((*P, s, t), n)[n] == f
            row.append((f, fs, ft))
        table.append(row)
    print("Grid", P, s, t, "parity", parity, "(f, shifted s, shifted t):", table)
    return table


def grids():
    table = grid_check((7, 13, 181), 263537, 955319, 1, [3, 4], [15, 16])
    assert [[v[0] for v in row] for row in table] == [[0, -1], [-1, -2]]
    assert grid_check((5, 7, 11), 109, 223, 0, [0], [0], True) == [[(4, 0, 0)]]
    assert grid_check((5, 7, 11), 5009, 14281, 0, [4], [11]) == [[(0, 2, 0)]]


def outside_grids(P, s, t, expected_n, vanish=False):
    """Test (12)-(14) independently of the formula for the two surviving terms."""
    p, q, r = P
    assert 5 <= p < q < r < s < t and all(prime(v) for v in (*P, s, t))
    m, D = prod(P), prod(v - 1 for v in P)
    E = m - D
    w = pow(t, -1, s)
    assert w % m == 0 and s % m in (1, m - 1) and q * w + 1 < s
    a, h = phi(P, D), phi(P, m - 1, True)
    if r < p + q:
        assert expected_n == r and phi((*P, s, t), r)[r] == -2
        return
    b = p - 2 if q % p == p - 1 else p - 1
    z = p + q - b
    i, j = (E, z) if s % m == 1 else (0, E - z)
    n = b + ((q - b) * w + i) * t + j * s
    assert n == expected_n < s * t
    hits = []
    for e in range(D + 1):
        I = (n - e) * w % s
        J, rem = divmod(n - e - I * t, s)
        assert not rem
        weight = a[e] * h[I % m] * h[J % m]
        if J >= 0 and weight:
            hits.append((e, weight))
    assert hits == [(b, 1), (q, 1)]
    if vanish:
        G = (q - p + 1) * r - (p - 1) * (q - 1)
        assert D * w + 2 * s <= min(D, G) * s
        for parity in (0, 1):
            # No nonzero representative at all, even before prefix cancellation.
            assert first_entries(a, h, s, t, parity) == ({}, {})
        if s % m == t % m == 1:
            # Check each four-prime parent by the complete cyclic prefix test.
            prefix = [0] * m
            support = [j for j, val in enumerate(h) if val]
            for k, val in enumerate(a):
                if val:
                    for pos in support:
                        idx = (k + pos) % m
                        prefix[idx] += val * h[pos]
                        assert abs(prefix[idx]) <= 1
            assert not any(prefix)
    print(
        "Outside grids",
        P,
        s,
        t,
        "index:",
        n,
        "terms:",
        hits,
        "vanishing tested:",
        vanish,
    )


def check_outside():
    outside_grids((7, 13, 181), 263537, 8685915967, 1175022030052853, True)
    outside_grids((7, 13, 181), 263537, 5007187, 677371203233, True)
    outside_grids((7, 13, 181), 296477, 5040127, 665163938133, True)
    outside_grids((5, 11, 109), 71941, 2086277, 91045991576, True)
    outside_grids((7, 17, 71), 152081, 760423, 70933163794, True)
    s = next_in_class(7 * 385 + 1, 1, 385)
    t = next_in_class(s, pow(385, -1, s), s)
    outside_grids((5, 7, 11), s, t, 11)


def direct_row(a, h, s, t, start, length):
    """Extract coefficients start+j*s from both numerator factors.

    Enumerate k, e and all admissible I from scratch. Collect repeated
    translated reciprocal series before expanding the requested row.
    """
    m = len(h)
    w = pow(t, -1, s)
    stop = start + (length - 1) * s
    groups = {}
    for k in range(1 + stop // (s * t)):
        if not a[k]:
            continue
        for e, weight in enumerate(a):
            if not weight:
                continue
            offset = start - k * s * t - e
            I = (w * offset) % s
            J, rem = divmod(offset - I * t, s)
            assert rem == 0
            while J + length > 0:
                factor = a[k] * weight * h[I % m]
                if factor:
                    key = (max(0, -J), J % m)
                    groups[key] = groups.get(key, 0) + factor
                I += s
                J -= t
    row = [0] * length
    for (low, offset), weight in groups.items():
        if weight:
            for j in range(low, length):
                row[j] += weight * h[(offset + j) % m]
    return row


def translated(P, s, t):
    p, q, r = P
    m = prod(P)
    g = (p - 1) * (q - 1)
    D = g * (r - 1)
    E = m - D
    w = pow(t, -1, s)
    x = 1 if s % m == 1 else -1
    assert 5 <= p < q < r < s < t and all(map(prime, (*P, s, t)))
    assert r > g + q and s % m == x % m and w % m == 0
    assert (q + p - 1) * w < 2 * s and s <= q * w + 1
    i = E - 1 if x == 1 else 1
    v = (w * t - 1) // s
    first = max(0, t - q * v)
    assert first + m <= v
    a, h = phi(P, D), phi(P, m - 1, True)
    start = 1 + ((q - 1) * w + i) * t + first * s
    actual = direct_row(a, h, s, t, start, m)
    y = x * t

    def R(z):
        return sum(h[(z - e) % m] for e in range(1, p))

    for j, value in enumerate(actual, first):
        z = 1 + j if x == 1 else 1 + E - j
        assert value == R(z) - h[(z - q) % m] + R(z - q - y)
    pos = max(range(m), key=lambda j: abs(actual[j]))
    assert abs(actual[pos]) >= 2
    print(
        "Translated correction",
        P,
        s,
        t,
        "w",
        w,
        "witness",
        start + pos * s,
        actual[pos],
    )


def every_w(P, s, t, expected):
    p, q, r = P
    m = prod(P)
    g = (p - 1) * (q - 1)
    D = g * (r - 1)
    E = m - D
    w = pow(t, -1, s)
    x = 1 if s % m == 1 else -1
    assert 5 <= p < q < r < s < t and all(map(prime, (*P, s, t)))
    assert r > g + q and s % m == x % m and w % m == 0 and (q + p - 1) * w >= 2 * s
    b = p - 1 - (q % p == p - 1)
    M = g + q - b + 1
    exceptions = {
        x * (a - d * s // w) * pow(d, -1, r) % r
        for d in range(1, M + 1)
        for a in range(p - 1 - g, p + q - b + 1)
    } - {0}
    assert len(exceptions) == expected <= M * (M + 1) and t % r not in exceptions
    i, j = (E - g, p + q - b) if x == 1 else (g, E - (p + q - b))
    n = b + ((q - b) * w + i) * t + j * s
    a, h = phi(P, D), phi(P, m - 1, True)
    assert direct_row(a, h, s, t, n, 1) == [2]
    print("All w", P, s, t, "w", w, "residues left", len(exceptions), "witness", n, 2)


def copy_cycles(s, w, x, expected):
    """Exhaust the units in one example of (18), (20), (21), using integers."""
    p, q, r = 5, 7, 1013
    b = p - 1
    g = (p - 1) * (q - 1)
    N = p * q
    m = N * r
    M = g + q - b + 1
    A0, B0 = g + 1 - p, p + q - b + 1
    assert r >= M * (M + 1) and prime(s) and s % m == x % m
    assert 0 < w < s and w % m == 0
    S = set(range(p)) | set(range(q, q + p))
    total = basic = short = arrows = 0
    for t in range(1, m):
        if gcd(t, m) != 1:
            continue
        total += 1
        hits = []
        for d in range(1, M + 1):
            # Exact division of dU+A0 by r, with U=xt+s/w.
            ell, rem = divmod(d * (x * t * w + s) + A0 * w, r * w)
            if rem < (A0 + B0) * w:
                hits.append((d, ell))
        if not hits:
            continue
        basic += 1
        assert all(d * hits[0][1] == ell * hits[0][0] for d, ell in hits)
        table = any(
            d * q <= 2 * M or (d * p <= 2 * M and ell % q == 0) or ell % N == 0
            for d, ell in hits
        )
        cover = all(any((a - ell) % N in S for d, ell in hits) for a in S)
        if cover:
            assert table
        short += table
        arrows += cover
    counts = (total, basic, short, arrows)
    assert counts == expected
    print("Unit classes, (18), (21), (20)", s, w, counts)


def outside_interval():
    """The single-translate identity (17) cannot be extended verbatim."""
    P = (5, 7, 37)
    s, t, w = 15541, 46619, 3885
    assert all(map(prime, (*P, s, t))) and w == pow(t, -1, s)
    m = prod(P)
    D = prod(v - 1 for v in P)
    assert s % m == 1 and w % m == 0 and 11 * w > 2 * s
    a, h = phi(P, D), phi(P, m - 1, True)
    j = 6
    n = 1 + (6 * w + m - D - 1) * t + j * s
    assert n == 1106828307 and direct_row(a, h, s, t, n, 1) == [1]
    z = 1 + j
    old = (
        sum(h[(z - e) % m] + h[(z - 7 - t - e) % m] for e in range(1, 5))
        - h[(z - 7) % m]
    )
    assert old == 0


def extensions():
    outside_interval()
    copy_cycles(354551, 283640, 1, (24288, 11904, 3876, 494))
    copy_cycles(283639, 212730, -1, (24288, 11952, 3904, 497))
    # Include the q*w=s-1 boundary and both signs.
    for P, s, t in [
        ((5, 7, 37), 18131, 181303),
        ((5, 7, 37), 15541, 77699),
        ((5, 7, 37), 31079, 217559),
        ((5, 11, 53), 23321, 396449),
        ((5, 19, 97), 221159, 221171),
        ((7, 13, 89), 80989, 728911),
        ((7, 17, 127), 211583, 1904233),
        ((7, 17, 127), 241807, 241823),
    ]:
        translated(P, s, t)
    every_w((5, 7, 1013), 354551, 37493767, 496)
    every_w((5, 7, 1013), 283639, 17491073, 498)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the exact checks are enabled.")
    extensions()
    check_outside()
    grids()
    pair_sign_check((5, 11, 31))
    pair_sign_check((7, 13, 181))
    reflection_check()
    check((5, 71, 79), 2, 3)
    check((7, 43, 251), 1, -1, False)
    check((5, 59, 61), 7, 13, False)
