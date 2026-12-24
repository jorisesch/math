"""Exact checks for parent-four-entries.md. Python 3.9+, no packages; about a minute.
Run python3 notes/coordinated-proof/check_parent_four.py. The note's proofs do not depend on it.
"""
from math import prod, isqrt, gcd
from itertools import combinations
from collections import Counter


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def series(P, n, inv=False):
    # Phi_{prod P} (inv=False) or (1 - X^N)/Phi_N (inv=True), coefficients 0..n.
    a = [1] + [0] * n
    for k in range(len(P) + 1):
        for S in combinations(P, k):
            d = prod(S)
            if (len(P) - k + int(inv)) % 2:
                for i in range(d, n + 1):
                    a[i] += a[i - d]
            else:
                for i in range(n, d - 1, -1):
                    a[i] -= a[i - d]
    return a


def base(P):
    p, q, r = P
    D = (p - 1) * (q - 1) * (r - 1)
    E = p * q * r - D
    A = series(P, D)
    B = series(P, E, True)
    return D, E, A, B


def HM(P, s):
    # H_M for M = pqrs, built independently as the full product series.
    D, E, A, B = base(P)
    L = E * s + D
    h = series(P + (s,), L, True)
    assert len(h) == L + 1 and h[-1] == -1
    return L, h


def part1():
    # Repair 1: 2E - 3(a+b) >= 10 whenever r < g; the minimum over primes is 20.
    ps = [x for x in range(5, 400) if prime(x)]
    low = None
    for p in ps:
        for q in ps:
            if q <= p:
                continue
            g = (p - 1) * (q - 1)
            for r in ps:
                if r <= q or r >= g:
                    continue
                E = (p + q - 1) * r + g
                v = 2 * E - 3 * (p * q + p * r)
                assert v == (2*q - p - 2)*r - p*q - 2*p - 2*q + 2
                low = v if low is None else min(low, v)
    assert low == 20
    print('part 1: min 2E-3(a+b) over primes with r<g is', low)


def lone_places(h, t):
    nz = [n for n, x in enumerate(h) if x]
    cnt = Counter(n % t for n in nz)
    return [n for n in nz if cnt[n % t] == 1]


def lone_by_directions(P, s, t, D, E, A, B):
    # Lemma 2.1: a place (i,j) is lone iff no direction z leads to a place.
    I = {i for i, x in enumerate(A) if x}
    J = {j for j, x in enumerate(B) if x}
    dirs = [divmod(z * t, s) for z in (1, 2, 3, -1, -2, -3)]
    out = []
    for j in sorted(J):
        for i in sorted(I):
            ok = True
            for dz, iz in dirs:
                ii, jj = i + iz, j + dz
                if ii >= s:
                    ii, jj = ii - s, jj + 1
                if ii in I and jj in J:
                    ok = False
                    break
            if ok:
                out.append(i + j * s)
    return out


def part2():
    # Lemma 2.1 against the direct class count, and Lemma L on 5*7*11, s = 241.
    P, s = (5, 7, 11), 241
    D, E, A, B = base(P)
    L, h = HM(P, s)
    assert all(h[i + j * s] == A[i] * B[j] for j in range(E + 1) for i in range(D + 1))
    tested = 0
    for t in range(L // 4 + 1, L // 3 + 1):
        if gcd(t, prod(P) * s) != 1:
            continue
        tested += 1
        lone = lone_places(h, t)
        assert lone, t
        if tested % 97 == 1:
            assert sorted(lone) == lone_by_directions(P, s, t, D, E, A, B), t
    print('part 2: lone place for all', tested, 't on 5*7*11, s=241; six-direction rule agrees')


def part3():
    # Item 5, z = 1: no lambda-periodicity B_{j+k} = lam B_j on [0, k-2] in the range of k.
    bases = [(5, 7, 11), (5, 7, 13), (5, 7, 17), (5, 11, 13), (7, 11, 13), (5, 7, 23),
             (11, 13, 17), (13, 17, 19), (5, 7, 71), (7, 11, 17), (5, 13, 17), (5, 11, 17)]
    for P in bases:
        D, E, A, B = base(P)
        Bp = B + [0] * (2 * E)
        for k in range(E // 4 - 1, E // 3 + 3):
            for lam in (1, -1):
                assert any(Bp[j + k] != lam * B[j] for j in range(k - 1)), (P, k, lam)
    print('part 3: no periodicity with shift E/4..E/3 on', len(bases), 'bases')


def part4():
    # Prop 2.2 fails for (5,7,17), s=389, t=24228, but a lone place exists elsewhere.
    P, s, t = (5, 7, 17), 389, 24228
    D, E, A, B = base(P)
    L, h = HM(P, s)
    assert L / 4 < t <= L / 3 and gcd(t, prod(P) * s) == 1
    lone = lone_places(h, t)
    assert lone and all(n // s >= 2 for n in lone)
    print('part 4: no lone place in blocks j=0,1, but', len(lone), 'elsewhere; first at block',
          min(n // s for n in lone))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    part1()
    part3()
    part4()
    part2()
