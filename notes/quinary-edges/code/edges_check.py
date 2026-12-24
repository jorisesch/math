#!/usr/bin/env python3
"""Checks for the note quinary-edges (mixed differences of the coefficients of Phi_pqrst).

Notation: N = pqrst, f the coefficients of Phi_N, m = pqr, M = pqrs, H_n = (1 - X^n)/Phi_n,
and for two primes i, j dividing N
    C_ij(n) = f(n) - f(n - N/i) - f(n - N/j) + f(n - N/i - N/j),
the coefficient of X^n in Phi_N(X)(1 - X^(N/i))(1 - X^(N/j)).

  1. the identities of the note as exact polynomial identities, for all ten pairs, on the
     full polynomials of 3*5*7*11*13 and 5*7*11*13*17;
  2. the edges at t on full polynomials with M - phi(M) < t: at every n = t*k + c, 0 <= c < t,
        f(n) - f(n - M) = a_M(k) H_M(c),   C_at(n) = (a_M(k) - a_M(k - M/a)) H_M(c);
  3. the edges at s for spaced primes (D < s, and no 1 <= d <= E, c with |d*t - c*s| <= D):
     n = s*y + t*i + e with 0 <= i <= E, 0 <= e <= D, H_m(i) a_m(e) != 0 in at most one way,
        C_as(n) = (a_mt(y) - a_mt(y - m*t/a)) H_m(i) a_m(e),
     and C_as(n) = 0 when there is no such way; f is computed from the one-prime formula;
  4. the thirty comparisons on five vertices: three four-cycles and no pair of triangles
     avoid the three edges pq, pr, qr.
Needs NumPy.  Usage: edges_check.py
"""
import itertools
import random
import numpy as np


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def product(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def series(primes, length, sign=1):
    """First `length` coefficients of Phi_n^sign, n the product of the distinct primes."""
    a = np.zeros(length, dtype=np.int64)
    a[0] = 1
    k = len(primes)
    for size in range(k + 1):
        for sub in itertools.combinations(primes, size):
            d = product(sub)
            if d >= length:
                continue
            if sign * (-1) ** (k - size) > 0:      # factor (1 - x^d)
                a[d:] = a[d:] - a[:-d]
            else:                                  # factor 1/(1 - x^d)
                pad = (-length) % d
                b = np.concatenate([a, np.zeros(pad, dtype=np.int64)])
                a = b.reshape(-1, d).cumsum(axis=0).reshape(-1)[:length]
    return a


def phi(primes):
    return product(x - 1 for x in primes)


def cyclo(primes):
    return series(primes, phi(primes) + 1)


def H(primes):
    """(1 - X^n)/Phi_n, of degree n - phi(n)."""
    n = product(primes)
    return series(primes, n - phi(primes) + 1, sign=-1)


def up(a, k):
    """a(X^k)."""
    out = np.zeros((len(a) - 1) * k + 1, dtype=np.int64)
    out[::k] = a
    return out


def binom(e):
    """1 - X^e."""
    out = np.zeros(e + 1, dtype=np.int64)
    out[0], out[e] = 1, -1
    return out


def mul(*polys):
    out = np.array([1], dtype=np.int64)
    for q in polys:
        out = np.convolve(out, q)
    return out


def same(a, b):
    n = max(len(a), len(b))
    a = np.concatenate([a, np.zeros(n - len(a), dtype=np.int64)])
    b = np.concatenate([b, np.zeros(n - len(b), dtype=np.int64)])
    return bool((a == b).all())


def part1():
    for primes in [(3, 5, 7, 11, 13), (5, 7, 11, 13, 17)]:
        p, q, r, s, t = primes
        N, m, M = product(primes), p * q * r, p * q * r * s
        f = cyclo(primes)
        edge = {}
        for i, j in itertools.combinations(primes, 2):
            edge[i, j] = mul(f, binom(N // i), binom(N // j))
            rest = [x for x in primes if x not in (i, j)]
            A, Hm = cyclo(rest), H(rest)
            assert same(edge[i, j], mul(A, up(A, i * j), up(Hm, i), up(Hm, j)))
        AM, HM = cyclo((p, q, r, s)), H((p, q, r, s))
        Amt, Am, Hm = cyclo((p, q, r, t)), cyclo((p, q, r)), H((p, q, r))
        assert same(HM, mul(Am, up(Hm, s)))
        for a in (p, q, r, s):
            assert same(edge[a, t], mul(up(mul(AM, binom(M // a)), t), HM))
        for a in (p, q, r):
            assert same(edge[a, s], mul(up(mul(Amt, binom(m * t // a)), s), Am, up(Hm, t)))
        Hpq = H((p, q))
        for a, b, c in ((p, q, r), (p, r, q), (q, r, p)):
            seed = mul(Am, binom(a * c), binom(b * c))
            comb = np.zeros(a * b * (c - 1) + 1, dtype=np.int64)
            comb[::a * b] = 1
            assert same(seed, mul(Hpq, binom(r), comb))
            assert np.count_nonzero(seed) <= 4 * p * c
            assert same(mul(edge[a, b], binom(m * s), binom(m * t)),
                        mul(up(seed, s * t), Am, up(Hm, s), up(Hm, t)))
        print("1. %s: height %d, ten master identities, four edges at t, three at s, "
              "three seeds: exact" % ("*".join(map(str, primes)), abs(f).max()))


def part2():
    for primes in [(3, 5, 7, 11, 677), (3, 5, 7, 13, 797)]:
        p, q, r, s, t = primes
        N, M = product(primes), p * q * r * s
        E_M = M - phi((p, q, r, s))
        assert E_M < t and is_prime(t)
        f = cyclo(primes)
        AM, HM = cyclo((p, q, r, s)), H((p, q, r, s))
        top = len(f) + M + N // p
        n = np.arange(top)
        k, c = n // t, n % t

        def at(arr, idx):
            ok = (idx >= 0) & (idx < len(arr))
            out = np.zeros(len(idx), dtype=np.int64)
            out[ok] = arr[idx[ok]]
            return out

        first = at(f, n) - at(f, n - M)
        assert (first == at(AM, k) * at(HM, c)).all()
        count = 0
        for a in (p, q, r, s):
            h = N // a
            C = first - (at(f, n - h) - at(f, n - h - M))
            assert (C == (at(AM, k) - at(AM, k - M // a)) * at(HM, c)).all()
            count += int(np.count_nonzero(C))
        print("2. %s: M - phi(M) = %d < t; first difference and four edges at t at all "
              "%d degrees (%d nonzero values): 0 mismatches"
              % ("*".join(map(str, primes)), E_M, top, count))


def spaced(D, E, s, t):
    return D < s and all(D < (d * t) % s < s - D for d in range(1, E + 1))


def find_spaced(m, D, E, start):
    s = start
    while True:
        s += 1
        if not is_prime(s) or m % s == 0:
            continue
        for t in range(s + 1, 3 * s):
            if is_prime(t) and m % t and spaced(D, E, s, t):
                return s, t


class OnePrime:
    """Coefficients of Phi_(n t) = Phi_n(X^t)/Phi_n(X) one at a time."""

    def __init__(self, primes, t):
        self.n = product(primes)
        self.t = t
        a = cyclo(primes)
        self.idx = np.nonzero(a)[0]
        self.val = a[self.idx]
        self.w = np.zeros(self.n, dtype=np.int64)        # 1/Phi_n, one period
        h = H(primes)
        self.w[:len(h)] = h

    def __call__(self, x):
        if x < 0:
            return 0
        cut = np.searchsorted(self.idx, x // self.t, side="right")
        return int((self.val[:cut] * self.w[(x - self.t * self.idx[:cut]) % self.n]).sum())


def part3(rng):
    for (p, q, r), start, points in [((3, 5, 7), 2800, 400), ((3, 5, 11), 6900, 200)]:
        m, D = p * q * r, phi((p, q, r))
        E = m - D
        s, t = find_spaced(m, D, E, start)
        N = m * s * t
        Am, Hm = cyclo((p, q, r)), H((p, q, r))
        f = OnePrime((p, q, r, s), t)
        parent = OnePrime((p, q, r), t)                  # Phi_(m t)
        deg_parent = D * (t - 1)
        supp_i = [i for i in range(E + 1) if Hm[i]]
        supp_e = [e for e in range(D + 1) if Am[e]]
        single = nonzero = empty = 0
        for trial in range(points):
            if trial % 2:
                n = rng.randrange(0, D * (s - 1) * (t - 1) + N // p)
            else:
                y = rng.randrange(0, deg_parent + m * t // p)
                n = s * y + t * rng.choice(supp_i) + rng.choice(supp_e)
            ways = []
            for i in supp_i:
                e = (n - t * i) % s
                if n - t * i - e >= 0 and e <= D and Am[e]:
                    ways.append(((n - t * i - e) // s, i, e))
            assert len(ways) <= 1
            single += len(ways)
            empty += not ways
            first = f(n) - f(n - m * t)
            for a in (p, q, r):
                C = first - (f(n - N // a) - f(n - N // a - m * t))
                want = sum((parent(y) - parent(y - m * t // a)) * int(Hm[i]) * int(Am[e])
                           for y, i, e in ways)
                assert C == want
                nonzero += C != 0
        print("3. base %d*%d*%d, s = %d, t = %d (spaced): %d degrees, %d with one way and %d "
              "with none; three edges at s each, %d nonzero values: 0 mismatches"
              % (p, q, r, s, t, points, single, empty, nonzero))


def part4():
    V = "pqrst"
    hard = {frozenset("pq"), frozenset("pr"), frozenset("qr")}
    cycles = bowties = free_cycles = free_bowties = 0
    for omit in V:
        a, b, c, d = [v for v in V if v != omit]
        pairings = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
        # a four-vertex comparison is the difference of two pairings: a four-cycle
        for one, two in itertools.combinations(pairings, 2):
            cycles += 1
            free_cycles += not (hard & {frozenset(e) for e in one + two})
        # two triangles with the common vertex `omit` and the outer edges of one pairing
        for one in pairings:
            edges = [frozenset((omit, v)) for v in (a, b, c, d)] + [frozenset(e) for e in one]
            bowties += 1
            free_bowties += not (hard & set(edges))
    print("4. %d four-vertex comparisons, %d of them without pq, pr, qr; "
          "%d two-triangle comparisons, %d of them without pq, pr, qr"
          % (cycles, free_cycles, bowties, free_bowties))
    assert (cycles, free_cycles, bowties, free_bowties) == (15, 3, 15, 0)


def main():
    rng = random.Random(2026)
    part1()
    part2()
    part3(rng)
    part4()
    print("all checks passed")


if __name__ == "__main__":
    main()
