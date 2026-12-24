#!/usr/bin/env python3
"""Checks for the section "Five primes: the fourth prime below pr"
(Lean: Quinary/SmallFour*.lean).

For primes p < q < r < s put B = Phi_pqrs, J = (1 - x^pqrs)/B and, for 0 <= i < y <= pr,
    U_i(y) = [x^y] B * J_{<= i}          (J cut off after degree i).
For a prime t = +-1 mod pqrs every U_i(y) is, up to sign, a coefficient of Phi_pqrst.

Checked here, with exact integers:
  1. the center formula of the note (Lean: SmallFour.short_eq) against U_i(y) computed
     directly from the two power series;
  2. the identity at degree pr (Lean: SmallFour.U_at_pr) and the sum over d
     (Lean: SmallFour.mono), at every isolated center;
  3. the theorem: for 5 <= p and s < pr some |U_i(y)| is at least 2.
Usage: small_four_check.py [rmax]     (default 90)
"""
import sys


def isprime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def primes_in(a, b):
    return [x for x in range(a, b) if isprime(x)]


def series(primes, L, inverse=False):
    """Phi_n (or 1/Phi_n) for n = product of the distinct primes, through degree L."""
    f = [1] + [0] * L
    divisors = [(1, 0)]
    for x in primes:
        divisors += [(d * x, k + 1) for d, k in divisors]
    for d, k in divisors:
        # exponent of (1 - x^d) in Phi_n is mu(n/d)
        mu = 1 if (len(primes) - k) % 2 == 0 else -1
        if inverse:
            mu = -mu
        if d > L:
            continue
        if mu == 1:
            for j in range(L, d - 1, -1):
                f[j] -= f[j - d]
        else:
            for j in range(d, L + 1):
                f[j] += f[j - d]
    return f


class Ctx:
    """The objects of the note for one quadruple (p, q, r, s)."""

    def __init__(self, p, q, r, s):
        self.p, self.q, self.r, self.s = p, q, r, s
        self.n = p * q
        self.g = (p - 1) * (q - 1)
        self.b = series([p, q], self.g)
        self.c = series([p, q], self.n - 1, inverse=True)  # period pq
        self._w = {}

    def W(self, z, d):
        """W_z(d) = sum_{d <= j <= z} b_j c_{z-j}; z <= 0 counts as z = 0."""
        z = max(z, 0)
        key = (z, d)
        if key not in self._w:
            self._w[key] = sum(self.b[j] * self.c[(z - j) % self.n]
                               for j in range(d, min(z, self.g) + 1))
        return self._w[key]

    def e(self, x):
        r, s = self.r, self.s
        return (x == 0) - (x == r) - (x == s) + (x == r + s)

    def T(self, x, d):
        r, s = self.r, self.s
        return self.W(x, d) - self.W(x - r, d) - self.W(x - s, d) + self.W(x - r - s, d)

    def G(self, i, x):
        return self.e(x) if x <= i else self.T(x, x - i)

    def U(self, i, y):
        total = 0
        for al in range(self.p):
            for be in range(self.p):
                ctr = al * self.r + be * self.s
                if ctr <= y:
                    total += self.G(i, y - ctr)
        return total

    def lam(self, y):
        if y <= 0:
            return 0
        return -(1 - (self.p if y % self.p == 0 else 0)) * (1 - (self.q if y % self.q == 0 else 0))


def prefix_table(p, q, r, s):
    """Yields (i, y, U_i(y)) for 0 <= i < y <= pr, computed from the two series."""
    L = p * r
    B = series([p, q, r, s], L)
    J = series([p, q, r, s], L, inverse=True)
    for y in range(1, L + 1):
        acc = 0
        for i in range(y):
            acc += J[i] * B[y - i]
            yield i, y, acc


def check_centers():
    count = 0
    for (p, q, r, s) in [(3, 5, 17, 23), (3, 7, 23, 29), (5, 7, 29, 31), (5, 7, 37, 71),
                         (5, 11, 43, 47), (5, 7, 31, 127)]:
        C = Ctx(p, q, r, s)
        for i, y, u in prefix_table(p, q, r, s):
            if (i * 7 + y * 3) % 11 == 0 or y == p * r:
                assert C.U(i, y) == u, (p, q, r, s, i, y)
                count += 1
    return count


def check_mono():
    terms = centers = 0
    for p in [5, 7]:
        for q in primes_in(p + 1, 20)[:2]:
            H, g = (p - 1) * q, (p - 1) * (q - 1)
            for r in primes_in(H + 1, H + 160)[::5]:
                for s in primes_in(r + 1, p * r)[::9]:
                    C = Ctx(p, q, r, s)
                    ctrs = [(a, b, a * r + b * s) for a in range(p) for b in range(p)]
                    for (a0, b0, c0) in ctrs:
                        x = p * r - c0
                        if x < r + g:
                            continue
                        if not all(c > p * r or c0 + g < c or c + g < c0
                                   for (a, b, c) in ctrs if (a, b) != (a0, b0)):
                            continue
                        total = 0
                        for d in range(1, g + 1):
                            u = C.U(x - d, p * r)
                            assert u == C.T(x, d) - 1, (p, q, r, s, a0, b0, d)
                            total += 1 + u
                            terms += 1
                        assert total == (C.lam(x) - C.lam(x - r) - C.lam(x - s)
                                         + C.lam(x - r - s)), (p, q, r, s, a0, b0)
                        centers += 1
    return terms, centers


def check_theorem(rmax):
    count = 0
    for p in [5, 7]:
        for q in primes_in(p + 1, 4 * p):
            for r in primes_in(q + 1, rmax):
                for s in primes_in(r + 1, p * r):
                    assert any(abs(u) >= 2 for _, _, u in prefix_table(p, q, r, s)), (p, q, r, s)
                    count += 1
    return count


if __name__ == "__main__":
    rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 90
    print("center formula: %d prefix coefficients agree" % check_centers())
    print("degree pr: %d coefficients, %d isolated centers agree" % check_mono())
    print("theorem: a prefix coefficient of absolute value >= 2 in all %d quadruples "
          "(p = 5, 7; r < %d; s < pr)" % (check_theorem(rmax), rmax))
