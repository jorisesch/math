"""Tests that the proof does not need. Standard library only, under a minute.
1. W, X1 and X2 of the paper against direct counts for 3 <= n <= 9.
2. An explicit sum for a(n) against a direct count for n <= 8.
3. Both recurrences on the terms a(0), ..., a(130) of that sum."""
import json, os
from fractions import Fraction
from itertools import permutations
from math import comb, factorial as f

here = os.path.dirname(os.path.abspath(__file__))


def successions(s):
    return [j + 1 for j in range(len(s) - 1) if s[j + 1] == s[j] + 1]


def step(u):
    """u -> M u for polynomials {(i, a, b): coefficient} in t^i x^a y^b."""
    def apply(parts):
        r = {}
        for P, terms in parts:
            for (i, a, b), q in P.items():
                for di, da, db, w in terms:
                    z = (i + di, a + da, b + db)
                    r[z] = r.get(z, 0) + w * q
        return r
    return (apply([(u[0], [(1, 1, 0, 1), (1, 0, 0, -1)]), (u[1], [(0, 0, 1, 1)])]),
            apply([(u[0], [(1, 1, 0, 1)]), (u[1], [(0, 0, 1, 1), (0, 0, 0, -1)])]))


def value(P, Q, j, a0, b0):
    """< [t^j] x^a0 y^b0 P Q >"""
    return sum(p * q * f(a + c + a0) * f(b + d + b0)
               for (i, a, b), p in P.items() for (k, c, d), q in Q.items() if i + k == j)


u = [({(0, 0, 0): 1}, {(0, 0, 0): 1})]
for _ in range(8):
    u.append(step(u[-1]))
d = [1, 0]
for e in range(1, 20):
    d.append(e * (d[e] + d[e - 1]))

for n in range(3, 10):
    h = (n + 1) // 2
    W = sum(all(j == h for j in successions(s)) for s in permutations(range(1, n + 1)))
    X1 = X2 = 0
    for s in permutations(range(1, n)):
        q, j = successions(s), s.index(h) + 1
        X1 += j <= h - 1 and all(i == h - 1 for i in q)
        X2 += h < j and all(i == h for i in q)
    left, right = u[h - 1], u[n - 1 - h]
    assert W == d[n] + 2 * d[n - 1] + d[n - 2]
    assert X1 == value(left[0], right[0], h - 2, 1, 0)
    assert X2 == value(left[1], right[1], h, 0, 1)
print('1. W, X1 and X2 agree with direct counts for 3 <= n <= 9')


def cuts(S, m):
    """Ways to cut a row of S letters into m intervals."""
    return int(m == 0) if S == 0 else (comb(S - 1, m - 1) if 1 <= m <= S else 0)


def a(n):
    """Inclusion and exclusion over four kinds of interval; an independent formula."""
    p, q, total = (n + 1) // 2, n // 2, 0
    for s in range(q + 1):
        R = range(s + 1)

        def table(S):
            w = [cuts(S, m) * (f(S) // f(m)) * (-1) ** m for m in range(S + 1)]
            return [[sum(w[m] * f(m + i) * f(m + j) for m in range(S + 1)) for j in R] for i in R]
        A, B = table(p - s), table(q - s)
        v = [cuts(s, i) * (f(s) // f(i)) * (-1) ** i for i in R]
        total += Fraction(sum(v[i] * v[j] * A[i][j] * B[j][i] for i in R for j in R),
                          f(p - s) * f(q - s) * f(s) ** 2)
    assert total.denominator == 1
    return (-1) ** n * total.numerator


terms = [a(n) for n in range(131)]
for n in range(9):
    assert terms[n] == sum(all(s[i + 2] - s[i] != 2 for i in range(n - 2)) for s in permutations(range(n)))
print('2. the explicit sum agrees with a direct count for n <= 8')

for name, rec in json.load(open(os.path.join(here, 'recurrences.json'))).items():
    for n in range(131 - len(rec) + 1):
        assert sum(sum(c * n ** i for i, c in enumerate(p)) * terms[n + j] for j, p in enumerate(rec)) == 0
    print('3.', name, 'holds on the terms a(0), ..., a(130)')
