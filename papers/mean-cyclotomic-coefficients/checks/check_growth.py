"""Small numerical checks of the eighth-root argument and saved interval minima."""

import cmath
import math
from itertools import combinations
from pathlib import Path


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def log_a(primes, z):
    """Sum the individual logarithms, avoiding branch choices for the product."""
    return sum((-1)**len(h) * -cmath.log(1 - z**math.prod(h))
               for h in subsets(primes))


def pair(primes, z):
    a = cmath.exp(log_a(primes, z))
    return a + 1/a - 2


def kernel(j, x):
    r = math.exp(-j/x)
    chi = 1 if j % 8 in (1, 7) else -1
    principal = -math.log1p(r**4) / 4
    twisted = math.log((1 + math.sqrt(2)*r + r*r) /
                       (1 - math.sqrt(2)*r + r*r)) / 4
    return principal + chi*twisted


def compare(actual, expected):
    assert cmath.isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-10), (
        actual, expected)


def check_identities():
    for x in (0.5, 5, 100):
        z = cmath.exp(-1/x + 1j*math.pi/4)
        for primes in subsets((3, 5, 7, 11, 17)):
            real = sum((-1)**len(h) * kernel(math.prod(h), x)
                       for h in subsets(primes))
            compare(log_a(primes, z).real, real)
            for p in (13, 23):
                compare(log_a(primes + (p,), z),
                        log_a(primes, z) - log_a(primes, z**p))
            compare(pair(primes + (2,), z), pair(primes, -z))
    print('Kernel decomposition, prime toggles and doubling passed.')


def check_expansion(low, high, z, sign):
    direct = sum(cmath.exp(sign*log_a(low + r, z)) / math.prod(r)
                 for r in subsets(high))
    weights = {q: cmath.exp(-sign*log_a(low, z**q)) / q for q in high}
    b = {h: cmath.exp(sign*(-1)**len(h)*log_a(low, z**math.prod(h))) - 1
         for h in subsets(high) if len(h) >= 2}

    # Selecting a family of interactions forces their union into the support.
    expanded = 0j
    for family in subsets(b):
        forced = set().union(*family)
        term = math.prod(b[h] for h in family)
        for q, weight in weights.items():
            term *= weight if q in forced else 1 + weight
        expanded += term
    compare(cmath.exp(sign*log_a(low, z)) * expanded, direct)


def check_high_primes():
    for x in (100, 1000):
        z = cmath.exp(-1/x + 1j*math.pi/4)
        for sign in (-1, 1):
            check_expansion((3,), (5, 7, 11), z, sign)
            check_expansion((3, 5), (7, 11, 13, 17), z, sign)
    print('Complex high-prime expansions passed for both orientations.')


def load():
    path = Path(__file__).resolve().with_name('intervals.txt')
    header, *lines = path.read_text().splitlines()
    scale = 2**66
    assert header == f'scale {scale}' and len(lines) == 5040
    rows = [tuple(map(int, line.split())) for line in lines]
    for n, row in enumerate(rows, 1):
        index, a, b, c, d = row
        assert index == n and a <= b and c <= d
    return rows, scale


def check_figure():
    rows, scale = load()
    for name, offset, first, count in (('e', 1, 3076, 265), ('g', 3, 2836, 256)):
        assert rows[0][offset:offset+2] == (0, 0)
        assert rows[1][offset:offset+2] == (scale//2, scale//2)
        assert all(row[offset] >= 0 or row[offset+1] < 0 for row in rows)
        negative = [row[0] for row in rows if row[offset+1] < 0]
        assert negative[0] == first and len(negative) == count
        assert all(2*row[offset+1] <= scale for row in rows[:-1])
        assert 2*rows[-1][offset] > scale
        print(f'{name} first negative at {first}, {count} negatives, first above 1/2 at 5040.')
        lo, hi = rows[4995][offset:offset+2]
        assert all(hi < row[offset] for row in rows if row[0] != 4996)
        print(f'{name} minimum on 1..5040 at 4996, interval [{lo}, {hi}]/{scale}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE.')
    check_identities()
    check_high_primes()
    check_figure()
