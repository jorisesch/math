"""Direct small divisor sums and consistency checks of the exact A086811 data.

The large values are recomputed by a086811_scan.cpp and a086811_pairs.cpp.
Pass their output files to check a fresh run, or omit them to check the saved data.
"""
import argparse
from hashlib import sha256
from math import prod, isqrt
from pathlib import Path


def prime(k):
    return k > 1 and all(k % d for d in range(2, isqrt(k)+1))


def factors(n):
    for p in range(2, n+1):
        if prime(p):
            t, e = n, 1
            while t%p == 0:
                t //= p
                e += 1
            yield p, e


def divisors(powers):
    if not powers:
        yield 1, []
        return
    p,e = powers[0]
    for d,ps in divisors(powers[1:]):
        yield d,ps
        for a in range(1,e+1):
            yield d*p**a,ps+[p]


def coeff(n,d,ps):
    # For d>1 expand the Möbius product. Phi_1 is X-1.
    if d==1:
        return int(n==1)-int(n==0)
    terms = [(d//prod(ps),(-1)**len(ps))]
    for p in ps:
        terms += [(m*p,-a) for m,a in terms if m*p<=n]
    f = [1]+[0]*n
    for m,a in terms:
        if a==1:
            for j in range(n,m-1,-1):
                f[j] -= f[j-m]
        else:
            for j in range(m,n+1):
                f[j] += f[j-m]
    return f[-1]


def twice_b(n,q):
    assert n>=2 and q>n and prime(q)
    powers = list(factors(n))
    M = n*prod(p for p,e in powers)
    return sum((M//d)*(coeff(n,d,ps)+coeff(n,d*q,ps+[q]))
               for d,ps in divisors(powers))


def check_witness(scan, witness, parts, expected):
    n, q = 3076, 3079
    assert 2 <= n < q and prime(q)
    assert n == 4*769 and prime(769)
    data = scan.read_bytes()
    rows = [tuple(map(int, row.split())) for row in data.splitlines()]
    assert [i for i, b in rows] == list(range(1,n+1))
    assert rows[0] == (1, 0)
    assert all(b > 0 for i, b in rows[1:-1])
    assert rows[:len(expected)] == list(enumerate(expected, 1))
    assert rows[-1] == tuple(map(int, witness.read_text().split()))
    b = rows[-1][1]
    assert b < 0
    terms = [tuple(map(int, row.split())) for row in parts.read_text().splitlines()]
    assert [t for t,x in terms] == [t for t in range(1,n+1) if n % t == 0]
    assert sum(x for t,x in terms) == 2*b
    scale = n*prod(p+1 for p in range(2,n+1) if prime(p))
    assert -3137760488857705*scale < 10**18*b < -3137760488857704*scale
    print('First negative index in the scan:', n)
    print('Signed bounds verified by integer multiplication.')
    print('SHA-256 of the complete scan:', sha256(data).hexdigest())


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require Python assertions. Run without -O.')
    folder = Path(__file__).resolve().parent / 'checks'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scan', type=Path, default=folder/'A086811-1-3076.txt')
    parser.add_argument('--witness', type=Path, default=folder/'A086811-3076.txt')
    parser.add_argument('--parts', type=Path, default=folder/'A086811-parts.txt')
    args = parser.parse_args()
    expected = [0,3,6,16,45,126,224,1344,684,1116,4752,23760,56784,286944,164664,
                281472,2449224,7371648,27086400,160392960,49635936,68277888,
                1049956992,6077306880,1252224000,3240801792,2083408128,4066530048,
                35225729280,142745587200,717382656000,6279166033920,2442775449600,
                2080906813440,2251759104000]
    for n in range(2,len(expected)+1):
        q = next(p for p in range(n+1,2*n+1) if prime(p))
        val = twice_b(n,q)
        assert val == twice_b(n,101) == 2*expected[n-1], (n,val)
    print('Both auxiliary primes match OEIS for 2 <= n <= 35.')
    check_witness(args.scan, args.witness, args.parts, expected)
