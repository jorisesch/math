"""Four primes on top of the proved three-prime family (data for the section
"Two steps in the class of 1").

Family: odd primes p < q with q = -1 mod p, prime r = 2 mod pq.  For s = 1 mod pqr the number
of coefficients +-2 of Phi_pqrs is (s-1)/(pqr) times the number S of entries +-2 of the walk
of the base pqr in the class of 1.  This script counts S with walk_count.c and compares it
with S = A_p(q) * n2 + B_p(q), n2 = (p^2-1)(q+1)(r-2)/(8 p^2 q) the number of coefficients
+-2 of Phi_pqr, for the fitted A_p, B_p (p = 3, 5, 7).

Build:  gcc -O2 -o walk_count walk_count.c
Run:    python3 four_family.py 3 5 7     (a few minutes)
"""
import subprocess
import sys
from fractions import Fraction as F

FORM = {
    3: (lambda q: F(7 * q * q - 19 * q - 8, 6), lambda q: F((q + 1) * (11 * q - 25), 18)),
    5: (lambda q: F(173 * q * q + 52 * q - 441, 36), lambda q: F(3 * (q + 1) * (13 * q - 7), 10)),
    7: (lambda q: F(209 * q * q + 190 * q - 1167, 24), lambda q: F((q + 1) * (19 * q - 7), 2)),
}
QMAX = {3: 200, 5: 150, 7: 100}


def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def walk(primes, u=1):
    out = subprocess.run(['./walk_count'] + [str(x) for x in primes] + ['--', str(u)],
                         capture_output=True, text=True, check=True).stdout
    return {int(a): int(b) for a, b in (x.split(':') for x in out.split(' :')[1].split())}


for p in [int(x) for x in sys.argv[1:]] or [3]:
    for q in range(p + 2, QMAX.get(p, 100), 2):
        if not isprime(q) or q % p != p - 1:
            continue
        rs = [r for r in range(2 + p * q, 2 + 40 * p * q, p * q) if isprime(r)][:3]
        for r in rs:
            h = walk([p, q, r])
            assert set(h) <= {1, 2}, (p, q, r, h)            # height 2
            n2 = F((p * p - 1) * (q + 1) * (r - 2), 8 * p * p * q)
            if p in FORM:
                A, B = FORM[p]
                assert A(q) * n2 + B(q) == h[2], (p, q, r, h)
        print(p, q, rs, 'ok', flush=True)
