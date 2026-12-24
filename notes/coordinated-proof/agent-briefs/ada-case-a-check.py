"""Finite checks for Ada's Case A note. Run with Python 3, standard library only.

The inputs are binary primes p,q and relation directions (ell,d).
These checks test the coefficient sums, not the existence of quintuplets of primes.
"""
from functools import lru_cache
from math import gcd


def kernel(p, q):
    n, g = p*q, (p-1)*(q-1)
    # Independent series division using (1-X^p)(1-X^q) Phi_pq = (1-X)(1-X^n).
    b = [0] * (g+1)
    for k in range(g+1):
        b[k] = int(k == 0) - int(k == 1)
        if k >= p:
            b[k] += b[k-p]
        if k >= q:
            b[k] += b[k-q]
        if k >= p+q:
            b[k] -= b[k-p-q]
    assert b == b[::-1]
    chi = [int(i < p)-int(q <= i < q+p) for i in range(n)]

    @lru_cache(None)
    def prefix(i, x):
        return sum(b[k]*chi[(x-k) % n] for k in range(i+1))

    def terms(ell, d, i, j, cut, start):
        result = []
        for z in range(-min((g-i)//ell, j//d), min(i//ell, (g-j)//d)+1):
            prod = b[i-z*ell]*b[j+z*d]
            if prod:
                val = prod*prefix(cut, (start+z*(ell-d)) % n)
                if val:
                    result.append((z, val))
        return result

    return terms


def check(p,q):
    assert q % p == p-1 and 5 <= p < q
    g = (p-1)*(q-1)
    terms = kernel(p,q)
    if (p,q) == (5,59):
        assert terms(31,2,211,0,85,0) == [(0,-1),(3,-1),(5,1)]
        assert terms(31,2,232,171,25,0) == [(0,-1),(1,-1)]
        assert sum(v for _,v in terms(23,22,114,151,0,0)) == -1
        assert terms(23,22,114,151,118,121) == [(0,-1),(1,-1)]
    total = second = 0
    for ell in range(2,q):
        for d in range(1,ell):
            h = ell-d
            if gcd(ell,d) > 1 or (ell*d*h) % p == 0:
                continue
            total += 1
            i, j = g-(ell % p - 1)*q, g-(d % p - 1)*q-d
            assert 0 <= i <= g and 0 <= j <= g
            first = terms(ell,d,i,j,h-h%p,0)
            if sum(v for _,v in first) <= -2:
                continue
            second += 1
            assert h <= (p-1)//2 and 2 <= ell%p <= p-2
            a = p-2-h
            new = terms(ell,d,i,j,a*q,a*q+a+1)
            if sum(v for _,v in new) > -2:
                raise AssertionError((p,q,ell,d,first,new))
    print(f"({p}, {q})   checked {total}   used second row {second}")
    return total, second


if __name__ == "__main__":
    pairs = [(5,19),(7,13),(5,59),(7,41),(11,43),(13,103),
             (17,101),(23,137),(29,173),(31,61),(41,163),(53,211)]
    counts = [check(p,q) for p,q in pairs]
    print("All directions checked:", sum(t for t,s in counts))
    print("Second row needed:", sum(s for t,s in counts))
