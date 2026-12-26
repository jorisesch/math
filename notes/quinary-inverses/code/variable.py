"""Witnesses and optional checks for variable.tex. Python 3.9+, no optimizer.
Use python3 variable.py for divisor-product checks. Add --literal for SymPy
checks via the independent quotient expansion in four_examples.py.
"""
from collections import Counter
from math import gcd
import sys


def minus(p, q, d, H):
    h = pow(p, -1, d)
    for j in range(1, max(1, d//H)+1):
        n = j*h % d
        if abs(n-j*H) >= H:
            continue
        if n < j*H:
            return 'M1', (d-1)*q+d, (d-1)*q
        k = (d-1)*q+(n-j*H)*p
        return 'M2', k+d, k
    raise ArithmeticError('minus gap lemma failed', p, q, d)


def plus(p, q, d, H):
    h = -pow(p, -1, d) % d
    hits = []
    for j in range(1, (d-2)//H+2):
        n = j*h % d
        if j*H < n <= (j+1)*H:
            return 'P1', d*q, d*q-n*p-j
        if (j-1)*H < n < j*H:
            hits.append((j, n))
    if all(n <= h for j, n in hits):
        return 'P2', d*q+1, d*q+1-(h*p+1)-d
    # The usable pair can come from a different hit.
    top = d-(d+H-1)//H
    a = min(range(1, top+1), key=lambda i: i*h % d)
    for j, n in hits:
        if a*h % d < d-n:
            a = next(i for i in range(1, top+1) if i*h % d < d-n)
            start = (a-1)*q+(j*H-n)*p+1
            return 'P3', start+d*(p-1), (a+j-1)*q+1
    raise ArithmeticError('plus gap lemma failed', p, q, d)


def rows(p, q, d):
    alpha = pow(d, -1, p)
    lam = min(alpha, p-alpha)
    b = int(alpha == lam)
    L = p-q*alpha % p
    if L < lam:
        k = q+d*L+1-b
        if k < 2*q:
            return 'F', k+d*lam, k
    if L > lam:
        V = (q+d*L)//p
        m = (d+V-1)//V
        if m == 1:
            return 'B', q+b+d*(L-lam), q+b
        if m*L < p and m*V*p <= d*q:
            return 'B'+str(m), m*V*p-d+b, m*q+b
    return None


def witness(p, q, d):
    """Return (label, y, k) or None. Assumes odd primes p < q and 2 <= d <= p-2.
    Check k < r and d*(M-phi(M)) < M-1 before lifting.
    """
    if q % p == 1:
        return plus(p, q, d, (q-1)//p)
    if q % p == p-1:
        return minus(p, q, d, (q+1)//p)
    return rows(p, q, d)


def binary(p, q, length):
    # Below pq, multiply (1-X) by the geometric series in X^p and X^q.
    a = [1, -1]+[0]*(length-2)
    for step in (p, q):
        for i in range(step, length):
            a[i] += a[i-step]
    return a


def recount(p, q, d, F, y, k):
    assert 0 <= k < p*q and k <= y <= d*q+1
    assert (y-k) % d == 0 and (y-k)//d < p
    v = 0
    for i in range(k, -1, -d):
        j = (y-i)//d
        v += F[i]*(int(j < p)-int(q <= j < q+p))
    assert abs(v) >= 2, (p, q, d, y, k, v)
    return v


def check():
    counts = Counter()
    for p in range(5, 62, 2):
        for q in range(p+2, 14*p, 2):
            if gcd(p, q) != 1:
                continue
            F = binary(p, q, p*q)
            for d in range(2, p-1):
                if gcd(d, p*q) != 1:
                    continue
                result = witness(p, q, d)
                if not result:
                    assert q % p not in (1, p-1) and 2*q <= p*d
                    continue
                row, y, k = result
                recount(p, q, d, F, y, k)
                if row.startswith('B') or row == 'F':
                    assert 2*q <= p*d or k <= 2*q+1
                counts[row] += 1
    print('Coprime inputs, including composite test values')
    for row, total in sorted(counts.items()):
        print(row, total)
    print('total', sum(counts.values()))
    # The failed endpoint variant of row F in the paper.
    F = binary(19, 29, 59)
    assert sum(F[58::-7]) == -1
    print('untrimmed endpoint (19,29,7)', sum(F[58::-7]))


def literal_checks():
    from sympy import isprime
    from four_examples import literal, series
    print('row p q d r s t sign y k N coefficient')
    for p, q, d, r, s in [
        (5, 7, 2, 11, 13), (5, 11, 2, 17, 19), (5, 13, 2, 17, 19),
        (7, 13, 2, 17, 19), (7, 13, 4, 47, 53), (11, 17, 4, 37, 41),
        (11, 23, 5, 71, 73), (13, 53, 8, 59, 61),
        (19, 31, 9, 97, 101), (29, 37, 10, 151, 157),
        (37, 53, 19, 269, 271)]:
        assert p < q < r < s and all(isprime(u) for u in (p, q, r, s))
        M = p*q*r*s
        W = M-(p-1)*(q-1)*(r-1)*(s-1)
        row, y, k = witness(p, q, d)
        assert d*W < M-1 and k < r
        val = recount(p, q, d, binary(p, q, k+1), y, k)
        z = (y-k)//d
        for sign in (1, -1):
            t = sign*pow(d, -1, M) % M
            while t <= s or not isprime(t):
                t += M
            N = k*t+(z if sign == 1 else W-z)
            c = literal(p, q, r, s, t, N)
            assert c == sign*val
            print(row, p, q, d, r, s, t, sign, y, k, N, c, flush=True)
        series.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
    if '--literal' in sys.argv:
        literal_checks()
