"""Optional direct checks of the large multipliers in variable.tex.
Run with Python 3.9+, SymPy and assertions enabled.
"""
from sympy import isprime, nextprime
from variable import witness, recount, binary
from four_examples import literal, series


def test(p, q, r, d):
    row, y, k = witness(p, q, d)
    m = p*q*r
    D = (p-1)*(q-1)*(r-1)
    E = m-D
    B, b = divmod(y, d)
    z = (y-k)//d
    assert k < r and m > d*E and all(isprime(x) for x in (p, q, r))
    val = recount(p, q, d, binary(p, q, k+1), y, k)
    for eps in (1, -1):
        u = m+eps*d
        lower = max((B-z+1)*u, (B+1)*u//d, (D+1)*u//(m-d*E))
        s = int(nextprime(lower))
        assert r < s and s < q*u
        I = B*u+(b if eps == 1 else E-b)
        for sig in (1, -1):
            t = sig*pow(u, -1, m*s) % (m*s)
            while t <= s or not isprime(t):
                t += m*s
            v = (u*t-sig)//s
            J = E*(1-eps*sig)//2-z*v
            N = D*(1-sig)//2+I*t+J*s
            c = literal(p, q, r, s, t, N)
            assert c == sig*val, (p, q, d, N, c, val)
            print(row, p, q, r, d, u, s, t, eps, sig, I//s, N, c, flush=True)
    series.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print('row p q r d u s t eps sign floor(I/s) N coefficient')
    for args in [(5, 7, 11, 2), (5, 11, 17, 2), (7, 13, 17, 2),
                 (7, 13, 47, 4), (11, 17, 37, 4), (11, 23, 71, 5),
                 (13, 53, 59, 8), (19, 31, 97, 9)]:
        test(*args)
