"""Count odd prime bases pqrs < 100000. Requires NumPy and SymPy."""
from math import isqrt

import numpy as np
from sympy import primerange


def series(n, numerator, denominator):
    """Expand the indicated products of 1-x^d modulo x^n."""
    a = np.zeros(n, dtype=np.int64)
    a[0] = 1
    for d in numerator:
        a[d:] -= a[:-d]
    for d in denominator:
        # 1/(1-y) = (1+y)(1+y^2)(1+y^4) ...
        while d < n:
            a[d:] += a[:-d]
            d *= 2
    return a


def counts():
    limit = 99_999
    total = np.zeros(4, dtype=int)
    for p in primerange(3, isqrt(isqrt(limit)) + 1):
        for q in primerange(p + 1, isqrt(limit // p) + 1):
            if p * q**3 > limit:
                break
            for r in primerange(q + 1, isqrt(limit // (p*q)) + 1):
                m = p*q*r
                phi = series(m, [p, q, r], [1, p*q, p*r, q*r])
                flat = np.abs(phi).max() <= 1
                for s in primerange(r + 1, limit // m + 1):
                    # (1-x^pqrs)/Phi_pqrs is the negative inverse polynomial.
                    psi = series(m*s, [p, q, r, s, m, p*q*s, p*r*s, q*r*s],
                                 [1, p*q, p*r, p*s, q*r, q*s, r*s])
                    inverse_flat = np.abs(psi).max() <= 1
                    total += [1, flat, inverse_flat, flat and inverse_flat]
    return total.tolist()


if __name__ == "__main__":
    result = counts()
    print("Bases, flat ternary, flat inverse, both:", result)
    if result != [2053, 460, 101, 100]:
        raise SystemExit("Unexpected counts")
