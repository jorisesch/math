"""Finite exceptional part of inverse-four.tex at p=7 and q<14.
Python 3.9+, standard library. Excludes the whole range 4*phi(M) <= 3*M+1.
"""
from itertools import combinations
from math import prod, isqrt


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def witness(ps, limit, inverse=False):
    # Multiply the Mobius factors, truncated through the target degree.
    # Below prod(ps) the inverse agrees with (1-X^prod(ps))/Phi.
    if limit >= prod(ps):
        raise ValueError("limit outside the reciprocal period")
    a = [1]+[0]*limit
    for k in range(len(ps)+1):
        for part in combinations(ps, k):
            step = prod(part)
            if (len(ps)-k+int(inverse)) % 2:
                for i in range(step, limit+1):
                    a[i] += a[i-step]
            else:
                for i in range(limit, step-1, -1):
                    a[i] -= a[i-step]
    for i, v in enumerate(a):
        if abs(v) >= 2:
            return i
    raise ArithmeticError("missing coefficient", ps, limit)


def main():
    count = 0
    peak = 0
    for q in (11, 13):
        for r in range(7+q+1, 53):
            if not prime(r):
                continue
            m, D = 7*q*r, 6*(q-1)*(r-1)
            if 4*D*r > 3*m*(r+1)+1:
                continue
            bound = witness((7, q, r), 600)
            if 4*bound >= m*(r+1)-1:
                raise ArithmeticError("prefix too long")
            used = []
            for s in range(r+1, bound+1):
                if not prime(s) or 4*D*(s-1) > 3*m*s+1:
                    continue
                k = witness((7, q, r, s), 600, True)
                if 4*k >= m*s-1:
                    raise ArithmeticError("prefix too long")
                used.append(k)
            count += len(used)
            peak = max(peak, bound, *used)
            print(q, r, bound, len(used), max(used, default=0))
    print("finite cases", count, "largest index", peak)


if __name__ == "__main__":
    main()
