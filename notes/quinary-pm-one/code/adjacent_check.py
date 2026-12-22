#!/usr/bin/env python3
"""Check the example in section 2 by the class formula, without short sums."""
from math import prod
from small_four_check import isprime, series


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    p, q, r, s = 5, 19, 191, 108869
    m = p * q * r
    M = m * s
    E = M - prod(u - 1 for u in (p, q, r, s))
    k = s + 18
    assert all(isprime(u) for u in (p, q, r, s))
    assert (q, r, s) == (4*p - 1, 2*p*q + 1, 6*m - 1)
    assert (M, k) == (1975428005, 108887)
    assert series([p, q], 20)[18:] == [0, 1, 0]
    parent = series([p, q, r, s], k + 2)
    assert parent[k+1:k+3] == [1, 1]

    # One period of 1/Phi_M is Phi_m(X) times ((1-X^m)/Phi_m)(X^s).
    # The blocks do not overlap because deg(Phi_m) < s.
    ternary = series([p, q, r], (p-1)*(q-1)*(r-1))
    inverse = series([p, q, r], m - 1, inverse=True)
    assert len(ternary) <= s

    def weight(index):
        block, offset = divmod(index % M, s)
        return inverse[block] * ternary[offset] if offset < len(ternary) else 0

    for t, b, expected in [(8*M + 1, 2, -2), (6*M - 1, E - 2, 2)]:
        assert isprime(t) and 0 <= b < t
        value = sum(parent[j] * weight(t*(k-j) + b) for j in range(k+1))
        assert value == expected
        print(f"t = {t}, degree = {t*k+b}, coefficient = {value}")


if __name__ == "__main__":
    main()
