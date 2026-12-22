#!/usr/bin/env python3
"""Checks for the section "From four primes to five" (Lean: Quinary/Transfer.lean).

Write S_m(k, c) = sum_{n<c} psi_m(n) a_m(k + c - n), with a_m the coefficients of Phi_m and
psi_m = (x^m - 1)/Phi_m.
Checked here:
  1. the duality S_{ms}(k, c) = -S_m(c - 1, k + 1) for primes s not dividing m and
     0 < c, k + c < min(s, m);
  2. for primes p < q < r < s and t = +-1 mod pqrs: the coefficient of Phi_pqrst at the index
     the proof predicts, computed directly from Phi_pqrs(x^t) / Phi_pqrs(x) as a power series.
Usage: transfer_check.py
"""
from elder_six_check import cyclo, isprime, witness


def psi_of(a, m):
    """(x^m - 1)/Phi_m, given the coefficients a of Phi_m."""
    num = [-1] + [0] * (m - 1) + [1]
    out = [0] * (m - len(a) + 2)
    num = num[:]
    for i in range(len(out) - 1, -1, -1):
        c = num[i + len(a) - 1]
        out[i] = c
        if c:
            for j, y in enumerate(a):
                num[i + j] -= c * y
    assert not any(num)
    return out


def short(a, psi, k, c):
    get = lambda v, i: v[i] if 0 <= i < len(v) else 0
    return sum(get(psi, n) * get(a, k + c - n) for n in range(c))


def check_duality():
    count = 0
    for primes in [(3, 5), (3, 7), (5, 7), (3, 5, 7), (3, 5, 11), (3, 7, 11)]:
        m = 1
        for x in primes:
            m *= x
        a = cyclo(list(primes))
        psi = psi_of(a, m)
        for s in [x for x in range(3, 60) if isprime(x) and m % x]:
            A = cyclo(list(primes) + [s])
            PSI = psi_of(A, m * s)
            for y in range(1, min(s, m)):
                for c in range(1, y + 1):
                    k = y - c
                    assert short(A, PSI, k, c) == -short(a, psi, c - 1, k + 1), (primes, s, k, c)
                    count += 1
    return count


def coeff_direct(a, psi, m, t, i):
    """Coefficient i of Phi_{mt} = -Phi_m(x^t) psi_m(x) (1 + x^m + x^2m + ...)."""
    total = 0
    for j, aj in enumerate(a):
        if aj and t * j <= i:
            rest = i - t * j
            # sum of psi(rest - m l), l >= 0; psi has degree < m
            if rest % m < len(psi):
                total += aj * psi[rest % m]
    return -total


def check_five():
    cases = [(3, 5, 7, 11), (3, 5, 7, 13), (3, 7, 11, 13), (5, 7, 17, 19), (3, 5, 13, 41),
             (3, 5, 17, 53), (3, 7, 17, 53), (5, 7, 11, 59)]
    count = 0
    for p, q, r, s in cases:
        k, c, T = witness(p, q, r)
        assert abs(T) == 2 and k + c in (r, p * r) and k + c < s, (p, q, r, s, k, c)
        m = p * q * r * s
        a = cyclo([p, q, r, s])
        psi = psi_of(a, m)
        found = 0
        t = m - 1
        while found < 4:
            for sign, tt in ((-1, t), (1, t + 2)):
                if isprime(tt):
                    kk, cc = c - 1, k + 1
                    if sign == 1:
                        i, want = tt * kk + cc, -T
                    else:
                        i, want = tt * kk + (len(psi) - 1) - cc, T
                    got = coeff_direct(a, psi, m, tt, i)
                    assert got == want, (p, q, r, s, tt, i, got, want)
                    found += 1
                    count += 1
            t += m
    return count


if __name__ == "__main__":
    print("duality: %d sums, no failures" % check_duality())
    print("five primes: %d coefficients of Phi_pqrst equal to +-2 at the predicted index"
          % check_five())
