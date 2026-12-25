#!/usr/bin/env python3
"""Exact checks for a4-grids.md. Run with plain Python 3.10+ and assertions on.

The first example uses the independent coefficient routine in check_diagonal.
The 19 rows below are a finite certificate, with no search over s or t.
"""
from collections import Counter
from math import gcd, isqrt
from check_diagonal import Base, coefficient, product


def isprime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def parent_bounds(base):
    """All prefix convolutions, including the complete (zero) convolution."""
    supp = [(i, v) for i, v in enumerate(base.h) if v]
    for x in (-1, 1):
        row = [0] * base.m
        for k, a in enumerate(base.a):
            if a:
                for i, v in supp:
                    j = (i + x*k) % base.m
                    row[j] += a*v
                    assert abs(row[j]) <= 1
        assert not any(row)


def starts(base, a, b, R, S):
    p, q, r = base.p, base.q, base.r
    assert min(a, b) >= 1 and a+b <= p-1
    assert all(i in range(p) or i in range(q, q+p) for i in (R, S))
    return base.E - (a*q-p+1+R*r), b*q-p+1+S*r


def degree(base, s, t, I, J):
    return base.D + I*t + J*s + (base.p-1)*s*t


def shifted_sum(base, cuts, I, J):
    """Formula (1), orientation -1, for a prescribed pair of cuts at each e.

    The two last fields are gamma and t-eta clipped to E+1. Only their
    comparisons with I and J are used. gamma_mod is kept separately.
    """
    K, m, h = base.p-1, base.m, base.h
    assert 0 <= I <= base.E and 0 <= J <= base.E
    total = 0
    for e, gamma_mod, gamma, tau in cuts:
        # Here s*eta = gamma*t + e with s = -1 and t = 1 modulo m.
        eta_mod = (-gamma_mod-e) % m
        left = int(I < gamma)
        right = -int(J >= tau)
        for z in range(left, K-right+1):
            hp = h[(I-gamma_mod-z) % m]
            if hp:
                for w in range(right, K-z+1):
                    total += base.a[e]*hp*h[(J+eta_mod+w) % m]
    return total


def actual_cuts(base, s, t):
    U = -pow(t, -1, s) % s
    for e, a in enumerate(base.a):
        if a:
            gamma = e*U % s
            eta, rem = divmod(gamma*t+e, s)
            assert rem == 0 and 0 <= eta < t
            yield e, gamma % base.m, gamma, t-eta


def stable_cuts(base, k, d):
    """All s=k*m-1 above the short-window bound, k given modulo 19.

    d is either 14 or the sentinel m for every larger admissible d.
    """
    m, E = base.m, base.E
    Umod = (14*k*(m//19)-1) % m
    yield 0, 0, 0, E+1
    for e in range(1, base.D+1):
        if not base.a[e]:
            continue
        # floor(e*U/s) = floor((14*e-1)/19) since 0 < 5*e < s.
        gamma_mod = (e*Umod+(14*e-1)//19) % m
        tau = (e//19)*d if e % 19 == 0 else E+1
        yield e, gamma_mod, E+1, min(E+1, tau)


def first_grid(base, cuts, pair=None):
    counts = Counter()
    for R in (*range(5), *range(19, 24)):
        for S in (*range(5), *range(19, 24)):
            I, J = starts(base, 1, 1, R, S)
            value = shifted_sum(base, cuts, I, J)
            if pair:
                s, t = pair
                assert coefficient(base, s, t, degree(base, s, t, I, J)) == value
            target = 0 if R < 5 and S == 4 else (-1 if (R < 5) == (S < 5) else 1)
            assert value == target
            counts[value] += 1
    assert counts == {-1: 45, 0: 5, 1: 50}


# k mod 19 -> (a,b,R,S,signed coefficient)
WITNESSES = [
    (1,1,0,0,-2), (1,1,19,23,-3), (1,1,20,19,-3), (1,1,19,4,3),
    (1,1,0,19,2), (1,1,0,19,2), (2,1,20,0,2), (1,1,19,0,2),
    (1,1,19,4,2), (1,1,19,4,2), (1,3,21,1,2), (1,1,4,0,-2),
    (1,1,0,1,-3), (1,1,4,0,-3), (2,1,0,0,-3), (1,1,0,4,-2),
    (1,1,0,2,-2), (1,1,0,0,-2), (1,1,0,0,-2),
]


def certificate():
    base = Base(5, 19, 191)
    m, E, D = base.m, base.E, base.D
    assert (m, E, D) == (18145, 4465, 13680)
    s, t = 108869, 1580647241
    assert all(isprime(v) for v in (5, 19, 191, s, t))
    assert s == 6*m-1 and t % m == 1 and 5*t-19 == 72594*s
    assert [k for k in range(1, (19*E+5*D+1)//m+1) if isprime(k*m-1)] == [6]
    parent_bounds(base)
    print("Both parent heights equal 1.")
    cuts = list(actual_cuts(base, s, t))
    first_grid(base, cuts, (s, t))
    vals = []
    for R in (1, 20):
        for S in (0, 19):
            I, J = starts(base, 2, 1, R, S)
            N = degree(base, s, t, I, J)
            val = coefficient(base, s, t, N)
            assert val == shifted_sum(base, cuts, I, J)
            if (R, S) == (20, 0):
                assert (N, val) == (689299715032682, 2)
            vals.append(val)
    assert vals == [-1, 1, 2, -2]
    print("First grid verified by both methods. Second square:", vals)
    assert len(WITNESSES) == 19
    for k, (a, b, R, S, val) in enumerate(WITNESSES):
        for d in (14, m):
            cuts = list(stable_cuts(base, k, d))
            if k == 6:
                first_grid(base, cuts)
            I, J = starts(base, a, b, R, S)
            assert shifted_sum(base, cuts, I, J) == val and abs(val) >= 2
            # Cross-check (1) on coprime integer representatives of the
            # rational function. Primality is unnecessary for this identity.
            h = int(d == m)
            lift = next(j for j in range(10, 105) if j % 19 == k and (14*j-h) % 5 == 0)
            S0 = lift*m-1
            T0 = ((14+h*m)*S0+19)//5
            assert gcd(S0, T0) == 1 and T0 % m == 1 and 5*T0-19 == (14+h*m)*S0
            assert coefficient(base, S0, T0, degree(base, S0, T0, I, J)) == val
    print("All 19 classes and both possible boundary regimes verified.")


def residues(m, D, u, v, s, t):
    """Cut intervals for the full coefficient set, orientation +1."""
    # Signed v represents sigma times the positive v of Proposition 3.
    assert s >= abs(v)*m+u*D and t > s and (u*t-v) % s == 0
    assert isprime(s) and isprime(t) and gcd(s*t, m) == 1
    U = pow(t, -1, s)
    cuts = []
    for e in range(D+1):
        gamma = e*U % s
        eta = (gamma*t-e)//s
        cuts.append((gamma, eta, e))
    cuts.sort()
    cuts.append((s, t, D+1))
    return [(e, g % m, h % m, min(m, G-g), min(m, H-h))
            for (g,h,e), (G,H,_) in zip(cuts,cuts[1:])]


def smoke_tests():
    # Full direct cyclotomic products for small unrelated examples.
    for u,v,pair1,pair2 in [(1,1,(23,47),(53,107)), (2,1,(41,349),(101,859)),
                            (3,2,(67,157),(157,367)), (3,-2,(59,137),(149,347))]:
        states, values = [], []
        for s,t in (pair1, pair2):
            states.append((s % (15*abs(v)), t % 15, min(15, (u*t-v)//s),
                           residues(15,8,u,v,s,t)))
            values.append(set(product(15*s*t, 1, 8*(s-1)*(t-1))) | {0})
        assert states[0] == states[1] and values[0] == values[1]
    print("Four pairs of full coefficient sets agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions")
    certificate()
    smoke_tests()
