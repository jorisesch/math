#!/usr/bin/env python3
"""Checks for the section "The classes t = +-1 mod s" of the note quinary-not-flat.

Notation: m = pqr, D = phi(m), a_m the coefficients of Phi_m, h the coefficients of the power
series 1/Phi_m (periodic modulo m), and s < t primes that do not divide m.  Coefficients of
Phi_mst are computed from the product of the factors (1 - x^d)^(mu(mst/d)), as power series
with exact integers.

  1. the two-prime class formula at random degrees of three polynomials:
     a_mst(N) = sum a_m(i) a_m(n) h(beta) h(gamma) over i*st + n + s*beta + t*gamma = N;
  2. t = s*l - 1 (D < s): for N = s*beta0 + y < t(s - D) with D - s < y <= D,
        a_mst(N) = sum a_m(y + delta) h(delta) h(beta0 - delta*l)
     over delta >= 0 with 0 <= y + delta <= D and delta*l <= beta0;
     t = s*l + 1: for N = s*beta0 + y < t(s - D) with 0 <= y < s,
        a_mst(N) = sum a_m(y - gamma) h(gamma) h(beta0 - gamma*l)
     over 0 <= gamma <= y with gamma*l <= beta0;
  3. 3 * 5 * 1021 * 8161 * 379343: no relation s*beta - t*gamma = lam, 0 < |lam| <= D, has
     both beta and gamma in the difference set of the support of h, so the polynomial is
     flat below degree st; its coefficient at the degree 7734484687 is -2.
Usage: twist_check.py
"""
import itertools
import random
import sys


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def series(primes, length):
    """The first `length` coefficients of Phi_n, n the product of the distinct primes."""
    a = [0] * length
    a[0] = 1
    k = len(primes)
    for size in range(k + 1):
        for sub in itertools.combinations(primes, size):
            d = 1
            for x in sub:
                d *= x
            if d >= length:
                continue
            if (k - size) % 2 == 0:          # factor (1 - x^d)
                for i in range(length - 1, d - 1, -1):
                    a[i] -= a[i - d]
            else:                            # factor 1/(1 - x^d)
                for i in range(d, length):
                    a[i] += a[i - d]
    return a


def base(p, q, r):
    m = p * q * r
    D = (p - 1) * (q - 1) * (r - 1)
    am = series([p, q, r], D + 1)
    inv = [0] * m                            # 1/Phi_m, one period
    inv[0] = 1
    full = am + [0] * (m - D - 1) if m > D + 1 else am[:m]
    for i in range(1, m):
        inv[i] = -sum(full[j] * inv[i - j] for j in range(1, min(i, D) + 1) if full[j])
    return m, D, am, inv


def coefficient(m, D, am, inv, s, t, N):
    """a_mst(N) from the formula at every degree."""
    t_inv = pow(t, -1, s)

    def w(L):                                # coefficient of x^L in Phi_mst / Phi_m
        if L < 0:
            return 0
        gamma0 = (L * t_inv) % s
        rest = L - t * gamma0
        if rest < 0:
            return 0
        K, beta0 = divmod(rest // s, t)      # L = s*beta0 + t*gamma0 + K*st
        total = 0
        for l1 in range(K + 1):
            cb = inv[(beta0 + t * l1) % m]
            if cb == 0:
                continue
            for l2 in range(K - l1 + 1):
                cg = inv[(gamma0 + s * l2) % m]
                i = K - l1 - l2
                if cg and i <= D and am[i]:
                    total += am[i] * cb * cg
        return total

    return sum(v * w(N - n) for n, v in enumerate(am) if v)


def main():
    bad = 0

    # 1. the two-prime class formula
    rng = random.Random(1)
    cases = 0
    for tup in [(3, 5, 7, 11, 13), (3, 5, 7, 11, 17), (3, 7, 11, 13, 17)]:
        p, q, r, s, t = tup
        m, D, am, inv = base(p, q, r)
        half = D * (s - 1) * (t - 1) // 2
        real = series(list(tup), half + 1)
        for N in rng.sample(range(half + 1), 300):
            cases += 1
            bad += coefficient(m, D, am, inv, s, t, N) != real[N]
    print(f"1. two-prime class formula: {cases} random coefficients of 3 polynomials,"
          f" mismatches: {bad}")

    # 2. t = s*l - 1 and t = s*l + 1
    for sign in (-1, 1):
        bad2 = cases = 0
        for (p, q, r, s) in [(3, 5, 7, 53), (3, 5, 7, 61), (3, 5, 11, 83), (3, 7, 11, 127)]:
            m, D, am, inv = base(p, q, r)
            a = lambda j: am[j] if 0 <= j <= D else 0
            for l in [l for l in range(2, 40) if is_prime(s * l + sign)][:2]:
                t = s * l + sign
                top = min(t * (s - D), 12 * s * l)
                real = series([p, q, r, s, t], top)
                for N in range(top):
                    beta0, y = divmod(N, s)
                    if sign == 1:
                        want = sum(a(y - g) * inv[g % m] * inv[(beta0 - g * l) % m]
                                   for g in range(0, y + 1) if g * l <= beta0)
                    else:
                        if y > D:            # write N = s*beta0 + y with D - s < y <= D
                            beta0, y = beta0 + 1, y - s
                        want = sum(a(y + dl) * inv[dl % m] * inv[(beta0 - dl * l) % m]
                                   for dl in range(max(0, -y), D - y + 1) if dl * l <= beta0)
                    cases += 1
                    bad2 += want != real[N]
        print(f"2. t = s*l {'+' if sign == 1 else '-'} 1: {cases} coefficients,"
              f" mismatches: {bad2}")
        bad += bad2

    # 3. a product that is flat below degree st
    p, q, r, s, t = 3, 5, 1021, 8161, 379343
    assert all(map(is_prime, (r, s, t)))
    m, D, am, inv = base(p, q, r)
    assert max(abs(v) for v in am) == 1 and max(abs(v) for v in inv) == 1 and D < s
    supp = [i for i in range(m) if inv[i]]
    diff = [False] * m
    for x in supp:
        for y in supp:
            diff[(y - x) % m] = True
    b = (-pow(t, -1, s)) % s
    meet = 0
    for lam in range(1, D + 1):
        for sign in (1, -1):
            gamma = (sign * lam * b) % s
            beta = (t * gamma + sign * lam) // s
            assert s * beta - t * gamma == sign * lam and 0 < beta < t
            meet += diff[beta % m] and diff[gamma % m]
    high = coefficient(m, D, am, inv, s, t, 7734484687)
    print(f"3. 3*5*1021*8161*379343: difference set has {sum(diff)} of {m} residues;"
          f" relations with both sides in it: {meet} of {2 * D};"
          f" t mod pqrs = {t % (m * s)} (not 1 or {m * s - 1});"
          f" coefficient at 7734484687 (st = {s * t}): {high}")
    bad += meet != 0 or high != -2

    print("all checks passed" if bad == 0 else f"FAILED: {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
