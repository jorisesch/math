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
  4. the base pq: for g = phi(pq) < r, h = Phi_pq(x) * C(x^r) with C = (1 - x^pq)/Phi_pq, and
     for a twist tau that is generic modulo r (no 1 <= e <= g with e*tau within g of a
     multiple of r) every sum T_tau(y, K, beta) = sum_{j <= K} h(j) a_m(y - j) h(beta - j*tau)
     has all its nonzero terms at one e:
        T = P(e) P(c) sum_alpha C(alpha) C(a0 - alpha*tau) a_m(y - e - alpha*r),
     beta - e*tau = r*a0 + c modulo m, 0 <= c <= g (indices of C modulo pq);
  5. the family: r + D < s, m <= l, t = s*l + 1 or s*l - 1 prime, l generic modulo r and
     l = +-(q + c) modulo pq with |c| < p: the coefficient at the degree of the theorem is
     2 or -2, with the predicted sign;
  6. the finite problem in the base pq: for each class rho of r modulo pq whose table
     a[k][nu] = a_m(k*r + nu) has height 1, the twists t0 modulo pq for which every sum
        sum_{alpha <= A} C(alpha) C(a0 - alpha*t0) a[k - alpha][nu]
     is -1, 0 or 1 (windows at any position included).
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


def two_prime(p, q):
    """n = pq, g = phi(n), P = Phi_pq and C = (1 - x^n)/Phi_pq (one period)."""
    n, g = p * q, (p - 1) * (q - 1)
    P = series([p, q], g + 1)
    C = [0] * n
    for a in range(p):
        C[a] = 1
    for a in range(q, q + p):
        C[a] = -1
    return n, g, P, C


def fast_base(p, q, r):
    """The same as base(p, q, r) for phi(pq) < r, from h = Phi_pq(x) * C(x^r)."""
    n, g, P, C = two_prime(p, q)
    assert g < r
    m, D = n * r, g * (r - 1)
    inv = [0] * m
    for al in range(n):
        if C[al]:
            for e in range(g + 1):
                inv[al * r + e] = C[al] * P[e]
    return m, D, series([p, q, r], D + 1), inv


def generic(l, r, g):
    return all(min((e * l) % r, (-e * l) % r) > g for e in range(1, g + 1))


def low_twists(p, q, rho):
    """Height of the table a[k][nu], and the twists whose sums all stay in {-1, 0, 1}."""
    n, g, P, C = two_prime(p, q)
    rows = []
    for k in range(g + 1):
        row = [sum(P[i] * C[(nu + (k - i) * rho) % n] for i in range(k + 1) if P[i])
               for nu in range(n)]
        rows.append([(nu, v) for nu, v in enumerate(row) if v])
    height = max(abs(v) for row in rows for _, v in row)
    if height > 1:
        return height, None
    quiet = []
    for t0 in range(1, n):
        found = False
        for k in range(n + g + 1):
            acc = {}
            for al in range(max(0, k - g), k + 1):
                ca = C[al % n]
                if ca == 0:
                    continue
                for a0 in range(n):
                    w = ca * C[(a0 - al * t0) % n]
                    if w == 0:
                        continue
                    for nu, v in rows[k - al]:
                        x = acc.get((a0, nu), 0) + w * v
                        acc[(a0, nu)] = x
                        if abs(x) >= 2:
                            found = True
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if not found:
            quiet.append(t0)
    return height, quiet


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

    # 4. generic twists: all nonzero terms of a sum sit at one e
    for tup in [(3, 5, 11), (3, 5, 29), (3, 7, 17)]:
        bad += base(*tup) != fast_base(*tup)
    rng = random.Random(2)
    cases = nonzero = bad4 = 0
    for (p, q, r) in [(3, 5, 151), (3, 7, 307), (5, 7, 1181)]:
        n, g, P, C = two_prime(p, q)
        m, D, am, inv = fast_base(p, q, r)
        a = lambda j: am[j] if 0 <= j <= D else 0
        supp = [i for i in range(m) if inv[i]]
        for _ in range(400):
            tau = rng.randrange(1, m)
            while not generic(tau, r, g):
                tau = rng.randrange(1, m)
            y = rng.randrange(D + 1)
            K = rng.randrange(y + 1)
            beta = (rng.choice(supp) + rng.choice(supp) * tau) % m
            direct = sum(inv[j] * am[y - j] * inv[(beta - j * tau) % m]
                         for j in range(K + 1) if inv[j] and am[y - j])
            want = used = 0
            for e in range(g + 1):
                c = (beta - e * tau) % r
                if P[e] == 0 or c > g or P[c] == 0:
                    continue
                a0 = ((beta - e * tau - c) % m) // r
                part = sum(C[al] * C[(a0 - al * tau) % n] * a(y - e - al * r)
                           for al in range(n) if C[al] and al * r + e <= K)
                used += part != 0
                want += P[e] * P[c] * part
            cases += 1
            nonzero += direct != 0
            bad4 += direct != want or used > 1
    print(f"4. generic twists, bases 3*5*151, 3*7*307, 5*7*1181: {cases} sums"
          f" ({nonzero} nonzero), mismatches: {bad4}")
    bad += bad4

    # 5. the family l = +-(q + c) modulo pq, l generic modulo r
    cases = bad5 = 0
    for (p, q, r) in [(3, 5, 151), (3, 7, 307), (5, 7, 1181)]:
        n, g, P, C = two_prime(p, q)
        m, D, am, inv = fast_base(p, q, r)
        s = r + D + 1
        while not is_prime(s):
            s += 1
        n0 = next(x for x in range(p) if C[(r + x) % n] == 0)
        assert am[n0] == 1 and am[r + n0] == -1
        family = {(sg * (q + c)) % n for sg in (1, -1) for c in range(1 - p, p)}
        for sign in (1, -1):
            found, l = 0, m - 1
            while found < 12:
                l += 1
                t = s * l + sign
                if l % n not in family or not generic(l, r, g) or not is_prime(t):
                    continue
                found += 1
                a0 = next(x for x in range(n) if C[x] and C[(x - l) % n] == -C[x])
                beta0 = next(b for b in range(r * l, (r + 1) * l) if b % m == (r * a0) % m)
                N = s * beta0 + (r + n0 if sign == 1 else n0)
                assert N < t * (s - D)
                want = sign * (C[(a0 - l) % n] - C[a0])
                cases += 1
                bad5 += abs(want) != 2 or coefficient(m, D, am, inv, s, t, N) != want
    print(f"5. the family: {cases} primes t = s*l +- 1 with l at least pqr,"
          f" coefficient 2 or -2 at the degree of the theorem, mismatches: {bad5}")
    bad += bad5

    # 6. the finite problem in the base pq
    expected = {(3, 11): [3, 15, 18, 30], (3, 13): [3, 9, 18, 21, 30, 36]}
    lines = []
    for (p, q) in [(3, 5), (3, 7), (5, 7), (3, 11), (5, 11), (3, 13), (5, 13), (7, 11)]:
        n = p * q
        flat = 0
        for rho in range(1, n):
            if rho % p == 0 or rho % q == 0:
                continue
            height, quiet = low_twists(p, q, rho)
            if height > 1:
                continue
            flat += 1
            want = expected.get((p, q), []) if rho in (1, n - 1) else []
            bad += quiet != want
        lines.append(f"{p}*{q}: {flat} classes of r")
    print("6. base pq, classes of r with a table of height 1: " + ", ".join(lines)
          + "; twists with no sum of size 2: only for 3*11 (3, 15, 18, 30) and"
          " 3*13 (3, 9, 18, 21, 30, 36), at r = +-1 modulo pq")

    print("all checks passed" if bad == 0 else f"FAILED: {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
