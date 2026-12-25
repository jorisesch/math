"""Rational bounds for the analytic constants in hierarchy.tex, Python 3.

Includes exact illustrations. All sides of analytic inequalities
are compared as rationals. Run without -O. This does not formalize the
cyclotomic argument or its reductions to these inequalities.
"""
from fractions import Fraction as F
from math import ceil, floor

if not __debug__:
    raise RuntimeError("Run without -O")

SCALE = 10**16


def exp_bounds(x):
    """Enclose exp(x) by range reduction and a Taylor sum with a tail bound."""
    x = F(x)
    a, k = abs(x), 1
    while a > 1:
        a /= 2
        k *= 2
    term = total = F(1)
    for j in range(1, 26):
        term *= a / j
        total += term
    # Starting at term 26, each next ratio is <= 1/27.
    left, right = total**k, (total + term * a / 26 * F(27, 26))**k
    if x < 0:
        left, right = 1 / right, 1 / left
    return F(floor(left*SCALE), SCALE), F(ceil(right*SCALE), SCALE)


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


def ch_hi(t):
    return (hi(t) + hi(-t)) / 2


def u_lo(p, q, a):
    return (1-F(1, p))*(q-1)*(1-hi(-F(a, q))) - F(2, p)


def constant(p, q, t, relax=False):
    z = 1 if relax else F(q, p)
    return (p*(1+hi(-2*t))*(1+hi(-2*z*t))
            / (lo(1)*t*(1-hi(-2*q*t))))


def certify(label, square, cap):
    # All bounds are positive. Squaring avoids half-integral powers.
    assert square < F(cap)**2, (label, cap)
    print(label, "<", cap)


t_big = F(8, 5)
for p, q in [(3, 5), (3, 7), (5, 7)]:
    v = F(25, 16) if q == 5 else F(49, 6)*(F(1, 8)+F(1, 10))
    bound = constant(p, q, 1)*hi(-u_lo(p, q, 3)+v/2)
    certify(f"small q, p={p}, q={q}", bound**2, "1.67")

for t, p0 in [(F(1), 3), (t_big, 11)]:
    assert hi(t*t/3) < (lo(t) + lo(-t))/2
    c = 1-hi(F(-1, 2))
    assert ch_hi(t) < lo(2*t*(1-F(1, p0))*c)
    if t == t_big:
        assert ch_hi(t) < lo(2*(t*c-F(1, 11)))

for p in (3, 5, 7, 11, 13, 17, 19):
    t = F(1) if p < 11 else t_big
    q = max(p+2, 11)
    bound = constant(p, q, t)*hi(-t*u_lo(p, q, 3))*ch_hi(t)**3
    certify(f"A=3, p={p}", bound**2, "1.94")

for p in (3, 5, 7, 11):
    t = F(1) if p < 11 else t_big
    q = max(p+2, 11)
    b = constant(p, q, t, relax=(p == 11))*hi(-t*u_lo(p, q, F(q, 2)))
    certify(f"A=q/2, p={p}", b*b*ch_hi(t)**q, "1.81" if p == 11 else "1.94")

w = 1+hi(-2*t_big)
assert hi(F(2, 5))*w < 2
b = F(25, 16)*w**5/(1-hi(-22*t_big))
certify("variable parameter at A=3", b*b, "1.91")


# Independent illustration of the count on page 13.
# First construct the entire polynomial by the Mobius product. Then use
# only the parent to compute the cyclic rows, counting their first slice.
def phi(primes):
    degree = 1
    exponents = {1: 1}
    for prime in primes:
        degree *= prime - 1
        exponents = {**{d*prime: s for d, s in exponents.items()},
                     **{d: -s for d, s in exponents.items()}}
    a = [1] + [0]*degree
    for d, s in exponents.items():
        if s == 1:
            for j in range(degree, d-1, -1):
                a[j] -= a[j-d]
        else:
            for j in range(d, degree+1):
                a[j] += a[j-d]
    return a


def check_counts(primes, t):
    from math import prod
    m = prod(primes)
    a = phi(primes)
    h = [1] + [0]*(m-1)
    terms = [(i, c) for i, c in enumerate(a) if i and c]
    for j in range(1, m):
        h[j] = -sum(c*h[j-i] for i, c in terms if i <= j)
    assert h[m-len(a)+2:] == [0]*(len(a)-2)
    row = [0]*m
    full = partial = 0
    cycles, u = divmod(t, m)
    for c in a[:-1]:
        # W_k(x) = W_{k-1}(x+u) + a_k h_x
        row = [r + c*b for r, b in zip(row[u:]+row[:u], h)]
        full += sum(v % 4 == 2 for v in row)
        partial += sum(v % 4 == 2 for v in row[:u])
    child = phi(primes + [t])
    count = sum(v % 4 == 2 for v in child)
    assert count == cycles*full + partial
    assert full % 2 == count % 2 == 0
    print(f"M={m}, T={t}, full={full}, count={count}")
    return full, count


assert check_counts([5, 7, 11, 13], 19) == (3452878, 12718)


def check_signs(primes, ell):
    """Compare ordinary cuts and their row sums with both actual children."""
    from math import isqrt, prod
    m = prod(primes)
    a = phi(primes)
    h = [1] + [0]*(m-1)
    for j in range(1, m):
        h[j] = -sum(c*h[j-i] for i, c in enumerate(a[1:j+1], 1))
    twos = holes = 0
    for y in range(1, m):
        cut = total = 0
        for c in range(1, y+1):
            if c <= len(a):
                cut += a[c-1]*h[y-c+1]
            total += cut
            twos += abs(cut) == 2
            holes += cut % 4 == 2
        assert total == prod(p-1 if y % p == 0 else -1 for p in primes)
    assert twos and twos % 2 == holes % 2 == 0
    for t in (ell*m-1, ell*m+1):
        assert all(t % k for k in range(2, isqrt(t)+1))
        f = phi(primes + [t])
        assert sum(abs(c) == 2 for c in f) == ell*twos
        assert sum(c % 4 == 2 for c in f) == ell*holes
        print(f"M={m}, T={t}, magnitude two={ell*twos}, count={ell*holes}")
    return ell*twos, ell*holes


assert check_signs([3, 5, 7, 11], 2) == (119724, 125492)
