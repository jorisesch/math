"""Symbolic arithmetic checks for Midpoint balance modulo eight.

Run with Python 3 and SymPy. No prime tuples are sampled. The complementary
interval count is checked separately by running `lean MidpointList.lean`.
Neither check asserts that every quintuple has a failed midpoint.
"""
from itertools import product

import sympy as S

p, q, r, s, t = primes = S.symbols("p q r s t", positive=True)
N = S.prod(primes)
B = r*s*t
d = S.prod(a-1 for a in primes)
R = d + sum(N/a for a in primes) - N
x, y, z = (p*q/a for a in (t, s, r))
g = (p-1)*(q-1)
L = 1+(p+q-1)*(x+y+z)/(p*q) + g*(x*y+x*z+y*z-x*y*z/(p*q))/(p*q)**2
assert S.cancel(R/B-L) == 0
assert S.cancel(d+N/r+N/s+N/t-(N+R-N/p-N/q)) == 0
assert sum(S.Rational(a, b) for a, b in [(4, 3), (1, 7), (2, 11), (3, 13)]) < 2
print("Degree formula and the early cutoff verified.")

# In variables a = (q/t,q/s,q/r) the two positive factors in L are
# (p+q-1)/q and (p-1)(q-1)/q**2. Bound them for each prime range.
def positive_coefficients(expression, variables):
    poly = S.Poly(S.cancel(expression), *variables)
    assert all(c >= 0 for c in poly.coeffs())
    assert not poly.is_zero

u, v = S.symbols("u v", nonnegative=True)
a, b, c = S.symbols("a b c")
for P, Q, c1, c2, lower in [
    (5+u, 7+u+v, S.Integer(2), S.Integer(1), 5),
    (3, 5+v, S.Rational(7, 5), S.Rational(2, 5), 3),
]:
    positive_coefficients(c1*Q-(P+Q-1), (u, v))
    positive_coefficients(c2*Q**2-(P-1)*(Q-1), (u, v))
    majorant = 1+c1*(a+b+c)+c2*(a*b+a*c+b*c)
    bounds = [
        10,
        6+S.Rational(4, 5)*lower*a,
        3+S.Rational(7, 10)*lower*(a+b),
        1+S.Rational(3, 5)*lower*(a+b+c),
    ]
    # Multi-affine interpolation is exact. Each interior point gives
    # positive weight to all eight vertices, at least one strictly positive.
    for bound in bounds:
        diff = S.Poly(bound-majorant, a, b, c)
        assert all(m <= 1 for m in diff.degree_list())
        vertices = [diff.eval(dict(zip((a, b, c), w)))
                    for w in product((0, 1), repeat=3)]
        assert min(vertices) >= 0 and max(vertices) > 0
# For p >= 5 bound (L-1)/w by 1/p + 2/q when w=x+y+z.
assert S.Rational(1, 5)+S.Rational(2, 7) < S.Rational(1, 2)
assert S.Rational(3, 2)/(1-S.Rational(3, 4)) == 6
print("All four strict bounds and the auxiliary estimate verified.")

# The normalised sum at an even power is diagonal plus twice the signed
# count of pairs. h stands for m mod 2 and i for support membership.
m, h, i, k = S.symbols("m h i k")
assert S.expand(i+2*(m-2*k)-i*(1-2*h)-2*(m+i*h-2*k)) == 0
assert [n**4-n**2 for n in (2, 3, 7)] == [12, 72, 2352]
print("Midpoint defect identity and moment constants verified.")
