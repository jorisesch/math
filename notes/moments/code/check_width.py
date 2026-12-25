"""Exact examples and independent checks for width.tex. Python >= 3.8.

No dependencies. The finite checks here do not prove either general result.
Run with assertions enabled.
"""
from itertools import product
from math import prod, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def prime(t):
    return t > 1 and all(t % d for d in range(2, isqrt(t)+1))


def poly(ps, inverse=False, limit=None):
    """Expand Phi or (1-X^M)/Phi from the Mobius product in Z[[X]]."""
    m, d = prod(ps), prod(p-1 for p in ps)
    degree = (m-d if inverse else d) if limit is None else limit
    signs = {1: 1}
    for p in ps:
        signs = {**{j*p: s for j, s in signs.items()},
                 **{j: -s for j, s in signs.items()}}
    if inverse:
        signs = {j: -s for j, s in signs.items() if j != m}
    coeff = [1]+[0]*degree
    for j, s in signs.items():
        if s == 1:
            for i in range(degree, j-1, -1):
                coeff[i] -= coeff[i-j]
        else:
            for i in range(j, degree+1):
                coeff[i] += coeff[i-j]
    return coeff


def witness(p, q, r, s):
    """Return case label, y, k, predicted U(y,k)."""
    if r < p+q:
        return 'R', 2*r, 0, -2
    c = q % p
    if c == p-1:
        return 'B', q+2, q, 2
    if c % 2 == 0:
        return 'A', q+p-c, q+1, -2
    if c > 1:
        return 'C', q+2*p-c, q-c+p+1, -2
    if r > 2*q-p-2:
        return 'D', 2*q+1, 2*q-p-2, 2
    b = r % p
    if b == p-1:
        return 'G', 2*r, 2*(r-q-p+2), -2
    if b % 2 == 0:
        return 'E', r+p-b, r+1, -2
    k = r+p-b
    if s <= k:
        return 'S', 2*s, 0, -2
    return 'F', k+2, k, 2


def check_row(ps, plus, minus):
    assert all(prime(x) for x in (*ps, plus, minus))
    assert tuple(sorted(set(ps))) == ps and 5 <= ps[0] and ps[3] < min(plus, minus)
    M = prod(ps)
    case, y, k, target = witness(*ps)
    a = poly(ps, limit=k)
    h = poly(ps, inverse=True)
    E = len(h)-1
    assert 2*E < M and 0 <= k <= y < M and (y-k) % 2 == 0
    cut = sum(a[i]*h[(y-i)//2] for i in range(y % 2, k+1, 2))
    assert cut == target
    h.extend([0]*(M-len(h)))
    z = (y-k)//2
    for t, sign, offset in [(plus, 1, z), (minus, -1, E-z)]:
        assert (2*t-sign) % M == 0 and 0 <= offset < t
        n = k*t + offset
        # Exact coefficient by A(X^t) H(X) / (1-X^M), including all parities.
        value = sum(a[i]*h[(n-t*i) % M] for i in range(k+1))
        assert value == sign*target
        if n <= 500_000:
            assert poly((*ps, t), limit=n)[n] == value
        print(case, ps, t, n, value)
    return case


def complete_orbit(P, A, m):
    """All canonical translates at a fixed parent."""
    orbit = []
    Q = P
    for _ in range(m):
        orbit.append(Q)
        Q = tuple(x-Q[-1]*a for x, a in zip((0,)+Q[:-1], A))
    assert Q == P
    return orbit


def width_check():
    # M=15 has a flat parent. Enumerate all 3^8-1 choices for the first section.
    # Verify (7) for every admissible eta, then (8) including both t<M and t>M.
    M, D = 15, 8
    A = poly((3, 5))
    for t in (7, 13, 17, 19, 31, 43):
        w, u = t*D, pow(t, -1, M)
        for P in product((-1, 0, 1), repeat=D):
            if not any(P):
                continue
            orbit = complete_orbit(P, A, M)
            rows = [orbit[-u*b % M] for b in range(t)]
            if any(abs(c) > 1 for row in rows for c in row):
                continue
            L = next(j for j in range(D) if orbit[-u*(t-1-j) % M][-1])
            degree = max(b+t*i for b, row in enumerate(rows)
                         for i, c in enumerate(row) if c)
            assert degree == t*D-1-L
            w = min(w, degree)
        F = poly((3, 5, t))
        assert (w == D*(t-1)) == (max(map(abs, F)) == 1)
        print(f"M=15, t={t}, degree={D*(t-1)}, W={w}, saving={t*D-w}")


if __name__ == '__main__':
    bases = [
        ((5, 7, 11, 13), 2503, 7507),
        ((5, 7, 13, 17), 27073, 34807),
        ((5, 7, 13, 61), 319183, 13877),
        ((5, 11, 17, 19), 79943, 26647),
        ((5, 13, 19, 23), 184633, 156227),
        ((5, 19, 29, 31), 42703, 2177827),
        ((5, 31, 37, 41), 822973, 1058107),
        ((5, 31, 41, 43), 1776223, 409897),
        ((5, 31, 41, 47), 8512523, 448027),
        ((7, 29, 41, 43), 1610501, 6263057),
    ]
    assert {check_row(*row) for row in bases} == set('ABCDEFGSR')
    width_check()
