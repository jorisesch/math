"""Finite checks of equal-signs.md. Run with Python 3.10+ and assertions enabled."""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import isqrt


def prime(x):
    return x > 1 and all(x % i for i in range(2, isqrt(x) + 1))


def check(p, q, r):
    n = p * q
    g = (p - 1) * (q - 1)
    m = n * r
    D = g * (r - 1)
    E = m - D
    eps = 1 if r % n == 1 else -1
    i = p if eps == 1 else q - p + 1
    assert all(map(prime, (p, q, r))) and 5 <= p < q < r
    assert q % p == p - 1 and r % n == eps % n
    assert g * (2*n + 1) < r

    # Ordinary power series for B through degree g, independent of its residue formula.
    b = [1, -1] + [0] * (g - 1)
    for step in (p, q):
        for j in range(step, g + 1):
            b[j] += b[j-step]
    assert b == [int((j+j//q) % p == 0) - int(j % p == 1) for j in range(g+1)]

    def chi(x):
        return int(x % n < p) - int(q <= x % n < q+p)

    @lru_cache(None)
    def a(x):
        if not 0 <= x <= D:
            return 0
        return sum(b[j] * chi(x - j*r) for j in range(x//r + 1))

    H = {R*r + f: chi(R)*bf for R in range(n) if chi(R)
         for f, bf in enumerate(b) if bf}
    assert max(H) == E and H[i] == H[E-1] == 1
    assert all(H[E-x] == -v for x, v in H.items())

    # Sparse cyclic convolution. These are the actual coefficients of H,
    # multiplied in their indices by v, with no use of the proposed gap test.
    @lru_cache(None)
    def data(v):
        pairs = sorted(((t*v) % m, h) for t, h in H.items())
        return tuple(zip(*(pairs + [(t+m, h) for t, h in pairs])))

    def parent(k, x, v):
        assert a(k) == 0
        pos, val = data(v)
        X = (v*x) % m
        L = bisect_left(pos, X)
        R = bisect_right(pos, X+k)
        return sum(val[z] * a(k+X-pos[z]) for z in range(L, R))

    # Independently expand each actual sign at a central column.
    def actual(k, x, v, sign):
        col = x if sign == 1 else E-x
        ans = 0
        for t, h in H.items():
            lag = ((t-col)*sign*v) % m
            if lag <= k and (lag or col >= 0):
                ans += h*a(k-lag)
        return sign*ans

    overlaps = 0
    short = 0
    for W in (n+1, 2*n+1):
        k = p*r - i*W + q+1
        K, j, c2 = (q, q, q+2) if eps == 1 else (q+p, q-p+1, q+1)
        k2 = K*r - j*W + c2
        assert a(k2) == 0 and H[j] == 1 and parent(k2, j, W) == 2
        T = g*r-(g-i)*W
        inv = pow(W, -1, m)
        assert j*W < r-i*W and (p+q-1)*r + (g-i)*W < T
        # Probe the endpoints of the forbidden interval and of the two
        # possible coefficient windows. Include both neighbours at each cut.
        cuts = [j*W, T]
        for end in (p*r+q+1, K*r+c2):
            cuts.extend([end, end - g*(W-1)])
        for cut in cuts:
            for L in (cut-1, cut, cut+1):
                if j*W <= L <= T:
                    ell = L*inv % m
                    assert not (parent(k, i-ell, W) and parent(k2, j-ell, W))
        for R in (j*W+1, (n+1)*(W-1), (T-1)//(p-1)):
            if j*W < R and (p-1)*R < T:
                ell = -R*inv % m
                for y in range(1, p):
                    for low in (i, j):
                        assert not H.get((low+y*ell) % m)
                assert not (parent(k, i+(p-1)*ell, W) and
                            parent(k2, j+(p-1)*ell, W))
        assert a(k) == 0 and parent(k, i, W) == 2 and parent(k, i-1, W) == -1
        for sign in (-1, 1):
            assert actual(k, i, W, sign) == actual(k2, j, W, sign) == 2
        for w in (n+1, 2*n+1):
            assert parent(k, E-1, w) == parent(k2, E-1, w) == 1
            assert parent(k, E-2, w) == -1
            for y in range(2, p-1):
                assert parent(k, E-1-y, w) == 0
            assert parent(k, E-p, w) == int(eps == 1 and q == 2*p-1)
            for sign in (-1, 1):
                assert actual(k, E-1, w, sign) == 1
            # For the opposite orientation take W as the first parameter.
            # All short products z*ell are covered, with a few extra.
            for step in range(1, i*g+1):
                assert parent(k, E-1+step, w) == 0
                short += 1
        # Examine every possible overlap with H, without a restriction on delta.
        # Include the periodic shift even if no primes s,t realize the pair.
        for t in H:
            ell = t-i
            if ell > g:
                assert not (parent(k, i-ell, W) and parent(k2, j-ell, W))
                overlaps += 1
    for e in (*range(2, p), q):
        u = q if e == q else p-e
        assert 0 <= u < (p-1)*e and a(u) and not a(u+e)
    for e in range(n, r-(p+q-1), n):
        u = r-e+int(eps == -1)
        assert a(u) == 1 and a(u+e) == 0
        assert (u < (p-1)*e) == (p*e > r+int(eps == -1))
    return short, overlaps


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    for triple in [(5, 19, 14249), (5, 19, 14251),
                   (7, 13, 13649), (7, 13, 13469),
                   (7, 41, 140629), (7, 41, 139483),
                   (11, 43, 400157), (11, 43, 398267)]:
        short, overlaps = check(*triple)
        print(triple, "short shifts", short, "possible overlaps", overlaps)
