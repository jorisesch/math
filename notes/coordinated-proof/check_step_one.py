"""Direct checks of the step-one proof. Standard library only."""
from math import isqrt
from collections import defaultdict


def prime(t):
    return t >= 2 and all((t % d for d in range(2, isqrt(t) + 1)))


def check(p,q,eps,scale):
    n = p * q
    g = (p - 1) * (q - 1)
    w = scale * n + 1
    r = next((x for x in range(((g * w - eps) // n + 1) * n + eps, 10 * g * w, n) if prime(x)))
    m = n * r
    K = q - p + 1
    chi = [int(z < p) - int(q <= z < q + p) for z in range(n)]
    b = [0] * (g + 1)
    b[0] = 1
    b[1] = -1
    for step in (p,q):
        for x in range(step,g+1):
            b[x] += b[x - step]
    def a(j):
        return sum((d * chi[(j - i * r) % n] for i, d in enumerate(b[:j // r + 1]))) if j >= 0 else 0
    entries = [(i * r + j * w, c * d) for i, c in enumerate(chi) if c for j, d in enumerate(b) if d]
    def Q(k,x,eta=0):
        return sum((bv * a(k - d) for y, bv in entries if eta <= (d := ((y - x) % m)) <= k))
    k0 = K * r - n + q
    k1 = (1 if eps == 1 else q) * r - n + p - 2
    for k,c in [(k0,1),(k1,eps)]:
        assert a(k) == Q(k, w) == c
    assert all((Q(k0, i * w) == 0 for i in range(2, p - 1)))
    assert all((a(p - e) == 1 and a(p) == 0 for e in range(2, p)))
    assert a(q) == -1 and a(2 * q) == 0
    for e in range(n,r,n):
        u = r - e + (1 if eps == 1 else 2)
        assert a(u) == 1 and a(u + e) == 0

    # Sweep all X of a fixed residue using the exact sum (2).
    # a(k-lambda) changes at row boundaries as well as entry and exit.
    def events(k,residue,eta,which,ev):
        for y,bv in entries:
            for row in range(k//r+1):
                low = max(eta, k - (row + 1) * r + 1)
                high = k - row * r
                # X = y - lambda modulo m, lambda in [low,high].
                for shift in (0,m):
                    left = max(0, y - high + shift)
                    right = min(m - 1, y - low + shift)
                    start = (left - residue + n - 1) // n
                    end = (right - residue) // n
                    if start > end:
                        continue
                    delta = (y - residue - start * n) % m
                    coeff = bv * a(k - delta)
                    ev[start][which] += coeff
                    ev[end + 1][which] -= coeff
    tests = 0
    for residue in (1,2,3):
        for eta in (0,1):
            ev = defaultdict(lambda: [0, 0])
            events(k0, residue, eta, 0, ev)
            events(k1, residue, eta, 1, ev)
            cuts = sorted(set(ev) | {0, r})
            val0 = val1 = 0
            for start,end in zip(cuts,cuts[1:]):
                val0 += ev[start][0]
                val1 += ev[start][1]
                tests += end - start
                if val0>0 and eps*val1>0:
                    for x in (residue+n*start,residue+n*(end-1)):
                        assert x < p * r and (x > 2 * w or residue == 1)
                        if residue==2:
                            R, Y = divmod(x, r)
                            if eps==1:
                                assert R == 1 and w <= Y <= p * w
                            else:
                                assert R == p - 1 and (p + 1) * w <= Y <= (q + p + 1) * w
    assert tests == 6 * r
    if eps==1:
        v = w - 1 + n
        k2 = q * r - v
        k3 = q * r - v + q
        alpha = 1
    else:
        v = w - 1 + n - p + 3
        k2 = 2 * q * r - v
        k3 = q * r - v
        alpha = -1
    assert abs(Q(k2, 2 * w)) == abs(Q(k3, 2 * w)) == 2
    # Check the last two columns with more than one reciprocal parameter.
    for y in sorted({n+1,w,3*n+1}):
        entries = [(i * r + j * y, c * d) for i, c in enumerate(chi) if c for j, d in enumerate(b) if d]
        if g * y >= r:
            continue
        # The shifted real column used for the multiple case.
        R = 1 if eps == 1 else p - 1
        j = (p - 2) * r + 1 if eps == 1 else 1
        lower = y if eps == 1 else (p + 1) * y
        upper = p * y if eps == 1 else (q + p + 1) * y
        row = k3
        for Y in range(lower, upper+1,n):
            ell = -pow(y, -1, m) * (R * r + Y - y) % m
            for step in (ell,ell+m):
                assert step % n == n - 1
                for z,expected in [(1,-eps),(2,0)]:
                    col = j - z * step
                    assert not any((col == i * r + a0 for i, c in enumerate(chi) if c for a0, d in enumerate(b) if d))
                    for sg in (1,-1):
                        eta = int((col if sg == -1 else m - g * (r - 1) - col) < 0)
                        assert Q(row, y * col, eta) == expected, (p, q, eps, w, y, Y, z, row, col, Q(row, y * col, eta))
        if eps==1:
            for delta in range(n,(p-1)*y+1,n):
                for eta in (0,1):
                    # High column with binary index zero.
                    assert Q(k2, (p - 1) * r + delta, eta) == 1
                    assert Q(k2, p * r + 2 * delta, eta) == 0
                    # The two low-column tests used for (12).
                    if delta>=v:
                        assert Q(k2, r + delta, eta) != Q(k2, 2 * r + 2 * delta, eta)
                    elif v<=(p-1)*y+delta:
                        assert Q(k2, r + p * y + delta, eta) != Q(k2, 2 * r + p * y + 2 * delta, eta)
                    else:
                        assert r > g * (y + delta)
        for x in range(1-(p-2)*(y-1),(p-1)*y,n):
            if x == y:
                continue
            for eta in (0,1):
                v2 = Q(k2, x, eta)
                v3 = Q(k3, x, eta)
                assert v2 + alpha * v3 == -int(x > y), (p, q, eps, y, x, v2, v3)
    print('p q r w', p, q, r, w, 'localization arguments', tests, 'OK', flush=True)


if __name__=='__main__':
    for p,q in [(5,19),(7,13),(7,41),(11,43)]:
        for ep in (1,-1):
            check(p, q, ep, 1 if q == 41 else 3)
