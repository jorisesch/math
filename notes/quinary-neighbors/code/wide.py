"""Check the wide-angle formula by enumerating original series indices."""
from small import prime, series

cases = [
    (5, 7, 11, 1163, 359599, 386, 119351),
    (5, 7, 11, 1543, 1782169, 386, 445831),
    (5, 19, 191, 54443, 790359919, 18146, 263429111),
    (5, 19, 191, 435503, 387207894839, 18146, 16133699331),
    (7, 13, 181, 49417, 11395362529, 16472, 3798377311),
    (7, 13, 181, 312967, 113407348073, 16472, 5968826865),
    (11, 23, 47, 35677, 1697012179, 11892, 565654871),
    (11, 23, 47, 83243, 33654645449, 11892, 4807864249),
]


def check(p, q, r, s, t, U, V):
    assert p < q < r < s < t and all(map(prime, (p, q, r, s, t)))
    m = p*q*r
    D = (p-1)*(q-1)*(r-1)
    E = m-D
    L, R = divmod(s, U)
    assert U*t-V*s == 1 and U % m == V % m == 1
    assert D*U <= (m-2*E+1)*s
    A = series([p,q,r], D+1)
    H = series([p,q,r], m, True)
    inv = pow(t, -1, s)
    values = []
    for j in range(min(p-2,L-1)+1):
        N = U*t+j
        assert 0 <= N < s*t
        val = 0
        for e, a in enumerate(A):
            if a:
                l = ((N-e)*inv) % s
                k = (N-e-l*t)//s
                if k >= 0:
                    val += a*H[l % m]*H[k % m]
        expected = -2
        if R % m == 0 and j+L+1 <= D:
            expected += A[j+L+1]
        assert expected == val
        values.append(val)
    print((p,q,r,s,t), "L", L, "R", R, "coefficients", values)


if __name__ == '__main__':
    assert __debug__
    for row in cases:
        check(*row)
