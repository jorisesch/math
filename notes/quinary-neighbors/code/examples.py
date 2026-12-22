"""Direct two-prime coefficient verification. Standard library, Python 3.9+."""
from small import series, prime, certificate
from math import gcd, prod


def test(p, q, r, u0, sigma):
    m = p*q*r
    D = (p-1)*(q-1)*(r-1)
    E = m-D
    U = u0
    while U <= E:
        U += m
    assert gcd(U, m) == 1 and all(prime(x) for x in (p, q, r))
    for S in range(D*U+1, D*U+20000):
        if not prime(S):
            continue
        w = (-sigma*pow(m*S, -1, U)) % U
        V = m*w
        T = (V*S + sigma)//U
        if S < T and prime(T):
            break
    else:
        raise AssertionError("No example found")
    assert U*T-V*S == sigma and D*V < T
    # Build A and H directly from the divisor products.
    A = series([p,q,r],D+1)
    h = series([p,q,r],E+1,True) + [0]*(D-1)
    H = {i:a for i,a in enumerate(h) if a}
    if max(map(abs,A)) > 1:
        i = j = next(i for i,a in enumerate(A) if abs(a)>1)
        z = 0
    elif max(map(abs,h)) > 1:
        i = j = 0
        z = next(z for z in H if abs(h[z])>1)
    else:
        i,j,z = certificate(A,m,H,pow(U,-1,m),{})
    zlast = (z-(j-i)*U)%m
    if j == D:
        i,j,z,zlast = D-j,D-i,E-zlast,E-z
    assert 0 <= i <= j < D and 0 <= zlast <= E
    I = j*U+zlast
    J = -i*V
    N = (D if sigma == -1 else 0) + I*T+J*S
    assert 0 <= N < S*T
    predicted = sum(A[e]*h[(I-e*U)%m] for e in range(i,j+1))
    # Independent enumeration of every (e,l,k) with e+l*T+k*S=N,
    # in the original, unreflected coordinates.
    tinv = pow(T,-1,S)
    actual = 0
    for e,a in enumerate(A):
        if a == 0:
            continue
        l = ((N-e)*tinv)%S
        k = (N-e-l*T)//S
        if k >= 0:
            actual += a*h[l%m]*h[k%m]
    assert actual == predicted and abs(actual) >= 2
    print((p,q,r,S,T), 'U,V,sign', U,V,sigma, 'interval',i,j,
          'degree',N,'value',actual, 't<=E4',T <= E*S+D)


if __name__ == '__main__':
    assert __debug__
    for p,q,r in [(5,7,71),(5,11,53),(5,19,191),(7,13,181),(11,23,1013)]:
        for u in [1,2,q*r+1 if (q*r+1)%p else q*r-1]:
            for sign in [1,-1]:
                test(p,q,r,u,sign)
