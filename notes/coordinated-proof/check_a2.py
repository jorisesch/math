"""A counterexample to A2 in Quinary/Spine.lean. Python 3, no dependencies.

The check uses the divisor products for A = Phi_m and H = (1-X^m)/A.
Every change to any coefficient column is tested. The variable 'row'
counts blocks of length s and 'j' is an exponent residue modulo m.
"""
from math import isqrt

def check(statement, message):
    if not statement:
        raise ArithmeticError(message)

def prime(t):
    return t >= 2 and all(t % d for d in range(2, isqrt(t)+1))

def coefficients(degree, numerator, denominator):
    v = [1]+[0]*degree
    for d in numerator:
        for j in range(degree, d-1, -1):
            v[j] -= v[j-d]
    for d in denominator:
        for j in range(d, degree+1):
            v[j] += v[j-d]
    return v

def verify():
    p, q, r, s, w = 5, 19, 7411, 5595691, 96
    m = p*q*r
    check(all(prime(t) for t in (p,q,r,s)), "primality")
    check(5 <= p < q < r < m < s and s % m not in (1, m-1), "A2 hypotheses")
    check((s*w) % m == 1 and w % (p*q) == 1 and (p-1)*(q-1)*w < r, "family")
    D = (p-1)*(q-1)*(r-1)
    pairs = [1,p*q,p*r,q*r]
    A = coefficients(D, [p,q,r,m], pairs)
    H = coefficients(m-D, pairs, [p,q,r])
    support = [(j, v) for j,v in enumerate(H) if v]
    acc = [0]*m
    updates = 0
    first = None
    for row, a in enumerate(A):
        if not a:
            continue
        base = row*s % m
        for j, h in support:
            col = (base+j) % m
            value = acc[col]+a*h
            acc[col] = value
            updates += 1
            if abs(value) > 2:
                raise ArithmeticError((row*s+j, value))
            if abs(value) == 2 and first is None:
                first = row*s+j, value
    check(not any(acc), "final periodic tail")
    check(first == (8611768454,-2), "attained height")
    print("m =",m,"s mod m =",s%m,"sw mod m =",s*w%m)
    print("nonzero entries in A, H =",sum(bool(x) for x in A),len(support))
    print("updates =",updates,"first height-two term (index, value) =",first)
    print("Exact height = 2. A2 is false.")

if __name__ == '__main__':
    verify()
