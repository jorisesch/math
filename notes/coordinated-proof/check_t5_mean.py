"""Integer certificate for the failed aligned-pair mean-square bound in PR 79.
Python 3.8+, standard library only. Uses a centered walk, not a Gamma table.
"""
from fractions import Fraction
from math import isqrt

p, q, r, s, t = 5, 7, 71, 8344631, 1261244161171
m, g = p*q*r, (p-1)*(q-1)*(r-1)
d = 2*m - p*q

def prime(n):
    return 2 <= n and all(n % a for a in range(2, isqrt(n)+1))

def coefficients():
    # Phi_m = prod_{b|m} (1-X^b)^mu(m/b), up to degree g.
    a = [1]+[0]*g
    for b in (1,p*q,p*r,q*r):
        for k in range(b,g+1):
            a[k] += a[k-b]
    for b in (p,q,r,m):
        for k in range(g,b-1,-1):
            a[k] -= a[k-b]
    # Recover H=(1-X^m)/Phi_m and check the full polynomial product.
    h = [1]+[0]*(m-g)
    for k in range(1,len(h)):
        h[k] = -sum(a[j]*h[k-j] for j in range(1,min(k,g)+1))
    product = [0]*(m+1)
    for j,x in enumerate(a):
        if x:
            for y,z in enumerate(h):
                product[j+y] += x*z
    assert product == [1]+[0]*(m-1)+[-1]
    return a,h

def columns():
    # c_m(v) = sum_{b|gcd(m,v)} b*mu(m/b).
    return [(b,sign*b,[0]*b) for sign,bs in
            ((-1,(1,p*q,p*r,q*r)),(1,(p,q,r,m))) for b in bs]

def add(table,z,weight):
    for b,factor,row in table:
        row[z % b] += factor*weight

def read(table,z):
    return sum(row[z % b] for b,_,row in table)

def main():
    assert all(map(prime,(p,q,r,s,t)))
    assert m*s < t and s % m == t % m == d*t % s == 1
    assert m <= d and g*d + m <= s and (d*d-d) % m != 0
    a,h = coefficients()
    assert max(map(abs,a)) == max(map(abs,h)) == 1
    events = sorted(((d*j+y) % m,-j,(j+y) % m,v*z)
                    for j,v in enumerate(a) if v for y,z in enumerate(h) if z)
    # At c0=0 we start at W(0,mu). The sum of W over c0 is zero.
    # Each event at c contributes to W(c+1),...,W(m-1).
    initial = columns()
    total = columns()
    for c,_,mu,w in events:
        add(initial,mu,-(m-1-c)*w)
        add(total,mu,w)
    assert all(read(total,u)==0 for u in range(m))
    assert all(read(initial,u)%m==0 for u in range(m))
    walk = columns()
    square = balance = hits = 0
    best = None
    for c,negj,mu,w in events:
        # Just before this event we have W(c,mu)+R_j(c,mu).
        before = read(initial,mu)//m + read(walk,mu)
        N = before + w*(g//2)
        balance += w*N
        square += N*N
        hits += int(g//2 < abs(N))
        best = max(best or (0,), (abs(N),N,c,-negj,mu,w,before))
        add(walk,mu,w)
    threshold = len(events)*(g//2)**2
    print("pairs, sum N^2, threshold, weighted balance, hits:",
          len(events),square,threshold,balance,hits)
    print("ratio:",Fraction(square,threshold))
    print("max example (abs(N),N,c0,j,mu,w,before):",best)
    assert balance == 0 and square < threshold and hits
    _,N,c0,j,mu,w,before = best
    c = j*d + (c0-j*d)%m
    assert c < min((j+1)*d,s)
    J = c+s*((mu-c)*pow(s,-1,m)%m)
    cm = (p-1 if mu%p==0 else -1)*(q-1 if mu%q==0 else -1)*(r-1 if mu%r==0 else -1)
    C = -s*before-d*cm
    print("J, C(J), phi(ms):",J,C,g*(s-1))
    assert g*(s-1) < abs(C)
    assert (len(events),square,hits) == (47770,23848839200,9756)
    # Independently check this one column from the progression formula.
    def ram(z):
        return (p-1 if z%p==0 else -1)*(q-1 if z%q==0 else -1)*(r-1 if z%r==0 else -1)
    direct = 0
    for e,v in enumerate(a):
        if v:
            rho = (c-d*e)%s
            partial = [z*ram(mu-e-i) for i,z in enumerate(h)]
            whole = sum(partial)
            gamma_m = m*sum(partial[:rho%m])-(rho%m)*whole
            direct -= v*(rho*whole+s*gamma_m)
    assert direct == m*C

if __name__ == "__main__":
    main()
