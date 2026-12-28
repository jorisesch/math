"""Exact, finite checks for Bounded line weights. Requires Python 3.10+ and NumPy.
The routines using int64 are for the displayed examples only. No LP solver.
Arrays have one axis per prime. A line function has size 1 on its own axis.
"""
from math import prod, lcm
from itertools import combinations, permutations, product
import numpy as np


def subsets(I):
    for k in range(1, len(I)+1):
        yield from combinations(I,k)


def poly(P, inverse=False):
    # Multiply the truncated proper-divisor product, not using any CAS.
    m = prod(P)
    a = np.zeros(m,dtype=np.int64)
    a[0] = 1
    for k in range(len(P)):
        for C in combinations(P,k):
            d = prod(C)
            if bool((len(P)-k)%2) != inverse:
                a = a.reshape(-1,d).cumsum(0).ravel()
            else:
                a[d:] -= a[:-d]
    return a


def crt(P,a):
    n = np.arange(prod(P))
    z = np.empty(P,dtype=np.int64)
    z[tuple(n % p for p in P)] = a
    return z


def parent_line(P,i):
    # -Theta(A(X^v) H(X))/M modulo X^M-1, via cyclic convolutions.
    v = P[i]
    Q = P[:i]+P[i+1:]
    m = prod(Q)
    A,H = poly(Q),poly(Q,True)
    k = np.arange(m)
    b = np.empty(m,dtype=np.int64)
    db = np.empty_like(b)
    b[(v*k)%m] = A
    db[(v*k)%m] = (v*k)*A
    c = -np.convolve(db,H)-np.convolve(b,k*H)
    c[:m-1] += c[m:]
    assert (c[:m]%m == 0).all()
    return np.expand_dims(crt(Q,c[:m]//m),axis=i)


def sums(x):
    return [x.sum(axis=i,keepdims=True) for i in range(x.ndim)]


def at_zero(a,i):
    return np.take(a,[0],axis=i)


def lift(P,S,active):
    # S need only be present on the active axes. Use a common denominator.
    k = len(active)
    D = prod(P[i] for i in active)*lcm(*range(1,k+1))
    z = [np.zeros(P[:i]+(1,)+P[i+1:],dtype=np.int64)
         for i in range(len(P))]
    for J in subsets(active):
        a = S[J[0]].sum(axis=J[1:],keepdims=True)
        m = prod(P[j] for j in J)*len(J)
        assert D % m == 0
        for i in J:
            z[i] += ((-1)**(len(J)+1)*(D//m))*a
    free = [i for i in range(len(P)) if i not in active]
    if free:
        assert free in ([0],[0,1])
        b = sum(z)
        z[0] = -at_zero(b,0)
        if len(free)==2:
            z[1] = at_zero(at_zero(b,1),0)-at_zero(b,1)
    original = sum(z)
    assert not (original%D).any()
    # Each unordered pair is processed once, using a centered residue.
    for i in range(len(P)):
        for j in range(i+1,len(P)):
            a = at_zero(z[j],i)
            c = (a + D//2)%D - D//2
            z[i] += c
            z[j] -= c
        assert not (z[i]%D).any()
    assert (sum(z)==original).all()
    return [a//D for a in z]


def mixed(x):
    return x-at_zero(x,0)-at_zero(x,1)+at_zero(at_zero(x,0),1)


def vmax(z):
    return max(int(abs(a).max()) for a in z)


def sort_gap(P,S):
    """Full-period sorted test. A negative capacity is reported separately."""
    if any(abs(z).max()>p for p,z in zip(P,S)):
        return None
    A = lift(P,[None]+S[1:],tuple(range(1,len(P))))[1:]
    assert vmax(A) <= {3:2,4:3,5:5}[len(P)]
    w = np.sort(sum(A),axis=0)[::-1]
    j = np.arange(P[0]).reshape((-1,)+(1,)*(len(P)-1))
    fill = np.clip(P[0]+S[0]-2*j,0,2)-1
    assert (fill.sum(axis=0,keepdims=True)==S[0]).all()
    target = sum(int((a*b).sum()) for a,b in zip(A,S[1:]))
    return target-int((w*fill).sum())


def verify_sorted_identity(P,S,x):
    # Check (4) separately on EVERY line passing its own capacity.
    p = P[0]
    A = lift(P,[None]+S[1:],tuple(range(1,len(P))))[1:]
    b = np.sort(sum(A),axis=0)[::-1].reshape(p,-1)
    f = np.sort(x,axis=0)[::-1].reshape(p,-1)
    assert (b-b[0]==f-f[0]).all()
    ok = abs(S[0].ravel())<=p
    s = S[0].ravel()[ok]
    b = b[:,ok]
    f = f[:,ok]
    lhs = p*(b*b).sum(0)-b.sum(0)**2
    k = np.arange(1,p).reshape(-1,1)
    rhs = ((b[:-1]-b[1:])*np.minimum(k*(p-s),(p-k)*(p+s))).sum(0)
    bad = abs(f).max(0)>1
    assert ((lhs>rhs)==bad).all()
    assert (lhs[~bad]==rhs[~bad]).all()
    assert ((lhs[bad]-rhs[bad])>=2*p).all()
    spread = b[0]-b[-1]
    central_sum = (b==b[0]).sum(0)-(b==b[-1]).sum(0)
    assert (bad==((spread>2)|((spread==2)&(central_sum!=s)))).all()
    print('  (4) checked on',len(s),'lines, strict on',int(bad.sum()))


def check(P,S,x):
    # x is independently supplied, exclusively for verification.
    assert all(np.array_equal(a,b) for a,b in zip(S,sums(x)))
    n = len(P)
    L = lift(P,S,tuple(range(n)))
    assert np.array_equal(sum(L),x)
    full = sum(int((a*b).sum()) for a,b in zip(L,S))-int(abs(sum(L)).sum())
    assert full == int((x*x-abs(x)).sum())
    # Force a test of the active construction with no passive inputs.
    A = lift(P,[None,None]+S[2:],tuple(range(2,n)))[2:]
    g = sum(A)
    assert (mixed(g)==mixed(x)).all()
    assert sum(int((a*b).sum()) for a,b in zip(A,S[2:]))==int((x*g).sum())
    passes = all(abs(y).max() <= p for p,y in zip(P,S))
    verify_sorted_identity(P,S,x)
    gap = sort_gap(P,S)
    if passes:
        assert gap>=full and (gap==0)==(full==0)
        assert vmax(A) <= {3:1,4:2,5:4}[n]
        assert vmax(L) <= {3:3,4:5,5:8}[n]
    print(P, 'full-box singles',passes,'active max',vmax(A),
          'full max',vmax(L),'direct gap',full,'sorted gap',gap)
    return g, full


def sharp(P):
    # The two special coordinates have at least k-1 nonzero choices.
    d = len(P)
    a,b = (0,1) if min(P) >= d else (d-2,d-1)
    assert min(P[a],P[b]) >= d
    C = np.ogrid[tuple(slice(0,p) for p in P)]
    maps = {}
    x = np.zeros(P,dtype=np.int64)
    lines = []
    def line(i,u,sgn):
        idx = list(u)
        idx[i] = slice(None)
        x[tuple(idx)] += sgn
        lines.append((i,tuple(idx),sgn))
    for axis in (a,b):
        maps[axis] = {}
        others = [i for i in range(d) if i != axis]
        line(axis,[0]*d,1)
        for val in range(1,P[axis]):
            j = others[val-1] if val<=d-1 else next(i for i in others if i not in (a,b))
            maps[axis].setdefault(j,val)
            # Use a unique preimage of the other special direction.
            u = [0]*d
            u[axis] = val
            line(j,u,-1)
    u = [0]*d
    u[a],u[b] = maps[a][b],maps[b][a]
    line(next(i for i in range(d) if i not in (a,b)),u,1)
    assert x.flat[0] == 2 and abs(x.ravel()[1:]).max() == 1
    assert sum(s*int(x[idx].sum()) for _,idx,s in lines)-abs(x).sum()==2
    for j in range(d):
        z = [0]*d
        z[j] = slice(1,None)
        assert not x[tuple(z)].any()
    star = np.zeros_like(x)
    for _,idx,sign in lines[:P[a]]:
        star[idx] += sign
    assert int((star*x-abs(star)).sum())==1
    assert len(set(i for i,_,_ in lines[:P[a]]))==d
    print('Star length',P[a],'gap 1, lower bound',min(P))
    S = sums(x)
    assert all(abs(z).max() <= p for z,p in zip(S,P))
    g,delta = check(P,S,x)
    assert delta == 2
    for omit in range(d):
        z = np.ones(P,dtype=np.int64)
        for i in range(d):
            J = C[i]
            if i == omit:
                z *= J == 0
            else:
                val = maps[i][omit] if i in maps else 1
                z *= (J == 0).astype(np.int64)-(J == val)
        y = x-z
        assert abs(y).max() == 1
        assert all(np.array_equal(S[i],T) for i,T in enumerate(sums(y)) if i != omit)
        assert int((x*y).sum()) == int(abs(x).sum())
        if omit >= 2:
            assert int((g*z).sum()) == 2
    # The theorem works for every ordering of the axes.
    if d == 5 and P[0]==3:
        for order in permutations(range(5)):
            T = tuple(P[i] for i in order)
            XX = x.transpose(order)
            B = lift(T,[None,None]+sums(XX)[2:],(2,3,4))[2:]
            assert vmax(B)<=4 and (mixed(sum(B)) == mixed(XX)).all()
        print('Checked all 120 orderings of the five axes.')


if __name__ == '__main__':
    for P in [(3,5,7),(3,5,31),(3,5,7,11),(3,5,7,11,13),(5,7,11,13,17)]:
        S = [parent_line(P,i) for i in range(len(P))]
        check(P,S,crt(P,poly(P)))
    P = (3,5,31,929)
    X = crt(P,poly(P))
    assert abs(X).max() == 1
    print('Flat four-prime control (using direct line sums)')
    check(P,sums(X),X)
    print('Constructed arrays, not cyclotomic polynomials')
    for P in [(3,5,7),(3,5,7,11),(3,5,7,11,13),(5,7,11,13,17)]:
        sharp(P)
