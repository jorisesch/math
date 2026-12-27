"""Finite checks for the reciprocal array construction. Python 3.10+, standard library.
All indices use ordinary integers. No array of length N is formed.
"""
from collections import Counter
from itertools import product
from math import prod, isqrt

P = (257, 263, 269, 271, 281)
t = P[-1]
N = prod(P)
D = prod(v-1 for v in P)
d = D//2
L = prod(P[:3])//200
K = t//16-1
assert all(all(v%i for i in range(2,isqrt(v)+1)) for v in P)


def clean(a):
    return {j:w for j,w in a.items() if w}


def mirror(a):
    return {D-j:w for j,w in a.items()}


def star(c):
    # All lines are reduced modulo N before the mask is applied.
    a = Counter()
    steps = [j for j in range(-(t//2), t//2+1) if j]
    labels = {j:P[k%4] for k,j in enumerate(steps)}
    for j in [0]+steps:
        n = c+j*(N//t)
        a[n%N] += 1
        if j:
            v = labels[j]
            for k in range(v):
                a[(n+k*(N//v))%N] -= 1
    g = {j:w for j,w in clean(a).items() if j<=D}
    return g,labels


def make(e, prefix=True):
    c = d-e
    assert 0<e<=N//8 and all(e%v for v in P)
    g,labels = star(c)
    x = Counter(g)
    x[c] += 1
    assert x.keys().isdisjoint(mirror(x))
    x.update(mirror(x))
    if prefix:
        # Any ternary prefix with constant term 1 works. Here take p ones
        # followed by zeros. This is synthetic data, not a cyclotomic expansion.
        assert all(L<=j<=D-L for j in x)
        for j in range(P[0]):
            x[j] = x[D-j] = 1
        x[d] = 1
        for b in (0,1):
            need = (1-b)-sum(w for j,w in x.items() if j%2==b)
            assert need%2==0
            z = L+(b-L)%2
            for _ in range(abs(need)//2):
                while z in x:
                    z += 2
                assert z<=N//32
                x[z] = x[D-z] = 1 if need>0 else -1
                z += 2
        assert sum(x.values()) == sum((-1 if j%2 else 1)*w for j,w in x.items()) == 1
    assert g[c]==1 and all(x[j]==-1 for j in g if j!=c)
    assert sum(w*x[j]-abs(w) for j,w in g.items())==1
    assert x==mirror(x) and max(map(abs,x.values()))==2
    assert {j for j,w in x.items() if abs(w)>1}=={c,D-c}
    return x,c,labels


def line_delta(a,v):
    out = Counter()
    for n,w in a.items():
        out[n%(N//v)] += w
    return clean(out)


def move(x,c,labels,h,asked):
    other = [v for v in P[:-1] if v!=h]
    forbidden = {j%t for i in asked for j in (i,D-i)}|{(D-c)%t}
    choices = [j for j in labels if abs(j)<=t//4 and (c+j*(N//t))%t not in forbidden]
    u = next(j for j in choices if labels[j]==h)
    w = next(j for j in choices if labels[j]!=h)
    step = {v:next(j*(N//v) for j in (2,4) if (2*c+j*(N//v)-D)%v) for v in P[:-1]}
    a = Counter()
    for bits in product((0,1),repeat=3):
        n = c+sum(step[v]*b for v,b in zip(other,bits))
        sign = (-1)**sum(bits)
        a[n] -= sign
        a[n+u*(N//t)] += sign
        a[n+step[h]] += sign
        a[n+step[h]+w*(N//t)] -= sign
    assert len(a)==32 and a.keys().isdisjoint(mirror(a))
    a.update(mirror(a))
    assert a==mirror(a) and all(L<=j<=D-L for j in a)
    assert a[c]==a[D-c]==-1
    assert all(abs(x.get(j,0)+z)<=1 for j,z in a.items())
    assert sum(a.values())==sum((-1 if j%2 else 1)*z for j,z in a.items())==0
    for v in P:
        diff = line_delta(a,v)
        if v==h:
            assert set(diff).isdisjoint(asked)
        else:
            assert not diff
    return len(line_delta(a,h))


if __name__ == '__main__':
    print('P, N, D, L, K =',P,N,D,L,K)
    for prefix in (False,True):
        # Select an offset without testing every full array.
        from itertools import combinations
        e = 1
        if prefix:
            while (any(e%v==0 for v in P) or any((d+sgn*e)%prod(J)<L
                  for sgn in (-1,1) for J in combinations(P,3))):
                e += 1
        x,c,labels = make(e,prefix)
        print('prefix, e, support, dual gap =',prefix,e,len(x),1)
        for h in P[:-1]:
            target = [(c+j*(N//t))%(N//h) for j in labels if labels[j]==h and abs(j)<=t//4]
            sizes = set()
            for i in range(len(target)):
                chosen = (target+target)[i:i+K]
                sizes.add(move(x,c,labels,h,chosen))
            print('omitted',h,'tests',len(target),'extra lines',K,
                  'changed h sums',sorted(sizes))
