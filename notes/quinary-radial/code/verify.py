"""Exact finite checks for joint.tex. Python 3.9+, no dependencies.
No primality assumption on the four nonzero residue classes is needed.
"""
from fractions import Fraction as F
from itertools import combinations, product, combinations_with_replacement
from math import prod, gcd
EDGES=list(combinations(range(4),2))
MATCHES=((0,5),(1,4),(2,3))

def least(n,p):
    return abs((n+p//2)%p-p//2)

def joint(V,a,p):
    # Equivalent to multiplying the normalized distances, including the empty factor.
    return F(p*p*prod(least(a*x,p) for x in V),
             least(a,p)*prod(least(a*V[i]*V[j],p) for i,j in EDGES))

def match_sums(V,p):
    answers=[F(0)]*3
    for a in range(1,p):
        num=prod(least(a*x,p) for x in V)
        den=[least(a*V[i]*V[j],p) for i,j in EDGES]
        for l,(i,j) in enumerate(MATCHES):
            answers[l]+=F(num,p**2*least(a,p)*den[i]*den[j])**2
    return answers

def triple(T,p):
    return sum(F(p*p,prod(least(a*t,p) for t in T))**2 for a in range(1,p))

def jump(p,U,W,R,a):
    # alpha*u = +/- beta*w (mod p)
    H=max(max(pair) for pair in R)
    assert all((x*u-y*w)%p==0 or (x*u+y*w)%p==0
               for u,w,(x,y) in zip(U,W,R))
    b=a
    used=set()
    while True:
        vals=[F(least(b*u,p),least(b*w,p)) for u,w in zip(U,W)]
        assert all(vals[i]*H>=1 for i in used)
        bad=[j for j in range(4) if j not in used and vals[j]*H**(4-len(used))<1]
        if not bad: break
        j=bad[0]
        b=(b*R[j][1])%p
        used.add(j)
    assert prod(vals)*H**(16-3*len(used))>=1
    return b,len(used)

def fractional(p,b,d,T):
    u=b*pow(d,-1,p)%p
    V=[u]+list(T)
    W=[1]+[u*v%p for v in T]
    R=[(d,b)]+[(b,d)]*3
    rest=[x*y%p for x,y in combinations(T,2)]
    H=max(b,d)
    pre=[0]*p
    jumps=0
    for a in range(1,p):
        aa,n=jump(p,V,W,R,a)
        pre[aa]+=1
        jumps=max(n,jumps)
        rhs=F(p*p,prod(least(a*z,p) for z in rest))
        assert joint(V,aa,p)*H**16>=rhs
    assert max(pre)<=16
    return jumps

def paired(p,x,y,C):
    b,c,d,e=C
    H=max(C)
    V=(b*x,c*x,d*y,e*y)
    X=pow(x,-1,p)
    Y=pow(y,-1,p)
    m=min(least(d*X,p),least(e*X,p))*min(least(b*Y,p),least(c*Y,p))
    first=joint(V,X*Y,p)
    assert first*(4*H**10)>=m
    if 4*H**2*m**2<=p:
        second=joint(V,m*m,p)
        assert second*H**16*m**2>=p*p
        answer=second
        case=1
    else:
        answer=first
        case=0
    assert (answer*8*H**14)**2>=p
    return case

def run():
    print("Exact sums for the sign family, in order p, sum over 3 matchings, joint sum (rounded for display)")
    for p in (17,101,503,1009,5003):
        V=(1,2,3,7)
        sums=match_sums(V,p)
        assert sum(sums)<1
        total=sum(joint(V,a,p)**2 for a in range(1,p))
        assert total==triple((6,14,21),p)
        print(p,format(float(sum(sums)),'.5g'),format(float(total),'.5g'))
    n=0
    for p in (3,5,7,11,13,17,19):
        D=(p-1).bit_length()-1
        for T in combinations_with_replacement(range(1,p//2+1),3):
            J=triple(T,p)
            assert J>=F(27,64)*F((D+1)*(D+2),2)*F(4**D,p*p)
            n+=1
    print('Checked the dyadic estimate on',n,'triples, including repeats.')
    n=0
    most=0
    for p in (7,11,17,29):
        for b,d in product(range(1,5),repeat=2):
            if gcd(b,d)!=1: continue
            for T in ((2,3,4),(1,1,1),(1,3,p-1),(1,p//2,2)):
                most=max(most,fractional(p,b,d,T))
                n+=p-1
    most=max(most,fractional(1009,2,3,(1,2,3)))
    n+=1008
    print('Checked the change of frequency at',n,'inputs. Max jumps there',most)
    # Force all four corrections in sequence in the general matching lemma.
    p=1000003
    U=[pow(3,-i,p) for i in range(4)]
    W=[2*u*pow(3,-1,p)%p for u in U]
    _,n=jump(p,U,W,[(2,3)]*4,1)
    assert n==4
    print('Constructed four-step test passed.')
    counts=[0,0]
    for p in (7,13,23,43,101):
        for x,y in product(range(1,p//2+1),repeat=2):
            for C in ((1,1,1,1),(1,2,1,3),(2,3,3,4),(3,5,2,5)):
                counts[paired(p,x,y,C)]+=1
    print("Two-pair checks, first and second branches",counts)
    # The fifth roots example uses no sign as an input residue.
    for p in (11,31,41,101,151,211):
        V=[x for x in range(2,p) if pow(x,5,p)==1]
        assert len(V)==4 and joint(V,1,p)==p*p
    print("Fifth root identity passed at six primes.")
if __name__=='__main__':
    run()
