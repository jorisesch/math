"""Reproduce the four-versus-five comparison. Run with Python 3.9+ and NumPy.
The small classification checks do not use prime samples. Each is over all
integer score patterns after removing the additive vertex terms.
"""
from itertools import combinations, product
from collections import Counter
from math import prod, isqrt
from ten import cyclo, row, reciprocal, P as five_base
assert __debug__

def edge(table,i,j):
    return table[min(i,j), max(i,j)]

def quartet(table,vertices):
    a,b,c,d = vertices
    sums = (table[a,b]+table[c,d],table[a,c]+table[b,d],table[a,d]+table[b,c])
    return max(sums)-min(sums),len(set(sums))<3,sums

def five_test(table):
    wl = [quartet(table,Q) for Q in combinations(range(5),4)]
    v = tuple(sorted(w for w,_,_ in wl))
    if v[-1]>4:
        return v,False,None
    first = v[2]==4 and v[0]!=v[1] and v[1]>2
    second = v==(1,3,3,4,4) and all(t for w,t,_ in wl if w==4)
    # Separately compute every two-triangle test.
    failures=[]
    for i in range(5):
        a,b,c,d=[vtx for vtx in range(5) if vtx!=i]
        def T(x,y):
            return edge(table,i,x)+edge(table,i,y)-edge(table,x,y)
        for j,k,l,h in [(a,b,c,d),(a,c,b,d),(a,d,b,c)]:
            size=abs(T(j,k)-T(l,h))
            if size>6: failures.append(size)
    assert (first or second)==bool(failures)
    assert len(failures)<=1
    return v,True,tuple(failures)

def exhaustive():
    # Subtract vertex potentials to set the four edges incident to vertex 4
    # and edge (0,1) equal to zero. The remaining scores are still integral.
    # The edges meeting (0,1) on the other four vertices lie in [-4,4].
    # The opposite edge differs from each of those four by at most four.
    counts=Counter()
    for y in product(range(-4,5),repeat=4):
        for z in range(max(y)-4,min(y)+5):
            table=dict(zip(combinations(range(4),2),[0,*y,z]))
            table.update({(i,4):0 for i in range(4)})
            widths,passes,failed=five_test(table)
            if passes: counts[widths,failed]+=1
    print("Normalized integer tables passing every individual quartet:",sum(counts.values()))
    print("Tables failing a two-triangle test:",sum(n for (v,f),n in counts.items() if f))
    print("Widths, failed magnitudes, number of tables:")
    for (v,f),n in sorted(counts.items()):
        if f or v==(1,3,3,4,4): print(v,f,n)
    assert sum(counts.values())==9975
    assert sum(n for (v,f),n in counts.items() if f)==510
    # Independent check on all 3^10 flat local double-shift patterns.
    shapes=set()
    for values in product([-1,0,1],repeat=10):
        table=dict(zip(combinations(range(5),2),values))
        widths,passes,failed=five_test(table)
        assert passes and not failed
        shapes.add(widths)
    print("Flat local double-shift patterns:",3**10,"distinct width lists:",len(shapes))

def flat_family():
    import numpy as np
    p,q,r=5,19,191
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    # P=Phi_pq, a=Phi_m=P(X^r)/P(X), H=(1-X^m)/Phi_m.
    P=np.array(cyclo((p,q)),dtype=np.int64)
    C=np.zeros(p*q,dtype=np.int64)
    C[:p]=1
    C[q:q+p]=-1
    H=np.zeros(m,dtype=np.int64)
    a=np.zeros(D+1,dtype=np.int64)
    for i in np.flatnonzero(C):
        H[i*r:i*r+len(P)]+=C[i]*P
    for i in np.flatnonzero(P):
        if i*r>D: break
        a[i*r:]+=P[i]*np.resize(C,len(a)-i*r)
    assert np.array_equal(a,cyclo((p,q,r)))
    # R_j(x)=sum_{i<=j} a_i H(x-j+i), for s=-1 mod m.
    R=np.zeros(m,dtype=np.int64)
    for j in range(D+1):
        R=np.roll(R,1)+a[j]*H
        assert np.max(abs(R))<=1
    assert not R.any()
    def f(subset):
        j=4704+sum((3629,3820,4370,386)[i] for i in subset)
        x=29+386*(3 in subset)
        return sum(int(a[i])*int(H[(x-j+i)%m]) for i in range(j+1))
    table={(i,j):f(())-f([i])-f([j])+f([i,j]) for i,j in combinations(range(4),2)}
    print("Flat base",m,"all primes s = -1 mod m. Pair scores",list(table.values()))
    print("Quartic width, tie, sums:",quartet(table,range(4)))
    assert quartet(table,range(4))==(4,False,(2,-2,0))
    assert (108869+1)%m==0
    assert all(108869%j!=0 for j in range(2,isqrt(108869)+1))

def five_example():
    A=cyclo(five_base)
    H=reciprocal(A)
    f=lambda S:row(A,H,S)
    table={(i,j):f([])-f([i])-f([j])+f([i,j]) for i,j in combinations(range(5),2)}
    print("Five-prime example, pair scores:",list(table.values()))
    for i in range(5):
        print("Omit",("5","7","11","13","t")[i],quartet(table,[v for v in range(5) if v!=i]))
    assert five_test(table)==((1,3,4,4,4),True,(7,))

if __name__=="__main__":
    flat_family()
    five_example()
    exhaustive()
