"""Exact, standalone check for the ten-partition note.
Run python3 ten.py for the full residue class (standard library).
Add --direct for an independent check mod 256 at t=15017 (NumPy).
Use Python 3.9 or later with assertions enabled.
"""
assert __debug__
from itertools import combinations,product
from math import prod,isqrt
P=(5,7,11,13)
M=prod(P)
D=prod(a-1 for a in P)
# h_i = d_i*t for the first four, h_5=338(t-2)
steps=(1001,1430,910,385,338)
V=range(5)
E=list(combinations(V,2))
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def cyclo(P):
    # Exact divisor product, truncated after phi(M).
    D=prod(a-1 for a in P)
    A=[1]+[0]*D
    for sel in product([0,1],repeat=len(P)):
        d=prod(a for a,b in zip(P,sel) if b)
        if (len(P)-sum(sel))%2:
            for j in range(d,D+1):A[j]+=A[j-d]
        else:
            for j in range(D,d-1,-1):A[j]-=A[j-d]
    return A
def reciprocal(A):
    H=[1]
    for n in range(1,M-D+1):
        H.append(-sum(A[i]*H[n-i] for i in range(1,min(n,D)+1)))
    return H+[0]*(D-1)
def row(A,H,S):
    j=25+sum(steps[i] for i in S)
    x=2774-676*(4 in S)
    assert 0<=j<D and 0<=x<M
    return sum(A[i]*H[(x+2*(j-i))%M] for i in range(j+1))
def local(C,U):
    for y in product([0,1,-1],repeat=len(U)):
        x=dict(zip(U,y))
        if all(abs(C[i,j]+x[i]+x[j])<=1 for i,j in combinations(U,2)):return y
    return None
def check():
    A=cyclo(P)
    H=reciprocal(A)
    f=row(A,H,())
    g=[row(A,H,[i]) for i in V]
    z={e:row(A,H,e) for e in E}
    C={(i,j):f-g[i]-g[j]+z[i,j] for i,j in E}
    print('center, singles, doubles:',f,g,list(z.values()))
    print('pair scores:',list(C.values()))
    assert f==0 and g==[0,-1,0,0,0]
    assert list(C.values())==[1,-1,1,1,1,2,-1,0,1,-1]
    def c(i,j):return C[tuple(sorted((i,j)))]
    four=[]
    five=[]
    for U in combinations(V,4):
        sol=local(C,U)
        print('four vertices (1-based)',[i+1 for i in U],sol)
        assert sol is not None
        i,j,k,l=U
        a,b,d=c(i,j)+c(k,l),c(i,k)+c(j,l),c(i,l)+c(j,k)
        four.extend([a-b,a-d,b-d])
    for i in V:
        j,k,l,m=[v for v in V if v!=i]
        def tri(a,b):return c(i,a)+c(i,b)-c(a,b)
        five.extend([tri(j,k)-tri(l,m),tri(j,l)-tri(k,m),tri(j,m)-tri(k,l)])
    print('15 comparisons on four vertices',four)
    print('15 comparisons on five vertices',five)
    assert max(map(abs,four))<=4 and max(map(abs,five))==7
    assert c(4,0)+c(4,2)-c(0,2)-c(4,1)-c(4,3)+c(1,3)==7
    assert local(C,V) is None
    # Exhaust all choices of six edges, and all choices of five, at center zero.
    solutions=[{(i,j) for i,j in E if abs(C[i,j]+y[i]+y[j])<=1}
               for y in product([-1,0,1],repeat=5)]
    def failures(k):
        return [S for S in combinations(E,k) if not any(set(S)<=sol for sol in solutions)]
    assert failures(5)==[]
    assert failures(6)==[((0,2),(0,4),(1,3),(1,4),(2,4),(3,4))]
    print("all 252 five-edge sets fit, exactly one of 210 six-edge sets fails")
    for y in [(-1,-1,-1,0,1),(0,0,0,0,0),(0,-1,0,0,0),
              (-1,-1,1,0,1),(0,0,0,-1,0),(1,0,-1,-1,1)]:
        print("single shifts",y,"failures (1-based)",
              [(i+1,j+1) for i,j in E if abs(C[i,j]+y[i]+y[j])>1])
    return f,g,z

def direct(f,g,z):
    # Independent full divisor-product expansion mod 256, without the row formula.
    import numpy as np
    t=15017
    assert prime(t) and t%M==2
    Q=P+(t,)
    d=D*(t-1)
    v=np.zeros(d+1,dtype=np.uint8)
    v[0]=1
    for sel in product([0,1],repeat=len(Q)):
        a=prod(r for r,b in zip(Q,sel) if b)
        if a>d: continue
        if (len(Q)-sum(sel))%2:
            if a<=1000000:
                w=(len(v)//a)*a
                block=v[:w].reshape(-1,a)
                np.cumsum(block,axis=0,out=block,dtype=np.uint8)
                v[w:]+=v[w-a:len(v)-a]
            else:
                for b in range(a,len(v),a):
                    v[b:b+a]+=v[b-a:min(b,len(v)-a)]
        else:
            v[a:]-=v[:-a]
    n=25*t+2774
    h=[t*x for x in steps[:4]]+[338*(t-2)]
    for S,val in [((),f)]+[((i,),g[i]) for i in V]+list(z.items()):
        pos=n+sum(h[i] for i in S)
        assert int(v[pos])==val%256
    print('direct expansion mod 256 passed, degree',d,'witness',n+h[1]+h[4],int(v[n+h[1]+h[4]]))
if __name__=='__main__':
    import sys
    answer=check()
    if '--direct' in sys.argv:direct(*answer)
