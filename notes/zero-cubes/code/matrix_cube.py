"""Exact checks of the matrix / cube note. Python 3.9+, standard library.
Run python3 matrix_cube.py without -O. Neither huge five-prime polynomial
nor its four-prime parents are stored. Finite checks only.
"""
from math import prod, gcd, isqrt
from itertools import product, combinations
from functools import lru_cache

@lru_cache(None)
def prime(n):
    return n > 1 and all(n%d for d in range(2,isqrt(n)+1))

def prime_in_class(res,mod,above):
    assert gcd(res,mod)==1
    v=above+1+(res-above-1)%mod
    while not prime(v):
        v+=mod
    return v

def polynomial(ps,degree,inv=False):
    """Truncated cyclotomic divisor product or its reciprocal series."""
    a=[1]+[0]*degree
    for j in range(len(ps)+1):
        for ss in combinations(ps,j):
            d=prod(ss)
            if (len(ps)-j+int(inv))%2:
                for k in range(d,degree+1): a[k]+=a[k-d]
            else:
                for k in range(degree,d-1,-1): a[k]-=a[k-d]
    return a

@lru_cache(None)
def base(p,q,r):
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    F=polynomial((p,q,r),D)
    H=polynomial((p,q,r),m-1,True)
    assert not any(H[m-D+1:])
    return F,H

def early(ps,s,t,n):
    """Independent extraction using n = e + I*t + J*s for n<s*t.
    For each e, the least possible I modulo s is the only candidate.
    """
    F,H=base(*ps)
    m=prod(ps)
    assert 0<=n<s*t
    inv=pow(t,-1,s)
    total=0
    for e,f in enumerate(F):
        if not f: continue
        I=((n-e)*inv)%s
        J=(n-e-I*t)//s
        if J>=0: total+=f*H[I%m]*H[J%m]
    return total

def parent_height(ps,u):
    """All columns of every prefix row occur when u>m."""
    F,H=base(*ps)
    m=prod(ps)
    assert u>m
    V=[0]*m
    peak=0
    support=[(k,g) for k,g in enumerate(H) if g]
    for i,f in enumerate(F):
        if f:
            for k,g in support:
                j=(k+i*u)%m
                V[j]+=f*g
                peak=max(peak,abs(V[j]))
    assert not any(V)
    return peak

corners=list(product(range(2),repeat=2))

def arrays(ps,s,t,X,Y,low,constant):
    m=prod(ps);M=m*s
    assert all(prime(w) for w in (*ps,s,t))
    assert max(X+Y)<t and min(X+Y)>=0 and t>s
    assert X[0]+X[3]==X[1]+X[2] and len(set(X))==4
    assert len(set(i-j for i,j in zip(X,Y)))==1
    assert (t+Y[0]-X[0])%M==0
    U=X+[t+w for w in Y]
    assert len(set(U))==8
    values=[early(ps,s,t,n) for n in U]
    assert values==low+[a-constant for a in low],(ps,s,t,X,Y,values)
    assert max(values)-min(values)==3
    for h in [1,2,4]:
        assert len({values[i+h]-values[i] for i in range(8) if i&h==0})==1
        for mask in [0,h]:
            side=[a for i,a in enumerate(values) if (i&h)==mask]
            assert max(side)-min(side)==2
    return U,values

def both_flat(p,q,r,s,x,y,b,show=False,parents=False):
    ps=(p,q,r);m=prod(ps);M=m*s
    g=(p-1)*(q-1);D=g*(r-1);E=m-D
    z=1 if r%(p*q)==1 else -1
    assert (r-z)%(p*q)==0 and q%p==p-1 and (s-x)%m==0
    assert 2<=b<=p-3
    d=q*(r-z);T=(p-1)*(r-z)
    R=y*(x*(q+b+1)*s-(q+b))
    t=prime_in_class(R,M,D+s*E)
    assert (t-y)%m==0 and t%M not in (1,M-1)
    def layer(h):
        L=b*q+b+1 if not h else (b-1)*q
        A=[]
        for i,j in corners:
            e=(1-z)//2*(p+q-1)+h*z*(q+b)+i*d
            u=q*r+(1-z)//2*g+z*L-i*d+j*T
            if x<0: u=E-u
            if y!=z: e,u=D-e,E-u
            A.append(e+u*s)
        return A
    X,Y=layer(0),layer(1)
    assert X[0]-Y[0]==R
    result=arrays(ps,s,t,X,Y,[x*y,0,0,-x*y],x*y)
    if show:
        n=result[0][-1]
        F,H=base(*ps)
        terms=[]
        for I in range(n//t+1):
            J,e=divmod(n-I*t,s)
            if e<len(F) and F[e]*H[I%m]*H[J%m]:
                terms.append((e,I,J,F[e]*H[I%m]*H[J%m]))
        assert terms==[(3610,0,39935,1),(3631,1,3667,1)]
        print('Contributing terms at',n,'(e,I,J,weight)',terms)
    if parents:
        assert parent_height(ps,s)==parent_height(ps,t)==1
    if show: print('Both parents flat:',(*ps,s,t), 'indices then coefficients:',*result)
    return 1

def all_pairs(p,q,r,s,a,c):
    ps=(p,q,r);m=prod(ps);M=m*s;D=(p-1)*(q-1)*(r-1)
    z=1 if r%(p*q)==1 else -1
    assert (r-z)%(p*q)==0 and s>D and 1<=a<=p-2 and 1<=c<=p-1
    assert (q+c)%p
    eps=int(q==2*p-1)
    L=q*r; l=a*r+p+eps; d=q*(r-z)
    R=(L-l)*s-d
    if gcd(R,M)!=1:return 0
    t=prime_in_class(R,M,D+(m-D)*s)
    X=[];Y=[]
    for i,j in corners:
        e=(1-z)//2*(p+q-1)+i*z*(q+c)
        X.append(e+(L+(i-j)*(r-p))*s)
        Y.append(e+d+(l+(i-j)*(r-p))*s)
    arrays(ps,s,t,X,Y,[-z,0,0,z],z*(-1)**eps)
    return 1

def smaller(p,q,r):
    F,H=base(p,q,r)
    v=q-p if q>2*p else p+1
    assert [F[i*p+j*v] for i,j in corners]==[1,0,0,-1]
    assert [H[2*i+(p-1)*j] for i,j in corners]==[1,0,0,-1]

def test_means():
    from fractions import Fraction
    for d,bound in [(2,2),(3,3),(4,3),(5,Fraction(15,4))]:
        points=list(product([-1,1], repeat=d))
        majority={w:(sum(w)>0)-(sum(w)<0) for w in points}
        mu=[Fraction(sum(majority[w]*w[i] for w in points),2**(d-1)) for i in range(d)]
        assert sum(map(abs,mu))==bound
        if d==3: assert mu==[1,1,1]
    points=list(product([-1,1],repeat=3))
    for values in product((-1,0,1),repeat=8):
        jumps=[sum(v*w[i] for w,v in zip(points,values)) for i in range(3)]
        total=sum(map(abs,jumps))
        assert total+values.count(0)<=12  # multiply the inequality by 4
        if total==12:
            sign=[1 if u>=0 else -1 for u in jumps]
            assert all(v*sum(a*b for a,b in zip(sign,w))>0 for w,v in zip(points,values))
    print('Three-axis zero bound: all 6561 flat arrays checked')
    for a,b,c,d in product(range(-2,3),repeat=4):
        assert abs(b-a+d-c)+abs(c-a+d-b)==2*max(abs(d-a),abs(b-c))

def test_windows():
    for ps in [(5,7,11),(5,19,191),(5,7,11,13),(5,7,11,13,17),(3,5,31,929)]:
        t=ps[-1];M=prod(ps[:-1]);D=prod(p-1 for p in ps[:-1]);N=M*t
        F=polynomial(ps,N-1)
        for v in ps[:-1]:
            B=M//v;C=M-D-B
            residues=sorted((i*B)%t for i in range(v))
            gap=max(y-x for x,y in zip(residues,residues[1:]+[residues[0]+t]))
            if t-gap<=C:continue
            for n,val in enumerate(F):
                if abs(val)<2: continue
                shifts=[n+i*B for i in range(v) if (n+i*B)%t>C]
                assert shifts
                row=[F[z] if 0<=z<N else 0 for z in (shifts[0]-i*B for i in range(v))]
                assert sum(row)==0 and max(row)-min(row)>2
            span=max(max(F[i::B])-min(F[i::B]) for i in range(B))
            height=max(map(abs,F))
            assert span>=height+(height+v-2)//(v-1)
            assert (height==1)==(span<=2)

# Distinct-subset-sum examples for actual three-, four- and five-dimensional cubes.
def check_full_cubes():
    for ps,origin,steps,sign in [
        ((571,631,691),540,(61,62,64),-1),
        ((227,233,239,7039),4*227,tuple((2**i)*227+12 for i in range(4)),1),
        ((571,631,691,751,811),540,(61,62,64,68,76),-1)]:
        assert all(prime(v) for v in ps)
        F=polynomial(ps,origin+sum(steps))
        values={origin+sum(sub):1+len(sub)*sign for k in range(len(ps)+1)
                for sub in combinations(steps,k)}
        assert len(values)==2**len(ps)
        assert all(F[x]==v for x,v in values.items())
        print(ps,len(values),'distinct vertices. Width',max(values.values())-min(values.values()))

def unaligned(p,q,r,s,h):
    ps=(p,q,r)
    k=(-pow(q,-1,p))%p
    eps=int(q%p==1)
    assert r>max(p+q+eps,min(k*q+1,(p-k)*q))
    m=prod(ps);D=prod(v-1 for v in ps); M=m*s
    assert s>D and 0<abs(h)<p
    j=q if k==1 else 0 if r>k*q+1 else p-1
    a=j*r+k*q+1-p
    b=q+eps
    R=(a-b)*s+h
    if gcd(R,M)!=1: return 0
    t=prime_in_class(R,M,D+(m-D)*s)
    L=[0,p,-q,p-q]
    X=[max(h,0)+s*(a+i) for i in L]
    Y=[max(-h,0)+s*(b+i) for i in L]
    z=1-2*(j==q)
    arrays(ps,s,t,X,Y,[z,0,0,-z],(-1)**eps)
    return 1

def extra_checks():
    count=0
    for p,q in [(5,7),(5,11),(5,19),(7,11),(7,17),(7,19),(11,13)]:
        k=(-pow(q,-1,p))%p
        eps=int(q%p==1)
        cutoff=max(p+q+eps,min(k*q+1,(p-k)*q))
        r=prime_in_class(1,2,cutoff)
        s=prime_in_class(1,2,(p-1)*(q-1)*(r-1))
        subtotal=sum(unaligned(p,q,r,s,h) for h in range(1-p,p) if h)
        assert subtotal>=2*(p-1)-5
        count+=subtotal
    print('Family C cubes:',count)

def count_classes(p,q,r,s):
    """Enumerate the guaranteed batch of classes from the last page."""
    ps=(p,q,r); m=prod(ps); M=m*s
    g=(p-1)*(q-1); D=g*(r-1)
    assert all(prime(i) for i in (p,q,r,s)) and r>g and s>D
    alpha=pow(p,-1,q); beta=pow(q,-1,p)
    k=p-beta
    assert alpha*p==k*q+1
    J=q if k==1 else 0 if r>k*q+1 else p-1
    a=J*r+k*q+1-p
    K=(alpha-1)*(beta-1)+(q-alpha-1)*(p-beta-1)
    L=(r-p)//(p*q)
    F,H=base(p,q,r)
    C=[*range(p),*range(q,q+p)]
    offsets=[0,p,-q,p-q]
    first=[H[a+i] for i in offsets]
    assert first[1:3]==[0,0] and first[0]==-first[3] and abs(first[0])==1
    residues=set()
    for sign,A,B in [(0,alpha,beta),(1,q-alpha,p-beta)]:
        for i,j,u in product(range(A-1),range(1,B),C):
            b=u*r+sign+i*p+j*q
            assert [H[b+v] for v in offsets]==[(-1)**(sign+(u>=q))]*4
            for l in range(-L,L+1):
                for h in range(1-p,p):
                    if not h: continue
                    e=max(l,0)*p*q+max(h,0)
                    f=max(-l,0)*p*q+max(-h,0)
                    assert F[e]==F[f]==1
                    residue=((a-b)*s+e-f)%M
                    if gcd(residue,M)==1:
                        assert residue not in residues
                        residues.add(residue)
    bound=2*p*K*(2*L+1)*(2*p-7)
    assert len(residues)>=bound
    print('Class count',(*ps,s),'bound',bound,'actual units',len(residues))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    countA=countB=0
    for p,q in [(5,7),(5,11),(5,19),(7,13),(7,17)]:
        for z in (-1,1):
            r=prime_in_class(z,p*q,q)
            smaller(p,q,r)
            for x in (-1,1):
                s=prime_in_class(x,p*q*r,r)
                if q%p==p-1:
                    for y in (-1,1):
                        for b in range(2,p-2):
                            shown=(p,q,z,x,y,b)==(5,19,1,-1,1,2)
                            countB+=both_flat(p,q,r,s,x,y,b,shown,shown)
                # c changes the cube, but not the prime class.
                s0=prime_in_class(1,2,(p-1)*(q-1)*(r-1))
                for a in range(1,p-1):
                    c=next(c for c in range(1,p) if (q+c)%p!=0)
                    countA+=all_pairs(p,q,r,s,a,c)
                    if x==1:countA+=all_pairs(p,q,r,s0,a,c)
    print('Family A cubes:',countA,'Family B cubes:',countB)
    extra_checks()
    for p,q,r in [(5,7,29),(5,11,41),(5,19,191),(7,13,73),(7,17,101)]:
        s=108869 if r==191 else prime_in_class(1,2,(p-1)*(q-1)*(r-1))
        count_classes(p,q,r,s)
    check_full_cubes()
    test_means()
    test_windows()
    print('Checks passed')

