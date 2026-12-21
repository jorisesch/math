"""Check symbolic witnesses using integer polynomial products and exact cell sums."""
from itertools import combinations,product
from sympy import primerange
from cells import base,coeff
from table import from_signature
import numpy as np

def witness(p,q,r):
    rho=q%p
    if rho<p-1:return rho,rho,q,2
    if p>=5:return 1,1,q+1,2
    if r<2*q:return (0,0,r,2) if r%3==2 else (q,1,r,2)
    if r<3*q:return (q,q,r,2) if r%3==1 else (q,1,r+1,2)
    return q+1,q,3*q,-2

def poly(n,plus,minus):
    w=np.zeros(n,dtype=np.int64);w[0]=1
    for k in plus:w[k:]-=w[:-k]
    for k in minus:
        while k<n:
            w[k:]+=w[:-k]
            k*=2
    return w

def test(p,q,r):
    i,j,n,ans=witness(p,q,r)
    num=[p,q,r];den=[1,p*q,p*r,q*r]
    a=poly(max(i,j)+1,num,den)
    h=poly(n+1,den,num)
    c=np.convolve(a[:i+1],a[:j+1])
    assert np.convolve(h,c)[n]==ans,(p,q,r)

def evaluate(m,state,I,J,K,P,Q):
    x,y,rows,_,_=state
    a,h=map(np.array,base(m))
    z=np.arange(K+2)
    total=0
    for index,(R,L,b) in enumerate(rows):
        u=z[int(index>P):]
        v=z-int(index>Q)
        if len(u)==0:continue
        row=np.convolve(h[(I-R+u*x)%m],h[(J+L+v*y)%m])
        lim=K-int(index>P)+int(index>Q)
        if lim>=0:total+=a[b]*(row[lim::-1]@a[:lim+1])
    return total

def cellcheck(p,q,r):
    m=p*q*r;D=len(base(m)[0])-1
    i,j,n,ans=witness(p,q,r)
    for x,y,rev,case in product([1,-1],[1,-1],[False,True],['R','L']):
        sig=-1 if rev else 1
        v=(x+y if case=='R' else x) if rev else (y if case=='R' else 0)
        key=(x%m,y%m,v%m,*((D-1,D,1,1) if rev else (0,1,1,D)),m,m,m,m)
        state=from_signature(m,key)
        f,g=(sig*y,x) if case=='R' else (sig*x,y)
        l=i if f==1 else D-i-1
        k=j if g==1 else D-j-1
        neg=(f<0)+(g<0)
        target=(n-neg*D)%m
        rank=sum(a!=0 for a in base(m)[0][:l+1])-1
        end=len(state[2])-1
        if case=='R':
            I,J,K,P,Q=target-k*x,y,k-1,end,rank
            value=-ans*(-1)**neg
        else:
            I,J,K,P,Q=0,target-k*y,k,rank,end
            value=ans*(-1)**neg
        # In reflected coordinates n_actual = D + I*t + J*s + K*s*t.
        # Undo the common point shift relative to the original e=0 cut.
        if rev:
            # R'_e = R_(D-e)-R_D for e<D, R'_D=s-R_D.
            # L'_e = L_(D-e)-L_D for e<D, L'_D=t-L_D.
            R,L,_=state[2][1]
            I+=R;J-=L
            if P==end:I-=x;K+=1;P=0
            else:P+=1
            if Q==end:J+=y;K-=1;Q=0
            else:Q+=1
        result=evaluate(m,state,I%m,J%m,K,P,Q)
        assert result==value,(p,q,r,x,y,rev,case,result,value)

if __name__=='__main__':
    triples=list(combinations(primerange(3,100),3))
    for triple in triples:test(*triple)
    print('Polynomial witnesses',len(triples),flush=True)
    for triple in [(3,5,7),(3,5,11),(3,5,13),(3,5,17),(3,7,11),(3,11,17),(5,7,11),(5,19,23)]:
        cellcheck(*triple)
        print('16 cell checks',triple,flush=True)
