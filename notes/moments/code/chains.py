"""Verify the symbolic chains using actual coefficients at both ends of columns."""
from collections import Counter
from two_check import series

def certificate(q,s):
    h=(q-2)//3
    J=q*s
    for i in [1,q+1,q+2,3*q+2]:
        yield 0,1,i,i-1
    for i in [q,4*q]:
        yield 0,q-2,i,i-q+2
    for start,count in [(0,2*h-1),(q-1,2*h)]:
        j=J+start
        for step in range(count):
            gap=1+step%2
            yield j,j+gap,gap,0
            j+=gap
    yield J+q-4,J+2*q-3,q+2,1
    yield J,J+q-1,4*q,3*q+1

def check(q,r,s):
    m=3*q*r
    assert q%3==2 and r>4*q and s%m==m-1
    pairs=list(certificate(q,s))
    a=series((3,q,r,s),q*s+(q+2)*r+4*q+1)
    g=series((3,q,r,s),4*q+1,True)
    left,right=Counter(),Counter()
    for j,l,i,b in pairs:
        assert j+i==l+b
        # Low pairs are first, high pairs checked from the column end.
        x=j+i
        events=[w for w in range(j,x+1) for _ in range(abs(a[w]*g[x-w]))]
        assert events[:2]==[j,l] and len(events)%2==0
        left.update([j,l])
        right.update([i,b])
    assert all(k%2==0 for k in [*left.values(),*right.values()])
    assert len(pairs)==4*((q-2)//3)+7
    for b in (0,1,2,q,q+1,q+2):
        J=q*s+b*r
        x=J+4*q
        tail=[a[j]*g[x-j] for j in range(J,x+1) if a[j]*g[x-j]]
        assert tail==([1,1,-1,-1] if b<q else [-1,-1,1,1])
        assert -sum(a[j]*g[x-j] for j in range(J+q,x+1))==(2 if b<q else -2)
    print(q,r,s,len(pairs))

if __name__=='__main__':
    def prime(n):
        return all(n%i for i in range(2,int(n**0.5)+1))
    for q in (5,11,17,23):
        r=4*q+1
        while not prime(r):r+=2
        m=3*q*r
        s=2*m-1
        while not prime(s):s+=2*m
        check(q,r,s)
