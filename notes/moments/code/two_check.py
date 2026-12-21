"""Exercise the symbolic u=2 witnesses against independent truncated products."""
from itertools import combinations
from collections import Counter
from math import prod

def series(primes, size, inverse=False):
    a=[1]+[0]*(size-1)
    for i in range(5):
        for factors in combinations(primes,i):
            n=prod(factors)
            if n>=size:continue
            if (i%2==0) != inverse:
                for j in range(size-1,n-1,-1):a[j]-=a[j-n]
            else:
                for j in range(n,size):a[j]+=a[j-n]
    return a

def check(p,q,r,s):
    rho=q%p
    if rho==1:return
    a=series((p,q,r,s),q+1)
    g=series((p,q,r,s),3*q+2,True)
    def witness(name,k,x):
        z=sum(a[j]*g[x-2*j] for j in range(k+1))
        assert abs(z)>=2 and 2*k<=x,(p,q,r,s,name,k,x,z)
        return name
    if r<q+p:return witness('first overlap',0,r)
    if not rho%2:return witness('even', (q+p-rho)//2,q+p)
    x=2*q+p-rho
    if s<r+p and s<=x+1:return witness('second overlap',0,s)
    if not any(w<=x and (x-w)%(2*p)==1 for w in (r,s)):
        return witness('odd first',q,x)
    if not any(w<=x+1 and (x+1-w)%(2*p)==0 for w in (r,s)):
        return witness('odd second',q,x+1)
    if (x-r)%(2*p)==1:
        return witness('minus', (r+p-(rho-1))//2,r+p)
    if rho<p-2:
        return witness('plus', (r+p+1-(rho+2))//2,r+p+1)
    return witness('last',(q+r-s-p+2)//2,q+r)

if __name__=='__main__':
    def prime(n):
        return all(n%i for i in range(2,int(n**0.5)+1))
    primes=[n for n in range(3,142,2) if prime(n)]
    counts=Counter()
    for p,q,r,s in combinations(primes,4):
        if q%p==1:continue
        name=check(p,q,r,s)
        if not counts[name]: print(name,p,q,r,s)
        counts[name]+=1
    print(counts)
