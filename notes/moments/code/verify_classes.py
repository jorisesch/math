"""Check the output of allclasses.cpp from stdin via the 465-base identities."""
from math import gcd
from sys import stdin
from moments_check import cyclotomic, inverse_period

m,s=465,929
M=m*s
A=cyclotomic(m)
h=inverse_period(m)
d=(len(A)-1)*(s-1)
assert (len(A),d)==(241,222720)
def a(k):
    return sum(A[b]*h[(k-b*s)%m] for b in range(min(k//s,len(A)-1)+1))
def g(z):
    i,j=divmod(z%M,s)
    return h[i]*A[j] if j<len(A) else 0
prefix=[a(k) for k in range(4650)]
count=0
largest=0
short=0
for u in range(1,M):
    if gcd(u,M)!=1:continue
    v,k,c,b=map(int,next(stdin).split())
    assert v==u and 0<=k<=4649 and 0<=c<(M if u<=s else u)
    assert abs(b)>=2 and b==sum(prefix[k-j]*g(c+j*u) for j in range(k+1))
    count+=1
    largest=max(largest,k)
    short+=k<=100
assert count==d and not stdin.read().strip()
print(count,largest,short)
