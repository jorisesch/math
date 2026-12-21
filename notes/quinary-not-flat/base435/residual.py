from math import gcd
from sympy import isprime
from poly import a,h
m=435
def witness(s,t):
    assert isprime(s) and isprime(t) and 224<s<t
    w=pow(t,-1,s)
    B=sorted((b*w%s,(b*w%s*t-b)//s,b) for b,x in enumerate(a) if x)
    N=len(B)
    B+=[(r+s,l+t,b) for r,l,b in B]
    for d in range(1,N-1):
        for i in range(1,N+1):
            j=i+d
            r,l=B[j][0],B[i][1]
            for u in range(min(m,B[j+1][0]-r)):
                if not h[u]*h[(r-B[i][0]+u)%m]:continue
                for v in range(min(m,l-B[i-1][1])):
                    if not h[v]*h[(B[j][1]-l+v)%m]:continue
                    n=(r+u)*t-(l-v)*s
                    val=sum(a[b]*h[(r+u-R)%m]*h[(L-l+v)%m] for R,L,b in B[i:j+1])
                    if abs(val)>1:return n,val
    raise ValueError((s,t))
def direct(s,t,n):
    assert 0<=n<s*t
    total=0
    for b,x in enumerate(a):
        i=(n-b)*pow(t,-1,s)%s
        j=(n-b-i*t)//s
        if j>=0:total+=x*h[i%m]*h[j%m]
    return total
with open('residual.txt','w') as out:
    for line in open('pairs.txt'):
        tag,s,t=line.split()
        if tag!='miss':continue
        s,t=int(s),int(t)
        n,z=witness(s,t)
        assert z==direct(s,t,n)
        print(s,t,n,z,file=out)
