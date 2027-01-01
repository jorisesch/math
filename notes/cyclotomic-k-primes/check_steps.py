"""Numerical check of the two first steps in cyclotomic-k-primes.tex (unit-circle maxima)."""
import numpy as np, itertools, math

def F(n_primes, x):
    # |Phi_n(e^{ix})| via Moebius over divisors
    k=len(n_primes); val=np.ones_like(x)
    for r in range(k+1):
        for S in itertools.combinations(n_primes,r):
            d=math.prod(S); mu=(-1)**(k-r)
            s=np.abs(np.sin(d*x/2)); s=np.maximum(s,1e-300)
            val*= s**mu
    return val
def L(ps,N=2_000_000):
    n=math.prod(ps)
    # search near all points; fine grid on [0,pi]
    x=np.linspace(1e-9,np.pi,N)
    v=F(ps,x); i=np.argmax(v)
    # refine
    xs=np.linspace(x[max(i-2,0)],x[min(i+2,N-1)],20001)
    return F(ps,xs).max()
p=3
for q in [101,107,1013]:
    c=L([p,q]); print("pq",q,q%3,c/q, "claim>=",p*math.cos(math.pi/(2*p))/math.pi*(1 if q%3 else 0))


def isprime(n):
    return n>1 and all(n%d for d in range(2,int(n**.5)+1))
p,q=3,101
x=np.linspace(1e-9,np.pi,2_000_000); v=F([p,q],x); xM=x[np.argmax(v)]; Lpq=v.max()
best=0
for r in range(20000,22000):
    if not isprime(r): continue
    k=np.arange(r); pts=np.concatenate([(xM+2*np.pi*k)/r,(2*np.pi-xM+2*np.pi*k)/r])
    vals=F([p,q,r],pts); i=np.argmax(vals)
    xs=np.linspace(pts[i]-2e-5/r*100,pts[i]+2e-5/r*100,4001)
    Lr=F([p,q,r],xs).max()
    rat=Lr/(Lpq*p*r); best=max(best,rat)
print("best L_pqr/(L_pq p r)",best,"claim >=",math.cos(math.pi/6)/(1.5*math.pi))
