"""Independent small checks using exact cyclotomic coefficients (SymPy)."""
from sympy import cyclotomic_poly,Symbol,primerange,nextprime,isprime
from math import gcd
from itertools import combinations
from collections import defaultdict
X=Symbol('X')
def phi(n):
 return list(map(int,reversed(cyclotomic_poly(n,X,polys=True).all_coeffs())))
def check(p,q,r):
 n=p*q;m=n*r;P=phi(n);a=phi(m);D=len(a)-1
 C={j+e*q:1-2*e for j in range(p) for e in range(2)}
 h={i+r*j:v*w for i,v in enumerate(P) if v for j,w in C.items()}
 assert len(P)<=r
 units=[x for x in range(1,m) if gcd(x,m)==1]
 options=defaultdict(dict)
 for i,v in h.items():
  for j,w in h.items():
   if v*w<0 and gcd(j-i,m)==1:
    options[(j-i)%n][(j-i)%r]=(i,j)
 for z in range(1,n):
  if gcd(z,n)==1:assert len(options[z])>=2
 # C(X^(xr)) depends only on x modulo pq.
 for x in sorted({u%n for u in units}):
  B=[0]*m
  for b,v in enumerate(a):
   if v:
    for j,w in C.items():B[(b+x*r*j)%m]+=v*w
  assert any(B) and B[n:]==B[:-n]
 print(p,q,r,len(units),min(len(options[z]) for z in options),flush=True)
 if m!=555:return
 # Concrete witness for the discrepancy-one counterexample.
 x=y=61
 i,I=next((i,I) for i,I in options[1].values() if (I-i)%r!=1)
 v=(I-i)%m
 B=[0]*m
 for b,t in enumerate(a):
  for j,w in C.items():B[(b+x*r*j)%m]+=t*w
 z=next(i for i,t in enumerate(B) if t)
 def select(Z,e):
  for j,w in C.items():
   b=(Z-x*(r*j+e))%m
   if b<=D and a[b]*w*B[z]>0:return b,r*j+e
 b,j=select(z,0);c,J=select(z+y*v,1)
 delta=c-b
 assert delta and h[i]*h[I]*h[j]*h[J]*a[b]*a[c]>0
 d=v+m
 while gcd(d,delta)!=1:d+=m
 s=x+m*((d*D+(d+i)*abs(delta))//m+1)
 while not isprime(s):s+=m
 t=y+m*((s-y)//m+1)
 t+=m*((delta-d*t)*pow(d*m,-1,s)%s)
 while not isprime(t):t+=m*s
 N=(d+i)*t+j*s+b
 terms=[]
 for U in range(N//t+1):
  V,e=divmod(N-U*t,s)
  if e<=D:terms.append((U,V,e,h.get(U%m,0)*h.get(V%m,0)*a[e]))
 assert len(terms)==2 and abs(sum(f[-1] for f in terms))==2 and N<s*t
 print('example',d,delta,s,t,N,terms)
for p,q in combinations(primerange(3,14),2):
 check(p,q,int(nextprime((p-1)*(q-1))))
check(3,5,37)
