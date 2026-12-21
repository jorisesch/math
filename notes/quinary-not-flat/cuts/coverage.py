from math import gcd
from sympy import cyclotomic_poly,Symbol
from itertools import product
X=Symbol('X')
def scan(m):
 a=list(map(int,reversed(cyclotomic_poly(m,X,polys=True).all_coeffs())))
 D=len(a)-1
 h=[1]
 for j in range(1,m):
  h.append(-sum(a[b]*h[j-b] for b in range(1,min(j,D)+1)))
 H=[{h[i]*h[(i+v)%m]//abs(h[i]*h[(i+v)%m]) for i in range(m) if h[i]*h[(i+v)%m]} for v in range(m)]
 A=[{a[b]*a[b+u]//abs(a[b]*a[b+u]) for b in range(D-u+1) if a[b]*a[b+u]} for u in range(1,D+1)]
 units=[u for u in range(1,m) if gcd(u,m)==1]
 def find(xinv,y):
  for u,S in enumerate(A,1):
   for v in range(m):
    if gcd(v,gcd(m,u))>1:continue
    T=H[(xinv*(v*y-u))%m]
    if any(s*t in S for s in H[v] for t in T):return u
  return 0
 from collections import Counter
 print(m,len(units)**2,Counter(find(xinv,y) for xinv,y in product(units,repeat=2)),flush=True)
for m in [105,165,231,385,435,465,903]:scan(m)
