from sympy import primerange, nextprime, isprime, cyclotomic_poly, Symbol
from itertools import combinations,product
X=Symbol('X')
def check(p,q,r,verbose=False):
 m=p*q*r
 a=list(map(int,reversed(cyclotomic_poly(m,X,polys=True).all_coeffs())))
 D=len(a)-1
 h=[0]*m
 h[0]=1
 for j in range(1,q+p+3):
  h[j]=-sum(a[b]*h[j-b] for b in range(1,j+1))
 if q%p==1:d,i,u,B,c=q+1-p,p,q+1,0,-p
 else:d,i,u,B,c=q,0,q-1,1,1
 for x,y in product([1,-1],repeat=2):
  s=((d*D+(d+i)*u+2*p+10)//m+1)*m+x
  while not isprime(s):s+=m
  t=y+m*((s-y)//m+1)
  t+=m*((y*u-d*t)*pow(d*m,-1,s)%s)
  while not isprime(t):t+=m*s
  j=max(0,-x*y*c)
  b=B+(u if y<0 else 0)
  n=(d+i)*t+j*s+b
  assert n<s*t
  terms=[]
  for I in range(n//t+1):
   J,b0=divmod(n-I*t,s)
   if b0<=D:terms.append((I,J,b0,a[b0]*h[I]*h[J%m]))
  assert len(terms)==2 and abs(sum(e[-1] for e in terms))==2,(p,q,r,x,y,terms)
  if verbose:print(p,q,r,x,y,s,t,n,terms)
check(3,5,29,True)
check(3,7,11,True)
for triple in combinations(primerange(3,21),3):check(*triple)
print('All passed')
for p,q,r in combinations(primerange(3,21),3):
 m=p*q*r
 a=list(map(int,reversed(cyclotomic_poly(m,X,polys=True).all_coeffs())))
 D=len(a)-1
 h=[1]
 for k in range(1,m):h.append(-sum(a[b]*h[k-b] for b in range(1,min(k,D)+1)))
 u,i=(p-1,q) if q%p==p-1 else (q+1,q+1)
 for y in [1,-1]:
  for z in [1,1+u]:
   d=z*m-u
   s=int(nextprime(d*D+(d+i)*u))
   t=y+m*((s-y)//m+1)
   t+=m*((-y*u-d*t)*pow(d*m,-1,s)%s)
   while not isprime(t):t+=m*s
   n=(d+i)*t+(u if y==1 else 0)
   terms=[]
   for I in range(n//t+1):
    J,b0=divmod(n-I*t,s)
    if b0<=D:terms.append(a[b0]*h[I%m]*h[J%m])
   assert terms==[a[u] if y==1 else 1]*2,(p,q,r,y,z,terms)
print("Unrestricted s tests passed")
