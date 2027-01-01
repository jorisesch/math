"""Exact check of the proof that A189281 satisfies the order-8 and order-13 recurrences for every n >= 0.
Uses no modular arithmetic and nothing from the search code. Needs python-flint for polynomials in m."""
import json,os,time
t00=time.time()
from fractions import Fraction as Q
from itertools import permutations
from math import factorial as f, comb
from flint import fmpz_poly as ZP, fmpq_poly as QP
here=os.path.dirname(os.path.abspath(__file__)); J=lambda n:json.load(open(os.path.join(here,n)))
# ---- Laurent polynomials in t,x,y (and later k or m in the coefficients): dict (t,x,y)->ZP
one=ZP([1]);mm=ZP([0,1])
def c(*a): return ZP(list(a))
def add(*Ps):
    r={}
    for P in Ps:
        for z,q in P.items(): r[z]=r.get(z,ZP([]))+q
    return {z:q for z,q in r.items() if q!=0}
def mul(A,B):
    r={}
    for a,p in A.items():
        for b,q in B.items():
            z=(a[0]+b[0],a[1]+b[1],a[2]+b[2]);r[z]=r.get(z,ZP([]))+p*q
    return {z:q for z,q in r.items() if q!=0}
def scal(s,P): return {z:q*s for z,q in P.items() if q*s!=0}
def mono(T,a,b): return {(T,a,b):one}
def sub(P,g): return {z:q(g) for z,q in P.items() if q(g)!=0}
def diff(P,v):
    i='txy'.index(v);r={}
    for z,q in P.items():
        if z[i]:
            w=list(z);w[i]-=1;r[tuple(w)]=q*z[i]
    return r
X,Y,T1={(0,1,0):one},{(0,0,1):one},{(1,0,0):one};U1={(0,0,0):one};neg=lambda P:scal(-1,P)
xm,ym=add(X,neg(U1)),add(Y,neg(U1))
# u^(0)=(1,1), u^(k+1)=M u^(k)
M=[[mul(T1,xm),Y],[mul(T1,X),ym]]
tau=add(M[0][0],M[1][1]);det=add(mul(M[0][0],M[1][1]),neg(mul(M[0][1],M[1][0])))
L=mul(mul(mul(T1,add(T1,neg(U1))),add(X,Y,neg(U1))),add(mul(tau,tau),scal(-4,det)))
# ---- step 1: derivative matrices.  L dv(u^(k)) = N_v(k) u^(k).
D=J('derivatives.json')
N={v:[[{tuple(z):ZP(q) for z,q in e} for e in r] for r in D[v]] for v in 'txy'}
mm2=lambda A,B:[[add(mul(A[i][0],B[0][j]),mul(A[i][1],B[1][j])) for j in(0,1)] for i in(0,1)]
for v in 'txy':
    Nk1=[[sub(e,c(1,1)) for e in r] for r in N[v]]
    l=mm2(Nk1,M);r=mm2(M,N[v]);dM=[[mul(L,diff(M[i][j],v)) for j in(0,1)] for i in(0,1)]
    assert all(add(l[i][j],neg(r[i][j]),neg(dM[i][j]))=={} for i in(0,1) for j in(0,1))
    N0=[[sub(e,c(0)) for e in r] for r in N[v]]
    assert all(add(*r)=={} for r in N0)
print(round(time.time()-t00,1),'s  1. derivative formulas hold for every k')
# ---- quadratic basis e=0,1,2 : u1^2, u1 u2, u2^2
def quad(A,B): return [mul(A[0],B[0]),add(mul(A[0],B[1]),mul(A[1],B[0])),mul(A[1],B[1])]
def rules(kind):
    k=c(-1,1) if kind=='even' else c(-2,1)          # k=m-1 or m-2
    n={v:[[sub(e,k) for e in r] for r in N[v]] for v in N}
    dq={}
    for v in n:
        (a0,a1),(b0,b1)=n[v]
        dq[v]=[[scal(2,a0),scal(2,a1),{}],[b0,add(a0,b1),a1],[{},scal(2,b0),scal(2,b1)]]
    C=-2 if kind=='even' else 0
    def row(v,e,T,a,b):                            # L times a Laurent polynomial whose functional is 0
        o=[{},{},{}];P=mono(T,a,b)
        if v=='s': o[e]=add(o[e],mul(L,P));o[2-e]=add(o[2-e],neg(mul(L,mono(C-T,b,a))));return o
        assert v=='t' or (v=='x' and a>0) or (v=='y' and b>0)
        o=[mul(dq[v][e][j],P) for j in range(3)];o[e]=add(o[e],mul(L,diff(P,v)))
        o[e]=add(o[e],scal(c(1,-1),mul(L,mono(T-1,a,b))) if v=='t' else neg(mul(L,P)));return o
    return row
SH=[quad(M[0],M[0]),quad(M[0],M[1]),quad(M[1],M[1])]
# symmetry: J M(1/t,y,x) J = M/t with J the swap
sw=lambda P:{(-t,b,a):q for (t,a,b),q in P.items()}
assert all(sw(M[1-i][1-j])==mul({(-1,0,0):one},M[i][j]) for i in(0,1) for j in(0,1))
cert={k:J(f'cert_{k}.json') for k in('even','odd','obs')}
def check(kind,MA,ce,target):
    row=rules(kind);tot=[scal(ZP(ce['D']),mul(L,P)) for P in target]
    for j,q in ce['S'].items():
        T,a,b,e=MA[int(j)];tot[e]=add(tot[e],neg(scal(ZP(q),mul(L,mono(T,a,b)))))
    for lab,q in ce['C']:
        r=row(*lab)
        for j in range(3): tot[j]=add(tot[j],neg(scal(ZP(q),r[j])))
    assert tot==[{},{},{}]
n=0
for kind in('even','odd'):
    for (T,a,b,e),ce in zip(cert[kind]['masters'],cert[kind]['cert']):
        check(kind,cert[kind]['masters'],ce,[mul(mono(T-1,a,b),P) for P in SH[e]]);n+=1
pre=add(X,mul(T1,X));check('odd',cert['odd']['masters'],cert['obs']['cert'][0],[mul(pre,M[0][0]),mul(pre,M[0][1]),{}])
print(round(time.time()-t00,1),'s  2. all',n+1,'reduction certificates are exact identities in m, t, x, y')
# ---- step 3: integer poles
def introots(P): return [z for z in range(-60,2000) if P(z)==0]
def safe(P,m0):
    P=ZP(P);a=[abs(int(z)) for z in P.coeffs()];B=2+max(a)//a[-1]   # Cauchy bound
    assert B<10**7
    return all(P(z)!=0 for z in range(m0,B+1))
m0=5
assert all(safe(ce['D'],m0) for k in cert for ce in cert[k]['cert'])
R=J('relations.json');free,bound,G=R['free'],R['bound'],R['G']
assert all(safe(g[1],m0) for r in G for g in r)
print(round(time.time()-t00,1),'s  3. no denominator vanishes at an integer m >=',m0)
# ---- rational functions of m
class F:
    __slots__=('n','d')
    def __init__(s,n,d=None):
        n=QP(n) if not isinstance(n,QP) else n;d=QP([1]) if d is None else (QP(d) if not isinstance(d,QP) else d)
        g=n.gcd(d);s.n,s.d=n//g,d//g
    def __add__(s,o): return F(s.n*o.d+o.n*s.d,s.d*o.d)
    def __mul__(s,o): return F(s.n*o.n,s.d*o.d)
    def sh(s,k): return F(s.n(QP([k,1])),s.d(QP([k,1])))
    def zero(s): return s.n==0
    def at(s,m): return Q(int(s.n(m).p),int(s.n(m).q))/Q(int(s.d(m).p),int(s.d(m).q))
Z0=F([0])
def matmul(A,B):
    o=[]
    for r in A:
        w=[]
        for j in range(len(B[0])):
            t=Z0
            for i,z in enumerate(r):
                if not z.zero() and not B[i][j].zero(): t=t+z*B[i][j]
            w.append(t)
        o.append(w)
    return o
# state: 9 even masters, 9 odd masters, d_(2m-2), d_(2m-3);  d = derangement numbers
S=[[Z0]*20 for _ in range(20)]
for o,k in((0,'even'),(9,'odd')):
    for i,ce in enumerate(cert[k]['cert']):
        for j,q in ce['S'].items(): S[o+i][o+int(j)]=F(q,ce['D'])
E=QP([-2,2]);S[19][18]=S[19][19]=F(E);S[18][18]=F((E+1)*(E+1));S[18][19]=F((E+1)*E)
oA=[Z0]*20;oB=[Z0]*20
for j,q in cert['obs']['cert'][0]['S'].items(): oA[9+int(j)]=F(q,cert['obs']['cert'][0]['D'])
iE=[i for i,z in enumerate(cert['even']['masters']) if z==[0,1,0,0]][0]
oB[iE]=F([2]);oB[18]=F((E+1)*(E+1)+2*E+1);oB[19]=F((E+1)*E+2*E);oA[18]=F(E+2);oA[19]=F(E+1)
# ---- step 4: the 13 linear relations are kept by the step m -> m+1
B=[None]*20
for i,z in enumerate(free): B[z]=[F([int(i==j)]) for j in range(7)]
for z,r in zip(bound,G): B[z]=[F(a,b) for a,b in r]
TB=matmul(S,B);Gs=[[g.sh(1) for g in B[z]] for z in bound];Fr=[TB[z] for z in free]
for z,r in zip(bound,matmul(Gs,Fr)): assert all((a+F([-1])*b).zero() for a,b in zip(TB[z],r))
print(round(time.time()-t00,1),'s  4. the 13 relations carry over from m to m+1')
# ---- step 5: start values from the definition
def uu(n):
    U=[[U1,U1]]
    for _ in range(n): a,b=U[-1];U.append([add(mul(M[i][0],a),mul(M[i][1],b)) for i in(0,1)])
    return U
U=uu(8)
def V(kind,m):
    u=U[m-1 if kind=='even' else m-2];P=quad(u,u);P[1]=mul(u[0],u[1]);o=[]
    for T,a,b,e in cert[kind]['masters']: o.append(sum(int(q[0])*f(A+a)*f(B_+b) for (t,A,B_),q in P[e].items() if t==m-2-T))
    return o
dr=[1,0]
for i in range(2,60): dr.append((i-1)*(dr[-1]+dr[-2]))
state=lambda m:V('even',m)+V('odd',m)+[dr[2*m-2],dr[2*m-3]]
z=state(m0)
for b in range(20): assert sum(B[b][j].at(m0)*z[free[j]] for j in range(7))==z[b]
print(round(time.time()-t00,1),'s  5. the relations hold at m =',m0)
# ---- step 6: both recurrences vanish on that space
P8,P13=J('recurrences.json')['order8'],J('recurrences.json')['order13']
# on that space the 7 free coordinates evolve by the 7x7 matrix Fr
ob=matmul([oA,oB],B);obs=[];cur=[[F([int(i==j)]) for j in range(7)] for i in range(7)]
for t in range(8):
    obs+=matmul([[g.sh(t) for g in r] for r in ob],cur);cur=matmul([[g.sh(t) for g in r] for r in Fr],cur)
def onspace(P,s):                       # P applied to a at n=2m-1+s, as a row on the 7 free coordinates
    nn=QP([-1+s,2]);r=[]
    for j in range(7):
        t=Z0
        for i,q in enumerate(P): t=t+F(QP(q)(nn))*obs[s+i][j]
        r.append(t)
    return r
for s in(0,1): assert all(t.zero() for t in onspace(P13,s))
# the order-8 recurrence needs one relation more, lam.y=0, with lam proportional to both of its rows
inv=lambda g:F(g.d,g.n)
r0,r1=onspace(P8,0),onspace(P8,1);jj=next(j for j in range(7) if not r0[j].zero());lam=[g*inv(r0[jj]) for g in r0]
minus=lambda a,b:a+F([-1])*b
assert all(minus(r1[j],r1[jj]*lam[j]).zero() for j in range(7))
nx=matmul([[g.sh(1) for g in lam]],Fr)[0]
assert all(minus(nx[j],nx[jj]*lam[j]).zero() for j in range(7))      # lam(m+1).y(m+1) = (factor) lam(m).y(m)
def nopole(g):
    den=1
    for c_ in g.d.coeffs(): den=den*int(c_.q)
    return safe([int(c_*den) for c_ in g.d.coeffs()],m0)
assert all(nopole(g) for g in lam+[nx[jj],r0[jj],r1[jj]])
assert sum(lam[j].at(m0)*z[free[j]] for j in range(7))==0
print(round(time.time()-t00,1),'s  6. order-8 and order-13 recurrences hold for every n >=',2*m0-1)
# ---- step 7: small n, and the formula against brute force
def a(n):
    if n<2: return 1
    def cc(S_,k): return int(k==0) if S_==0 else (comb(S_-1,k-1) if k else 0)
    p,q=(n+1)//2,n//2;t=Q(0)
    for s in range(q+1):
        for i in range(s+1):
            for j in range(s+1):
                w=cc(s,i)*cc(s,j)
                if w:
                    A=sum(Q((-1)**k*cc(p-s,k)*f(k+i)*f(k+j),f(k)) for k in range(p-s+1));C=sum(Q((-1)**k*cc(q-s,k)*f(k+i)*f(k+j),f(k)) for k in range(q-s+1))
                    t+=Q((-1)**(i+j)*w,f(i)*f(j))*A*C
    assert t.denominator==1
    return (-1)**n*t.numerator
# formulas (1) and (2) of the note, straight from the definition of u^(k); these carry the small cases of the proof
Us=[[{(0,0,0):1}]*2]
def imul(P,terms):
    r={}
    for (t,A_,B_),q in P.items():
        for T,a_,b_,w in terms: z_=(t+T,A_+a_,B_+b_);r[z_]=r.get(z_,0)+w*q
    return r
def iadd(P,R):
    r=dict(P)
    for z_,q in R.items(): r[z_]=r.get(z_,0)+q
    return r
for _ in range(11):
    p_,q_=Us[-1]
    Us.append([iadd(imul(p_,[(1,1,0,1),(1,0,0,-1)]),imul(q_,[(0,0,1,1)])),iadd(imul(p_,[(1,1,0,1)]),imul(q_,[(0,0,1,1),(0,0,0,-1)]))])
def lam_xuv(P,R,e):                     # < [t^e] x P R >
    return sum(w*v*f(a_+c_+1)*f(b_+d_) for (t,a_,b_),w in P.items() for (T,c_,d_),v in R.items() if t+T==e)
def a12(n):
    if n<3: return [1,1,2][n]
    W=dr[n]+2*dr[n-1]+dr[n-2]
    if n%2==0: h=n//2;return W+2*lam_xuv(Us[h-1][0],Us[h-1][0],h-2)
    h=(n+1)//2;return W+lam_xuv(Us[h-1][0],Us[h-2][0],h-2)+lam_xuv(Us[h-1][0],Us[h-2][0],h-3)
A=[a12(n) for n in range(24)]
assert A==[a(n) for n in range(24)]     # cross-check with a separate explicit sum
assert A[:9]==[sum(all(p[i+2]-p[i]!=2 for i in range(n-2)) for p in permutations(range(n))) for n in range(9)]
for m in range(m0,9):
    z=state(m) ;v=[sum(r[i].at(m)*z[i] for i in range(20) if not r[i].zero()) for r in(oA,oB)]
    assert v==[A[2*m-1],A[2*m]]
for P in(P8,P13):
    for n in range(0,10): assert sum(sum(q*n**i for i,q in enumerate(c_))*A[n+j] for j,c_ in enumerate(P))==0
print(round(time.time()-t00,1),'s  7. n = 0..9 checked directly. PROVED for every n >= 0')
