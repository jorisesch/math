import json, sys, math
from fractions import Fraction as F
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
for fn in sys.argv[1:]:
    L=[json.loads(l) for l in open(fn)]; hdr=L[0]; L=L[1:]
    N=hdr['N']; ps=[p for p in range(2,N+1) if N%p==0 and isprime(p)]; d=math.prod(p-1 for p in ps)
    bad=[]; mind=None; zero=[]
    for x in L:
        q2,q1,q0=map(F,x['q'])
        if x['zero']: zero.append((x['a'],x['b'],x['rho'])); continue
        s1=(abs(x['b'])+1)*d
        # integer roots > s1 in class
        if q2==0:
            roots=[-q0/q1] if q1 else []
        else:
            disc=q1*q1-4*q2*q0
            roots=[]
            if disc>=0:
                r=math.isqrt(int(disc*disc.denominator**2))  # crude: check rational roots by sqrt
                for sg in (1,-1):
                    num=disc.numerator; den=disc.denominator
                    rn=math.isqrt(num); rd=math.isqrt(den)
                    if rn*rn==num and rd*rd==den:
                        roots.append((-q1+sg*F(rn,rd))/(2*q2))
        for r in roots:
            if r.denominator==1 and r>s1 and isprime(int(r)) and int(r)%(N*abs(x['b']))==x['rho']: bad.append((x,int(r)))
        # positivity of leading behaviour
        if q2<0 or (q2==0 and q1<0): bad.append((x,'negative lead'))
    print(fn,'families',len(L),'all checks ok',all(x['ok'] for x in L),'identically zero',sorted(zero),'prime roots/negatives',len(bad), bad[:3])
