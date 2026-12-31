"""Usage: gcc -O2 -o quadratic_wd quadratic_wd.c; python3 quadratic_sweep.py N B > out.jsonl; python3 quadratic_roots.py out.jsonl
Sweep for the quadratic law: for base N, all a in [0,N), 0<|b|<=B, every class rho of s mod N|b|:
fit Q from the 3 smallest primes s > (|b|+1)d in the class, check 1 more, report Q == 0 (flat family) or roots.
Also list every prime s in (maxprime(N), s1] for a direct check. Output JSON lines."""
import sys, math, subprocess, json
from fractions import Fraction as F
from multiprocessing import Pool
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def wd(M,u): return int(subprocess.run([__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'quadratic_wd'),str(M),str(u)],capture_output=True,text=True).stdout.split()[2])
def lag(xs,ys,x):
    s=F(0)
    for i,(xi,yi) in enumerate(zip(xs,ys)):
        t=F(yi)
        for j,xj in enumerate(xs):
            if j!=i: t*=F(x-xj,xi-xj)
        s+=t
    return s
N=int(sys.argv[1]); B=int(sys.argv[2])
ps=[p for p in range(2,N+1) if N%p==0 and isprime(p)]; d=math.prod(p-1 for p in ps)
def job(x):
    a,b,rho=x; P=N*abs(b); s1=(abs(b)+1)*d
    qs=[]; s=rho
    while len(qs)<4:
        if s>s1 and isprime(s) and N%s and math.gcd(a*s+b,N*s)==1: qs.append(s)
        s+=P
    v=[wd(N*s,(a*s+b)%(N*s)) for s in qs]
    ok=lag(qs[:3],v[:3],qs[3])==v[3]
    c=[lag(qs[:3],v[:3],z) for z in (0,1,-1)]
    q2=(c[1]+c[2])/2-c[0]; q1=(c[1]-c[2])/2; q0=c[0]
    zero = q2==0 and q1==0 and q0==0
    return dict(a=a,b=b,rho=rho,ok=ok,q=[str(q2),str(q1),str(q0)],zero=zero,qs=qs,v=v)
if __name__=="__main__":
    jobs=[]
    for b in [x for x in range(-B,B+1) if x]:
        P=N*abs(b)
        for a in range(N):
            for rho in range(P):
                # class must contain primes and give units
                if math.gcd(rho,P)!=1: continue
                if math.gcd((a*rho+b)%N,N)!=1: continue
                jobs.append((a,b,rho))
    print(json.dumps(dict(N=N,B=B,jobs=len(jobs))),flush=True)
    with Pool(4) as Pl:
        for r in Pl.imap_unordered(job,jobs,chunksize=4): print(json.dumps(r),flush=True)
