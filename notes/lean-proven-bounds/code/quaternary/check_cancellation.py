from math import gcd
def phi_pq(p,q):
    P=p*q; a=[0]*(P+1); a[0]=1
    for i in range(P,0,-1): a[i]-=a[i-1]
    for i in range(P,P-1,-1): a[i]-=a[i-P]
    for i in range(p,P+1): a[i]+=a[i-p]
    for i in range(q,P+1): a[i]+=a[i-q]
    return a[:P]
for p,q in [(3,5),(3,7),(5,7),(5,11),(7,11)]:
    P=p*q; f=phi_pq(p,q)
    psi=[1 if j<p else (-1 if q<=j<q+p else 0) for j in range(P)]
    bad=0
    for u in range(1,P):
        if gcd(u,P)>1: continue
        for v in range(1,P):
            if gcd(v,P)>1: continue
            for al in range(P):
                t=sum(f[e]*f[e2]*psi[(al-u*e-v*e2)%P] for e in range(P) if f[e] for e2 in range(P) if f[e2])
                if t: bad+=1
    print(p,q,'nonzero cases',bad)
