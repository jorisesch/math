"""Four primes: check V_k = g * sum_e nu_e X^{ue} C_{k-e}(X^u) for a base pqr and count the switches per residue.

    python3 grid_four.py
"""
import sys, numpy as np, itertools
def mul(n,num,den):
    a=np.zeros(n+1,dtype=np.int64);a[0]=1
    for d in num:
        b=a.copy(); b[d:]-=a[:-d]; a=b
    for d in den:
        for st in range(d): a[st::d]=np.cumsum(a[st::d])
    return a
def run(p,q,r,u):
    M=p*q*r; d=(p-1)*(q-1)*(r-1)
    gens=[1,p*q,p*r,q*r]; numE=[p,q,r]
    A=mul(d,numE,gens)                       # Phi_pqr coefficients up to d
    Gfull=mul(M-1,gens,numE)                  # (1-X)(1-X^pq)..../((1-X^p)(1-X^q)(1-X^r)) = -psi
    G=Gfull.copy()
    cc=mul(d,[],gens)                         # lattice point counts by weight
    # Num(Y) terms
    Num={}
    for sub in itertools.product((0,1),repeat=3):
        e=sum(s*x for s,x in zip(sub,numE)); Num[e]=Num.get(e,0)+(-1)**sum(sub)
    # field F_k = D(X) * C_k(X^u) on Z_M, D = prod (1-X^g)
    Dpoly={}
    for sub in itertools.product((0,1),repeat=4):
        e=sum(s*x for s,x in zip(sub,gens)); Dpoly[e]=Dpoly.get(e,0)+(-1)**sum(sub)
    win=np.zeros(M,dtype=np.int64); win[0]=1          # prod [u]_{X^{p_i}}
    for g in numE:
        w2=np.zeros(M,dtype=np.int64)
        for i in range(u): w2+=np.roll(win,(i*g)%M)
        win=w2
    def cyc(a,b):   # cyclic convolution
        return np.rint(np.fft.irfft(np.fft.rfft(a,M)*np.fft.rfft(b,M),M)).astype(np.int64)
    V=np.zeros(M,dtype=np.int64); F=np.zeros(M,dtype=np.int64); switches=np.zeros(M,dtype=np.int64)
    Cu=[np.zeros(M,dtype=np.int64)]  # C_k(X^u) history for edge
    hmax=0; hF=0
    Ck=np.zeros(M,dtype=np.int64); hist={}
    for k in range(d):
        V+=A[k]*np.roll(G,(u*k)%M)
        if cc[k]:
            Ck=Ck.copy(); Ck[(u*k)%M]+=cc[k]
            for e,v in Dpoly.items(): switches[(u*k+e)%M]+=cc[k]
        hist[k]=Ck
        # exact: V_k = G * sum_e nu_e X^{ue} C_{k-e}(X^u)
        acc=np.zeros(M,dtype=np.int64)
        for e,v in Num.items():
            if k-e>=0: acc+=v*np.roll(hist[k-e],(u*e)%M)
        W=cyc(G,acc)
        assert (W==V).all()
        Fk=np.zeros(M,dtype=np.int64)
        for e,v in Dpoly.items(): Fk+=v*np.roll(Ck,e%M)
        hF=max(hF,int(abs(Fk).max())); hmax=max(hmax,int(abs(V).max()))
        main=cyc(Fk,win)
        if k==d//2: mid=(int(abs(main).max()),int(abs(V-main).max()))
    return dict(M=M,u=u,height=hmax,field_height=hF,switch_max=int(switches.max()),switch_mean=float(switches.mean()),mid_main_edge=mid)
for args in ((3,5,7,2),(3,5,7,11),(3,5,11,2),(3,7,11,2),(5,7,11,2),(3,5,29,2),(3,5,29,7)):
    print(args,run(*args))
