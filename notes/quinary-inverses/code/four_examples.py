"""Exact checks of selected coefficients. Run python3 four_examples.py with SymPy installed.
No general assertion rests on this list of examples.
"""
from sympy import isprime
from math import prod
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def series(primes,length,reciprocal=False):
    """Divisor product, with no interval or spacing restrictions."""
    C=[1]+[0]*(length-1)
    for k in range(len(primes)+1):
        for subset in combinations(primes,k):
            j=prod(subset)
            if (len(primes)-k+int(reciprocal))%2:
                for i in range(j,length):
                    C[i]+=C[i-j]
            else:
                for i in range(length-1,j-1,-1):
                    C[i]-=C[i-j]
    return C

def literal(p,q,r,s,t,N):
    """Use the original quotient, solving it+js=N-e-kst by i mod s.
    There are no hypotheses here on the signed inverse or on the witness.
    """
    m=p*q*r
    D=(p-1)*(q-1)*(r-1)
    A=series((p,q,r),D+1)
    H=series((p,q,r),m,True)
    assert 0<=N<=D*(s-1)*(t-1)
    w=pow(t,-1,s)
    total=0
    for k in range(1+N//(s*t)):
        if not A[k]: continue
        for e,a in enumerate(A):
            if not a:continue
            L=N-e-k*s*t
            i=L*w%s
            j=(L-i*t)//s
            while j>=0:
                total+=a*A[k]*H[i%m]*H[j%m]
                i+=s
                j-=t
    return total

def example(case,p,q,r,s,left,k):
    M=p*q*r*s
    W=M-(p-1)*(q-1)*(r-1)*(s-1)
    assert p<q<r<s and all(isprime(z) for z in (p,q,r,s))
    assert M-4*W>1
    A=series((p,q,r,s),k+1)
    H=series((p,q,r,s),2*q,True)
    for a in left:
        y=a+4*p-4
        assert 0<=a<=k<=y and (k-a)%4==0 and y//4<len(H)
        z=(y-k)//4
        v=sum(A[i]*H[(y-i)//4] for i in range(k,-1,-4))
        if abs(v)>1:
            break
    else:
        raise ArithmeticError(case,p,q,r,s)
    for sig in (1,-1):
        t=(sig*pow(4,-1,M))%M
        while t<=s or not isprime(t):
            t+=M
        N=k*t+(z if sig==1 else W-z)
        c=literal(p,q,r,s,t,N)
        assert c==v*sig and abs(c)>=2
        print(case,p,q,r,s,t,sig,a,k,N,c,flush=True)
    series.cache_clear()


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    print("case p q r s t sign a k N coefficient")
    for args in [
        ("short",13,19,37,53,[13],45),
        ("boundary",19,37,79,101,[81],93),
        ("ahead",13,31,127,149,[31],39),
        ("back+",13,41,167,181,[13],41),
        ("back-",11,53,223,239,[34],54),
        ("long-",11,43,173,191,[93],129),
        ("long+",13,53,223,239,[165],169),
        ("long2",29,59,239,269,[125],145),
        ("I-",7,41,53,61,[41],53),
        ("II-",7,41,61,71,[82],82),
        ("III-",7,83,103,127,[180],180),
        ("IV-",7,83,197,227,[242],254),
        ("V-",7,83,197,233,[280],284),
        ("VI-",11,131,353,431,[420],432),
        ("VII-",23,229,599,829,[824],848),
        ("I+",13,53,71,89,[72],80),
        ("II+",13,53,67,83,[81],97),
        ("III+",13,53,67,107,[121],121),
        ("IV+",13,53,107,163,[160],164),
        ("VII+",29,59,127,157,[120],148),
        ("T",13,131,467,487,[598-26+3,598-13+2],603),
        ("T-",13,131,467,587,[598-26-1],587),
        ("T1",13,131,467,599,[598],610),
        ("T5",29,233,811,1049,[1044],1072)
    ]:
        example(*args)
