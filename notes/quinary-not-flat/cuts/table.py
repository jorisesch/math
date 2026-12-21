from cells import *
def from_signature(m,key):
    x,y,w,a,b,c,d,U,V,W,Z=key
    polys,h=base(m)
    inv=pow(x,-1,m)
    points=[]
    for e,A in enumerate(polys):
        if not A:continue
        f=e*(a+c)//(b+d)
        R=(e*w-f*x)%m
        points.append((e*c-f*d,e*a-f*b,R,(R*y-e)*inv%m,e))
    points.sort(key=lambda p:p[0]+p[1])
    rows=tuple(p[2:] for p in points)
    points.append((d,b,x,y,None))
    I=[];J=[]
    for k,(P,Q) in enumerate(zip(points,points[1:])):
        g=Q[0]-P[0];j=Q[1]-P[1]
        assert g>=0 and j>=0 and g+j>0
        I.extend(((P[2]+i)%m,k) for i in range(min(m,g*U+j*V)))
        J.extend(((y-Q[3]+i)%m,k) for i in range(min(m,g*W+j*Z)))
    return x,y,rows,tuple(I),tuple(J)

def generic(m,x,y):
    """Yield each saturated signature with its asymptotic weight."""
    from fractions import Fraction
    D=len(base(m)[0])-1
    a,b,c,d=0,1,1,D
    while True:
        for w in range(m):
            yield (x,y,w,a,b,c,d,m,m,m,m),Fraction(1,m*b*d)
        if c==d:return
        k=(D+b)//d
        a,b,c,d=c,d,k*c-a,k*d-b
if __name__=='__main__':
    for m in [3,5,15,105,435,555]:
        cases=0
        for s in list(primerange(max(len(base(m)[0]),7),max(len(base(m)[0]),7)+55)):
            for t in primerange(s+1,s+60):
                if gcd(s*t,m)!=1:continue
                assert from_signature(m,signature(m,s,t))==cells(m,s,t)
                cases+=1
        print(m,cases,'exact reconstructions')
    for m,s,t in [(435,1741,2609),(555,637201,2705812651),(435,376709,378449),(435,1741,909151)]:
        assert from_signature(m,signature(m,s,t))==cells(m,s,t)
    for m in [3,5,15]:
        assert sum(p for key,p in generic(m,1,1))==1
        if m<=5:
            ans=Counter()
            for key,p in generic(m,1,1):
                height=max(map(abs,spectrum(m,from_signature(m,key))))
                ans[height]+=p
            print(m,'heights, x=y=1',ans)
