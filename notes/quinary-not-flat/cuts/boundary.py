from outer import *
def check(p,q,r):
    m=p*q*r;D=len(base(m)[0])-1;E=m-D
    i,j,n,ans=witness(p,q,r)
    for x,y,rev,case in product([1,-1],[1,-1],[False,True],['R','L']):
        sig=-1 if rev else 1
        f,g=(sig*y,x) if case=='R' else (sig*x,y)
        l=i if f==1 else D-i-1
        k=j if g==1 else D-j-1
        neg=(f<0)+(g<0)
        target=n-neg*D
        if case=='R' and k==0:
            k=D-1;target+=D;neg+=1
        if case=='L' and k==D-1:
            k=0;target+=D;neg-=1
        nu,mu=(sig*y,0) if case=='R' else (0,-sig*x)
        rows=tuple((b*nu%m,b*mu%m,b) for b,c in enumerate(base(m)[0]) if c)
        state=x,y,rows,None,None
        rank=sum(a!=0 for a in base(m)[0][:l+1])-1
        end=len(rows)-1
        for step in [0,1]:
            if case=='R':
                I,J,K,P,Q=target-k*x,y+(0 if y==1 else E),k-1,end-step,rank
                value=-y*ans*(-1)**neg
            else:
                I,J,K,P,Q=E if x==1 else 0,target-k*y,k,rank,end-step
                value=-x*ans*(-1)**neg
            result=evaluate(m,state,I,J,K,P,Q)
            assert result==value,(p,q,r,x,y,rev,case,step,result,value)
if __name__=='__main__':
    for t in [(3,5,7),(3,5,11),(3,5,13),(3,5,17),(3,7,11),(3,11,17),(5,7,11),(5,19,23)]:
        check(*t)
        print('32 tests',t,flush=True)
