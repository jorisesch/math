# generic small-angle polynomial: g_K(I,J) = sum_b a_b Q(K; I-b*nu, J+b*mu), nu*y - mu*x = 1 (mod m)
# mean square over K<=D, I,J in Z/m, via Fourier.
import sys, numpy as np
def series(n,num,den):
    a=[0]*(n+1);a[0]=1
    for d in num:
        for i in range(n,d-1,-1):a[i]-=a[i-d]
    for d in den:
        for i in range(d,n+1):a[i]+=a[i-d]
    return a
p,q,r,x,y=map(int,sys.argv[1:6])
m=p*q*r;D=(p-1)*(q-1)*(r-1)
a=np.array(series(D,[p,q,r],[1,p*q,p*r,q*r])); h=np.array(series(m-1,[1,p*q,p*r,q*r],[p,q,r]))
idx=np.arange(m)[:,None]; c=np.arange(D+1)[None,:]
Gx=h[(idx+c*x)%m].astype(float); Gy=h[(idx+c*y)%m].astype(float)
L=1<<int(np.ceil(np.log2(3*(D+1))))
Fa=np.fft.rfft(a,L); Fx=np.fft.rfft(Gx,L,axis=1)*Fa[None,:]; Fy=np.fft.rfft(Gy,L,axis=1)
W=np.zeros((m,m))
Q=np.zeros((m,m,D+1),dtype=np.float32)
for i0 in range(0,m,29):
    Q[i0:i0+29]=np.rint(np.fft.irfft(Fx[i0:i0+29][:,None,:]*Fy[None,:,:],L,axis=2)[:,:,:D+1])
for K in range(D+1):
    W+=np.abs(np.fft.fft2(Q[:,:,K].astype(float)))**2
# g_K hat(alpha,beta) = Qhat_K(alpha,beta) * sum_b a_b w^{-(alpha*(b nu) ... )}: shift I->I-b nu multiplies by w^{-alpha b nu}; J->J+b mu by w^{+beta b mu}
Ahat=np.abs(np.fft.fft(np.concatenate([a,np.zeros(m-D-1)])))**2   # |A(w^{-k})|^2 , k mod m
al=np.arange(m)[:,None]; be=np.arange(m)[None,:]
xi=pow(x,-1,m)
res=[]
for nu in range(m):
    mu=((nu*y-1)*xi)%m
    k=(al*nu-be*mu)%m
    E=(Ahat[k]*W).sum()/m**2
    res.append((E/(m*m*(D+1)),nu,mu))
res.sort()
print("m",m,"x,y",x,y," mean square of generic coefficients, smallest 12:")
for e,nu,mu in res[:12]+[z for z in res if z[1] in (137,136,7,261)]: print("  nu=%d mu=%d  msq=%.4f"%(nu,mu,e))
print(" count msq<=1:",sum(e<=1 for e,_,_ in res)," of",m,"; median %.3f max %.3f"%(res[m//2][0],res[-1][0]))
