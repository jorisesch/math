// max over lambda unit mod m=pqr and nu0 of |sum_e f_e a_pqr((nu0+lambda e) mod m)| (cyclic, a=0 beyond deg)
#include <stdio.h>
#include <stdlib.h>
typedef long long I;
static void mul1(I*a,long N,long k){if(k>=N)return;for(long i=N-1;i>=k;i--)a[i]-=a[i-k];}
static void div1(I*a,long N,long k){for(long i=k;i<N;i++)a[i]+=a[i-k];}
static long g(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){long p=atol(v[1]),q=atol(v[2]),r=atol(v[3]); long m=p*q*r;
 I*t=calloc(m,sizeof(I)); t[0]=1; long Nm=(p-1)*(q-1)*(r-1)+1;
 mul1(t,Nm,p);mul1(t,Nm,q);mul1(t,Nm,r);div1(t,Nm,1);div1(t,Nm,p*q);div1(t,Nm,p*r);div1(t,Nm,q*r);
 long P=p*q; I*f=calloc(P,sizeof(I)); f[0]=1; mul1(f,P,1);div1(f,P,p);div1(f,P,q); // Phi_pq up to deg<pq (1-x^pq irrelevant)
 long E[400],ne=0; for(long e=0;e<P;e++) if(f[e]) E[ne++]=e;
 I best=0; long bl=0,bn=0; I *acc=malloc(m*sizeof(I));
 for(long l=1;l<m;l++){ if(g(l,m)!=1) continue;
   for(long x=0;x<m;x++) acc[x]=0;
   for(long k=0;k<ne;k++){ long e=E[k]; I fe=f[e]; long sh=(l*e)%m; // acc[nu0] += fe * t[(nu0+sh)%m]
     for(long x=0;x<m;x++){ long y=x+sh; if(y>=m)y-=m; acc[x]+=fe*t[y]; } }
   for(long x=0;x<m;x++) if(llabs(acc[x])>best){best=llabs(acc[x]);bl=l;bn=x;} }
 printf("%ld %ld %ld max APcorr=%lld (lambda=%ld mod pq=%ld) pq=%ld p^2q=%ld\n",p,q,r,best,bl,bl%P,P,p*p*q);
}
