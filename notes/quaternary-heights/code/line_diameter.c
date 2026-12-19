// for p: scan q,r residues; D* = max_t max_j |a(j)-a(j-qrt mod m)|, report max D*/p and A
#include <stdio.h>
#include <stdlib.h>
typedef long I;
static int isp(I n){if(n<2)return 0;for(I d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
int main(int c,char**v){I p=atol(v[1]),qmax=atol(v[2]),rmax=atol(v[3]);
 I bestD=0,bq=0,br=0,bt=0,bestA=0;
 for(I q=p+1;q<=qmax;q++){ if(!isp(q))continue;
  for(I r=q+1;r<=rmax;r++){ if(!isp(r))continue;
   I m=p*q*r,N=(p-1)*(q-1)*(r-1)+1; I*a=calloc(m,sizeof(I)); a[0]=1;
   I ks[3]={p,q,r}; for(int z=0;z<3;z++){I k=ks[z];for(I i=N-1;i>=k;i--)a[i]-=a[i-k];}
   I ds[4]={1,p*q,p*r,q*r}; for(int z=0;z<4;z++){I k=ds[z];for(I i=k;i<N;i++)a[i]+=a[i-k];}
   I A=0;for(I i=0;i<N;i++){I x=labs(a[i]);if(x>A)A=x;} if(A>bestA)bestA=A;
   for(I t=1;t<p;t++){I sh=q*r*t;for(I j=0;j<m;j++){I k=j-sh;if(k<0)k+=m;I d=labs(a[j]-a[k]);if(d>bestD){bestD=d;bq=q;br=r;bt=t;}}}
   free(a);}}
 printf("p=%ld maxA=%ld (2p/3=%.2f) maxD=%ld at q=%ld r=%ld t=%ld  D/p=%.3f\n",p,bestA,2.0*p/3,bestD,bq,br,bt,(double)bestD/p);}
