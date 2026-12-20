#include <stdio.h>
#include <stdlib.h>
typedef long I;
static int isp(I n){if(n<2)return 0;for(I d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
int main(int c,char**v){I p=atol(v[1]),qmax=atol(v[2]),rmax=atol(v[3]); double best=0;I bq=0,br=0;
 for(I q=p+1;q<=qmax;q++){ if(!isp(q))continue;
  for(I r=q+1;r<=rmax;r++){ if(!isp(r))continue;
   I m=p*q*r,N=(p-1)*(q-1)*(r-1)+1; I*a=calloc(m,sizeof(I)); a[0]=1;
   I ks[3]={p,q,r}; for(int z=0;z<3;z++){I k=ks[z];for(I i=N-1;i>=k;i--)a[i]-=a[i-k];}
   I ds[4]={1,p*q,p*r,q*r}; for(int z=0;z<4;z++){I k=ds[z];for(I i=k;i<N;i++)a[i]+=a[i-k];}
   I S=0;for(I i=0;i<N;i++)S+=labs(a[i]); double x=(double)S/((double)p*p*q*r); if(x>best){best=x;bq=q;br=r;}
   free(a);}}
 printf("p=%ld max S/(p^2 q r)=%.4f at q=%ld r=%ld\n",p,best,bq,br);}
