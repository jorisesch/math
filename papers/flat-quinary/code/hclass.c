// Full height via the class formula, for t = given (t>m uses all c; t<m restricted c<t).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static void mul1(ll *a, ll N, ll k){ for(ll i=N-1;i>=k;i--) a[i]-=a[i-k]; }
static void div1(ll *a, ll N, ll k){ for(ll i=k;i<N;i++) a[i]+=a[i-k]; }
static void build(ll *pr,int np,ll *a,ll N,int inv){ memset(a,0,sizeof(ll)*N); a[0]=1;
 for(int pass=0;pass<2;pass++) for(int S=0;S<(1<<np)-1;S++){ ll d=1;int sz=0; for(int i=0;i<np;i++) if(S>>i&1){d*=pr[i];sz++;}
  int mu=((np-sz)%2==0)?1:-1; int e=inv?-mu:mu; if(d>=N)continue; if(pass==0&&e==1)mul1(a,N,d); if(pass==1&&e==-1)div1(a,N,d);} }
int main(int argc,char**argv){ int np=argc-2; ll pr[8],m=1,ph=1; for(int i=0;i<np;i++){pr[i]=atoll(argv[1+i]);m*=pr[i];ph*=pr[i]-1;}
 ll t=atoll(argv[argc-1]), u=t%m; ll *a=malloc(sizeof(ll)*(ph+1)); build(pr,np,a,ph+1,0); ll *ps=malloc(sizeof(ll)*m); build(pr,np,ps,m,1);
 ll *R=calloc(m,sizeof(ll)); ll H=0, cmax = t<m?t:m;
 for(ll k=0;k<=ph;k++){ ll sh=k*u%m; if(a[k]) for(ll c=0;c<m;c++){ ll d=c+sh; if(d>=m)d-=m; R[d]+=a[k]*ps[c]; }
   for(ll c=0;c<cmax;c++){ ll d=c+sh; if(d>=m)d-=m; ll v=llabs(R[d]); if(v>H)H=v; } }
 printf("class formula: m=%lld t=%lld height=%lld\n",m,t,H); }
