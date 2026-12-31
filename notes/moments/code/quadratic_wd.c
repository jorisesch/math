// quadratic_wd M u1 u2 ...: prints M, u, W_D(M,u)/12 and the walk height (g = period of 1/Phi_M), M squarefree.
// wdc M u1 u2 ... : prints W_D(M,u)/12 for squarefree M (exact, int64 with overflow-free sizes)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int ps[16],np;
static void mulpow(ll*a,int n,int d,int e){ // a *= (1-x^d)^e, e=+1/-1, mod x^n
  if(d>=n) return;
  if(e==1){ for(int i=n-1;i>=d;i--) a[i]-=a[i-d]; }
  else { for(int i=d;i<n;i++) a[i]+=a[i-d]; }
}
static void cyc(ll*a,int n,ll M,int inv){
  memset(a,0,sizeof(ll)*n); a[0]=1;
  for(int mask=0;mask<(1<<np);mask++){ ll pr=1; int r=0; for(int i=0;i<np;i++) if(mask>>i&1){pr*=ps[i];r++;}
    ll d=M/pr; int e=(r%2)?-1:1; if(inv) e=-e; mulpow(a,n,(int)d,e);}
}
int main(int argc,char**argv){
  ll M=atoll(argv[1]); ll m=M; np=0;
  for(ll p=2;p*p<=m;p++) if(m%p==0){ps[np++]=p; m/=p;} if(m>1) ps[np++]=m;
  ll phi=1; for(int i=0;i<np;i++) phi*=ps[i]-1;
  ll*A=malloc(sizeof(ll)*(phi+1)); cyc(A,phi+1,M,0);
  ll*G=malloc(sizeof(ll)*M); cyc(G,M,M,1);
  int*nz=malloc(sizeof(int)*M); int nnz=0; for(int i=0;i<M;i++) if(G[i]) nz[nnz++]=i;
  ll*V=malloc(sizeof(ll)*M);
  for(int a=2;a<argc;a++){ ll u=atoll(argv[a]); memset(V,0,sizeof(ll)*M);
    ll S=0, W=0, H=0; // S = sum P(V) current
    for(ll k=0;k<phi;k++){
      if(A[k]){ ll sh=(k%M)*u%M;
        for(int t=0;t<nnz;t++){ ll x=nz[t]+sh; if(x>=M) x-=M; ll v=V[x]; S-=v*v*(v*v-1); v+=A[k]*G[nz[t]]; V[x]=v; if(v>H)H=v; if(-v>H)H=-v; S+=v*v*(v*v-1);} }
      W+=S; }
    printf("%lld %lld %lld %lld\n",M,u,W/12,H); fflush(stdout);}
}
