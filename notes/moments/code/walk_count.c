// wk p1 p2 ... -- u1 u2 ... : walk histogram for base M=prod p_i, class u
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int main(int argc,char**argv){
  int np=0; ll ps[8]; int i=1;
  for(;i<argc&&strcmp(argv[i],"--");i++) ps[np++]=atoll(argv[i]);
  i++;
  ll M=1; for(int j=0;j<np;j++) M*=ps[j];
  int nd=1<<np; ll phi=1; for(int j=0;j<np;j++) phi*=ps[j]-1;
  int *a=calloc(M+2,sizeof(int)); int *g=calloc(M+1,sizeof(int)); a[0]=1; g[0]=1;
  // Phi_M = prod (1-x^d)^{mu(M/d)} truncated at phi ; g=(1-x^M)/Phi_M = -prod_{d<M}(1-x^d)^{-mu(M/d)} ... sign handled below
  for(int pass=0;pass<2;pass++) for(int msk=0;msk<nd;msk++){ ll d=1; int bits=0; for(int j=0;j<np;j++) if(msk>>j&1){d*=ps[j];bits++;}
    int mu=((np-bits)%2)?-1:1; // mu(M/d)
    // multiplications first (pass 0), divisions second (pass 1) -- any order is fine for power series
    for(int which=0;which<2;which++){ int *v=which?g:a; ll L=which?M-phi:phi; int e=which?-mu:mu; if(which&&d==M) continue;
      if(e==1&&pass==0){ for(ll t=L;t>=d;t--) v[t]-=v[t-d]; }
      if(e==-1&&pass==1){ for(ll t=d;t<=L;t++) v[t]+=v[t-d]; } } }
  for(ll t=M-phi+1;t<=M;t++) g[t]=0;
  ll ns=0; ll *sy=malloc(M*sizeof(ll)); int *sv=malloc(M*sizeof(int));
  for(ll y=0;y<M;y++) if(g[y]){ sy[ns]=y; sv[ns]=g[y]; ns++; }
  for(;i<argc;i++){ ll u=atoll(argv[i])%M;
    int *V=calloc(M,sizeof(int)); ll hist[64]={0}, H[64]={0}; // hist of |V|, nonzero only
    ll sh=0;
    for(ll k=0;k<phi;k++){ int c=a[k];
      if(c) for(ll t=0;t<ns;t++){ ll x=sy[t]+sh; if(x>=M) x-=M; int v=V[x]; if(v) hist[abs(v)]--; v+=c*sv[t]; V[x]=v; if(v) hist[abs(v)]++; }
      for(int h=1;h<64;h++) H[h]+=hist[h];
      sh+=u; if(sh>=M) sh-=M; }
    printf("M=%lld phi=%lld supp_g=%lld u=%lld :",M,phi,ns,u);
    for(int h=1;h<64;h++) if(H[h]) printf(" %d:%lld",h,H[h]);
    printf("\n"); fflush(stdout); free(V); }
}
