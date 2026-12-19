// Flat quinary search. For base m = p q r s (odd primes p<q<r<s) decide, for every
// residue class u = t mod m (gcd(u,m)=1), whether Phi_{m t} is flat for primes t > m,
// and for every prime t with s < t < m whether Phi_{m t} is flat.
// Formula: a_{mt}(t k + c) = sum_{i<=k} a_m(i) psi((u(k-i) + c) mod m), 0 <= c < t,
// psi = (1 - x^m)/Phi_m (degree < m). For t > m every c mod m occurs, so the
// coefficient set depends only on u.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef long long ll;
static ll gcd(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
static int isprime(ll n){if(n<2)return 0;for(ll d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
static void mul1(ll *a, ll N, ll k){ for(ll i=N-1;i>=k;i--) a[i]-=a[i-k]; }
static void div1(ll *a, ll N, ll k){ for(ll i=k;i<N;i++) a[i]+=a[i-k]; }
// Series, length N, of Phi_m = prod_{d|m,d<m} (1-x^d)^{mu(m/d)} (the factor 1-x^m does not
// matter below degree m) or of psi = (1-x^m)/Phi_m = prod_{d|m,d<m} (1-x^d)^{-mu(m/d)}.
static void build(ll *pr, int np, ll *a, ll N, int inverse_psi){
  memset(a,0,sizeof(ll)*N); a[0]=1;
  for(int pass=0;pass<2;pass++)
  for(int S=0;S<(1<<np);S++){ ll d=1; int sz=0; for(int i=0;i<np;i++) if(S>>i&1){d*=pr[i];sz++;}
    int mu = ((np-sz)%2==0)?1:-1;          // mu(m/d)
    int e = inverse_psi ? -mu : mu;
    if(inverse_psi && sz==np) continue;    // psi = prod_{d<m} (1-x^d)^{-mu(m/d)}
    if(!inverse_psi && sz==np) continue;   // (1-x^m) irrelevant below degree m
    if(d>=N) continue;
    if(pass==0 && e==1) mul1(a,N,d);
    if(pass==1 && e==-1) div1(a,N,d);
  }
}
int main(int argc,char**argv){
  int np=argc-1; ll pr[8]; ll m=1, ph=1; for(int i=0;i<np;i++){ pr[i]=atoll(argv[1+i]); m*=pr[i]; ph*=pr[i]-1; }
  ll *a=malloc(sizeof(ll)*(ph+1)); build(pr,np,a,ph+1,0);
  ll *ps=malloc(sizeof(ll)*m); build(pr,np,ps,m,1);
  ll Am=0; for(ll i=0;i<=ph;i++){ll v=llabs(a[i]); if(v>Am)Am=v;}
  ll nz=0; ll *pi=malloc(sizeof(ll)*m); for(ll i=0;i<m;i++) if(ps[i]) pi[nz++]=i;
  ll *ak=malloc(sizeof(ll)*(ph+1)); ll nk=0; for(ll k=0;k<=ph;k++) if(a[k]) ak[nk++]=k;
  int nflat=0, nflatsmall=0; int W=getenv("W")!=0;
  #pragma omp parallel
  { ll *R=calloc(m,sizeof(ll)); ll *touch=malloc(sizeof(ll)*m); char *seen=calloc(m,1);
  #pragma omp for schedule(dynamic,64) reduction(+:nflat)
  for(ll u=1;u<m;u++){ if(gcd(u,m)!=1) continue;
    int bad=0; ll nt=0;
    for(ll j=0;j<nk && !bad;j++){ ll k=ak[j], A=a[k], sh=(k%m)*u%m;
      for(ll t=0;t<nz;t++){ ll d=pi[t]+sh; if(d>=m)d-=m; if(!seen[d]){seen[d]=1;touch[nt++]=d;}
        ll v=(R[d]+=A*ps[pi[t]]); if(v>1||v<-1){bad=1; if(W){ ll c=(d-sh+m)%m; printf("C %lld %lld %lld %lld\n",u,k,c,v);} break;} } }
    if(!bad){ ll z=0; for(ll d=0;d<m;d++) if(R[d]) z++;
      nflat++; printf("  m=%lld flat class u=%lld (residual nonzero %lld)\n",m,u,z); fflush(stdout); }
    for(ll i=0;i<nt;i++){ R[touch[i]]=0; seen[touch[i]]=0; }
  }
  // primes s < t < m: restricted window c < t
  #pragma omp for schedule(dynamic,16) reduction(+:nflatsmall)
  for(ll t=pr[np-1]+1;t<m;t++){ if(!isprime(t)) continue; ll u=t%m;
    int bad=0; ll j=0; ll nt=0;
    for(ll k=0;k<=ph && !bad;k++){
      if(j<nk && ak[j]==k){ ll A=a[k], sh=k*u%m; for(ll x=0;x<nz;x++){ ll d=pi[x]+sh; if(d>=m)d-=m; if(!seen[d]){seen[d]=1;touch[nt++]=d;} R[d]+=A*ps[pi[x]]; } j++; }
      ll sh=k*u%m; for(ll c=0;c<t;c++){ ll d=c+sh; if(d>=m)d-=m; if(R[d]>1||R[d]<-1){bad=1; if(W) printf("T %lld %lld %lld %lld\n",t,k,c,R[d]); break;} }
    }
    if(!bad){ nflatsmall++; printf("  FLAT small t=%lld n=%lld\n",t,m*t); fflush(stdout); }
    for(ll i=0;i<nt;i++){ R[touch[i]]=0; seen[touch[i]]=0; }
  }
  free(R); free(touch); free(seen); }
  for(int i=0;i<np;i++) printf("%lld ",pr[i]);
  printf("m=%lld A(m)=%lld flatclasses=%d flat_small_t=%d\n",m,Am,nflat,nflatsmall);
  return 0;
}
