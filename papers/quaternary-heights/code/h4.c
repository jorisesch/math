// Height of Phi_{pqrs} for distinct odd primes (or the inclusion-exclusion analogue for coprime ints).
// Phi = (1-x) * prod_pairs (1-x^{ab}) / ( prod_primes (1-x^a) * prod_triples (1-x^{abc}) ), coefficients 0..phi/2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef long long ll;
static void mul1(int *a, ll N, ll k){ for(ll i=N-1;i>=k;i--) a[i]-=a[i-k]; }
static void div1(int *a, ll N, ll k){ for(ll i=k;i<N;i++) a[i]+=a[i-k]; }
int height4(ll p, ll q, ll r, ll s, int **bufp, ll *capp, int *amax, int *amin){
  ll ph=(p-1)*(q-1)*(r-1)*(s-1), N=ph/2+1;
  if(N>*capp){ free(*bufp); *capp=N; *bufp=malloc(sizeof(int)*N); }
  int *a=*bufp; memset(a,0,sizeof(int)*N); a[0]=1;
  ll P[4]={p,q,r,s};
  // (1-x)/(1-x^p) ; then pairs over primes interleaved
  mul1(a,N,1); div1(a,N,p);           // 1/(1+x+..+x^{p-1})... ok
  mul1(a,N,p*q); div1(a,N,q);
  mul1(a,N,p*r); div1(a,N,r);
  mul1(a,N,p*s); div1(a,N,s);
  mul1(a,N,q*r); div1(a,N,p*q*r);
  mul1(a,N,q*s); div1(a,N,p*q*s);
  mul1(a,N,r*s); div1(a,N,p*r*s);
  div1(a,N,q*r*s);
  int mx=0,mn=0; for(ll i=0;i<N;i++){ if(a[i]>mx)mx=a[i]; if(a[i]<mn)mn=a[i]; }
  *amax=mx; *amin=mn; return mx>-mn?mx:-mn;
}
int main(int argc,char**argv){
  // reads lines "p q r s", prints "p q r s A max min"
  static ll Q[2000000][4]; ll n=0;
  while(n<2000000 && scanf("%lld %lld %lld %lld",&Q[n][0],&Q[n][1],&Q[n][2],&Q[n][3])==4) n++;
  static int H[2000000][3];
  #pragma omp parallel
  { int *buf=NULL; ll cap=0;
    #pragma omp for schedule(dynamic,1)
    for(ll i=0;i<n;i++){ int mx,mn; H[i][0]=height4(Q[i][0],Q[i][1],Q[i][2],Q[i][3],&buf,&cap,&mx,&mn); H[i][1]=mx; H[i][2]=mn; }
    free(buf); }
  for(ll i=0;i<n;i++) printf("%lld %lld %lld %lld %d %d %d\n",Q[i][0],Q[i][1],Q[i][2],Q[i][3],H[i][0],H[i][1],H[i][2]);
}
