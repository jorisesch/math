// Height of Phi_n for squarefree odd n given as list of primes, directly from
// Phi_n = prod_{d|n} (1-x^d)^{mu(n/d)}, coefficients up to degree phi(n)/2 (palindromic).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int main(int argc,char**argv){ int np=argc-1; ll pr[16]; ll n=1, ph=1;
  for(int i=0;i<np;i++){pr[i]=atoll(argv[1+i]); n*=pr[i]; ph*=pr[i]-1;}
  ll N=ph/2+1; ll *a=calloc(N,sizeof(ll)); a[0]=1;
  for(int pass=0;pass<2;pass++) for(int S=0;S<(1<<np);S++){ ll d=1; int sz=0;
    for(int i=0;i<np;i++) if(S>>i&1){d*=pr[i];sz++;}
    int mu=((np-sz)%2==0)?1:-1; if(d>=N) continue;
    if(pass==0&&mu==1) for(ll i=N-1;i>=d;i--) a[i]-=a[i-d];
    if(pass==1&&mu==-1) for(ll i=d;i<N;i++) a[i]+=a[i-d]; }
  ll H=0; for(ll i=0;i<N;i++){ll v=llabs(a[i]); if(v>H)H=v;}
  printf("n=%lld phi=%lld height=%lld\n",n,ph,H); }
