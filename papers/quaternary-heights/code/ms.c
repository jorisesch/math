// For m = p*q*r (distinct odd primes), compute for each u in [1,m) coprime to m:
//   Hfull(u)  = max_{k,c} |S_k(c)|  = A(m*s) for every prime s > m with s = u mod m
//   Hres(u)   = same restricted to c < u = A(m*u) when u itself is a prime > r
// where a_{ms}(sk+c) = S_k(c) = sum_{j<=k} a_m(k-j) psi((u j + c) mod m),
// psi = (1-x)(1-x^pq)(1-x^pr)(1-x^qr)/((1-x^p)(1-x^q)(1-x^r)), deg < m.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef long long ll;
static ll gcd(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
static void mul1(ll *a, ll N, ll k){ for(ll i=N-1;i>=k;i--) a[i]-=a[i-k]; }
static void div1(ll *a, ll N, ll k){ for(ll i=k;i<N;i++) a[i]+=a[i-k]; }
static int isprime(ll n){if(n<2)return 0;for(ll d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
int main(int argc,char**argv){
  ll p=atoll(argv[1]),q=atoll(argv[2]),r=atoll(argv[3]); int verbose=argc>4;
  ll m=p*q*r, ph=(p-1)*(q-1)*(r-1);
  // a = Phi_m = (1-x^p)(1-x^q)(1-x^r) / ((1-x)(1-x^pq)(1-x^pr)(1-x^qr))  (mod x^{ph+1})
  ll *a=calloc(ph+1,sizeof(ll)); a[0]=1;
  mul1(a,ph+1,p); div1(a,ph+1,1); mul1(a,ph+1,q); div1(a,ph+1,p*q); mul1(a,ph+1,r); div1(a,ph+1,p*r); div1(a,ph+1,q*r);
  // ps = psi = (1-x)(1-x^pq)(1-x^pr)(1-x^qr) / ((1-x^p)(1-x^q)(1-x^r)), a polynomial of degree < m
  ll *ps=calloc(m,sizeof(ll)); ps[0]=1;
  mul1(ps,m,1); mul1(ps,m,p*q); div1(ps,m,p); mul1(ps,m,p*r); div1(ps,m,q); mul1(ps,m,q*r); div1(ps,m,r);
  // nonzero support of psi
  ll nz=0; ll *pi=malloc(sizeof(ll)*m); for(ll i=0;i<m;i++) if(ps[i]) pi[nz++]=i;
  int *Hf=calloc(m,sizeof(int)), *Hr=calloc(m,sizeof(int));
  #pragma omp parallel
  { ll *R=malloc(sizeof(ll)*m);
    #pragma omp for schedule(dynamic,1)
    for(ll u=1;u<m;u++){ if(gcd(u,m)!=1) continue; if(u>m-u) continue; // u and -u give same full set
      int wantres = (u>r && isprime(u)) || (m-u>r && isprime(m-u));
      memset(R,0,sizeof(ll)*m); ll mf=0, mr1=0, mr2=0;
      for(ll k=0;k<=ph;k++){ ll ak=a[k]; if(!ak) continue; ll sh=(k*u)%m;
        for(ll t=0;t<nz;t++){ ll c=pi[t]; ll d=c+sh; if(d>=m)d-=m; R[d]+=ak*ps[c]; }
        // after update, R_k(d) = S_k(d - k u). check changed entries
        for(ll t=0;t<nz;t++){ ll c=pi[t]; ll d=c+sh; if(d>=m)d-=m; ll v=R[d]; if(v<0)v=-v; if(v>mf) mf=v; }
        if(wantres){ // restricted maxima need all entries R_k(d) with c=(d-k u) mod m < s; do full sweep
          for(ll d=0;d<m;d++){ ll v=R[d]; if(v<0)v=-v; if(v<=mr1 && v<=mr2) continue; ll c=d-sh; if(c<0)c+=m;
            if(c<u && v>mr1) mr1=v; // s=u
            // s = m-u : multiplier m-u, shift k*(m-u) = -k u
            }
        }
      }
      Hf[u]=Hf[m-u]=mf; Hr[u]=mr1; 
    }
    free(R); }
  // restricted for s=m-u (u>m/2): compute separately with multiplier m-u directly
  #pragma omp parallel
  { ll *R=malloc(sizeof(ll)*m);
    #pragma omp for schedule(dynamic,1)
    for(ll u=m/2;u<m;u++){ if(gcd(u,m)!=1 || !(u>r && isprime(u))) continue;
      memset(R,0,sizeof(ll)*m); ll mr=0;
      for(ll k=0;k<=ph;k++){ ll ak=a[k]; if(!ak) continue; ll sh=(k*u)%m;
        for(ll t=0;t<nz;t++){ ll c=pi[t]; ll d=c+sh; if(d>=m)d-=m; R[d]+=ak*ps[c]; }
        for(ll d=0;d<m;d++){ ll v=R[d]; if(v<0)v=-v; if(v<=mr) continue; ll c=d-sh; if(c<0)c+=m; if(c<u) mr=v; } }
      Hr[u]=mr; }
    free(R); }
  int M=0; ll Mu=0; int Mres=0; ll Mresu=0;
  for(ll u=1;u<m;u++){ if(gcd(u,m)!=1) continue; if(Hf[u]>M){M=Hf[u];Mu=u;} if(u>r&&isprime(u)&&Hr[u]>Mres){Mres=Hr[u];Mresu=u;} }
  printf("%lld %lld %lld  maxLarge %d at u=%lld  maxSmall %d at s=%lld\n",p,q,r,M,Mu,Mres,Mresu);
  if(verbose){ for(ll u=1;u<m;u++){ if(gcd(u,m)!=1) continue; printf("u %lld full %d", u, Hf[u]); if(u>r&&isprime(u)) printf(" small %d",Hr[u]); printf("\n"); } }
}
