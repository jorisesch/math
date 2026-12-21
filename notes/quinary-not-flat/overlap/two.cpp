// Two-prime class formula for Phi_{m s t}, m = pqr:
//   a_{mst}(n) = sum_{b=0}^{D} a_b * Q(K; i mod m, j mod m),   n - b = K s t + i t + j s, 0<=i<s, 0<=j<t,
//   Q(K;i,j) = sum_{k+c+e=K} a_k hh(i + c x) hh(j + e y),  hh = period-m coefficients of 1/Phi_m, x = s mod m, y = t mod m.
// usage: two p q r s t mode [args]
//   mode check N seed : compare with the one-prime class formula on N random n
//   mode rand N seed  : height statistics on N random n
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL;
int m,D,E; vector<int> a,h; ll s,t; int x,y; vector<int> Q; // Q[(i*m+j)*(D+1)+K]
vector<int> ser(int n, vector<int> num, vector<int> den){ vector<int> c(n+1); c[0]=1;
  for(int d:num) for(int i=n;i>=d;--i) c[i]-=c[i-d]; for(int d:den) for(int i=d;i<=n;++i) c[i]+=c[i-d]; return c; }
ll inv(ll a_, ll mod){ ll g=mod,xx=0,yy=1,aa=a_%mod; while(aa){ ll q=g/aa; g-=q*aa; swap(g,aa); xx-=q*yy; swap(xx,yy);} return (xx%mod+mod)%mod; }
ll tis, sit; // t^{-1} mod s, s^{-1} mod t
int f(LL n){ int tot=0;
  for(int b=0;b<=D;b++){ if(!a[b]) continue; LL N=n-b; if(N<0) break;
    ll i=(ll)((LL)(N%s)*tis%s), j=(ll)((LL)(N%t)*sit%t);
    LL R=N-(LL)i*t-(LL)j*s; if(R<0) continue; ll K=(ll)(R/((LL)s*t)); if(K>D) { /* beyond table: Q is zero only if truly; handle */ continue; }
    tot+=a[b]*Q[((i%m)*m+(j%m))*(D+1)+K]; }
  return tot; }
// one-prime route: coefficient of Phi_{Mt}, M = m s
int Bs(ll e){ if(e<0) return 0; int tot=0; ll kmax=min((ll)D,e/s); for(ll w=0;w<=kmax;w++) if(a[w]) tot+=a[w]*h[(int)(((e-w*s)%m+m)%m)]<0? 0:0; return tot; }
int main(int c,char**v){ int p=atoi(v[1]),q=atoi(v[2]),r=atoi(v[3]); s=atoll(v[4]); t=atoll(v[5]);
  m=p*q*r; D=(p-1)*(q-1)*(r-1); E=m-D; x=s%m; y=t%m;
  a=ser(D,{p,q,r},{1,p*q,p*r,q*r}); h=ser(m-1,{1,p*q,p*r,q*r},{p,q,r});
  // P[i][k] = sum_w a_w h((i+(k-w)x) mod m)
  vector<int> P((size_t)m*(D+1));
  for(int i=0;i<m;i++) for(int k=0;k<=D;k++){ int sm=0; for(int w=0;w<=k;w++) if(a[w]) sm+=a[w]*h[(i+(ll)(k-w)*x)%m]; P[(size_t)i*(D+1)+k]=sm; }
  Q.assign((size_t)m*m*(D+1),0);
  #pragma omp parallel for schedule(dynamic,8)
  for(int j=0;j<m;j++){ vector<int> hy(D+1); for(int e=0;e<=D;e++) hy[e]=h[(j+(ll)e*y)%m];
    for(int i=0;i<m;i++){ const int*Pi=&P[(size_t)i*(D+1)]; int*Qo=&Q[((size_t)i*m+j)*(D+1)];
      for(int e=0;e<=D;e++) if(hy[e]) for(int K=e;K<=D;K++) Qo[K]+=hy[e]*Pi[K-e]; } }
  tis=inv(t%s,s); sit=inv(s%t,t);
  string mode=v[6]; ll N=atoll(v[7]); mt19937_64 rng(atoll(v[8]));
  LL deg=(LL)D*(s-1)*(t-1);
  if(mode=="check"){ // one-prime class formula: f(n)=sum_j a_M(j) Gper(n-tj), M=m s, G=A(X)H(X^s)
    ll M=(ll)m*s; ll tinv=inv(t%M,M); ll degM=(ll)D*(s-1); int bad=0;
    for(ll it=0;it<N;it++){ LL n=(LL)(rng()%(unsigned long long)(deg/2)); if(it<5) n=it*s*3+it; 
      int tot=0;
      for(int i=0;i<=E;i++) if(h[i]) for(int b=0;b<=D;b++) if(a[b]){ ll e=(ll)i*s+b; ll jj=(ll)((LL)((ll)(((n-e)%M+M)%M))*tinv%M);
        if(jj<=degM && (LL)t*jj<=n){ int B=0; ll km=min((ll)D,jj/s); for(ll w=0;w<=km;w++) if(a[w]) B+=a[w]*h[(int)((jj-w*s)%m)]; tot+=a[b]*h[i]*B; } }
      int g=f(n); if(g!=tot){ bad++; if(bad<5) printf("MISMATCH n=%lld two=%d one=%d\n",(ll)(n%1000000007),g,tot); } }
    printf("check %lld samples, mismatches %d\n",N,bad); }
  else { map<int,ll> hist; LL first=-1; int fv=0;
    for(ll it=0;it<N;it++){ LL n=(LL)(((LL)rng()<<32 ^ rng())%(deg/2)); if(n<0) n=-n; int g=f(n); hist[abs(g)]++; if(abs(g)>=2&&first<0){first=it;fv=g;} }
    printf("s=%lld t=%lld x=%d y=%d tinv/s=%.6f :",s,t,x,y,(double)tis/s); for(auto&kv:hist) printf(" |%d|:%lld",kv.first,kv.second); printf("  first>=2 at sample %lld\n",(ll)first); }
}
