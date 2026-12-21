// Own enumeration of the large-prime (s > 2DE) four-corner argument, written from the
// paper statement (sections 1-3), not from the supplied code.
// usage: enum p q r      prints surviving residue pairs / relation cases.
#include <bits/stdc++.h>
using namespace std;
int m,D,E; vector<int> a,h,I,B;
vector<int> ser(int n, vector<int> num, vector<int> den){
  vector<int> c(n+1); c[0]=1;
  for(int d:num) for(int i=n;i>=d;--i) c[i]-=c[i-d];
  for(int d:den) for(int i=d;i<=n;++i) c[i]+=c[i-d];
  return c; }
// Q_x(k,z): coefficient of Phi_{mu} at k*u+z, u = x mod m, -u<z<u.
struct Prof{ vector<vector<int>> pos,neg; int height=0; };
Prof prof(int x){ Prof P; P.pos.assign(D+1, vector<int>(m)); P.neg=P.pos;
  for(int k=0;k<=D;k++) for(int z=0;z<m;z++){
    int sp=0,sn=0;
    for(int w=0;w<=k;w++){ int t=a[w]*h[(((k-w)*x+z)%m+m)%m]; sp+=t; if(w<k) sn+=t; }
    P.pos[k][z]=sp; P.neg[k][z]=sn; P.height=max(P.height,abs(sp)); }
  return P; }
int main(int c,char**v){ int p=atoi(v[1]),q=atoi(v[2]),r=atoi(v[3]);
  m=p*q*r; D=(p-1)*(q-1)*(r-1); E=m-D;
  a=ser(D,{p,q,r},{1,p*q,p*r,q*r}); h=ser(m-1,{1,p*q,p*r,q*r},{p,q,r});
  for(int i=0;i<=E;i++) if(h[i]) I.push_back(i);
  for(int b=0;b<=D;b++) if(a[b]) B.push_back(b);
  map<int,Prof> low;
  for(int x=1;x<m;x++) if(__gcd(x,m)==1){ Prof P=prof(x); if(P.height<=2) low[x]=P; }
  printf("m=%d D=%d E=%d L=%d low units:",m,D,E,2*D*E); for(auto&kv:low) printf(" %d(h%d)",kv.first,kv.second.height); puts("");
  long long cases=0,surv=0;
  auto bad=[](int U,int V,int W){ return max(max(abs(U),abs(V)),max(abs(U-V),abs(U+V-W)))>2; };
  for(auto&[x,X]:low) for(auto&[y,Y]:low){
    auto Qv=[&](const Prof&P,int k,long long z){ int rz=((z%m)+m)%m; return z>=0?P.pos[k][rz]:P.neg[k][rz]; };
    // l given as (exact value if small) or (residue, generic large)
    auto uvw=[&](int k,int i,int j,int b,int d,int delta,long long l,int zm,int&U,int&V,int&W){
      U=V=W=0;
      for(int z=-zm;z<=zm;z++){ int cc=b-z*delta; if(cc<0||cc>D||!a[cc]) continue;
        long long J=j+z*l; int N=i-z*d;
        int g=(J>=0&&J<=E)?h[J]:0, f=(N>=0&&N<=E)?h[N]:0;
        if(g) U+=a[cc]*g*Qv(X,k,N);
        if(f) V+=a[cc]*f*Qv(Y,k,J);
        W+=a[cc]*g*f*a[k]; } };
    struct T{int k,i,j;}; vector<T> W0;
    for(int k=0;k<=D;k++) for(int i:I) for(int j:I){ int U,V,W; uvw(k,i,j,0,1,1,0,0,U,V,W); if(bad(U,V,W)) W0.push_back({k,i,j}); }
    if(W0.empty()){ printf("pair %d %d: no witness even without a relation\n",x,y); surv++; continue; }
    int xi=1; while(xi*x%m!=1) xi++;
    long long before=surv;
    auto run=[&](int d,int delta,long long l){
      cases++; int zm=min(E/d,D/abs(delta)); int U,V,W;
      for(auto&t:W0) for(int b:B){ uvw(t.k,t.i,t.j,b,d,delta,l,zm,U,V,W); if(bad(U,V,W)) return; }
      for(int k=0;k<=D;k++) for(int i:I) for(int j:I) for(int b:B){ uvw(k,i,j,b,d,delta,l,zm,U,V,W); if(bad(U,V,W)) return; }
      surv++; printf("survivor x=%d y=%d d=%d delta=%d l=%lld\n",x,y,d,delta,l); };
    for(int d=1;d<=E;d++) for(int delta=-D;delta<=D;delta++) if(delta && __gcd(d,abs(delta))==1){
      int l0=(((d*y+delta)%m+m)%m)*xi%m;
      if(l0>=d && l0<=E && __gcd(l0,d)==1) run(d,delta,l0);   // exact small l
      run(d,delta,(long long)l0+ (l0<=E? m:0) + 0);           // l > E: only residue and sign matter
    }
    fprintf(stderr,"pair %d %d done, cases %lld, survivors %lld\n",x,y,cases,surv);
  }
  printf("cases %lld survivors %lld\n",cases,surv);
}
