// Integer verification of the neighboring supports criterion.
// Usage: c++ -O3 -std=c++17 sweep.cpp -o sweep && ./sweep 5 19
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <tuple>
using namespace std;
using V = vector<int>;
int mod(int a,int n){return (a%n+n)%n;}
bool prime(int a){if(a<2)return false;for(int d=2;d*d<=a;++d)if(a%d==0)return false;return true;}
int mask(int a){return a==1?1:2;}
struct Atom{int b,c,sg;};
struct Stats{long long cells=0,bad=0,dirs=0,peaks=0;};
struct Search{
 int p,q,n,g;
 V P,C;vector<Atom> H;
 Search(int p,int q):p(p),q(q),n(p*q),g((p-1)*(q-1)),P(n),C(n){
  for(int i=0;i<n;i+=p)for(int j=i;j<n;j+=q)P[j]++;
  for(int i=n-1;i>0;i--)P[i]-=P[i-1];
  for(int j=0;j<p;j++)C[j]=1,C[q+j]=-1;
  for(int b=0;b<=g;b++)if(P[b]) for(int c=0;c<n;c++)if(C[c])H.push_back({b,c,P[b]*C[c]});
 }
 V rows(int x){
  V T(g*n);
  for(int i=0;i<g;i++)for(int z=0;z<n;z++)
   T[i*n+z]=(i?T[(i-1)*n+z]:0)+P[i]*C[mod(z-i*x,n)];
  return T;
 }
 // signs of products T[k,z] T[k+j,z+w] over all complete rows k
 V hits(const V& T){
  V hit((n+2)*n);
  for(int j=0;j<g;j++)for(int k=0;k+j<g;k++)
   for(int z=0;z<n;z++)if(int a=T[k*n+z])
    for(int l=0;l<n;l++)if(int b=T[(k+j)*n+l])
     hit[j*n+mod(l-z,n)]|=mask(a*b);
  return hit;
 }
 void infinite(int x,int y,const V &hit,Stats &stats){
  // beta = v/r. At each open Farey cell a/b < beta < c/d
  // take the mediant. Sort atoms by (atom.b * beta + atom.c * y) mod n.
  const int N=H.size(); V pos(N),res(N),ids(N);
  for(int i=0;i<N;i++)res[i]=mod((H[i].b+H[i].c*x)*y,n);
  int a=0,b=1,c=1,d=g;
  int old=-1;
  ++stats.dirs;
  while(a<n*b){
   int L=a+c,B=b+d;
   for(int i=0;i<N;i++)pos[i]=(H[i].b*L+mod(H[i].c*y,n)*B)%(n*B);
   ++stats.cells;
   bool ok=false;
   // Try the start of the previous certificate first.
   auto test=[&](int i,int j){
    int dist=mod(pos[j]-pos[i],n*B);
    assert(dist>0);
    int J=dist/B,w=mod(res[j]-res[i],n);
    int bit=mask(H[i].sg*H[j].sg);
    return (hit[J*n+w]&bit) && (dist%B==0 || (hit[(J+1)*n+w]&bit));
   };
   if(old>=0){
    int first=0,best=n*B+1;
    for(int j=0;j<N;j++)if(j!=old){
     int dist=pos[j]-pos[old];if(dist<0)dist+=n*B;
     if(dist<best)best=dist,first=j;
    }
    ok=test(old,first);
   }
   if(!ok){
    iota(ids.begin(),ids.end(),0);
    sort(ids.begin(),ids.end(),[&](int i,int j){return pos[i]<pos[j];});
    for(int k=0;k<N;k++)if(test(ids[k],ids[(k+1)%N])){
     old=ids[k];ok=true;break;
    }
   }
   if(!ok){
    ++stats.bad;
    if(stats.bad<=6)cout<<"unresolved x="<<x<<" y="<<y<<" beta in ("<<a<<"/"<<b<<","<<c<<"/"<<d<<")"<<endl;
   }
   int k=(g+b)/d;
   int e=k*c-a,f=k*d-b;
   a=c;b=d;c=e;d=f;
  }
  assert(a==n*b);
 }
 void run(){
  Stats stats;
  for(int x=1;x<n;x++)if(gcd(x,n)==1){
   V T=rows(x);
   if(any_of(T.begin(),T.end(),[](int v){return abs(v)>1;})){stats.peaks++;continue;}
   auto hit=hits(T);
   cout<<"full flat rows x="<<x<<endl;
   for(int y=1;y<n;y++)if(gcd(y,n)==1)infinite(x,y,hit,stats);
   cout<<"  cumulative cells "<<stats.cells<<" unresolved "<<stats.bad<<endl;
  }
  cout<<"p="<<p<<" q="<<q<<" peaks="<<stats.peaks<<" directions="<<stats.dirs<<" cells="<<stats.cells<<" unresolved="<<stats.bad<<endl;
 }
};
int main(int argc,char**argv){
 assert(argc==3);
 int p=atoi(argv[1]),q=atoi(argv[2]);assert(prime(p)&&prime(q)&&p>=5&&p<q&&p*q<=100);
 Search(p,q).run();
}
