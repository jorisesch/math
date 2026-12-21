#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Vec=vector<int>;
constexpr int cap=222, period=84;
constexpr int limit=12*(cap+period);
Vec series(int length, Vec num, Vec den){
 Vec a(length);a[0]=1;
 for(int d:num)for(int i=length-1;i>=d;--i)a[i]-=a[i-d];
 for(int d:den)for(int i=d;i<length;++i)a[i]+=a[i-d];
 return a;
}
int main(){
 long long count=0,skip=0,hits[5]={};
 for(int r=43;r<=limit;r+=42){
  int m=21*r,D=12*(r-1),E=m-D,k=3*r+5;
  Vec a=series(D+1,{3,7,r},{1,21,3*r,7*r});
  Vec h=series(m,{1,21,3*r,7*r},{3,7,r});
  Vec support,v[3]={Vec(),Vec(m),Vec(m)};
  for(int i=0;i<m;i++)if(h[i])support.push_back(i);
  for(int x:{1,2})for(int b=0;b<=k;b++)if(a[b])for(int w:support)v[x][(w-x*(k-b)+m)%m]+=a[b]*h[w];
  auto val=[&](int x,int u){
    int j=(u%m+m)%m;
    return x>0?v[x][j]:-v[-x][(E-j+m)%m];
  };
  assert(a[k]==0);
  for(int x:{1,-1,2,-2})for(int y:{1,-1,2,-2}){
   if(abs(x)+abs(y)==2)continue;
   struct W{int f,i,j;};
   vector<W> ws;
   for(int f:{1,-1})for(int i=0;i<=6;i++)for(int j=0;j<=6;j++)
    if(h[i]*val(x*f,i)+h[j]*val(-y*f,j)>2)ws.push_back({f,i,j});
   assert(!ws.empty());
   auto test=[&](int d,int l,int delta,W w,int beta){
    auto [f,i,j]=w;
    int I=f==1?i:E-i,J=f==1?E-j:j;
    int b=f*delta<0?beta:D-beta;
    int U=0,V=0;
    for(int z=-beta/abs(delta);z<=max(i/d,j/l);z++){
     int c=b-z*f*delta;
     if(c<0||c>D||!a[c])continue;
     int L=I-f*z*d,R=J+f*z*l;
     if(R>=0&&R<=E&&h[R])U+=a[c]*h[R]*val(x,L);
     if(L>=0&&L<=E&&h[L])V+=a[c]*h[L]*val(y,R);
    }
    return abs(U)+abs(V)>2;
   };
   for(int d=1;d<=6;d++)for(int delta=-D;delta<=D;delta++)if(delta){
    int l=(delta+d*y)*(x>0?1:-1);
    if(abs(x)==2)l=(l+(l%2?m:0))/2;
    l=(l+m)%m;
    for(int L:{l,l+m}){
     if(L<d||(L==l&&L>E))continue;
     count++;
     if(d==1&&l==0&&abs(delta)==1){skip++;continue;}
     for(int beta=0;beta<=2;beta++)for(auto w:ws){
      if(test(d,L,delta,w,beta)){hits[beta]++;goto found;}
     }
     for(int beta=0;beta<=2;beta++)for(int f:{1,-1})for(int i=0;i<7*d;i++)for(int j=0;j<min(7*L,42);j++)if(test(d,L,delta,{f,i,j},beta)){hits[3]++;goto found;}
     if(abs(delta)*7>D)for(int b:{0,1,D,D-1})for(int I:support)for(int J:support){int U=0,V=0;for(int z=-6;z<=6;z++){int c=b-z*delta;if(c<0||c>D||!a[c])continue;int R=J+z*L,T=I-z*d;if(R>=0&&R<=E)U+=a[c]*h[R]*val(x,T);if(T>=0&&T<=E)V+=a[c]*h[T]*val(y,R);}if(abs(U)+abs(V)>2){hits[4]++;goto found;}}
     cerr<<"FAIL "<<r<<" "<<x<<" "<<y<<" "<<d<<" "<<L<<" "<<delta<<endl;
     return 1;
     found:;
    }
   }
  }
  cout<<r<<" "<<count<<" "<<skip;for(auto n:hits)cout<<" "<<n;cout<<endl;
 }
}
