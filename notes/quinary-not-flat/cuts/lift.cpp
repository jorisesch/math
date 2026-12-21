#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Vec=vector<int>;
constexpr int N=21, cap=128, period=42;
constexpr int limit=16*(cap+period);
Vec series(int length, Vec num, Vec den){
 Vec a(length);a[0]=1;
 for(int d:num)for(int i=length-1;i>=d;--i)a[i]-=a[i-d];
 for(int d:den)for(int i=d;i<length;++i)a[i]+=a[i-d];
 return a;
}
int main(){
 long long count=0,exc=0;
 for(int r=43;r<=limit;r+=period){
  int m=N*r,D=12*(r-1),E=m-D,k=3*r+1;
  Vec a=series(D+1,{3,7,r},{1,21,3*r,7*r});
  Vec h=series(m,{1,21,3*r,7*r},{3,7,r});
  // Profiles at k, for all offsets. Only nonzero H entries are needed.
  Vec support, v(m);
  for(int i=0;i<m;i++)if(h[i])support.push_back(i);
  for(int b=0;b<=k;b++)if(a[b])for(int w:support)v[(w-k+b+m)%m]+=a[b]*h[w];
  auto val=[&](int sign,int u){
    int j=(u%m+m)%m;
    return (sign==1?v[j]:-v[(E-j+m)%m])-(u<0?a[k]*h[j]:0);
  };
  assert(a[k]==1);
  long long hits[4]={},skip=0;
  for(int x:{1,-1})for(int y:{1,-1}){
   auto test=[&](int d,int l,int delta,int f,int beta){
    int i=x*f==1?4:8,j=y*f==1?8:4;
    int I=f==1?i:E-i,J=f==1?E-j:j;
    int b=f*delta<0?beta:D-beta;
    int sum=0;
    for(int z=-beta;z<=max(i/d,j/l);z++){
     int c=b-z*f*delta;
     if(c<0||c>D||!a[c])continue;
     int L=I-f*z*d,R=J+f*z*l;
     int u=L>=0&&L<=E?h[L]:0,w=R>=0&&R<=E?h[R]:0;
     if(u||w)sum+=a[c]*(w*val(x,L)+u*val(y,R)-a[k]*w*u);
    }
    return abs(sum)>2;
   };
   assert(test(9,9,1,1,0));
   for(int d=1;d<=8;d++)for(int delta=-D;delta<=D;delta++)if(delta){
    int l=((delta+d*y)*x%m+m)%m;
    for(int L:{l,l+m}){
     if(L<d||(L==l&&L>E))continue;
     count++;
     if(d==1&&l==0&&delta==-y){skip++;exc++;continue;}
     int slot=0;
     for(int beta:{0,1})for(int f:{1,-1}){
      if(test(d,L,delta,f,beta)){hits[slot]++;goto found;}
      slot++;
     }
     cerr<<"FAIL "<<r<<" "<<x<<" "<<y<<" "<<d<<" "<<L<<" "<<delta<<endl;
     return 1;
     found:;
    }
   }
  }
  cout<<r;for(auto n:hits)cout<<" "<<n;cout<<" "<<skip<<endl;
 }
 cout<<"END "<<count<<" "<<exc<<endl;
}
