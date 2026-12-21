// g++ -O3 -std=c++17 fourth.cpp -o fourth && ./fourth
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z=long long;
int main(){
 const int M=3*5*31*929, d=2*4*30*928;
 vector<int>a(M),h(M);a[0]=h[0]=1;
 for(int n=1;n<M;n++)if(M%n==0){
  int mu=1;for(int p:{3,5,31,929})if(n%p==0)mu=-mu;
  auto &num=mu==1?a:h, &den=mu==1?h:a;
  for(int j=M-1;j>=n;j--)num[j]-=num[j-n];
  for(int j=n;j<M;j++)den[j]+=den[j-n];
 }
 vector<int>H;
 for(int i=0;i<M;i++){
  if(h[i])H.push_back(i);
  assert(abs(a[i])<=1 && abs(h[i])<=1);
 }
 assert(a[d]==1 && H.back()==M-d);
 for(int u:{1,2,4,7,11,464,466,928,930,12347}){
  if(gcd(u,M)!=1)continue;
  vector<int>v(M);
  Z q=0,f=0,o=0,Q=0,F=0,O=0;int peak=0;
  for(int k=0;k<=d;k++){
   int shift=Z(k)*u%M;
   if(a[k])for(int i:H){
    int j=i+shift;if(j>=M)j-=M;
    Z b=v[j],c=(v[j]+=a[k]*h[i]);
    q+=c*c-b*b; f+=c*c*c*c-b*b*b*b; o+=(abs(c)%2)-(abs(b)%2);
    peak=max(peak,abs(v[j]));assert(peak<=40);
   }
   Q+=q;F+=f;O+=o;
  }
  assert(!q && !f && !o && F-Q>=3*(Q-O));
  cout<<u<<" "<<peak<<" "<<Q<<" "<<F<<" "<<O<<" "<<F-Q<<" "<<3*(Q-O)<<endl;
 }
}
