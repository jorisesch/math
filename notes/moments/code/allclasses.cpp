// g++ -O3 -std=c++17 allclasses.cpp -o allclasses && ./allclasses > certificates.txt
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(){
 constexpr int s=929,M=465*s,d=240*(s-1);
 vector<int>a(M),h(M);a[0]=h[0]=1;
 for(int n=1;n<M;n++)if(M%n==0){
  int mu=1;for(int p:{3,5,31,s})if(n%p==0)mu=-mu;
  auto &num=mu==1?a:h, &den=mu==1?h:a;
  for(int j=M-1;j>=n;j--)num[j]-=num[j-n];
  for(int j=n;j<M;j++)den[j]+=den[j-n];
 }
 vector<int>H,A;
 for(int i=0;i<M;i++){
  if(h[i])H.push_back(i);
  if(a[i])A.push_back(i);
  assert(abs(a[i])<=1 && abs(h[i])<=1);
 }
 assert(A.back()==d && H.back()==M-d);
 vector<int>stamp(M),v(M);
 int count=0,largest=0;
 for(int u=1;u<M;u++){
  if(gcd(u,M)!=1)continue;
  bool found=false;
  for(int k:A){
   if(k>=d)break;
   int shift=1LL*k*u%M;
   for(int i:H){
    int x=i+shift;if(x>=M)x-=M;
    if(stamp[x]!=u){stamp[x]=u;v[x]=0;}
    v[x]+=a[k]*h[i];
    if(abs(v[x])>=2 && (i<u || u<=s)){
     cout<<u<<" "<<k<<" "<<i<<" "<<v[x]<<"\n";
     ++count;largest=max(largest,k);found=true;break;
    }
   }
   if(found)break;
  }
  if(!found)cerr<<"miss "<<u<<"\n";
  if(u%50000==1)cerr<<u<<" "<<count<<" "<<largest<<endl;
 }
 cerr<<count<<" total, largest k "<<largest<<endl;
}
