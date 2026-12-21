// Check s below the short-prefix cutoff. Each unit class uses its shortest required block.
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cassert>
using namespace std;
bool prime(int n){
 for(int i=2;i*i<=n;++i)if(n%i==0)return false;
 return n>1;
}
void check(int p,int q,int r,int cutoff){
 int m=p*q*r, cases=0,miss=0,largest=0;
 for(int s=r+1;s<=cutoff;s++)if(prime(s)){
  int M=m*s,d=(p-1)*(q-1)*(r-1)*(s-1);
  vector<int>a(M),h(M),A,H;
  a[0]=h[0]=1;
  for(int n=1;n<M;n++)if(M%n==0){
   int mu=1;for(int P:{p,q,r,s})if(n%P==0)mu=-mu;
   auto &num=mu==1?a:h,&den=mu==1?h:a;
   for(int j=M-1;j>=n;j--)num[j]-=num[j-n];
   for(int j=n;j<M;j++)den[j]+=den[j-n];
  }
  for(int i=0;i<M;i++){if(h[i])H.push_back(i);if(a[i])A.push_back(i);}
  assert(A.back()==d && H.back()==M-d);
  vector<int>stamp(M),v(M);int id=0;
  for(int b=-16;b<=16;b++){
   int z=abs(b);
   if(z==0 || (m!=465 && z!=1) || (z>8 && z!=12 && z!=14 && z!=16))continue;
   if(m==465 && s>240+32*z)continue;
   for(int L=1;L<=m;L++){
    if(L==m && z==1)continue;
    int u=(L*s+b)%M;
    if(gcd(u,M)!=1)continue;
    int limit=u>s && prime(u)?u:M;
    id++;cases++;
    bool found=false;
    for(int k:A){
     int shift=1LL*k*u%M;
     for(int i:H){
      int x=i+shift;if(x>=M)x-=M;
      if(stamp[x]!=id){stamp[x]=id;v[x]=0;}
      v[x]+=a[k]*h[i];
      if(abs(v[x])>=2 && i<limit){largest=max(largest,k);found=true;break;}
     }
     if(found)break;
    }
    if(!found){if(miss<10)cerr<<"miss "<<m<<" "<<s<<" "<<u<<" "<<b<<endl;miss++;}
   }
  }
 }
 cout<<m<<" "<<cases<<" "<<miss<<" "<<largest<<endl;
}
int main(){
 check(3,5,31,752);
 check(3,5,59,759);
 check(3,5,61,785);
 check(3,7,43,547);
}
