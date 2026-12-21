// g++ -std=c++17 -O3 rays.cpp -o rays && ./rays
#include <iostream>
#include <vector>
#include <cassert>
#include <algorithm>
#include <numeric>
using namespace std;
int main(){
 constexpr int m=465,D=240,E=m-D;
 vector<int>a(m),h(m),A,H;a[0]=h[0]=1;
 for(int n:{1,3,5,31,15,93,155}){
   bool one=n==3||n==5||n==31;
   auto &num=one?a:h,&den=one?h:a;
   for(int j=m-1;j>=n;--j)num[j]-=num[j-n];
   for(int j=n;j<m;++j)den[j]+=den[j-n];
 }
 for(int j=0;j<m;j++){if(a[j])A.push_back(j);if(h[j])H.push_back(j);}
 assert(A.back()==D && H.back()==E);
 for(int b=1;b<=16;b++){
   int width=D+E*b+1;
   vector<int> z(m*width),stamp(m*width);
   for(int y:{-1,1}){
    int maxk=0,miss=0;
    for(int v=1;v<=m;v++){
     if(gcd(gcd(v,b),m)>1)continue;
     int best=-1;
     for(int k:H){
       for(int i:A)for(int j:H){
         int row=(j+k*v)%m, col=i+b*(y==1?k:E-k);
         int pos=row*width+col;
         if(stamp[pos]!=y*v){stamp[pos]=y*v;z[pos]=0;}
         z[pos]+=h[k]*a[i]*h[j];
         if(abs(z[pos])>=2 && (j<v || (b%2==0 && v%2==0))){best=k;break;}
       }
       if(best>=0)break;
     }
     if(best<0){miss++;if(miss<=10)cout<<v<<",";}
     maxk=max(maxk,best);
    }
    cout<<" b="<<y*b<<" max="<<maxk<<" miss="<<miss<<endl;
   }
 }
}
