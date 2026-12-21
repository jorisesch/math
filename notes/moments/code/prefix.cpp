#include <iostream>
#include <vector>
#include <map>
#include <cassert>
#include <algorithm>
using namespace std;
void check(int p,int q,int r){
 int m=p*q*r,D=(p-1)*(q-1)*(r-1),E=m-D;
 vector<int>a(m),h(m),A,H;a[0]=h[0]=1;
 for(int n:{1,p,q,r,p*q,p*r,q*r}){
   bool one=n==p||n==q||n==r;
   auto &num=one?a:h,&den=one?h:a;
   for(int j=m-1;j>=n;--j)num[j]-=num[j-n];
   for(int j=n;j<m;++j)den[j]+=den[j-n];
 }
 for(int j=0;j<m;j++){if(a[j])A.push_back(j);if(h[j])H.push_back(j);}
 assert(A.back()==D && H.back()==E);
 cout<<m<<endl;
 for(int mode:{0,1})for(int y:{1,-1}){
   map<int,int>C;vector<int>B;
   vector<int> z(m*m);
   for(int v=1;v<m;++v){
     vector<int> touched;
     int best=-1;
     for(int k:H){
       for(int i:A)for(int j:H){
         int row=(j+k*v)%m, col=i+(y==1?k:E-k);
         int pos=row*m+col;
         if(!z[pos])touched.push_back(pos);
         z[pos]+=h[k]*a[i]*h[j];
         if(abs(z[pos])>=2 && (mode==0 || (j<v && i<m-1))){best=k;break;}
       }
       if(best>=0)break;
     }
     for(int pos:touched)z[pos]=0;
     if(best<0)B.push_back(v);
     ++C[best];
   }
   cout<<(mode?"short":"full")<<" "<<y<<"  ";for(auto [i,n]:C)cout<<i<<":"<<n<<" ";
   cout<<"exceptions ";for(int j:B)cout<<j<<",";cout<<endl;
 }
}
int main(){check(3,5,29);check(3,5,31);check(3,5,59);check(3,5,61);check(3,7,43);}
