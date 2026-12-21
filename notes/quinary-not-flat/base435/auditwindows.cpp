#include <bits/stdc++.h>
using namespace std;
constexpr int M=435,D=224;
int mod(int x){return (x%M+M)%M;}
int main(){
 // Read the polynomials in ascending order, supplied by the separate SymPy script.
 int A[D+1],H[M];
 for(int &z:A)if(!(cin>>z))abort();
 for(int &z:H)if(!(cin>>z))abort();
 int first[M][2];
 for(int i=0;i<M;i++){
  first[i][0]=first[i][1]=M;
  for(int j=M-1;j>=0;--j)if(int z=H[j]*H[mod(i+j)])first[i][z>0]=j;
 }
 long long cells=0,num=0,extra=0,maxspan=0;
 // Consecutive terms in the Farey sequence of order D.
 int a=0,b=1,c=1,d=D;
 while(a<b){
  cells++;
  assert(b*c-a*d==1 && b+d>D);
  vector<int> B;
  for(int j=0;j<=D;j++)if(A[j])B.push_back(j);
  int n=B.size();
  sort(B.begin(),B.end(),[&](int i,int j){return i*(a+c)%(b+d)<j*(a+c)%(b+d);});
  int floorB[200],idx[200],r[200],l[200];
  for(int i=0;i<2*n+1;i++){
    idx[i]=B[i%n];floorB[i]=idx[i]*(a+c)/(b+d)-i/n;
  }
  for(int x:{-1,1})for(int y:{-1,1})for(int w=0;w<M;w++){
   num++;
   int u=mod(b*w-a*x-1)+1,v=mod(c*x-d*w-1)+1;
   // If the actual distance to either endpoint is 1, handle t = +/- 1 mod Ms separately.
   if(b==1&&u==1&&y==1)u+=M;
   if(d==1&&v==1&&y==-1)v+=M;
   int s=d*u+b*v,z=c*u+a*v;
   assert(mod(s)==mod(x)&&mod(z)==w);
   for(int i=0;i<=2*n;i++){
    r[i]=idx[i]*z-floorB[i]*s;
    l[i]=mod((r[i]*y-idx[i])*x);
    if(i)assert(r[i]>r[i-1]);
   }
   bool good=false;
   for(int len=1;len<n-1&&!good;len++)for(int i=1;i<=n&&!good;i++){
    int j=i+len;
    int dr=mod(r[j]-r[i]),dl=mod(l[j]-l[i]);
    for(int z0=0;z0<=1;z0++){
     int alpha=first[dr][z0],beta=first[dl][z0^(A[idx[i]]!=A[idx[j]])];
     if(alpha==M||beta==M||alpha>=r[j+1]-r[j]||beta>=r[i]-r[i-1])continue;
     int sum=0;
     for(int k=i;k<=j;k++)sum+=A[idx[k]]*H[mod(alpha+r[j]-r[k])]*H[mod(beta+l[k]-l[i])];
     if(abs(sum)>1){good=true;maxspan=max(maxspan,(long long)len+1);break;}
    }
   }
   if(!good){extra++;if(extra<10)cerr<<b<<" "<<d<<" "<<x<<" "<<y<<" "<<w<<endl;}
  }
  int q=(D+b)/d;
  int e=q*c-a,f=q*d-b;
  a=c;b=d;c=e;d=f;
 }
 cout<<"cells "<<cells<<" classes "<<num<<" misses "<<extra<<" longest interval "<<maxspan<<endl;
 return extra!=0;
}
