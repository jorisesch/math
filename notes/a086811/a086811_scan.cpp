// Exact simultaneous scan of A086811 through N. See A086811.md.
// Compile with c++ -std=c++17 -O3 a086811_scan.cpp -lgmpxx -lgmp -o scan
// ./scan 3076 > values.txt
// All coefficients and weights are GMP integers. The timer only measures CPU cost.
#include <vector>
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cstdlib>
#include <ctime>
#include <gmpxx.h>
#include <iostream>
using namespace std;
using V=vector<mpz_class>;
using P=vector<pair<int,int>>;
static vector<int> primes;
int L,t;
static V sums;
static size_t countleaves=0;

// Multiply A by (1-X^d)^s modulo X^(N+1). In the inverse case the
// ascending loop is the coefficient recurrence for division by 1-X^d.
template<class T> static inline void mul(vector<T> &A, int d, int s){
  int N=int(A.size())-1;
  if(s==1){
    for(int j=N;j>=d;--j) A[j]-=A[j-d];
  } else {
    for(int j=d;j<=N;++j) A[j]+=A[j-d];
  }
}

// This prime has no possible interaction with any unassigned prime.
// b(Y) = F_selected(Y)^(-s). Multiply by b(X^p) plus the omission
// weight (p or zero). Descend so every source coefficient is still old.
static void large(V &A, int p, const P &terms, int s) {
  int J=L/p;
  vector<mpz_class> b(J+1);b[0]=1;
  for(auto [d,e]:terms) if(d<=J)mul(b,d,-s*e);
  bool forced=t%p==0;
  for(int j=L;j>=0;--j){
    if(!forced) A[j]*=p+1;
    for(int i=1;i*p<=j;i++)if(b[i]!=0)mpz_addmul(A[j].get_mpz_t(),A[j-i*p].get_mpz_t(),b[i].get_mpz_t());
  }
}

// The unassigned primes are primes[k..top]. Each (d,e) in terms gives
// a squarefree product of selected primes d <= L and its sign e = mu(d).
// A contains F_selected^s times the factors already averaged. The integer
// weight includes excluded small primes and primes beyond the degree bound.
static void dfs(V A,int k,int top,P terms,const mpz_class &weight,int s){
  int p=primes[k];
  for(;top>=k && primes[top]>L/p;--top){
    if(primes[top]*primes[top]<=L) break;
    large(A,primes[top],terms,s);
  }
  if(p*p>L){
    for(;top>=k;--top)large(A,primes[top],terms,s);
    for(int i=1;i<=L;++i){
      A[i]*=i;
      mpz_addmul(sums[i*t].get_mpz_t(),A[i].get_mpz_t(),weight.get_mpz_t());
    }
    ++countleaves;
    return;
  }
  // Exclude p where allowed, then include p by adjoining every product pd.
  if(t%p!=0) dfs(A,k+1,top,terms,weight*p,s);
  int sz=terms.size();
  for(int i=0;i<sz;++i){
    auto [d,e]=terms[i];
    if(p*d>L)continue;
    terms.emplace_back(p*d,-e);
    mul(A,p*d,-s*e);
  }
  dfs(std::move(A),k+1,top,std::move(terms),weight,s);
}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):256;
 if(N<2 || N>3076) { cerr<<"Expected 2 <= N <= 3076"<<endl;return 2; }
 for(int i=2;i<=N;++i){
   bool f=true;
   for(int p: primes){if(p*p>i)break;if(i%p==0){f=false;break;}}
   if(f)primes.push_back(i);
 }
 sums.resize(N+1);
 // Reuse a single polynomial for every n=i*t with this t.
 for(t=1;t<=N;t++){
   if(t==2) fprintf(stderr,"t1 %.2fs\n",double(clock())/CLOCKS_PER_SEC);
   L=N/t;
   int top=upper_bound(primes.begin(),primes.end(),L)-primes.begin()-1;
   mpz_class wt=1;
   for(int p:primes)if(p>L && t%p!=0)wt*=p+1;
   for(int s:{1,-1}) {
     V A(L+1);A[0]=1;
     mul(A,1,s);
     dfs(std::move(A),0,top,{{1,1}},wt,s);
   }
 }
 // At row i remove the factor 2 and the choices for primes in (i,N].
 mpz_class scale=2, prefix=1;
 for(int p:primes) scale*=p+1;
 int k=0;
 for(int i=1;i<=N;++i){
   if(k<primes.size()&&primes[k]==i) {++k;prefix*=i+1;scale/=i+1;}
   if(sums[i]%scale!=0){cerr<<"nonintegral b at "<<i<<endl;return 1;}
   sums[i]/=scale;
   cout<<i<<" "<<sums[i]<<'\n';
   if(i>=2 && sums[i]<=0)cerr<<"nonpositive b at "<<i<<endl;
 }
 fprintf(stderr,"total %.2fs %zu leaves\n",double(clock())/CLOCKS_PER_SEC,countleaves);
}
