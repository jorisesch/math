#include <algorithm>
#include <numeric>
#include <iostream>
#include <vector>
#include <map>
using namespace std;
using V=vector<int>;
V series(int n,V num,V den){
 V a(n+1);a[0]=1;
 for(int d:num)for(int i=n;i>=d;--i)a[i]-=a[i-d];
 for(int d:den)for(int i=d;i<=n;++i)a[i]+=a[i-d];
 return a;
}
bool flat(const V&a){for(int v:a)if(abs(v)>1)return false;return true;}
bool prime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return false;return true;}
#include <cassert>
#include <array>
struct Point{int k,i,j;};
int main(int argc,char**argv){
 int p=3,q=7,r=11;
 if(argc==4){p=atoi(argv[1]);q=atoi(argv[2]);r=atoi(argv[3]);}
 int m=p*q*r,D=(p-1)*(q-1)*(r-1),E=m-D;
 V num={p,q,r},den={1,p*q,p*r,q*r};
 V a=series(D,num,den),h=series(m-1,den,num),I,B;
 for(int i=0;i<=E;i++)if(h[i])I.push_back(i);
 for(int b=0;b<=D;b++)if(a[b])B.push_back(b);
 map<int,vector<V>> P;
 for(int u=1;u<m;u++)if(gcd(u,m)==1){
 V v(m);vector<V> rows;
 bool ok=true;
 for(int b:a){
 rotate(v.begin(),v.begin()+u,v.end());
 for(int i:I){v[i]+=b*h[i];if(abs(v[i])>2)ok=false;}
 if(!ok)break;
 rows.push_back(v);
 }
 if(ok){P[u]=rows;int mx=0;for(auto &row:rows)for(int z:row)mx=max(mx,abs(z));cerr<<"unit "<<u<<" height "<<mx<<endl;}
 }
 assert(flat(a)&&flat(h));
 long long total=0,miss=0;
 for(auto &[x,X]:P)for(auto &[y,Y]:P){
 vector<Point> W;
 auto hit=[](int U,int Vv,int T){return max({abs(U),abs(Vv),abs(U-Vv),abs(U+Vv-T)})>2;};
 for(int k=0;k<=D;k++)for(int i:I)for(int j:I)
 if(hit(h[j]*X[k][i],h[i]*Y[k][j],a[k]*h[i]*h[j]))W.push_back({k,i,j});
 if(W.empty()){cerr<<"generic survives "<<x<<" "<<y<<endl;continue;}
 int inv=1;while(inv*x%m!=1)inv++;
 auto test=[&](int l,int d,int delta){
 ++total;

 // The profile is periodic within a block. On crossing the left
 // boundary subtract the summand from the current block.
 auto value=[&](const V&v,int k,int n){int u=(n%m+m)%m;return v[u]-(n<0?a[k]*h[u]:0);};
 auto at=[&](int k,int i,int j,int b){
 int U=0,Vv=0,T=0;
 for(int z=-min(E/d,D/abs(delta));z<=min(E/d,D/abs(delta));z++){
 int c=b-z*delta;if(c<0||c>D||!a[c])continue;
 int J=j+z*l,N=i-z*d;
 int g=J>=0&&J<=E?h[J]:0,f=N>=0&&N<=E?h[N]:0;
 if(g)U+=a[c]*g*value(X[k],k,N);
 if(f)Vv+=a[c]*f*value(Y[k],k,J);
 T+=a[c]*g*f*a[k];
 }
 return hit(U,Vv,T);
 };
 // Try the endpoint allowing only positive or only negative z.
 for(auto [k,i,j]:W){
 if(i<d&&j+l>E){assert(at(k,i,j,delta>0?D:0));return;}
 if(i+d>E&&j<l){assert(at(k,i,j,delta>0?0:D));return;}
 }
 for(auto [k,i,j]:W)for(int b:B)if(at(k,i,j,b))return;
 ++miss;cout<<x<<" "<<y<<" "<<l<<" "<<d<<" "<<delta<<endl;
 };
 // Primitive relations l*s-d*t=delta. Above E only l modulo m matters.
 for(int d=1;d<=E;d++)for(int delta=-D;delta<=D;delta++)if(delta&&gcd(d,abs(delta))==1){
 int l=((d*y+delta)%m+m)*inv%m;
 if(l>=d&&l<=E)test(l,d,delta);
 test(l<=E?l+m:l,d,delta);
 }
 cerr<<x<<" "<<y<<" "<<W.size()<<" cumulative "<<total<<" "<<miss<<endl;
 }
}
