#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
const int m=231,D=120,E=111,L=26640;
V series(int n,V num,V den){
 V a(n+1);a[0]=1;
 for(int d:num)for(int i=n;i>=d;--i)a[i]-=a[i-d];
 for(int d:den)for(int i=d;i<=n;++i)a[i]+=a[i-d];
 return a;
}
int main(){
 V a=series(D,{3,7,11},{1,21,33,77}),h=series(m-1,{1,21,33,77},{3,7,11}),I,B;
 for(int i=0;i<=E;i++)if(h[i])I.push_back(i);
 for(int j=0;j<=D;j++)if(a[j])B.push_back(j);
 V prime(E*L+D+1,1),ps;
 for(int i=2;i<(int)prime.size();i++)if(prime[i]){
 ps.push_back(i);for(int j=i+i;j<(int)prime.size();j+=i)prime[j]=0;
 }
 V high(m); vector<vector<V>> profiles(m);
 for(int x=1;x<m;x++)if(gcd(x,m)==1){
 V v(m);
 for(int b:a){rotate(v.begin(),v.begin()+x,v.end());for(int i:I){v[i]+=b*h[i];if(abs(v[i])>2)high[x]=1;}profiles[x].push_back(v);}
 }
 map<pair<int,int>,vector<pair<int,int>>> corners;
 for(int x=1;x<m;x++)if(!profiles[x].empty()&&!high[x])
 for(int y=1;y<m;y++)if(!profiles[y].empty()&&!high[y])
 for(int i:I)for(int j:I)for(int k=0;k<=D;k++){
 int U=h[j]*profiles[x][k][i],Vv=h[i]*profiles[y][k][j],W=a[k]*h[i]*h[j];
 if(abs(U-Vv)>2||abs(U+Vv-W)>2){corners[{x,y}].push_back({i,j});break;}
 }
 long long cnt[8]={};int miss=0;
 for(int s:ps){
 if(s<=11)continue;if(s>L)break;
 int M=m*s,R=E*s+D;
 V H(R+1),Z;
 for(int i:I)for(int b:B)H[i*s+b]+=a[b]*h[i];
 int g=0;
 for(int i=0;i<=R;i++)if(H[i]){
  Z.push_back(i);if(!g&&abs(H[i])>1)g=i;
 }
 V raw; if(s<=m)raw=series(D*(s-1),{1,21,33,77,3*s,7*s,11*s},{3,7,11,s,231,21*s,33*s,77*s});
 auto coeff=[&](int i){return s<=m?raw[i]:profiles[s%m][i/s][i%s%m];};
 int big=-1;
 for(int k=0;k<D&&big<0;k++)
 for(int i=0;i<min(m,s)&&k*s+i<=D*(s-1);i++)if(abs(coeff(k*s+i))>2){big=k*s+i;break;}
 V iso(s,-1);
 auto check=[&](int t){
 if(g&&g<t){cnt[0]++;return;}
 if(big>=0&&t>L&&s>D){cnt[1]++;return;}
 if(big>=0){
 for(int b:{0,D}){
 if(b>=t)continue;
 int v=0;
 for(int j=0;j<=big&&j*t+b<=R;j++)v+=H[j*t+b]*coeff(big-j);
 if(abs(v)>2){cnt[2]++;return;}
 }
 }
 if(s>m&&high[t%m]){
 int u=t%s;
 if(iso[u]<0){
 iso[u]=0;
 for(int b:{0,D}){
 bool alone=true;
 for(int i:I)if(i){int r=(b+s*E-i*u)%s;if(r<=D&&a[r]){alone=false;break;}}
 if(alone){iso[u]=1;break;}
 }
 if(!iso[u]){
 V c(s);for(int i:I)for(int b:B)c[(i*u+b)%s]++;
 iso[u]=find(c.begin(),c.end(),1)!=c.end();
 }
 }
 if(iso[u]){cnt[3]++;return;}
 }
 if(s>m&&!high[s%m]&&!high[t%m]){
 auto uniqueTerm=[&](int i,int b,int u,int v){
 if(v>E*u+D)return true;
 for(int l:I)if(i!=l){
 int c=((long long)(i-l)*u+b)%v;if(c<0)c+=v;
 if(c<=D&&a[c])return false;
 }
 return true;
 };
 for(auto [i,j]:corners.at({s%m,t%m}))for(int b:{0,D})
 if(uniqueTerm(i,b,t,s)&&uniqueTerm(j,b,s,t)){cnt[6]++;return;}
 }
 // For t>R, a residue modulo M suffices here, since all offsets used are <=R.
 V shifts;
 for(int j=1;j<=min(1000,D*(s-1));j++){
 shifts.push_back((long long)j*t%M);
 if(t>R&&!coeff(j))continue;
 for(int z:Z){
 if(z>=t)break;
 int v=coeff(j)*H[z];
 for(int k=1;k<=j;k++){
 int off=z+shifts[k-1];if(off>=M)off-=M;
 if(off<=R)v+=coeff(j-k)*H[off];
 }
 if(abs(v)>1){cnt[4]++;return;}
 }
 }
 cnt[5]++;if(++miss<30)cerr<<"miss "<<s<<" "<<t<<endl;
 };
 for(int t:ps){if(t<=s)continue;if(t>R)break;
 if(t>L&&big>=0&&s>D)break;
 check(t);
 }
 if(!(big>=0&&s>D))for(int v=1;v<s;v++)for(int u=v;u<M;u+=s)if(gcd(u,m)==1)check(M+u);
 if(s%231==1||s%231==230||s==233||s==347){cout<<s;for(auto n:cnt)cout<<" "<<n;cout<<endl;}
 }
 assert(miss==0); cout<<"END";for(auto n:cnt)cout<<" "<<n;cout<<endl;
}
