// Compile with g++ -std=c++17 -O3 example.cpp -o example
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
#include <iterator>
#include <cstdint>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <random>
using namespace std;
using Z=long long;
constexpr int r=133571,m=95*r,s=8*m-1,D=72*(r-1),E=m-D;
bool prime(int n){for(int j=2;j*j<=n;j++)if(n%j==0)return false;return true;}
int inv(int a){Z b=s-2,v=1,w=a;for(;b;b/=2,w=w*w%s)if(b%2)v=v*w%s;return int(v);}
struct Window{int i,j,z;};
int C[95]={},P[80]={};
vector<int> G={0,1,2,3,4,19,20,21,22,23};
vector<int> A(D+1);
// Exact second pass. Never form the degree Kst+It+Js.
using Wide=__int128_t;
constexpr Z M=Z(m)*s;
int mod(Z a,int n=m){return (a%n+n)%n;}
struct Row{int R,L,a; Z gap;};
struct Point{int K,I,J;};
vector<int> support;
vector<Row> rows;
int H(int j){
    int i=mod(j),b=i/r;
    if(i%r>72 || (b>=5 && (b<19 || b>=24)))return 0;
    return (b<5?1:-1)*P[i%r];
}
int coefficient(Point p,int y){
    int val=0;
    for(auto u:rows){
        int alpha=p.I<u.R, beta=p.J>=u.gap;
        for(int z=alpha;z<=p.K+beta;z++){
            int h=H(p.I-u.R-z);
            if(!h)continue;
            for(int v=-beta;v<=p.K-z;v++)
                val+=u.a*h*H(p.J+u.L+y*v)*A[p.K-z-v];
        }
    }
    return val;
}
void scan(vector<int> const& left,int y){
    int done=0,miss=0,maxtries=0,special=0;
    for(int w:left){
        Z t0=y+Z(m)*mod(Z(inv(w)-y)*inv(m),s);
        if(t0<=s)t0+=M;
        for(Z t=t0;;t+=M){
            assert((Wide(w)*t)%s==1 && mod(t)==mod(y));
            // The sign theorem applies to t = y mod ms.
            if(w==mod(y,s)){
                assert((t-y)%M==0);
                special++;
                if(t>=M)break;
                continue;
            }
            rows.clear();
            for(int e:support){
                int R=Z(e)*w%s;
                Z L=(Wide(R)*t-e)/s;
                assert(L>=0 && L<t && Wide(R)*t-Wide(L)*s==e);
                rows.push_back({R,mod(L),A[e],t-L});
            }
            bool ok=false;
            mt19937 gen(803);
            for(int k=0;k<2000;k++){
                int i,j,K;
                if(k<100){i=G[k/10]*r+38;j=G[k%10]*r+38;K=4;}
                else {i=G[gen()%10]*r;
                    i+=gen()%73;
                    j=G[gen()%10]*r;
                    j+=gen()%73;
                    K=gen()%17;}
                Point p{K,i,y==1?E-j:j};
                int z=coefficient(p,y);
                if(abs(z)>=2){
                    ok=true;
                    maxtries=max(maxtries,k+1);
                    if(getenv("PRINT_WITNESSES"))
                        cout<<"W "<<y<<" "<<w<<" "<<t<<" "<<K<<" "<<p.I<<" "<<p.J<<" "<<z<<"\n";
                    break;
                }
            }
            if(!ok){if(miss<10)cout<<"miss "<<w<<" "<<t<<endl;miss++;}
            done++;
            if(t>=M)break;
        }
    }
    cout<<y<<" exact "<<done<<" sign theorem "<<special<<" misses "<<miss<<" max tries "<<maxtries<<endl;
    assert(!miss && done==(y==1?2439:2699) && special==(y==1?1:2));
}

int main(){
    assert(prime(r)&&prime(s)&&r%95==1);


    for(int b:G)C[b]=b<5?1:-1;
    for(int i=0;i<=72;i++)for(int j=0;j<=i;j+=5)if((i-j)%19==0)P[i]++;
    for(int i=72;i;i--)P[i]-=P[i-1];
    vector<int> inverse(D+1);
    for(int j=0;j<=72;j++)for(int b:G)if(j*r+b<=D)A[j*r+b]+=P[j]*C[b];
    for(int e=95;e<=D;e++)A[e]+=A[e-95];
    // Both offsets are within 72 of block starts and K <= 16.
    for(int e=0;e<=D;e++)if(A[e] && min(e%r,r-e%r)<=160)support.push_back(e);
    vector<Window> W[5];
    for(int k:{3,4})for(int i=0;i<=72+k;i++)for(int j=0;j<=72+k;j++){
        int z=0;
        for(int u=0;u<=min(k,i);u++)for(int v=0;v<=min(k-u,j);v++)
            z+=P[i-u]*P[j-v];
        if(z)W[k].push_back({i,j,z});
        if(k==4&&i==38&&j==38)assert(z==2);
    }
    // Necessary signed interference at all 100 translated positions.
    for(int y:{-1,1}){
        vector<int> left;
        int step=0;
        for(int c:G)for(int d:G){
            int X=38+c*r,Y=38+d*r,I=X,J=y==1?E-Y:Y;
            vector<int> hit;
            for(auto cuts:{pair<int,int>{1,0},{0,0},{1,1}}){
                auto [a,b]=cuts;
                int lo=a?(b?s-J:I+1):1,hi=a?s-1:I;
                for(int h:G)for(int l:G)for(auto [i,j,z]:W[4-a+b]){
                    int e=(m-y*((h+l)*r+i+j-X-Y+a-b))%m;
                    if(e==0||e>D||A[e]*C[h]*C[l]*z*C[c]*C[d]>=0)continue;
                    int residue=(m+X-a-h*r-i)%m;
                    int first=lo+((residue-lo)%m+m)%m;
                    if(first>hi)continue;
                    if(!inverse[e])inverse[e]=inv(e);
                    for(int R=first;R<=hi;R+=m)hit.push_back(Z(R)*inverse[e]%s);
                }
            }
            sort(hit.begin(),hit.end());
            hit.erase(unique(hit.begin(),hit.end()),hit.end());
            if(!step)left.swap(hit);
            else{
                vector<int> shared;
                set_intersection(left.begin(),left.end(),hit.begin(),hit.end(),back_inserter(shared));
                left.swap(shared);
            }
            step++;
            if(step==1||step==10||step==100)cout<<y<<" "<<step<<" "<<left.size()<<endl;
        }
        assert(left.size()==(y==1?1222u:1352u));
        scan(left,y);
    }
}
