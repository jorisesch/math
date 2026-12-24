// Direct independent check. Compile with g++ -O3 -std=c++17 all_classes.cpp.
// Run with assertions enabled without external data files.
#include <array>
#include <cassert>
#include <algorithm>
#include <random>
#include <iostream>
#include <vector>
#include <numeric>
#include <cstdlib>
using namespace std;
using Z=long long;
constexpr int p=5,q=19,r=191,m=p*q*r,s=108869,D=13680,E=m-D;
constexpr Z M=Z(m)*s;
int mod(Z x,int n=m){int a=x%n;return a<0?a+n:a;}
using Poly=array<int,m>;
Poly make(bool reciprocal){
    Poly B{}; B[0]=1;
    for(int a:{1,p*q,p*r,q*r}) {
        if(!reciprocal)for(int j=a;j<m;j++)B[j]+=B[j-a];
        else for(int j=m-1;j>=a;j--)B[j]-=B[j-a];
    }
    for(int a:{p,q,r,m}) {
        if(reciprocal)for(int j=a;j<m;j++)B[j]+=B[j-a];
        else for(int j=m-1;j>=a;j--)B[j]-=B[j-a];
    }
    return B;
}
const Poly A=make(false),H=make(true);
vector<int> S;
// For N=Kst+It+Js, write N-e=i*t+j*s with 0<=i<s.
// Enumerate all nonnegative indices i+as and j-(a+b)t.
struct Term{int R; Z L; int a;};
vector<Term> terms;
int value(int K,int I,Z J,Z t){
    int sum=0;
    for(auto [R,L,c]:terms){
        int i=I-R;
        Z j=K*t+J+L;
        if(i<0){i+=s;j-=t;}
        for(;j>=0;i+=s,j-=t)if(int h=H[i%m]){
            int b=0;
            for(Z l=j;l>=0;l-=t,b++)sum+=c*h*A[b]*H[l%m];
        }
    }
    return sum;
}
vector<int> T;
void check_parents(){
    for(int z:{p,q,r,s})for(int i=2;i*i<=z;i++)assert(z%i);
    for(int i=0;i<m;i++)if(H[i])T.push_back(i);
    assert(S.size()==849 && T.size()==310);
    for(int y=1;y<m;y++)if(gcd(y,m)==1){
        Poly v{};int peak=0;
        for(int b:S){
            for(int j:T)peak=max(peak,abs(v[(b*y+j)%m]+=A[b]*H[j]));
            if(peak>=3)break;
        }
        assert((y==1 || y==m-1) ? peak==1 : peak>=3);
    }
    cout<<"Parent rows passed"<<endl;
    vector<pair<int,int>> candidates;
    for(int i:T)for(int b:S)candidates.push_back({i,b});
    mt19937 gen(7);
    shuffle(candidates.begin(),candidates.end(),gen);
    for(int z=1;z<s;z++){
        bool found=false;
        for(auto [i,b]:candidates){
            bool unique=true;
            for(int j:T)if(j!=i){
                int a=mod((i-j)*z+b,s);
                if(a<m && A[a]){unique=false;break;}
            }
            if(unique){found=true;break;}
        }
        assert(found);
    }
    cout<<"All 108868 isolation checks passed"<<endl;
}
// Deterministic candidates. No probabilistic inference is used.
bool extra(Z t,int y){
    mt19937 gen(72);
    for(int k=0;k<2048;k++){
        int K=k<100?4:k<512?7:15;
        int I,J;
        if(k<32){
            I=(k/4%2?23:0)*r+38;
            J=(k/8%2?23:0)*r+38;
            if(y==1)J=E-J;
            K=k%4+3;
        }else{
            I=T[gen()%T.size()];J=T[gen()%T.size()];
        }
        if(abs(value(K,I,J,t))>=2)return true;
    }
    return false;
}
int main(){
#ifdef NDEBUG
#error Assertions must be enabled
#endif
    array<int,s> inv{};inv[1]=1;
    for(int i=2;i<s;i++) inv[i]=s-Z(s/i)*inv[s%i]%s;
    for(int i=0;i<m;i++) if(A[i]) S.push_back(i);
    check_parents();
    for(int y:{-1,1}){
        int w; Z t;
        int count=0;
        for(w=1;w<s;w++){
            Z t0=y+Z(m)*mod(Z(inv[w]-y)*inv[m],s);
            if(t0<=s)t0+=M;
            for(t=t0;;t+=M){
                assert(mod(w*t,s)==1 && mod(t)==mod(y));
                terms.clear();
                for(int e:S){
                    int R=mod(Z(w)*e,s);
                    terms.push_back({R,(R*t-e)/s,A[e]});
                }
                bool ok=false;
                if(mod(t,M)==mod(y,M)){
                    Z c=y==1?2:Z(E)*s+D-2;
                    int I0=mod(18+c*w,s);
                    Z J0=(18*t+c-I0*t)/s;
                    assert(J0*s==18*t+c-I0*t);
                    ok=abs(value(1,I0,J0,t))>=2;
                } else {
                    for(auto [i,j]:vector<pair<int,int>>{{0,23},{23,0},{23,23},{0,0},{4,23},{23,4},{19,0},{0,19}}){
                        int u=38+i*r,v=38+j*r;
                        if(abs(value(4,u,y==1?E-v:v,t))>=2){ok=true;break;}
                    }
                    if(!ok)ok=extra(t,y);
                }
                if(!ok){cerr<<"Failure "<<y<<" "<<w<<" "<<t<<endl;return 1;}
                count++;
                if(t>=M)break;
            }
        }
        cout<<y<<" checked "<<count<<" representatives"<<endl;
    }
}
