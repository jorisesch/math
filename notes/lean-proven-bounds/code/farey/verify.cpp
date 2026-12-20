// C++17. All comparisons are exact. No symmetry reduction on R or S.
// g++ -O3 -std=c++17 verify.cpp -o verify && ./verify
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

template<int p,int q>
class Search {
    static constexpr int M=p*q, D=(p-1)*(q-1), H=D/2;
    using Row=array<int,M>;
    using Table=array<Row,M>;
    Row P{}, B{};
    vector<int> support, shifts, units;
    vector<pair<int,int>> samples;
    // G[t+1][z][k] is the sum up to cutoff t. G[0] is identically zero.
    vector<Table> G=vector<Table>(H+1);
    Table T{};
    array<Row,H> low{}, high{};
    static int mod(int x) { return (x%M+M)%M; }

    void make_table(int R,int S) {
        for (int t=0;t<H;t++) for (int z=0;z<M;z++) {
            T[t][z]=0;
            for(int u:shifts) {
                int i=mod(z-u*R);
                if(i<=t) T[t][z]+=B[u]*P[i];
            }
        }
        for(int t=0;t<H;t++) for(int z=0;z<M;z++) {
            int mn=10000, mx=-10000;
            for(int k=0;k<M;k++) {
                int prev=G[t][z][k], next=prev;
                for(int v:shifts) if(mod(k-v*S)==t)
                    next+=B[v]*T[t][mod(z-v*S)];
                G[t+1][z][k]=next;
                mn=min(mn,min(prev,next));
                mx=max(mx,max(prev,next));
            }
            low[t][z]=mn;
            high[t][z]=mx;
        }
    }

    // For each shift A, state x is k_j+j*A mod M. A step either leaves
    // x unchanged (cutoff cannot fall) or decrements x (cutoff cannot rise).
    int path(int h,int RS,int m,int sign,int A) const {
        Row lo{},hi{};
        for(int j=0;j<=D;j++) {
            Row next_lo, next_hi;
            int z=mod(h-j*RS), w=sign*P[j];
            for(int x=0;x<M;x++) {
                int y=(x+1)%M, k=mod(x-j*A);
                next_lo[x]=max(lo[x],max(lo[y],hi[y]))+w*G[m][z][k];
                next_hi[x]=max(hi[x],max(hi[y],lo[x]))+w*G[m+1][z][k];
            }
            lo=next_lo; hi=next_hi;
        }
        return max(*max_element(lo.begin(),lo.end()),*max_element(hi.begin(),hi.end()));
    }

    // Exact search on a surviving tuple. The floor pattern changes at the
    // points {j*delta}. For a fixed initial fraction, the high cutoffs form
    // a prefix in increasing order of the new fractional parts.
    int farey(int h,int RS,int m,int sign,int A,int upper) const {
        int best=-100000;
        for(auto [a,b]:samples) {
            vector<int> order=support;
            for(int u:support) {
                int x=u*a%b;
                Row diff{}, key{};
                for(int j:support) {
                    int v=x-j*a+b*D; // nonnegative, avoids signed division
                    diff[j]=v/b-D;
                    key[j]=v%b;
                }
                sort(order.begin(),order.end(),[&](int i,int j){return key[i]<key[j];});
                for(int k0=0;k0<M;k0++) {
                    int val=0;
                    Row change{};
                    for(int j:support) {
                        int k=mod(k0-j*A+diff[j]),z=mod(h-j*RS);
                        int w=sign*P[j];
                        val+=w*G[m][z][k];
                        change[j]=w*(G[m+1][z][k]-G[m][z][k]);
                    }
                    best=max(best,val); // empty prefix
                    for(int j:order){ val+=change[j]; best=max(best,val); }
                    if(best>upper) throw logic_error("path upper bound failed");
                    if(best==upper) return best;
                }
            }
        }
        return best;
    }

public:
    Search(){
        for(int i=0;i<M;i++) {
            P[i]=(i>=p?P[i-p]:0)+(i>=q?P[i-q]:0)
                -(i>=p+q?P[i-p-q]:0)+(i==0)-(i==1);
            B[i]=(i<p)-(i>=q && i<p+q);
            if(P[i])support.push_back(i);
            if(B[i])shifts.push_back(i);
            if(gcd(i,M)==1)units.push_back(i);
        }
        if(support.back()!=D || int(units.size())!=D) throw logic_error("setup");
        vector<pair<int,int>> fracs;
        for(int b=1;b<=D;b++)for(int a=0;a<=b;a++)
            if(gcd(a,b)==1)fracs.emplace_back(a,b);
        sort(fracs.begin(),fracs.end(),[](auto x,auto y){
            return x.first*y.second < y.first*x.second;
        });
        for(size_t i=1;i<fracs.size();i++) {
            auto [a,b]=fracs[i-1];auto [c,d]=fracs[i];
            if(b*c-a*d!=1 || b+d<=D)throw logic_error("Farey list");
            samples.emplace_back(a+c,b+d);
        }
    }

    void run(int target) {
        long long tested=0,blocks=0,paths=0,attained=0;
        int raw=-1,dpm=-1,exact=-1;
        set<pair<int,int>> pairs;
        for(int R:units)for(int S:units) {
            make_table(R,S);
            for(int m=0;m<H;m++)for(int h=0;h<M;h++)for(int sign:{-1,1}) {
                ++tested;
                int bound=0;
                for(int j:support) {
                    int z=mod(h-j*R*S),w=sign*P[j];
                    bound+=w*(w>0?high[m][z]:low[m][z]);
                }
                raw=max(raw,bound);
                if(bound<target)continue;
                ++blocks;
                for(int A=0;A<M;A++) {
                    int ub=path(h,R*S,m,sign,A);
                    dpm=max(dpm,ub);
                    if(ub<target)continue;
                    ++paths;
                    int peak=farey(h,R*S,m,sign,A,ub);
                    exact=max(exact,peak);
                    if(peak<target)continue;
                    ++attained;
                    pairs.emplace(R,S);
                    if(peak>target)throw logic_error("larger cell found");
                }
            }
        }
        if(exact!=target)throw logic_error("target not reached");
        cout<<"(p,q) = ("<<p<<","<<q<<")   raw / path / Farey maxima = "
            <<raw<<" / "<<dpm<<" / "<<exact<<"\n"
            <<"blocks tested = "<<tested<<", blocks retained = "<<blocks
            <<", paths retained = "<<paths<<", maximizing tuples = "<<attained<<"\n"
            <<"maximizing inverse pairs";
        for(auto [r,s]:pairs)cout<<" ("<<r<<","<<s<<")";
        cout<<"\n\n"<<flush;
    }
};

int main() {
    Search<3,11>().run(22);
    Search<3,13>().run(26);
    Search<3,17>().run(34);
    Search<3,19>().run(38);
    Search<5,7>().run(44);
}
