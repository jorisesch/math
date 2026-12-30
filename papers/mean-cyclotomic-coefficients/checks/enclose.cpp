// Enclose the means e_n and g_n for all 1 <= n <= N, with N <= 5040.
// c++ -std=c++17 -O3 -pthread enclose.cpp -o enclose
// ./enclose 5040 > intervals.txt
// Requires GCC or Clang with signed 128-bit integers and overflow builtins.
#include <future>
#include <algorithm>
#include <string>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

using Z = __int128;
const Z scale = Z(1) << 66;
Z add(Z x, Z y) {
    Z z;
    if (__builtin_add_overflow(x,y,&z)) throw overflow_error("sum");
    return z;
}
Z sub(Z x, Z y) {
    Z z;
    if (__builtin_sub_overflow(x,y,&z)) throw overflow_error("difference");
    return z;
}
Z mul(Z x, Z y) {
    Z z;
    if (__builtin_mul_overflow(x,y,&z)) throw overflow_error("product");
    return z;
}

// An interval [lo,hi] divided by scale. Integer division rounds toward zero.
struct I { Z lo, hi; };
// Enclose (p*a + b)/(p+1), where a omits p and b includes p.
I average(I a, I b, int p) {
    Z l = add(mul(p,a.lo),b.lo), h = add(mul(p,a.hi),b.hi);
    return {sub(l,l<0 ? p : 0)/(p+1), add(h,h>0 ? p : 0)/(p+1)};
}
using Poly = vector<I>;
using Terms = vector<pair<int,int>>;

// Multiply by (1-x^d)^s modulo x^(L+1).
void factor(Poly& a, int d, int s) {
    int L = int(a.size())-1;
    if (s == 1) {
        for (int i=L; i>=d; --i)
            a[i] = {sub(a[i].lo,a[i-d].hi),sub(a[i].hi,a[i-d].lo)};
    } else {
        for (int i=d; i<=L; ++i)
            a[i] = {add(a[i].lo,a[i-d].lo),add(a[i].hi,a[i-d].hi)};
    }
}

vector<int> primes;
// terms lists all products d <= L of selected primes, with s=z*mu(d).
// F(x) = product of (1-x^d)^mu(d) over those products, including d=1.
// a is exactly F^z of these selected primes. The return value averages
// over choices from primes[k] to primes[top], conditional on
// including all the odd prime divisors of t. Two levels of branching
// may run concurrently. The arithmetic order is deterministic.
Poly oddMean(Poly a, Terms terms, int k, int top, int t, int depth) {
    int L = int(a.size())-1;
    if (k>top) return a;
    int end=top;
    while (top>=k && primes[top]*primes[k]>L) --top;
    if (k<=top) {
        int p=primes[k];
        bool forced = t%p==0;
        Poly omitted;
        future<Poly> task;
        if (!forced) {
            if (depth>0)
                task=async(launch::async,oddMean,a,terms,k+1,top,t,depth-1);
            else
                omitted=oddMean(a,terms,k+1,top,t,0);
        }
        Terms next=terms;
        for (auto [d,s] : terms) if (d*p<=L) {
            factor(a,d*p,-s);
            next.emplace_back(d*p,-s);
        }
        a=oddMean(std::move(a),std::move(next),k+1,top,t,max(0,depth-1));
        if (task.valid()) omitted=task.get();
        if (!forced)
            for (int i=0; i<=L; ++i) a[i]=average(omitted[i],a[i],p);
    }
    // A prime p with no possible interaction contributes F(x^p)^(-z)
    // if forced, and (p + F(x^p)^(-z))/(p+1) otherwise.
    for (int j=top+1; j<=end; ++j) {
        int p=primes[j];
        Poly b=a;
        for (auto [d,s] : terms) if (d*p<=L) factor(b,d*p,-s);
        if (t%p==0) a.swap(b);
        else for (int i=p; i<=L; ++i) a[i]=average(a[i],b[i],p);
    }
    return a;
}

bool prime(int p) {
    if (p<2) return false;
    for (int d=2; d*d<=p; ++d) if (p%d==0) return false;
    return true;
}

// Outward rounding for signed m and positive d.
I times(I a, int m, Z d) {
    if (d<=0) throw logic_error("denominator");
    if (m<0) swap(a.lo,a.hi);
    Z l=mul(m,a.lo), h=mul(m,a.hi);
    return {sub(l,l<0 ? d-1:0)/d, add(h,h>0 ? d-1:0)/d};
}

I plusI(I a,I b) {
    return {add(a.lo,b.lo),add(a.hi,b.hi)};
}

string decimal(Z a) {
    if (a<0) return "-"+decimal(sub(0,a));
    if (a<10) return string(1,char('0'+a));
    return decimal(a/10)+char('0'+a%10);
}

Poly start(int z,int L,int t,int depth) {
    Poly a(L+1);
    a[0]={scale,scale};
    factor(a,1,z);
    int top=int(upper_bound(primes.begin(),primes.end(),L)-primes.begin())-1;
    return oddMean(std::move(a),{{1,z}},0,top,t,depth);
}

int main(int argc,char**argv) {
    int N=argc>1?stoi(argv[1]):5040;
    if (N<1 || N>5040) return 2;
    for (int p=3; p<=N; p+=2) if (prime(p)) primes.push_back(p);
    Poly e(N+1),g(N+1);
    for (int t=1; t<=N; ++t) {
        int L=N/t;
        Z den=6*t;
        // Include the probability cost even for primes above L.
        for (int p:primes) if (t%p==0) den=mul(den,p+1);
        int depth=L>2400 ? 2 : 0;
        future<Poly> task;
        if (depth) task=async(launch::async,start,1,L,t,depth);
        Poly a=start(-1,L,t,depth);
        Poly b=task.valid()?task.get():start(1,L,t,depth);
        for (int j=1; j<=L; ++j) {
            int m=2*(t%2)+(j%2?-1:1);
            I term=times(plusI(a[j],b[j]),m,den);
            if (t==1) g[j]=term;
            e[t*j]=plusI(e[t*j],term);
        }
    }
    cout << "scale " << decimal(scale) << '\n';
    for (int n=1; n<=N; ++n) {
        if (e[n].lo>e[n].hi || g[n].lo>g[n].hi)
            throw logic_error("invalid interval");
        cout << n << ' ' << decimal(e[n].lo) << ' ' << decimal(e[n].hi)
             << ' ' << decimal(g[n].lo) << ' ' << decimal(g[n].hi) << '\n';
    }
}
