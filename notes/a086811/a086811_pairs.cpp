// Independent exact evaluation of A086811, valid for 2 <= n < 3108.
// c++ -std=c++17 -O3 a086811_pairs.cpp -lgmpxx -lgmp -o pairs
// ./pairs 3076
// ./pairs 3076 --terms   also writes each (t, contribution to 2*b) on stderr
//
// For primes in S, write F_S = product_{m|prod S}(1-X^m)^mu(m).
// Set d = t prod S, t|n, with S containing every prime factor of t.
// The two coefficients for d and dq sum to [X^(n/t)] (F_S + 1/F_S).
// The sign adjustment at d=1 does not affect degrees >= 2.
// Weight by M_n/d = (n/t) prod_{p not in S} p. Divide by 2 at the end.
//
// For odd S, F_{S union {2}}(X) = 1/F_S(-X). After adding both
// exponents +/-1 this handles the prime 2 without branching.
// At exponent L=n/t the weight for 2 is (-1)^L + (t odd ? 2 : 0).
//
// An odd prime p with no remaining possible interactions contributes
// B_p = F_S(X^p)^(-s) when included, or p when omitted (unless p|t).
// Once all odd primes <37 are assigned, no term with three remaining
// primes can occur. Two different pairs cost at least 37*(41+43).
// For one pair p<q the interaction is (1-X^(pq))^s, since the next
// possible odd multiple 3pq exceeds 3107. Its nonconstant terms need
// both primes present. We condition on them by replacing their averaged
// factors G_p, G_q by B_p, B_q using exact scaled series quotients.

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

namespace {
using Integer = mpz_class;
using Poly = std::vector<Integer>;
using Terms = std::vector<std::pair<int, int>>;

void binomial(Poly& a, int d, int s) {
    int n = static_cast<int>(a.size()) - 1;
    if (s == 1) {
        for (int j = n; j >= d; --j) a[j] -= a[j-d];
    } else {
        for (int j = d; j <= n; ++j) a[j] += a[j-d];
    }
}

struct DivisorTerm {
    const std::vector<int>& primes;
    int t, L;

    // Store B_p as a polynomial in Y = X^p.
    Poly included(int p, const Terms& terms, int s) const {
        Poly b(L/p + 1);
        b[0] = 1;
        for (auto [m, mu] : terms)
            if (m <= L/p) binomial(b, m, -s*mu);
        return b;
    }

    // A *= G_p = B_p + (p|t ? 0 : p), truncated through L.
    void average(Poly& a, int p, const Poly& b) const {
        std::vector<int> shifts;
        for (int i = 1; i <= L/p; ++i)
            if (b[i] != 0) shifts.push_back(i);
        for (int j = L; j >= 0; --j) {
            if (t % p != 0) a[j] *= p+1;
            for (int i : shifts) {
                if (i*p > j) break;
                if (b[i] == 1) a[j] += a[j-i*p];
                else if (b[i] == -1) a[j] -= a[j-i*p];
                else a[j] += a[j-i*p] * b[i];
            }
        }
    }

    // Return (D * B_p/G_p, D) through degree k in Y.
    // After step i all coefficients have the common denominator G_p(0)^(i+1).
    std::pair<Poly,Integer> quotient(const Poly& b, int p, int k) const {
        Poly c(k+1);
        if (t % p == 0) {
            c[0] = 1;
            return {c,1};
        }
        Integer d = 1;
        for (int i = 0; i <= k; ++i) {
            Integer a = b[i] * d;
            for (int j = 1; j <= i; ++j) a -= c[i-j] * b[j];
            for (int j = 0; j < i; ++j) c[j] *= p+1;
            c[i] = a;
            d *= p+1;
        }
        return {c,d};
    }

    // [X^j] H * (B_p/G_p) * (B_q/G_q).
    Integer conditioned(const Poly& h, const Poly& a, const Poly& b,
                        int p, int q, int j) const {
        auto [v,d] = quotient(a,p,j/p);
        auto [w,e] = quotient(b,q,j/q);
        Integer x = 0;
        for (int i = 0; i <= j/p; ++i) {
            Integer y = 0;
            for (int k = 0; k <= (j-i*p)/q; ++k)
                y += h[j-i*p-k*q] * w[k];
            x += y * v[i];
        }
        d *= e;
        if (x % d != 0) throw std::logic_error("inexact pair correction");
        return x/d;
    }

    Integer finish(Poly& h, int k, int top, const Terms& terms, int s) const {
        std::vector<Poly> b;
        for (int i = k; i <= top; ++i) {
            b.push_back(included(primes[i],terms,s));
            average(h,primes[i],b.back());
        }
        Integer x = h[L];
        for (int i = k; i <= top; ++i) {
            for (int j = i+1; j <= top; ++j) {
                int p = primes[i], q = primes[j];
                if (p*q > L) break;
                for (int r = 1; r*p*q <= L && (r == 1 || s == -1); ++r)
                    x -= s * conditioned(h,b[i-k],b[j-k],p,q,L-r*p*q);
            }
        }
        return x;
    }

    Integer visit(Poly a, int k, int top, Terms terms, int s) const {
        if (k > top) return a[L];
        int p = primes[k];
        // No product of a prime > L/p and another unassigned prime fits.
        while (top >= k && primes[top] > L/p) {
            int q = primes[top--];
            average(a,q,included(q,terms,s));
        }
        if (p >= 37 || k > top) return finish(a,k,top,terms,s);
        Integer x = 0;
        if (t % p != 0) x = p * visit(a,k+1,top,terms,s);
        int size = static_cast<int>(terms.size());
        for (int i = 0; i < size; ++i) {
            auto [m,mu] = terms[i];
            if (p*m > L) continue;
            terms.emplace_back(p*m,-mu);
            binomial(a,p*m,-s*mu);
        }
        x += visit(std::move(a),k+1,top,std::move(terms),s);
        return x;
    }

    Integer evaluate() const {
        int top = static_cast<int>(primes.size()) - 1;
        Integer weight = L * ((t%2 ? 2 : 0) + (L%2 ? -1 : 1));
        while (top >= 0 && primes[top] > L) {
            int p = primes[top--];
            if (t % p != 0) weight *= p+1;
        }
        Integer sum = 0;
        for (int s : {-1,1}) {
            Poly a(L+1);
            a[0] = 1;
            binomial(a,1,s);
            sum += visit(std::move(a),0,top,{{1,1}},s);
        }
        return sum * weight;
    }
};

Integer twice_b(int n, bool report) {
    std::vector<int> primes;
    for (int p = 3; p <= n; p += 2) {
        bool prime = true;
        for (int q : primes) {
            if (q*q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    Integer sum = 0;
    for (int t = 1; t <= n; ++t) {
        if (n % t != 0) continue;
        Integer part = DivisorTerm{primes,t,n/t}.evaluate();
        if (report) std::cerr << t << " " << part << "\n";
        sum += part;
    }
    return sum;
}
} // namespace

int main(int argc, char** argv) {
    bool report = argc == 3 && std::string(argv[2]) == "--terms";
    int n = argc == 2 || report ? std::atoi(argv[1]) : 0;
    if (n < 2 || n >= 37*(41+43)) {
        std::cerr << "Usage: pairs n [--terms]  (2 <= n <= 3107)\n";
        return 2;
    }
    Integer x = twice_b(n, report);
    if (x % 2 != 0) throw std::logic_error("odd doubled result");
    std::cout << n << " " << x/2 << "\n";
}
