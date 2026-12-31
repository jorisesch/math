// elder_search.cpp: overnight search for a flat cyclotomic polynomial of order five.
//
// Elder's conjecture says that no Phi_{pqrst} (five distinct odd primes) is flat, that is,
// no Phi_{pqrst} has all its coefficients in {-1, 0, 1}. This program looks for a counterexample.
//
// Method (exact, no floating point). Let M = pqrs, b = coefficients of Phi_M, d = deg Phi_M,
// and h = coefficients of H_M = (1 - X^M)/Phi_M, made periodic mod M. For a prime t with
// t not dividing M,
//     coeff of X^(j t + c) in Phi_{M t} = sum_{i=0..j} b_i * h[((j - i) t + c) mod M],  0 <= c < t.
// The right side depends on t only through u = t mod M (and on c < t). So:
//   * for a residue class u mod M (primes t > M), scanning all blocks j = 0..d and all c < M
//     decides EXACTLY whether Phi_{Mt} is flat, for every prime t in that class at once;
//   * for a single prime s < t < M, the same scan with c < t decides it for that t.
// The program stops a check as soon as it sees a coefficient of absolute value >= 2.
// If a full scan finds none, Phi_{Mt} is flat: a COUNTEREXAMPLE, printed with a banner and
// appended to counterexamples.txt.
//
// Version 2 adds two things.
//
// 1. The height-2 lemma. Let m = pqr, D = phi(m), E = m - D. If s > 2DE, then
//        2 A(pqrst) >= max(A(pqrs), A(pqrt)),
//    so a flat Phi_{pqrst} needs A(pqrs) <= 2 and A(pqrt) <= 2. For a prime v > m the height
//    A(m v) depends only on v mod m, so there is a set G of residues mod m (computed here, once
//    per pqr) that both s and t must lie in. When s > 2DE the program therefore
//      * drops the base at once if s is not in G (nothing to test),
//      * tests only classes t = w (mod m) with w in G, and only small primes t in G,
//      * can be EXHAUSTIVE: --targets 0 tests every class of t mod M that the lemma leaves,
//        which settles the base for every prime t > M.
//    For s <= 2DE the lemma is not available and the program samples classes as before.
//    --nolemma switches the lemma off.
//
// 2. A sparse kernel. H_M = Phi_m(X) * H_m(X^s) has at most (D+1)(E+1) nonzero coefficients
//    (about 47,000 for m = 435, against M = 2e8), and b comes from a small table
//    b[s k + c] = T[k][c mod m]. One block then costs (D+1)(E+1) steps instead of M, and no
//    array of length M is built except one 2-byte work array per thread.
//    The original dense kernel is kept for bases with s <= D and for the self test.
//
// What is skipped, and why:
//   * t > g, where g is the first index with |h_g| >= 2: then Phi_{Mt} has the coefficient h_g at
//     index g (block 0), so it is not flat.
//   * t = +-1 (mod M) when s = +-1 (mod pqr): proved non-flat in Lean (jorisesch/math,
//     Quinary.exists_coeff_two). The witness is very deep (block about s*q), so skipping saves time.
//   * (s > 2DE) every t outside G mod pqr, and every base with s outside G: the height-2 lemma.
//
// Build:   g++ -O3 -march=native -std=c++17 -pthread elder_search.cpp -o elder_search
// Test:    ./elder_search --selftest          (takes a few seconds; must print "SELFTEST PASSED")
// Run:     ./elder_search --mode elder --mmin 2e8 --mmax 3e8 --threads 8
//          ./elder_search --mode h2 --mmin 4e7 --mmax 3e8 --threads 8      (all bases the lemma allows)
//          ./elder_search --base 3 5 29 94621 --targets 0                   (exhaustive for one base)
// See --help for all options. Results go to results.txt (one line per finished base; rerunning
// skips bases already listed there), counterexamples go to counterexamples.txt.
// A line is printed when a base starts and when it ends, and --progress N prints a line every
// N seconds inside a long base.
//
// Memory: sparse kernel 2*M bytes per thread (+ M/4 bytes); M = 3e8 with 8 threads needs ~5.5 GB.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;
typedef long long ll;
typedef unsigned long long ull;

// ---------- primality ----------
static ull mulmod(ull a, ull b, ull m) { return (unsigned __int128)a * b % m; }
static ull powmod(ull a, ull e, ull m) {
    ull r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
static bool is_prime(ull n) {
    if (n < 2) return false;
    for (ull p : {2ull, 3ull, 5ull, 7ull, 11ull, 13ull, 17ull, 19ull, 23ull, 29ull, 31ull, 37ull})
        if (n % p == 0) return n == p;
    ull d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    for (ull a : {2ull, 3ull, 5ull, 7ull, 11ull, 13ull, 17ull, 19ull, 23ull, 29ull, 31ull, 37ull}) {
        ull x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) { x = mulmod(x, x, n); if (x == n - 1) { comp = false; break; } }
        if (comp) return false;
    }
    return true;
}

// ---------- series ----------
// Coefficients 0..n of prod_{e in num} (1 - X^e) / prod_{e in den} (1 - X^e).
static vector<int> series(ll n, const vector<ll>& num, const vector<ll>& den) {
    vector<int> a(n + 1, 0);
    a[0] = 1;
    for (ll e : num) if (e <= n) for (ll i = n; i >= e; --i) a[i] -= a[i - e];
    for (ll e : den) if (e <= n) for (ll i = e; i <= n; ++i) a[i] += a[i - e];
    return a;
}

struct Base {
    vector<ll> primes;   // distinct odd primes, increasing
    ll M = 1, d = 1;
    vector<int> b;       // Phi_M, length d+1            (dense kernel only)
    vector<int> h;       // H_M, length M (zero padded)  (dense kernel only)
    int heightPhi = 0, heightH = 0;
    ll g = -1;           // first index with |h_g| >= 2, or -1
    // sparse kernel (four primes, s > D)
    bool sparse = false;
    ll m = 0, s = 0, D = 0, E = 0;
    vector<int16_t> T;   // (D+1) x m: b[s k + c] = T[k*m + c mod m]
    vector<ll> hp;       // positions of the nonzero h
    vector<int8_t> hv;   // their values
};

static void build(Base& B) {
    B.M = 1; B.d = 1;
    for (ll p : B.primes) { B.M *= p; B.d *= (p - 1); }
    int k = B.primes.size();
    // Phi_M = prod_{e | M} (1 - X^e)^{mu(M/e)}, H_M = prod_{e | M, e < M} (1 - X^e)^{-mu(M/e)}.
    vector<ll> phiNum, phiDen, hNum, hDen;
    for (int mask = 0; mask < (1 << k); ++mask) {
        ll div = 1; int bits = 0;
        for (int i = 0; i < k; ++i) if (mask >> i & 1) { div *= B.primes[i]; ++bits; }
        ll e = B.M / div;                 // M/e = div, mu(div) = (-1)^bits
        bool muPlus = (bits % 2 == 0);
        (muPlus ? phiNum : phiDen).push_back(e);
        if (e < B.M) (muPlus ? hDen : hNum).push_back(e);
    }
    B.b = series(B.d, phiNum, phiDen);
    vector<int> hh = series(B.M - B.d, hNum, hDen);
    B.h.assign(B.M, 0);
    copy(hh.begin(), hh.end(), B.h.begin());
    B.heightPhi = 0; for (int x : B.b) B.heightPhi = max(B.heightPhi, abs(x));
    B.heightH = 0; B.g = -1;
    for (ll i = 0; i < (ll)hh.size(); ++i) {
        B.heightH = max(B.heightH, abs(hh[i]));
        if (B.g < 0 && abs(hh[i]) >= 2) B.g = i;
    }
}

// ---------- three-prime data, the set G, and the sparse base ----------
struct Triple {
    ll m = 0, D = 0, E = 0;
    vector<int> f, g;        // Phi_m (0..D), H_m (0..E)
    vector<char> inG;        // inG[w] = 1 iff A(m v) <= 2 for primes v > m, v = w mod m
    vector<ll> G;            // the residues in G
};
// Coefficients of Phi_{m v} for a prime v = w (mod m), v > m, as the table T[k*m + c]
// (coefficient of X^(v k + c'), c' = c mod m, c' < v). Returns the height. T may be null.
static int table(const Triple& t, ll w, int16_t* T) {
    const ll m = t.m; vector<int> R(m, 0); int ht = 0;
    for (ll k = 0; k <= t.D; ++k) {
        ll sh = k * w % m;
        if (t.f[k]) for (ll i = 0; i <= t.E; ++i) if (t.g[i]) { ll d = i + sh; if (d >= m) d -= m; R[d] += t.f[k] * t.g[i]; }
        for (ll c = 0; c < m; ++c) { ll d = c + sh; if (d >= m) d -= m; int v = R[d]; if (T) T[k * m + c] = (int16_t)v; ht = max(ht, abs(v)); }
    }
    return ht;
}
static map<ll, Triple> tripleCache;
static mutex tripleMutex;
static const Triple& triple(ll p, ll q, ll r, bool needG) {
    lock_guard<mutex> lk(tripleMutex);
    Triple& t = tripleCache[p * q * r];
    if (t.m == 0) {
        Base B; B.primes = {p, q, r}; build(B);
        t.m = B.M; t.D = B.d; t.E = B.M - B.d; t.f = B.b; t.g.assign(B.h.begin(), B.h.begin() + t.E + 1);
    }
    if (needG && t.inG.empty()) {
        t.inG.assign(t.m, 0);
        for (ll w = 1; 2 * w < t.m; ++w) {
            if (w % p == 0 || w % q == 0 || w % r == 0) continue;
            if (table(t, w, nullptr) <= 2) { t.inG[w] = t.inG[t.m - w] = 1; }   // A(m v) is even in v mod m
        }
        for (ll w = 1; w < t.m; ++w) if (t.inG[w]) t.G.push_back(w);
    }
    return t;
}
// Sparse data for M = m s; needs s > D so that the terms of Phi_m(X) H_m(X^s) do not overlap.
static void build_sparse(Base& B, const Triple& t) {
    B.sparse = true; B.m = t.m; B.D = t.D; B.E = t.E; B.s = B.primes.back();
    B.M = t.m * B.s; B.d = t.D * (B.s - 1);
    B.T.assign((t.D + 1) * t.m, 0);
    B.heightPhi = table(t, B.s % t.m, B.T.data());
    B.heightH = 0; B.g = -1; B.hp.clear(); B.hv.clear();
    for (ll e = 0; e <= t.E; ++e) if (t.g[e]) for (ll a = 0; a <= t.D; ++a) if (t.f[a]) {
        int v = t.f[a] * t.g[e]; ll pos = a + B.s * e;
        B.hp.push_back(pos); B.hv.push_back((int8_t)v);
        B.heightH = max(B.heightH, abs(v));
        if (abs(v) >= 2 && (B.g < 0 || pos < B.g)) B.g = pos;
    }
}

// First block j with a coefficient of absolute value >= 2 among indices j*t + c, 0 <= c < size,
// where u = t mod M and size = min(t, M). Returns -1 if Phi_{Mt} is flat (full scan, exact).
static ll first_block(const Base& B, ll u, ll size, vector<int>& w) {
    const ll M = B.M, d = B.d;
    const int* h = B.h.data();
    for (ll c = 0; c < size; ++c) if (abs(h[c]) >= 2) return 0;
    memcpy(w.data(), h, sizeof(int) * M);
    for (ll j = 1; j <= d; ++j) {
        ll off = (ll)((unsigned __int128)j * u % M);
        int bj = B.b[j];
        if (bj && size == M) {
            // Fused update and test, in chunks, so a hit stops the block early.
            int* W = w.data();
            const int* src1 = h + (M - off);
            const int* src2 = h - off;
            const ll CH = 4096;
            for (ll k0 = 0; k0 < M; k0 += CH) {
                ll k1 = min(M, k0 + CH);
                int bad = 0;
                for (ll k = k0; k < k1; ++k) {
                    int v = W[k] + bj * (k < off ? src1[k] : src2[k]);
                    W[k] = v;
                    bad |= (v >= 2) | (v <= -2);
                }
                if (bad) return j;
            }
            continue;
        }
        if (bj) {
            // w[k] += bj * h[(k - off) mod M]
            int* W = w.data();
            const int* src1 = h + (M - off);
            for (ll k = 0; k < off; ++k) W[k] += bj * src1[k];
            const int* src2 = h - off;
            for (ll k = off; k < M; ++k) W[k] += bj * src2[k];
        } else if (size == M) continue;   // nothing changed and the same positions are tested
        {
            for (ll c = 0; c < size; ++c) {
                ll k = off + c; if (k >= M) k -= M;
                if (w[k] >= 2 || w[k] <= -2) return j;
            }
        }
    }
    return -1;
}

// Sparse version of first_block. W is a zeroed work array of length M and is zero again on return.
// For size == M the returned block is the first one, as in first_block. For size < M (a single
// prime t) a value >= 2 outside the window 0 <= c < t is remembered with the block in which it
// enters the window; the returned block is then a block with a bad coefficient, not always the first.
struct Work { vector<int16_t> W; vector<uint32_t> touch; vector<pair<ll, ll>> pend; };
static ll first_block_sparse(const Base& B, ll u, ll size, Work& wk) {
    const ll M = B.M, s = B.s, m = B.m, d = B.d, nz = (ll)B.hp.size();
    const ll* hp = B.hp.data(); const int8_t* hv = B.hv.data();
    int16_t* W = wk.W.data();
    const bool big = (size == M); const ll t = size;
    const size_t cap = wk.touch.capacity(); wk.touch.clear(); bool over = false;
    // pending (due block, position), smallest due first
    typedef pair<ll, ll> Pend;
    vector<Pend>& pl = wk.pend; pl.clear();
    auto later = [](const Pend& x, const Pend& y) { return x.first > y.first; };
    ll res = -1, sh = 0, j = 0;   // sh = j*u mod M
    for (ll kk = 0; kk <= B.D && res < 0; ++kk) {
        const int16_t* row = B.T.data() + kk * m; ll c3 = 0;
        for (ll c = 0; c < s && j <= d; ++c, ++j) {
            int bj = row[c3]; if (++c3 == m) c3 = 0;
            if (bj) {
                // pending values whose window block has passed: nothing touched them since
                while (!pl.empty() && pl.front().first < j) {
                    int v = W[pl.front().second];
                    if (v >= 2 || v <= -2) { res = pl.front().first; break; }
                    pop_heap(pl.begin(), pl.end(), later); pl.pop_back();
                }
                if (res >= 0) break;
                for (ll x = 0; x < nz; ++x) {
                    ll pos = hp[x] + sh; if (pos >= M) pos -= M;
                    int o = W[pos], v = o + bj * hv[x];
                    if (o == 0) { if (wk.touch.size() < cap) wk.touch.push_back((uint32_t)pos); else over = true; }
                    if (v > 30000 || v < -30000) { fprintf(stderr, "work value overflow\n"); exit(3); }
                    W[pos] = (int16_t)v;
                    if (v >= 2 || v <= -2) {
                        ll cc = pos - sh; if (cc < 0) cc += M;      // this is the coefficient at j*t + cc if cc < t
                        if (big || cc < t) { res = j; break; }
                        pl.push_back(Pend(j + cc / t, pos)); push_heap(pl.begin(), pl.end(), later);
                    }
                }
                if (res >= 0) break;
            }
            sh += u; if (sh >= M) sh -= M;
        }
    }
    if (res < 0) for (const Pend& p : pl) { int v = W[p.second]; if ((v >= 2 || v <= -2) && p.first <= d) { res = p.first; break; } }
    if (over) memset(W, 0, sizeof(int16_t) * M); else for (uint32_t p : wk.touch) W[p] = 0;
    return res;
}

// ---------- options ----------
struct Opt {
    string mode = "elder";
    double mmin = 1e5, mmax = 1e7;
    int threads = max(1u, thread::hardware_concurrency());
    ll targets = 2000;   // classes of t mod M to test per base (0 = all the lemma leaves; see usage)
    ll random = 200;     // random unit classes per base (only where the lemma does not apply)
    ll small = 20000;    // test every prime s < t < min(M, small)
    double sample = 1.0; // hardcore mode: fraction of bases to keep
    vector<ll> base;
    bool selftest = false;
    string results = "results.txt", cex = "counterexamples.txt";
    ull seed = 12345;
    bool allBases = false;
    bool nolemma = false;
    double progress = 60;
    string list;
};

static mutex outMutex;

static ll find_prime_in_class(ll u, ll M) {
    for (ll k = 1; k < 100000; ++k) {
        ull t = (ull)u + (ull)k * (ull)M;
        if (is_prime(t)) return (ll)t;
    }
    return -1;
}

static void report_counterexample(const Opt& o, const Base& B, ll u, bool isClass, ll t) {
    lock_guard<mutex> lk(outMutex);
    string ps;
    for (ll p : B.primes) ps += to_string(p) + " ";
    char buf[1024];
    if (isClass) {
        ll tp = find_prime_in_class(u, B.M);
        snprintf(buf, sizeof buf,
                 "primes %s| M = %lld | every prime t = %lld (mod M), for example t = %lld | Phi_{M t} is FLAT",
                 ps.c_str(), B.M, u, tp);
    } else {
        snprintf(buf, sizeof buf, "primes %s| M = %lld | t = %lld | Phi_{M t} is FLAT", ps.c_str(), B.M, t);
    }
    fprintf(stdout,
            "\n"
            "############################################################################\n"
            "###                                                                      ###\n"
            "###   COUNTEREXAMPLE TO ELDER'S CONJECTURE FOUND (flat order-5 Phi_n)    ###\n"
            "###                                                                      ###\n"
            "############################################################################\n"
            "%s\n"
            "The full scan over every block found no coefficient of absolute value >= 2.\n"
            "Please verify independently (for example with a second run using --base).\n"
            "############################################################################\n\n",
            buf);
    fflush(stdout);
    FILE* f = fopen(o.cex.c_str(), "a");
    if (f) { fprintf(f, "%s\n", buf); fclose(f); }
}

struct Task { ll u, size, t; bool isClass; };

static string prefix(const Base& B) {
    ostringstream os;
    for (ll p : B.primes) os << p << " ";
    os << "M=" << B.M;
    return os.str();
}

// Runs all checks for one base with o.threads threads. Returns summary string.
static string run_base(const Opt& o, Base& B, const string& tag = "") {
    const ll s = B.primes.back();
    const bool four = B.primes.size() == 4;
    ll m = 1; for (size_t i = 0; i + 1 < B.primes.size(); ++i) m *= B.primes[i];
    const Triple* tr = nullptr;
    bool lemma = false;
    if (four) {
        tr = &triple(B.primes[0], B.primes[1], B.primes[2], false);
        lemma = !o.nolemma && (double)s > 2.0 * (double)tr->D * (double)tr->E;
        if (lemma) tr = &triple(B.primes[0], B.primes[1], B.primes[2], true);
        // sparse kernel: needs s > D; worth it when H_M is sparse and the table is not huge
        double nzEst = (double)(tr->D + 1) * (double)(tr->E + 1);
        if (s > tr->D && nzEst * 8 < (double)m * s && (double)(tr->D + 1) * m <= 4e8) build_sparse(B, *tr);
    }
    if (!B.sparse) build(B);
    const ll M = B.M;
    if (lemma && !tr->inG[s % m]) {
        ostringstream os;
        os << prefix(B) << " A(Phi_M)=" << B.heightPhi << " settled_by_height_lemma (s > 2DE and A(Phi_M) > 2) checks=0 flat_found=0";
        return os.str();
    }
    bool sPM1 = (s % m == 1 || s % m == m - 1);
    vector<Task> tasks;
    bool exhaustive = false;
    // Small primes s < t < min(M, small), and t <= g if g >= 0. With the lemma only t in G.
    ll cap = min(M - 1, o.small);
    if (B.g >= 0) cap = min(cap, B.g);
    if (cap > s) {
        if (lemma) {
            for (ll w : tr->G) for (ll t = w + (s / m) * m; t <= cap; t += m)
                if (t > s && is_prime(t)) tasks.push_back({t % M, t, t, false});
        } else {
            vector<char> comp(cap + 1, 0);
            for (ll i = 2; i <= cap; ++i) if (!comp[i]) {
                for (ll k = i * i; k <= cap; k += i) comp[k] = 1;
                if (i > s && M % i) tasks.push_back({i % M, i, i, false});
            }
        }
    }
    // Classes for t > M: only needed when H_M is flat (otherwise t > g > ... settled; note g < M).
    if (B.g < 0) {
        mt19937_64 rng(o.seed ^ (ull)M);
        set<ll> seen;
        auto addClass = [&](ll u, bool dedup) {
            u %= M; if (u < 0) u += M;
            if (std::gcd(u, M) != 1) return;
            if (sPM1 && (u == 1 || u == M - 1)) return;   // proved in Lean
            if (dedup && !seen.insert(u).second) return;
            tasks.push_back({u, M, -1, true});
        };
        if (lemma) {
            // Only t = w (mod m) with w in G can give a flat Phi_{Mt}. All of them, or a sample.
            const ll ng = (ll)tr->G.size();
            if (o.targets == 0 || o.targets >= ng * s) {
                exhaustive = true;
                for (ll w : tr->G) for (ll k = 0; k < s; ++k) addClass(k * m + w, false);
            } else {
                for (ll i = 0; i < o.targets; ++i) addClass((ll)(rng() % s) * m + tr->G[i % ng], true);
                if (!sPM1) { addClass(1, true); addClass(M - 1, true); }
            }
        } else {
            // targeted: t = +-1 mod pqr (these keep Phi_{pqr t} flat-prone)
            if (o.targets == 0 || o.targets >= s) {
                for (ll k = 0; k < s; ++k) { addClass(k * m + 1, true); addClass(k * m - 1, true); }
            } else {
                for (ll i = 0; i < o.targets; ++i) {
                    ll k = (ll)(rng() % s);
                    addClass(k * m + 1, true); addClass(k * m - 1, true);
                }
            }
            for (ll i = 0; i < o.random; ++i) {
                ll u; do { u = (ll)(rng() % M); } while (std::gcd(u, M) != 1);
                addClass(u, true);
            }
            if (!sPM1) { addClass(1, true); addClass(M - 1, true); }
        }
    }
    {
        lock_guard<mutex> lk(outMutex);
        printf("%s start %s A(Phi_M)=%d: %zu checks (%s kernel%s%s)\n", tag.c_str(), prefix(B).c_str(), B.heightPhi,
               tasks.size(), B.sparse ? "sparse" : "dense", lemma ? ", height lemma" : "", exhaustive ? ", exhaustive" : "");
        fflush(stdout);
    }
    atomic<ll> next(0), maxDepth(0), flats(0), finished(0);
    atomic<ll> deepU(-1);
    atomic<bool> stop(false);
    vector<thread> pool;
    int T = max(1, min<int>(o.threads, (int)max<size_t>(1, tasks.size())));
    auto t0 = chrono::steady_clock::now();
    for (int ti = 0; ti < T; ++ti) {
        pool.emplace_back([&]() {
            vector<int> w; Work wk;
            if (B.sparse) { wk.W.assign(M, 0); wk.touch.reserve(M / 16 + 1024); } else w.resize(M);
            const ll CH = B.sparse ? 64 : 1;
            for (;;) {
                ll i0 = next.fetch_add(CH);
                if (i0 >= (ll)tasks.size()) break;
                for (ll i = i0; i < min<ll>(i0 + CH, tasks.size()); ++i) {
                    const Task& tk = tasks[i];
                    ll j = B.sparse ? first_block_sparse(B, tk.u, tk.size, wk) : first_block(B, tk.u, tk.size, w);
                    if (j < 0) { ++flats; report_counterexample(o, B, tk.u, tk.isClass, tk.t); }
                    else {
                        ll cur = maxDepth.load();
                        while (j > cur && !maxDepth.compare_exchange_weak(cur, j)) {}
                        if (j >= maxDepth.load()) deepU = tk.isClass ? tk.u : tk.t;
                    }
                    ++finished;
                }
            }
        });
    }
    thread reporter([&]() {
        if (o.progress <= 0) return;
        auto last = chrono::steady_clock::now();
        while (!stop.load()) {
            this_thread::sleep_for(chrono::milliseconds(200));
            auto now = chrono::steady_clock::now();
            if (chrono::duration<double>(now - last).count() < o.progress) continue;
            last = now;
            double el = chrono::duration<double>(now - t0).count();
            ll f = finished.load();
            lock_guard<mutex> lk(outMutex);
            printf("%s   ... %lld of %zu checks, %.0f s, about %.0f s left, deepest block %lld\n", tag.c_str(), f, tasks.size(),
                   el, f ? el / f * (tasks.size() - f) : 0.0, maxDepth.load());
            fflush(stdout);
        }
    });
    for (auto& th : pool) th.join();
    stop = true; reporter.join();
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    ostringstream os;
    os << prefix(B) << " A(Phi_M)=" << B.heightPhi << " A(H_M)=" << B.heightH << " g=" << B.g
       << " lemma=" << (lemma ? 1 : 0) << " exhaustive=" << (exhaustive ? 1 : 0)
       << " checks=" << tasks.size() << " max_block=" << maxDepth.load() << " deepest_at=" << deepU.load()
       << " seconds=" << (ll)el << " flat_found=" << flats.load();
    return os.str();
}

// ---------- enumeration ----------
static bool byM(const vector<ll>& a, const vector<ll>& b) { return a[0] * a[1] * a[2] * a[3] < b[0] * b[1] * b[2] * b[3]; }

static vector<vector<ll>> enum_elder(double mmin, double mmax) {
    vector<vector<ll>> out;
    for (ll p = 3; p * p * p * p <= mmax; p += 2) {
        if (!is_prime(p)) continue;
        for (ll q = 2 * p - 1; p * q * q * q <= mmax; q += p) {          // q = -1 mod p
            if (q <= p || !is_prime(q)) continue;
            ll pq = p * q;
            for (ll k = 1; ; ++k) {
                bool any = false;
                for (ll r : {k * pq - 1, k * pq + 1}) {                   // r = +-1 mod pq
                    if (pq * r * r > mmax) continue;
                    any = true;
                    if (r <= q || !is_prime(r)) continue;
                    ll m = pq * r;
                    for (ll kk = 1; ; ++kk) {
                        bool any2 = false;
                        for (ll s : {kk * m - 1, kk * m + 1}) {           // s = +-1 mod pqr
                            if ((double)m * s > mmax) continue;
                            any2 = true;
                            if (s <= r || !is_prime(s)) continue;
                            if ((double)m * s >= mmin) out.push_back({p, q, r, s});
                        }
                        if (!any2) break;
                    }
                }
                if (!any) break;
            }
        }
    }
    sort(out.begin(), out.end(), byM);
    return out;
}

// Every base the height-2 lemma leaves open: any p < q < r, s > 2DE prime with A(pqrs) <= 2.
static vector<vector<ll>> enum_h2(const Opt& o) {
    vector<vector<ll>> out;
    for (ll p = 3; p * p * p <= o.mmax; p += 2) {
        if (!is_prime(p)) continue;
        for (ll q = p + 2; p * q * q <= o.mmax; q += 2) {
            if (!is_prime(q)) continue;
            for (ll r = q + 2; ; r += 2) {
                ll m = p * q * r, D = (p - 1) * (q - 1) * (r - 1), E = m - D;
                if ((double)m * 2.0 * D * E >= o.mmax) break;             // no s > 2DE fits
                if (!is_prime(r)) continue;
                const Triple& t = triple(p, q, r, true);
                ll lo = max<ll>(2 * D * E + 1, (ll)ceil(o.mmin / m)), hi = (ll)floor(o.mmax / m);
                for (ll w : t.G) for (ll s = w + (lo / m) * m; s <= hi; s += m)
                    if (s >= lo && is_prime(s)) out.push_back({p, q, r, s});
            }
        }
    }
    sort(out.begin(), out.end(), byM);
    return out;
}

// All bases with flat Phi_pqr (s is then tested for flat H inside the run; sampling by o.sample).
static vector<vector<ll>> enum_hardcore(const Opt& o) {
    vector<vector<ll>> out;
    mt19937_64 rng(o.seed);
    uniform_real_distribution<double> U(0, 1);
    for (ll p = 3; p * p * p * p <= o.mmax; p += 2) {
        if (!is_prime(p)) continue;
        for (ll q = p + 2; p * q * q * q <= o.mmax; q += 2) {
            if (!is_prime(q)) continue;
            for (ll r = q + 2; p * q * r * r <= o.mmax; r += 2) {
                if (!is_prime(r)) continue;
                if (!o.allBases) {
                    Base T; T.primes = {p, q, r}; build(T);
                    if (T.heightPhi > 1) continue;              // hardcore: keep only flat Phi_pqr
                }
                ll m = p * q * r;
                for (ll s = r + 2; (double)m * s <= o.mmax; s += 2) {
                    if ((double)m * s < o.mmin || !is_prime(s)) continue;
                    if (U(rng) <= o.sample) out.push_back({p, q, r, s});
                }
            }
        }
    }
    sort(out.begin(), out.end(), byM);
    return out;
}

// ---------- self test ----------
static int selftest(const Opt& o0) {
    Opt o = o0; o.cex = "/dev/null";
    bool ok = true;
    vector<int> w;
    auto expect = [&](bool cond, const string& what) {
        printf("  %-70s %s\n", what.c_str(), cond ? "ok" : "FAILED");
        if (!cond) ok = false;
    };
    printf("Self test\n");
    // 1. Positive control: Phi_{15 t} is flat for every prime t = +-1 (mod 15) (Kaplan 2007).
    {
        Base B; B.primes = {3, 5}; build(B); w.assign(B.M, 0);
        expect(first_block(B, 1, B.M, w) == -1, "positive control: class t = 1 mod 15 is flat (Phi_{15t})");
        expect(first_block(B, 14, B.M, w) == -1, "positive control: class t = -1 mod 15 is flat");
        // small prime t = 31 (31 = 1 mod 15): Phi_465 is flat
        expect(first_block(B, 31 % 15, 15, w) == -1, "positive control: t = 31, Phi_465 flat");
        // Phi_105 = Phi_{15*7} has coefficient -2 (t = 7)
        expect(first_block(B, 7, 7, w) >= 0, "negative control: t = 7, Phi_105 is not flat");
    }
    // 2. Known heights.
    {
        Base B; B.primes = {3, 5, 7}; build(B);
        expect(B.heightPhi == 2, "height of Phi_105 is 2");
        Base K; K.primes = {3, 5, 31, 929}; build(K);
        expect(K.heightPhi == 1, "Kaplan: Phi_{3*5*31*929} is flat");
        Base S; S.primes = {3, 5, 31, 929}; build_sparse(S, triple(3, 5, 31, false));
        expect(S.heightPhi == 1 && S.heightH == K.heightH && S.g == K.g, "sparse build agrees on 3*5*31*929");
    }
    // 3. Ada's depth example: M = 3*5*29*211, classes +-1 need block 61.
    {
        Base B; B.primes = {3, 5, 29, 211}; build(B); w.assign(B.M, 0);
        expect(B.g < 0, "H_{91785} is flat");
        expect(first_block(B, 1, B.M, w) == 61 && first_block(B, B.M - 1, B.M, w) == 61,
               "M = 91785: classes t = +-1 first non-flat in block 61");
    }
    // 4. Lean theorem's deep witness: M = 3*5*29*1741 (s = 1 mod 435): block s*q + 3 = 8708.
    //    Also: the sparse kernel must agree with the dense one, block for block.
    {
        Base B; B.primes = {3, 5, 29, 1741}; build(B); w.assign(B.M, 0);
        ll j1 = first_block(B, 1, B.M, w);
        expect(j1 == 8708, "M = 757335, t = 1 mod M: first block = s*q + 3 = 8708 (Lean witness)");
        Base S; S.primes = B.primes; build_sparse(S, triple(3, 5, 29, false));
        Work wk; wk.W.assign(S.M, 0); wk.touch.reserve(S.M / 16 + 1024);
        bool same = S.heightPhi == B.heightPhi && S.heightH == B.heightH && S.g == B.g;
        for (ll x = 0; x <= B.d && same; x += 997) same = B.b[x] == S.T[(x / S.s) * S.m + (x % S.s) % S.m];
        expect(same, "sparse build: same heights and same Phi_M coefficients");
        expect(first_block_sparse(S, 1, S.M, wk) == 8708, "sparse kernel: t = 1 mod M gives block 8708");
        mt19937_64 rng(7); bool agree = true; int n = 0;
        for (int i = 0; i < 60 && agree; ++i) {
            ll u; do { u = (ll)(rng() % B.M); } while (std::gcd(u, B.M) != 1);
            agree = first_block(B, u, B.M, w) == first_block_sparse(S, u, S.M, wk); ++n;
        }
        expect(agree, "sparse kernel = dense kernel on 60 random classes (same first block)");
        agree = true;
        for (ll t = 1747; t < 60000 && agree; t += 2) if (is_prime(t) && t % 37 == 5) {
            bool fd = first_block(B, t % B.M, t, w) < 0, fs = first_block_sparse(S, t % S.M, t, wk) < 0;
            agree = (fd == fs);
        }
        expect(agree, "sparse kernel = dense kernel on small primes t < 60000 (same verdict)");
        bool clean = true; for (ll x = 0; x < S.M && clean; ++x) clean = wk.W[x] == 0;
        expect(clean, "sparse kernel leaves its work array clean");
    }
    // 5. The height-2 residues for pqr = 435: +-1, +-104, +-121, +-194, +-209.
    {
        const Triple& t = triple(3, 5, 29, true);
        vector<ll> want = {1, 104, 121, 194, 209, 226, 241, 314, 331, 434};
        expect(t.G == want, "A(435 v) <= 2 exactly for v = +-1, +-104, +-121, +-194, +-209 mod 435");
    }
    printf(ok ? "SELFTEST PASSED\n" : "SELFTEST FAILED: do not trust results\n");
    return ok ? 0 : 1;
}

static void usage() {
    printf(
        "elder_search: look for a flat Phi_{pqrst} (counterexample to Elder's conjecture)\n"
        "  --selftest                 run the self test and exit\n"
        "  --mode elder|h2|hardcore|all  which bases M = pqrs to scan (default elder)\n"
        "      elder:    q = -1 mod p, r = +-1 mod pq, s = +-1 mod pqr (Phi_M can be flat there)\n"
        "      h2:       every base the height-2 lemma leaves: s > 2DE and A(Phi_pqrs) <= 2\n"
        "      hardcore: all bases whose Phi_pqr is flat (use --sample to thin them out)\n"
        "      all:      every base p<q<r<s, flat or not (use --sample to thin them out)\n"
        "  --list FILE                check the bases listed in FILE, one 'p q r s' per line\n"
        "  --base p q r s             check this single base instead\n"
        "  --mmin X --mmax Y          range of M = pqrs (default 1e5 .. 1e7)\n"
        "  --threads N                worker threads (default: all cores)\n"
        "  --targets N                classes of t mod M per base (default 2000), 0 = all.\n"
        "                             s > 2DE: drawn from t in G mod pqr (A(pqrt) <= 2); 0 settles the base.\n"
        "                             otherwise: N classes t = +-1 mod pqr, as before.\n"
        "  --random N                 random residue classes per base where the lemma does not apply (default 200)\n"
        "  --small N                  test every prime s < t < min(M, N) (default 20000)\n"
        "  --nolemma                  do not use the height-2 lemma\n"
        "  --progress S               seconds between progress lines inside a base (default 60, 0 = off)\n"
        "  --sample F                 hardcore mode: keep this fraction of bases (default 1)\n"
        "  --results FILE             finished bases, used to resume (default results.txt)\n"
        "  --cex FILE                 counterexamples (default counterexamples.txt)\n"
        "  --seed N                   random seed\n");
}

int main(int argc, char** argv) {
    Opt o;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        auto nxt = [&]() -> string { if (i + 1 >= argc) { usage(); exit(1); } return argv[++i]; };
        if (a == "--help" || a == "-h") { usage(); return 0; }
        else if (a == "--selftest") o.selftest = true;
        else if (a == "--mode") o.mode = nxt();
        else if (a == "--mmin") o.mmin = atof(nxt().c_str());
        else if (a == "--mmax") o.mmax = atof(nxt().c_str());
        else if (a == "--threads") o.threads = atoi(nxt().c_str());
        else if (a == "--targets") o.targets = atoll(nxt().c_str());
        else if (a == "--random") o.random = atoll(nxt().c_str());
        else if (a == "--small") o.small = atoll(nxt().c_str());
        else if (a == "--sample") o.sample = atof(nxt().c_str());
        else if (a == "--nolemma") o.nolemma = true;
        else if (a == "--progress") o.progress = atof(nxt().c_str());
        else if (a == "--results") o.results = nxt();
        else if (a == "--cex") o.cex = nxt();
        else if (a == "--list") o.list = nxt();
        else if (a == "--seed") o.seed = strtoull(nxt().c_str(), 0, 10);
        else if (a == "--base") { for (int k = 0; k < 4; ++k) o.base.push_back(atoll(nxt().c_str())); }
        else { printf("unknown option %s\n", a.c_str()); usage(); return 1; }
    }
    if (o.selftest) return selftest(o);
    if (selftest(o) != 0) return 1;

    vector<vector<ll>> bases;
    if (!o.base.empty()) bases.push_back(o.base);
    else if (!o.list.empty()) {
        ifstream in(o.list); ll a, b2, c, d2;
        while (in >> a >> b2 >> c >> d2) bases.push_back({a, b2, c, d2});
    }
    else if (o.mode == "elder") bases = enum_elder(o.mmin, o.mmax);
    else if (o.mode == "h2") bases = enum_h2(o);
    else if (o.mode == "hardcore") bases = enum_hardcore(o);
    else if (o.mode == "all") { o.allBases = true; bases = enum_hardcore(o); }
    else { usage(); return 1; }

    set<string> done;
    { ifstream in(o.results); string line;
      while (getline(in, line)) { istringstream is(line); ll a, b, c, d; if (is >> a >> b >> c >> d) done.insert(to_string(a) + " " + to_string(b) + " " + to_string(c) + " " + to_string(d)); } }

    printf("%zu bases to scan (%zu already in %s)\n", bases.size(), done.size(), o.results.c_str());
    fflush(stdout);
    ll idx = 0, cexCount = 0;
    for (auto& pr : bases) {
        ++idx;
        string key = to_string(pr[0]) + " " + to_string(pr[1]) + " " + to_string(pr[2]) + " " + to_string(pr[3]);
        if (o.base.empty() && done.count(key)) continue;
        // validity
        bool valid = pr[0] >= 3 && pr[0] < pr[1] && pr[1] < pr[2] && pr[2] < pr[3];
        for (ll x : pr) valid = valid && is_prime(x);
        if (!valid) { printf("skip invalid base %s\n", key.c_str()); continue; }
        Base B; B.primes = pr;
        string tag = "[" + to_string(idx) + "/" + to_string(bases.size()) + "]";
        string summary = run_base(o, B, tag);
        if (summary.find("flat_found=0") == string::npos) ++cexCount;
        {
            lock_guard<mutex> lk(outMutex);
            printf("%s %s\n", tag.c_str(), summary.c_str());
            fflush(stdout);
            FILE* f = fopen(o.results.c_str(), "a");
            if (f) { fprintf(f, "%s\n", summary.c_str()); fclose(f); }
        }
    }
    if (cexCount)
        printf("\n*** %lld base(s) produced a FLAT Phi_{pqrst}: see %s ***\n", cexCount, o.cex.c_str());
    else
        printf("\nDone. No counterexample found in this run.\n");
    return 0;
}
