/*
 * Upper bound for M(p), the largest |coefficient| of Phi_{pqr} over primes p < q < r.
 *
 * Implements the finite check of Section "The value M(17) = 10" of ternary-two-thirds.tex.
 * By Kaplan's lemma, for k >= 0,
 *   a_{pqr}(k) = sum_{h=0,1} sum_{i=0}^{p-1} (-1)^h [t_{ih} <= k/(qr)] w_{ih},
 *   t_{ih} = (X - iY - hv) mod p,  w_{ih} = [floor t >= j_{ih}] - [floor t >= j'_{ih}],
 *   j_{ih} = (u(abar - iv) - hv) mod p,  j'_{ih} = (j_{ih} - u) mod p,
 * with u = q^-1, v = r^-1 mod p, b = r^-1 mod pq, alpha = kb mod pq, abar = alpha mod p,
 * X = alpha/q, Y = b/q. The sorted weight sequence depends only on the cell of (X, Y):
 * floor(Y), the gap of frac(Y) in the Farey sequence of order p-1, floor(X), and the gap of
 * frac(X) among the values frac(iY), 0 <= i < p. For one sample point per cell and every
 * (u, v, abar) this program computes the largest |prefix sum| of the sorted weights.
 * All arithmetic is exact (integers scaled by a common denominator).
 *
 * Build: cc -O2 -pthread -o scan scan.c     Run: ./scan 17   (about 1.5 min on 4 cores)
 * Output: the table of bounds for u = 1..p-1 (rows) and v = 1..p-1 (columns), and their max.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef long long ll;
#define MAXP 31
#define NTHREADS 4

static int P, NF;
static int farey_num[400], farey_den[400];     /* Farey sequence of order P-1 in [0, 1] */
static int best[MAXP][MAXP];                    /* best[u][v]: largest |prefix sum| */
static ll ncells;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static ll mod(ll a, ll m) { a %= m; return a < 0 ? a + m : a; }
static int cmp_ll(const void *a, const void *b) {
  ll x = *(const ll *)a, y = *(const ll *)b; return (x > y) - (x < y);
}
typedef struct { ll t; int i, h; } Term;
static int cmp_term(const void *a, const void *b) {
  ll x = ((const Term *)a)->t, y = ((const Term *)b)->t; return (x > y) - (x < y);
}

static void *work(void *arg) {
  int id = (int)(long)arg, job = 0;
  int loc[MAXP][MAXP]; memset(loc, 0, sizeof loc);
  ll cells = 0;
  for (int Y0 = 0; Y0 < P; Y0++)
    for (int g = 0; g + 1 < NF; g++) {
      if ((job++) % NTHREADS != id) continue;
      /* y = midpoint of the Farey gap, Y = YN / W0 */
      ll W0 = 2LL * farey_den[g] * farey_den[g + 1];
      ll YN = Y0 * W0 + (ll)farey_num[g] * farey_den[g + 1] + (ll)farey_num[g + 1] * farey_den[g];
      ll phi[MAXP + 1];
      for (int i = 0; i < P; i++) phi[i] = mod((ll)i * YN, W0);  /* frac(iY), scaled */
      qsort(phi, P, sizeof(ll), cmp_ll);
      phi[P] = W0;
      for (int l = 0; l < P; l++)
        if (phi[l] == phi[l + 1]) { fprintf(stderr, "tie in frac(iY)\n"); exit(1); }
      ll W = 2 * W0;                                   /* X = XN / W, Y = 2YN / W */
      for (int l = 0; l < P; l++)
        for (int X0 = 0; X0 < P; X0++) {
          ll XN = X0 * W + phi[l] + phi[l + 1];        /* frac(X) = midpoint of the gap */
          ll s[MAXP];
          for (int i = 0; i < P; i++) s[i] = mod(XN - (ll)i * 2 * YN, (ll)P * W);
          for (int v = 1; v < P; v++) {
            Term t[2 * MAXP];
            for (int i = 0; i < P; i++) {
              t[2 * i] = (Term){ s[i], i, 0 };
              t[2 * i + 1] = (Term){ mod(s[i] - (ll)v * W, (ll)P * W), i, 1 };
            }
            qsort(t, 2 * P, sizeof(Term), cmp_term);
            int fl[2 * MAXP];
            for (int e = 0; e < 2 * P; e++) fl[e] = (int)(t[e].t / W);
            for (int u = 1; u < P; u++)
              for (int abar = 0; abar < P; abar++) {
                int sum = 0, hi = 0, lo = 0;
                for (int e = 0; e < 2 * P; e++) {
                  int i = t[e].i, h = t[e].h;
                  int j = (int)mod((ll)u * (abar - (ll)i * v) - (ll)h * v, P);
                  int jp = (int)mod(j - u, P);
                  int w = (fl[e] >= j) - (fl[e] >= jp);
                  sum += h ? -w : w;
                  if (sum > hi) hi = sum;
                  if (sum < lo) lo = sum;
                }
                if (hi > loc[u][v]) loc[u][v] = hi;
                if (-lo > loc[u][v]) loc[u][v] = -lo;
              }
          }
          cells++;
        }
    }
  pthread_mutex_lock(&lock);
  for (int u = 0; u < MAXP; u++)
    for (int v = 0; v < MAXP; v++)
      if (loc[u][v] > best[u][v]) best[u][v] = loc[u][v];
  ncells += cells;
  pthread_mutex_unlock(&lock);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s p\n", argv[0]); return 1; }
  P = atoi(argv[1]);
  if (P < 3 || P >= MAXP) { fprintf(stderr, "need 3 <= p < %d\n", MAXP); return 1; }
  /* Farey sequence of order n = P-1 by the next-term recurrence */
  int n = P - 1, a = 0, b = 1, c = 1, d = n;
  farey_num[0] = 0; farey_den[0] = 1; NF = 1;
  while (c <= n) {
    int k = (n + b) / d, e = k * c - a, f = k * d - b;
    a = c; b = d; c = e; d = f;
    farey_num[NF] = a; farey_den[NF] = b; NF++;
  }
  pthread_t th[NTHREADS];
  for (long i = 0; i < NTHREADS; i++) pthread_create(&th[i], NULL, work, (void *)i);
  for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);
  int M = 0;
  printf("p = %d, Farey gaps = %d, cells = %lld, cases = %lld\n",
         P, NF - 1, ncells, ncells * (P - 1) * (P - 1) * P);
  for (int u = 1; u < P; u++) {
    for (int v = 1; v < P; v++) {
      printf("%3d", best[u][v]);
      if (best[u][v] > M) M = best[u][v];
    }
    printf("\n");
  }
  printf("max = %d\n", M);
  return 0;
}
