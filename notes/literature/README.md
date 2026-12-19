# Literature notes

Short notes on papers we read, with what they contain and how they relate to the work here.
Summaries only; follow the links for the papers themselves.

## Brookfield, "The Coefficients of Cyclotomic Polynomials" (2016)

Gary Brookfield, *Mathematics Magazine* 89(3), 2016, 179–188.
[PDF at Cal State LA](https://www.calstatela.edu/sites/default/files/cyclotomic.pdf).

**What it is.** An expository introduction for undergraduates.

**What it proves:**
- the standard facts x^n − 1 = ∏_{d|n} Φ_d, integer coefficients, and that Φ_n is palindromic;
- Φ_{mn}(x) = Φ_n(x^m) when every prime of m divides n;
- Φ_{2n}(x) = Φ_n(−x) for odd n;
- Φ_q(x^p) = Φ_pq(x)·Φ_q(x);
- Migotti's theorem: the coefficients of Φ_pq lie in {−1, 0, 1}. The proof goes through Φ_q(x^p)Φ_p(x^q), whose coefficients are 0 or 1;
- the same holds for n with at most two odd prime factors, so 105 is the first n with a coefficient outside {−1, 0, 1}.

**What it surveys without proof:**
- three primes: Bang's A(pqr) ≤ p − 1, Beiter's conjecture and its failure at 17·29·41, Gallot–Moree's corrected 2p/3 bound, Bachman's flat ternary family, and the fact that neighbouring ternary coefficients differ by at most 1;
- four or more primes: Schur's unboundedness, and record heights for products of nine odd primes.

**Relevance here.** It is a good readable reference for the primer sections of
`papers/ternary-two-thirds` and `notes/quaternary-heights`. It contains nothing on bounds for four
primes (Bloom, Bateman–Pomerance–Vaughan, Bzdęga), on inverse cyclotomic polynomials, or on
p²q- or p³q-type bounds, so it doesn't affect the p²q question in `notes/quaternary-heights`.
