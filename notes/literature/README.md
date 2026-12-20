# Literature notes

Short notes on papers we read, with what they contain and how they relate to the work here.
Summaries only; follow the links for the papers themselves.

A longer report on the published bounds for four primes (upper and lower constants, Bzdęga's
asymptotic constants, techniques, and what was not checked) is in
[`four-prime-constant.md`](four-prime-constant.md).

## Brookfield, "The Coefficients of Cyclotomic Polynomials" (2016)

Gary Brookfield, *Mathematics Magazine* 89(3), 2016, 179–188.
[PDF at Cal State LA](https://www.calstatela.edu/sites/default/files/cyclotomic.pdf).

**What it is.** An expository introduction for undergraduates.

**What it proves:**
- the standard facts x^n − 1 = ∏_{d|n} Φ_d, integer coefficients, and that Φ_n is palindromic for n > 1;
- Φ_{mn}(x) = Φ_n(x^m) when every prime of m divides n;
- Φ_{2n}(x) = Φ_n(−x) for odd n > 1;
- Φ_q(x^p) = Φ_pq(x)·Φ_q(x) for distinct primes p and q;
- Migotti's theorem: the coefficients of Φ_pq lie in {−1, 0, 1}. The proof goes through Φ_q(x^p)Φ_p(x^q), whose coefficients are 0 or 1;
- the same holds for n with at most two odd prime factors, so 105 is the first n with a coefficient outside {−1, 0, 1}.

**What it surveys without proof:**
- three primes: Bang's A(pqr) ≤ p − 1, Beiter's conjecture and its failure at 17·29·41, Gallot–Moree's corrected 2p/3 bound, Bachman's flat ternary family, and the fact that neighbouring ternary coefficients differ by at most 1;
- four or more primes: Schur's unboundedness, and record heights for products of nine odd primes.

**Relevance here.** It is a good readable reference for the primer sections of
the paper (`notes/lean-proven-bounds`). It contains nothing on bounds for four
primes (Bloom, Bateman–Pomerance–Vaughan, Bzdęga), on inverse cyclotomic polynomials, or on
p²q- or p³q-type bounds, so it doesn't bear on the four-prime work there.

## Bzdęga, "On a generalization of the Beiter conjecture" (2016)

Bartłomiej Bzdęga, *Acta Arithmetica* 173 (2016), 133–140. [arXiv:1407.3359](https://arxiv.org/abs/1407.3359).

**Main result (Theorem 1).** The Bateman–Pomerance–Vaughan product M_n = ∏_{i ≤ ω−2} p_i^(2^(ω−1−i) − 1)
is the optimal order for the height. For every ω ≥ 3 and ε > 0 there is an n = p_1⋯p_ω, each prime
as large as desired compared with the product of the previous ones, with A(n) > (1 − ε)·c_ω·M_n.
For four primes M_n = p³q and c_4 = (2/π)^6/12 ≈ 0.0055.

**Method.** A(n) ≥ L_n/n, where L_n = max over |z| = 1 of |Φ_n(z)|. The primes are chosen one at a
time so that the product formula for |Φ_n(e^{ix})| is large near a zero of the previous factor.

**Relevance here.** It shows that no bound of order p²q holds for all p, so the conjecture in our
first draft of the "Cancellation" appendix of the paper was false. The best uniform constant C₄ in A(pqrs) ≤ C₄p³q satisfies
2/27 ≤ C₄ ≤ 7/30 by the [repository results](../lean-proven-bounds/lean-proven-bounds.pdf).
The lower bound comes from M(3,5) = 10. For the separate limit as p → ∞,
Bzdęga gives a lower bound of c₄. The estimate c₄p³q exceeds 0.25p²q when
p > 0.25/c₄ ≈ 45.07. This compares the two estimates and places no restriction
on when an individual example can exceed 0.25p²q.
