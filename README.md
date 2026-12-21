# math

Machine-checked mathematics: proofs formalized in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4), with write-ups.

Everything so far is about the coefficients of cyclotomic polynomials Φ_n, for n a product of
three to six primes.

## Results

| Result | Statement | Lean theorem | Axioms | Write-up |
|---|---|---|---|---|
| A(pqr) ≤ (2/3)p (Gallot–Moree bound; formalization of Juran et al.) | For primes p < q < r, every coefficient of Φ_pqr satisfies 3·\|a\| ≤ 2p | [`dt_two_thirds`](lean/Math/NumberTheory/Cyclotomic/TernaryTwoThirds/Main.lean) | standard | [paper](notes/lean-proven-bounds/lean-proven-bounds.pdf) §4 |
| M(17) = 10 | For primes 17 < q < r, every coefficient of Φ_17qr has \|a\| ≤ 10, and 10 occurs | [`M17_eq_ten`](lean/Math/NumberTheory/Cyclotomic/M17/Main.lean) | + `native_decide` | [paper](notes/lean-proven-bounds/lean-proven-bounds.pdf) App. A |
| Four primes, constants 2/3, 1/2, 1/3, 1/4 | For primes p < q < r < s, every coefficient of Φ_pqrs satisfies 4·\|a\| ≤ p³q | [`quaternary_bound_quarter`](lean/Math/NumberTheory/Cyclotomic/QuaternaryBound/Quarter.lean) (also `quaternary_bound`, `_half`, `_third`) | standard | [paper](notes/lean-proven-bounds/lean-proven-bounds.pdf) §5 |
| Four primes, constant 7/30 | 30·\|a\| ≤ 7p³q for every coefficient of Φ_pqrs | [`quaternary_bound_seven_thirty`](lean/Math/NumberTheory/Cyclotomic/QuaternaryBound/SevenThirty/Bound.lean) | + `native_decide` | [paper](notes/lean-proven-bounds/lean-proven-bounds.pdf) §5; standalone paper [`seven-thirty`](notes/seven-thirty/seven-thirty.pdf) |
| Five and six primes | 135·\|a\| ≤ 7p⁷q³r for Φ_pqrst and 18225·\|a\| ≤ 49p¹⁵q⁷r³s for Φ_pqrstu; on the way 9·S(Φ_pqr) ≤ 4p²qr | [`quinary_bound`](lean/Math/NumberTheory/Cyclotomic/HigherBound/Bound.lean), [`senary_bound`](lean/Math/NumberTheory/Cyclotomic/HigherBound/Bound.lean), [`ternary_mass`](lean/Math/NumberTheory/Cyclotomic/HigherBound/TernaryMass.lean) | + `native_decide` (through 7/30) | [paper](notes/lean-proven-bounds/lean-proven-bounds.pdf) §6, App. D |
| M(3,5) = 10, M(3,7) = 14 | For primes 5 < r < s, every coefficient of Φ_15rs has \|a\| ≤ 10; for 7 < r < s, every coefficient of Φ_21rs has \|a\| ≤ 14; both occur | [`M35`](lean/Math/NumberTheory/Cyclotomic/Quaternary/Main35.lean), [`M37`](lean/Math/NumberTheory/Cyclotomic/Quaternary/Main37.lean) | + `native_decide` | [paper](notes/lean-proven-bounds/lean-proven-bounds.pdf) App. B |
| A non-flat five-prime family (extends Elder's Theorem 50) | For primes 3 ≤ p < q < r < s < t with s ≡ ±1 (mod pqr) and t ≡ ±1 (mod pqrs), Φ_pqrst has a coefficient ±2 (no condition on r) | [`exists_coeff_two`](lean/Math/NumberTheory/Cyclotomic/Quinary/Main.lean) | standard | [`quinary-not-flat`](notes/quinary-not-flat/quinary-not-flat.pdf) |
| Flat five-prime polynomials have low parents | For primes v ∤ n with v > n − φ(n): a_n(i) = a_nv(vi) − a_nv(vi − n), so A(n) ≤ 2·A(nv). For m = pqr, D = φ(m), E = m − D and s > 2DE: if Φ_pqrst is flat then A(pqrs) ≤ 2 and A(pqrt) ≤ 2 (idea: a model of OpenAI) | [`quinary_parents`](lean/Math/NumberTheory/Cyclotomic/Quinary/Parent.lean), [`coeff_parent`](lean/Math/NumberTheory/Cyclotomic/Quinary/Parent.lean) | standard | [`quinary-not-flat`](notes/quinary-not-flat/quinary-not-flat.pdf) §4 |
| Four corners of a flat five-prime polynomial | m ≥ 2, D = φ(m), E = m − D, primes s < t not dividing m, s > D, and no integers 1 ≤ d ≤ E, c with \|dt − cs\| ≤ D. At n = kst + it + js (i, j ≤ E), with f the coefficients of Φ_mst: f(n) − f(n−ms) = −ψ_m(j)·[X^{ks+i}]Φ_ms, f(n) − f(n−mt) = −ψ_m(i)·[X^{kt+j}]Φ_mt, and the four-corner sum f(n) − f(n−ms) − f(n−mt) + f(n−ms−mt) = a_m(k)ψ_m(i)ψ_m(j). If Φ_mst is flat, \|U − V\| ≤ 2 and \|U + V − W\| ≤ 2 (idea: a model of OpenAI) | [`four_corners`](lean/Math/NumberTheory/Cyclotomic/Quinary/Corner.lean), [`four_corners_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/Corner.lean) | standard | — |
| A non-flat five-prime family with all five primes free | Primes p < q < r < s < t with q > 2p, q mod p ≤ p − 2, r ≡ 1 (mod pq), s, t ≡ ±1 (mod pqr) and the spacing condition above: Φ_pqrst is not flat (witness k = pr + (q mod p), i = q − p − (q mod p) + 1, or E − i for the residue −1; family: a model of OpenAI) | [`CornerFamily.not_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/CornerFamily.lean) | standard | — |
| Close primes are never flat | Primes 3 ≤ p < q < r < s < t with φ(pqr) < s and t < s + p (for example twin primes s, t): the coefficient of X^t in Φ_pqrst is −2. No congruence condition on any prime | [`coeff_close`](lean/Math/NumberTheory/Cyclotomic/Quinary/Close.lean), [`not_flat_of_close`](lean/Math/NumberTheory/Cyclotomic/Quinary/Close.lean) | standard | [`quinary-not-flat`](notes/quinary-not-flat/quinary-not-flat.pdf) |
| Four primes, class of 2 | Primes 3 ≤ p < q < r < s with s ≡ 2 mod pqr and r > 2q + 1, and p ≥ 5 or q ≢ 1 mod p: Φ_pqrs has an explicit coefficient ±2, so it is not flat. All four primes free | [`ClassTwo.exists_coeff_abs_two`](lean/Math/NumberTheory/Cyclotomic/Quinary/ClassTwo.lean), [`ClassTwo.not_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/ClassTwo.lean), [`ClassTwo.coeff_window`](lean/Math/NumberTheory/Cyclotomic/Quinary/ClassTwo.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Sampling: the low part of Φ_mt in the class t ≡ u | Any m ≥ 2, prime t ∤ m, u = t mod m, G with Φ_m(x^u) = Φ_m·G: [x^(tk+c)]Φ_mt = [x^(uk+c)]G for c < u, uk + c < m; for t ≡ −u (m < t): [x^(t(φ(m)−L)+c)]Φ_mt = −[x^(uL+c)]G − a_m(L)ψ_m(c). For a prime ℓ ∤ m with (ℓ−1)φ(m) < 2m (ℓ = 2, 3): if Φ_mℓ is not flat, neither is Φ_mt for any prime t ≡ ℓ mod m. So t ≡ 3 mod pqrs (p ≥ 5) reduces to Φ_3pqrs | [`Sampling.coeff_sample`](lean/Math/NumberTheory/Cyclotomic/Quinary/Sampling.lean), [`Sampling.coeff_sample_neg`](lean/Math/NumberTheory/Cyclotomic/Quinary/Sampling.lean), [`Sampling.not_flat_of_class`](lean/Math/NumberTheory/Cyclotomic/Quinary/Sampling.lean) | standard | — |
| Five primes, t ≡ ±2 mod pqrs | Primes 3 ≤ p < q < r < s < t with q ≢ 1 mod p, r > 2q + p and t ≡ ±2 mod pqrs: Φ_pqrst has an explicit coefficient ±2, so it is not flat. No condition on s. Below r the class formula is a step-two convolution of Φ_pq with ψ_pq; five witness families by ρ = q mod 2p | [`FiveClassTwo.exists_coeff_two`](lean/Math/NumberTheory/Cyclotomic/Quinary/FiveClassTwo.lean), [`FiveClassTwo.not_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/FiveClassTwo.lean), [`FiveClassTwo.coeff_plus`](lean/Math/NumberTheory/Cyclotomic/Quinary/FiveClassTwo.lean), [`FiveClassTwo.coeff_minus`](lean/Math/NumberTheory/Cyclotomic/Quinary/FiveClassTwo.lean) | standard | — |
| Four primes, classes of ±1 (a case of Elder's Conjecture 6) | Primes 3 ≤ p < q < r < s with s ≡ ±1 mod pqr and r ≢ ±1 mod pq: Φ_pqrs has a coefficient of absolute value at least 2. So in these classes a flat Φ_pqrs forces r ≡ ±1 mod pq; with Elder's Theorem 47 (its necessary half is in Lean, see below; its flatness half is not) this settles the case s ≡ ±1 mod pqr of his Conjecture 6. All four primes free (idea: a model of OpenAI) | [`ElderSix.exists_coeff_two`](lean/Math/NumberTheory/Cyclotomic/Quinary/ElderSix.lean), [`ElderSix.r_of_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/ElderSix.lean), [`ElderSix.W_closed`](lean/Math/NumberTheory/Cyclotomic/Quinary/ElderSix.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Five primes, t ≡ ±1 mod pqrs: the fourth prime above pr | Duality: for a prime s ∤ m and k + c < min(s, m), the short sum S_ms(k, c) equals −S_m(c − 1, k + 1), with no congruence on s. So for primes 3 ≤ p < q < r < s and a prime t ≡ ±1 mod pqrs, Φ_pqrst has a coefficient of absolute value at least 2 when s > pr and r ≢ ±1 mod pq, and for every s when q < r mod pq < pq − q. A flat Φ_pqrst in this family has r > (p − 1)q. No condition on the class of s (prefix idea: a model of OpenAI) | [`Transfer.short_dual`](lean/Math/NumberTheory/Cyclotomic/Quinary/Transfer.lean), [`Transfer.exists_coeff_two_of_gt`](lean/Math/NumberTheory/Cyclotomic/Quinary/Transfer.lean), [`Transfer.exists_coeff_two_of_mid`](lean/Math/NumberTheory/Cyclotomic/Quinary/Transfer.lean), [`Transfer.r_gt_of_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/Transfer.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Five primes, t ≡ ±1 mod pqrs: the fourth prime below pr | For primes 5 ≤ p < q < r < s < pr and a prime t ≡ ±1 mod pqrs, Φ_pqrst has a coefficient of absolute value at least 2. With the row above: for p ≥ 5 a flat Φ_pqrst with t ≡ ±1 mod pqrs needs s > pr and r ≡ ±1 mod pq. Steps: the base through degree pr as translates of Φ_pq at the centers αr + βs, tail sums with total λ, no pair jr, ks within (p − 1)q for j ≤ (p − 1)/2, an inequality at degree pr (argument: a model of OpenAI; Lean proof ours) | [`SmallFour.exists_coeff_two_of_lt`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourFinal.lean), [`SmallFour.exists_coeff_two_of_lt_or`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourFinal.lean), [`SmallFour.no_close_pair`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourPairs.lean), [`SmallFour.mono`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourMono.lean), [`SmallFour.short_eq`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFour.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Elder's Theorem 47, the necessary half | For primes 3 ≤ p < q < r with r ≡ ±1 mod pq and q ≢ −1 mod p there is a short sum of the base pqr of absolute value 2 that ends below pr + pq. So Φ_pqrs has a coefficient of absolute value at least 2 for s ≡ ±1 mod pqr (the necessity of q ≡ −1 mod p in Elder's Theorem 47, by a different proof), and Φ_pqrst has one for t ≡ ±1 mod pqrs and s ≥ pr + pq in any class. With the rows above: a flat Φ_pqrs with s ≡ ±1 mod pqr has r ≡ ±1 mod pq and q ≡ −1 mod p; a flat Φ_pqrst with t ≡ ±1 mod pqrs has s > pr, r ≡ ±1 mod pq, and q ≡ −1 mod p or s < pr + pq (every p ≥ 3; for p = 3 by the row below). The flatness half of Theorem 47 is not in Lean | [`FortySeven.exists_short`](lean/Math/NumberTheory/Cyclotomic/Quinary/FortySeven.lean), [`FortySeven.exists_coeff_two`](lean/Math/NumberTheory/Cyclotomic/Quinary/FortySeven.lean), [`FortySeven.of_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/FortySeven.lean), [`FortySeven.exists_coeff_two_of_ge`](lean/Math/NumberTheory/Cyclotomic/Quinary/FortySeven.lean), [`FortySeven.of_flat_five`](lean/Math/NumberTheory/Cyclotomic/Quinary/FortySeven.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Five primes, t ≡ ±1 mod pqrs: the smallest prime 3 | For primes 3 ≤ p < q < r < s < pr and a prime t ≡ ±1 mod pqrs, Φ_pqrst has a coefficient of absolute value at least 2; the case p = 3 is new here, by a shorter argument. Steps: with flat prefixes and s < 2r, the prefix coefficients at degree 2r give λ(2r − s) ≤ 1 (every p ≥ 3), so for p = 3 the integer 2r − s is divisible by 3q; the inequality at degree 3r then reads 0 ≤ 6 − 2q. Left in this family for every p ≥ 3: s > pr with r ≡ ±1 mod pq and q ≡ −1 mod p, and pr < s < pr + pq with r ≡ ±1 mod pq | [`SmallFour.exists_coeff_two_of_lt'`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourThree.lean), [`SmallFour.three_contra`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourThree.lean), [`SmallFour.Lam_two_r_le`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourThree.lean), [`SmallFour.U_at_two_r`](lean/Math/NumberTheory/Cyclotomic/Quinary/SmallFourThree.lean), [`FortySeven.of_flat_five`](lean/Math/NumberTheory/Cyclotomic/Quinary/FortySeven.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Three parents (all primes free) | For distinct primes r, s, t not dividing M: Φ_Mrst·Φ_M(x^rs)Φ_M(x^rt)Φ_M(x^st) = Φ_Mr·Φ_Ms·Φ_Mt·Φ_M²·Φ_M(x^rst); so below rs, rt, st the coefficients of Φ_Mrst are those of Φ_MrΦ_MsΦ_MtΦ_M² (with M = pq: Φ_pqrst from Φ_pqr, Φ_pqs, Φ_pqt) | [`three_parents`](lean/Math/NumberTheory/Cyclotomic/Quinary/Ancestors.lean), [`coeff_three_parents`](lean/Math/NumberTheory/Cyclotomic/Quinary/Ancestors.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| A child from its ancestors | n coprime to M, N = Mn, D = Φ_M(x^n)/Φ_N = product of the ancestors Φ_Md (d \| n, d < n), t ≡ 1 (mod N) prime: a_Nt(tk + c) = Σ_(nj<c) ψ_M(j)·S_k(c − nj) with S_k(c) = Σ_(i<c) D_i·a_N(k + c − i), and = −S_k(c) for c ≤ n. For M = pq, n = rs: Φ_pqrst from Φ_pqrs and Φ_pqΦ_pqrΦ_pqs; any number of new primes | [`coeff_ancestors_full`](lean/Math/NumberTheory/Cyclotomic/Quinary/Ancestors.lean), [`coeff_ancestors_list`](lean/Math/NumberTheory/Cyclotomic/Quinary/Ancestors.lean), [`coeff_three_ancestors`](lean/Math/NumberTheory/Cyclotomic/Quinary/Ancestors.lean), [`ancestors_sum_le_one_of_flat`](lean/Math/NumberTheory/Cyclotomic/Quinary/Ancestors.lean) | standard | [`moments`](notes/moments/moments.pdf) |
| Moments are affine along a residue class | For M ≥ 2, primes t, t + Md not dividing M and any f : ℤ → ℤ, the f-moment of the coefficients of Φ_{M(t+Md)} equals that of Φ_{Mt} plus d·W_f(M, t mod M), a walk energy; so D = Σa⁴ − Σa² never decreases along a class | [`moment_shift`](lean/Math/NumberTheory/Cyclotomic/Moments/Linear.lean), [`defect_mono`](lean/Math/NumberTheory/Cyclotomic/Moments/Linear.lean) | standard | [`moments`](notes/moments/moments.pdf) |

"Standard" means the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). A row
marked `native_decide` also trusts Lean's compiler for a finite check. No proof uses `sorry`.

The statements, proofs, sources and open questions are in the paper,
[*Lean-proven bounds on cyclotomic polynomials*](notes/lean-proven-bounds/lean-proven-bounds.pdf). It links every Lean declaration it names
to its source file and lists them in its last appendix. This README does not repeat it.

## Layout

```
README.md
lean/                              one Lake project for all formal proofs
  Math.lean                        imports every result
  Math/NumberTheory/Cyclotomic/    one folder per result (see the table)
  M17Checker.lean, QuatChecker.lean, SevenThirtyChecker.lean
                                   plain Lean programs run by native_decide
notes/
  lean-proven-bounds/              the paper (LaTeX source and PDF)
    code/m17/                      independent C scan and check for M(17)
    code/quaternary/               searches, direct heights and data for four primes
    code/bounds/                   coefficient sums for the overview of general order
    code/farey/                    further extrema and a periodicity example (outside Lean)
  seven-thirty/                    standalone proof of the four-prime bound
  quinary-not-flat/                note on the non-flat five-prime family
  moments/                         note on moments along a residue class (and code/ checks)
  inverse-gap/                     small inverses and four-prime flatness (paper only)
  literature/                      what the literature says: notes on papers read, and a report
                                   on published bounds for four primes
.github/workflows/lean.yml         CI that builds the Lean project
```

To add a proof, put it in a new folder `lean/Math/<Area>/<Result>/`, import its main file from
`lean/Math.lean`, write it up in `notes/`, and add a row to the table. Area names follow
Mathlib's top-level folders where possible. Use a namespace or a prefix for new top-level
declarations, so that results don't clash when imported together.

The [inverse-gap note](notes/inverse-gap/inverse-gap.pdf) studies Elder's Conjecture 6
when the least absolute inverse of s modulo pqr is at most r/φ(pq). The argument is
on paper, with [exact coefficient checks](notes/inverse-gap/code/inverse_gap_check.py).
The general case remains open.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build
```

With the Mathlib cache, the build takes a couple of minutes, plus the `native_decide` checks
(about seven minutes for M(17) and half an hour of CPU time for M(3,7)).

The papers build with `pdflatex` (run it twice) in their folders.
