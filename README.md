# math

Machine-checked mathematics: proofs formalized in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4), each with a short write-up.

## Results

The combined paper, *Lean-proven bounds on cyclotomic polynomials*: a summary of known results
for orders one to four (Φ_p, Φ_pq, Φ_pqr, Φ_pqrs), the Lean proof of the 2p/3 bound, the best
four-prime constant we can prove, its consequences for five and six primes, and the rest in
appendices: [`notes/lean-proven-bounds`](notes/lean-proven-bounds) (assembled from the topic
notes below by `build.py`).

Overview of what is known for products of k primes (upper and lower bounds for k = 3, 4, 5, 6 and
general k, with sources and open gaps): [`notes/cyclotomic-bounds`](notes/cyclotomic-bounds).

| Result | Statement | Lean | Write-up |
|---|---|---|---|
| Gallot–Moree bound (corrected Sister Beiter conjecture; formalization of Juran et al.) | For primes p < q < r, every coefficient of Φ_pqr satisfies 3·\|a\| ≤ 2p | [`Math/NumberTheory/Cyclotomic/TernaryTwoThirds`](lean/Math/NumberTheory/Cyclotomic/TernaryTwoThirds) | [`notes/ternary-two-thirds`](notes/ternary-two-thirds) |
| M(17) = 10 | For primes 17 < q < r, every coefficient of Φ_17qr has \|a\| ≤ 10, and 10 occurs | [`Math/NumberTheory/Cyclotomic/M17`](lean/Math/NumberTheory/Cyclotomic/M17) | [`notes/ternary-two-thirds`](notes/ternary-two-thirds) §5 |
| General four-prime bound | For primes p < q < r < s, every coefficient of Φ_pqrs satisfies 4·\|a\| ≤ p³q | [`Math/NumberTheory/Cyclotomic/QuaternaryBound`](lean/Math/NumberTheory/Cyclotomic/QuaternaryBound) | [`notes/quaternary-heights`](notes/quaternary-heights), section "The constant 1/4: pairs" |
| Four-prime bound 7/30 | For primes p < q < r < s, every coefficient of Φ_pqrs satisfies 30·\|a\| ≤ 7p³q (`quaternary_bound_seven_thirty`; three finite checks by `native_decide`) | [`Math/NumberTheory/Cyclotomic/QuaternaryBound/SevenThirty`](lean/Math/NumberTheory/Cyclotomic/QuaternaryBound/SevenThirty) | [`notes/quaternary-heights`](notes/quaternary-heights), section "The constant 7/30: columns"; paper: [`notes/seven-thirty`](notes/seven-thirty) |
| Five- and six-prime bounds (Bzdęga's chain with the halving step and 7/30) | For primes p < q < r < s < t < u: 135·\|a\| ≤ 7p⁷q³r for every coefficient of Φ_pqrst, and 18225·\|a\| ≤ 49p¹⁵q⁷r³s for every coefficient of Φ_pqrstu; on the way, 9·S(Φ_pqr) ≤ 4p²qr for the sum S of the absolute values of the coefficients | [`Math/NumberTheory/Cyclotomic/HigherBound`](lean/Math/NumberTheory/Cyclotomic/HigherBound) | [`notes/cyclotomic-bounds`](notes/cyclotomic-bounds), Propositions "k=5", "k=6" |
| Non-flat five-prime family (extends Elder's Theorem 50) | For primes 3 ≤ p < q < r < s < t with s ≡ ±1 (mod pqr) and t ≡ ±1 (mod pqrs), Φ_pqrst has a coefficient ±2, unless p = 3, q ≡ 2 (mod 3) and r < 4q | [`Math/NumberTheory/Cyclotomic/Quinary`](lean/Math/NumberTheory/Cyclotomic/Quinary) | [`notes/quinary-not-flat`](notes/quinary-not-flat) |
| M(3,5) = 10, M(3,7) = 14 (four primes) | For primes 5 < r < s, every coefficient of Φ_15rs has \|a\| ≤ 10; for 7 < r < s, every coefficient of Φ_21rs has \|a\| ≤ 14; both occur | [`Math/NumberTheory/Cyclotomic/Quaternary`](lean/Math/NumberTheory/Cyclotomic/Quaternary) | [`notes/quaternary-heights`](notes/quaternary-heights) |

### Gallot–Moree bound

```lean
theorem dt_two_thirds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (n : ℕ) :
    3 * |(cyclotomic (p * q * r) ℤ).coeff n| ≤ 2 * p
```

A Lean formalization of a known theorem: the proof is that of
Juran–Moree–Riekert–Schmitz–Völlmecke, arXiv:2304.09250, building on Zhao–Zhang and Bzdęga,
followed step by step. No `sorry`. `#print axioms dt_two_thirds` gives
`[propext, Classical.choice, Quot.sound]`. Where Mathlib lacks a result the paper cites
(Bachman–Moree), an elementary Dirichlet argument is used instead, and one step is arranged so
that the same argument covers p = 7.

### M(17) = 10

```lean
theorem M17_eq_ten :
    (∀ q r n : ℕ, q.Prime → r.Prime → 17 < q → q < r →
      |(cyclotomic (17 * q * r) ℤ).coeff n| ≤ 10) ∧
    |(cyclotomic (17 * 29 * 41) ℤ).coeff 4801| = 10
```

No `sorry`. The bound is reduced by hand-checked lemmas (Kaplan's lemma, a cell argument) to a
finite check independent of q and r, which [`M17Checker.lean`](lean/M17Checker.lean) runs with
`native_decide` (about seven minutes). So `#print axioms M17_eq_ten` gives the three standard
axioms plus two `native_decide` axioms: you trust Lean's compiler as well as its kernel. Write-up:
Section 5 of [`notes/ternary-two-thirds`](notes/ternary-two-thirds); an independent C scan
is in [`notes/ternary-two-thirds/m17`](notes/ternary-two-thirds/m17).

### The general four-prime bound

A Lean formalization of Bzdęga's bound for Φ_pqrs (2012); the mathematics is his, with one small
observation of ours that improves the constant to 1/2, a halving step that improves it to 1/3, and a
pairing argument that improves it to 1/4, and a column count that improves it to 7/30 (the last three are an OpenAI model's; here they are checked in Lean).

```lean
theorem quaternary_bound {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    3 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ 2 * p ^ 3 * q
```

No `sorry` and no finite computation: the axioms are the three standard ones. The proof is Bzdęga's
reduction: Φ_pqrs·(1 − x^pqr) = Φ_pqr(x^s)·Φ_pq·Φ_p(x^r)·(1 − x^qr). It uses the Lam–Leung form of Φ_pq
to count its coefficients (absolute sum ≤ pq/2), and the 2p/3 bound above for Φ_pqr. Write-up:
[`notes/quaternary-heights`](notes/quaternary-heights), Theorem 1.

The constant improves from 2/3 to 1/2 when the factors Φ_pqr(x^s)/(1 − x^pqr) and 1 − x^qr are
bounded together, by the diameter of Φ_pqr (largest minus smallest coefficient, at most p:
Bachman's bound, here deduced from Bzdęga's two bounds) in place of twice its height:

```lean
theorem quaternary_bound_half {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    2 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q
```

Same three standard axioms. Write-up: the section "The constant 1/2" of the same note.

A different step gives 1/3. The product Φ_pqr(x^s)·Ψ_pqr equals (x^pqr − 1)·Φ_pqrs, so its
coefficients sum to zero in each residue class mod pqr; a coefficient of Φ_pqrs is a partial sum
of such a class and also minus the complementary partial sum, which halves the bound
(`half_step`, stated for a general factor). The idea is an OpenAI model's (research draft, December 2026);
it is checked here.

```lean
theorem quaternary_bound_third {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    3 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q
```

Same three standard axioms. Write-up: the section "The constant 1/3: halving".

Combining the two ideas pair by pair gives 1/4. After halving, each monomial of Φ_pq·Φ_p(x^r)
contributes a pair of coefficients of Φ_pqr whose indices differ by d·qr modulo pqr, with d the
distance of s⁻¹ mod p from 0. A pair separated by the cut is bounded by Bzdęga's two caps on
Φ_pqr, which add up to p; any other pair is at most 2d, because coefficients of Φ_pqr at
distance qr differ by at most 2 (`ternary_step`). The argument is an OpenAI model's (same draft).

```lean
theorem quaternary_bound_quarter {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    4 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q
```

Same three standard axioms. Write-up: the section "The constant 1/4: pairs".

```lean
theorem quaternary_bound_seven_thirty {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    30 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ 7 * p ^ 3 * q
```

Besides the standard axioms this uses `native_decide` for three finite checks, written as plain
Lean programs in `lean/SevenThirtyChecker.lean`: the finite inequality for each odd prime p < 101
(`checkP_small`), a box certificate for p ≥ 101 (`boxes_ok`, 491,577 boxes) and the exact
separated pairs for (p, q) = (5, 7) (`check57_ok`); and the two existing checks behind M(3,5) = 10.
Write-up: the section "The constant 7/30: columns".

### Five and six primes

A Lean formalization of the step from four primes to five and six in Bzdęga's paper (2012),
with the halving step and the constant 7/30 in place of his constants. For a prime ℓ not dividing
n, Φ_nℓ·(1 − x^n) = Φ_n(x^ℓ)·(−Ψ_n) with Ψ_n = (x^n − 1)/Φ_n, so the halving step gives
2·A(nℓ) ≤ A(n)·S(Ψ_n), and Ψ_nℓ = Φ_n·Ψ_n(x^ℓ) gives S(Ψ_nℓ) ≤ S(Φ_n)·S(Ψ_n). The new piece is
the mass bound S(Φ_pqr) ≤ (4/9)p²qr (Bzdęga's Lemma 5), proved from three bounds on a coefficient
a_m of Φ_pqr: 2(⌊m/qr⌋ + 1) (Bloom, from `ternary_step`), the same from the top end (Φ_pqr is
palindromic), and 2p/3 (`dt_two_thirds`).

```lean
theorem ternary_mass {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    9 * mass (cyclotomic (p * q * r) ℤ) ≤ 4 * p ^ 2 * (q * r)

theorem quinary_bound {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (n : ℕ) :
    135 * |(cyclotomic (p * q * r * s * t) ℤ).coeff n| ≤ 7 * p ^ 7 * q ^ 3 * r

theorem senary_bound {p q r s t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (htu : t < u) (n : ℕ) :
    18225 * |(cyclotomic (p * q * r * s * t * u) ℤ).coeff n| ≤
      49 * p ^ 15 * q ^ 7 * r ^ 3 * s
```

`ternary_mass` uses only the three standard axioms. The two bounds use 7/30, so they inherit its
`native_decide` checks. Write-up: Propositions "k=5" and "k=6" of
[`notes/cyclotomic-bounds`](notes/cyclotomic-bounds).

### A non-flat five-prime family

```lean
theorem exists_coeff_two {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs1 : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hcase : 5 ≤ p ∨ q % 3 = 1 ∨ 4 * q < r ∨ (s % (p * q * r) = 1 ∧ 3 * q < r)) :
    ∃ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| = 2
```

`elder_theorem_50` (Elder, arXiv 1207.5811: also r ≡ ±1 (mod pq)) follows as a corollary.
`not_flat_of_ternary` covers a different range, with no congruence conditions: if Φ_pqr has a
coefficient of absolute value ≥ 2 at an index below s, then Φ_pqrst is not flat (low coefficients
are inherited, `coeff_inherit`: a_Mst(n) = a_M(n) for n < min(s, t)). Only the
three standard axioms. Elder's conjecture that no Φ_pqrst is flat stays open; the case p = 3,
q ≡ 2 (mod 3), r < 4q of this family is open too. Write-up:
[`notes/quinary-not-flat`](notes/quinary-not-flat).

### M(3,5) = 10 and M(3,7) = 14 (four primes)

```lean
theorem M35 :
    (∀ r s : ℕ, r.Prime → s.Prime → 5 < r → r < s → ∀ n,
      |(cyclotomic (3 * 5 * r * s) ℤ).coeff n| ≤ 10) ∧
    |(cyclotomic (3 * 5 * 71 * 1039) ℤ).coeff 157039| = 10

theorem M37 :
    (∀ r s : ℕ, r.Prime → s.Prime → 7 < r → r < s → ∀ n,
      |(cyclotomic (3 * 7 * r * s) ℤ).coeff n| ≤ 14) ∧
    |(cyclotomic (3 * 7 * 139 * 4801) ℤ).coeff 3381155| = 14
```

No `sorry`. An exact coefficient formula for Φ_pqrs is proved from Mathlib's definition. Hand-checked
lemmas then reduce the bound to a finite check that doesn't depend on r and s.
[`QuatChecker.lean`](lean/QuatChecker.lean) runs that check with `native_decide`: about a minute for
(3,5) and about half an hour of CPU time for (3,7), split into 12 files. So, as for M(17), the
axioms are the three standard ones plus the `native_decide` axioms. Write-up:
[`notes/quaternary-heights`](notes/quaternary-heights).

## Layout

```
README.md
lean/                          one Lake project for all formal proofs
  lakefile.toml                pins Lean and Mathlib
  lean-toolchain
  Math.lean                    imports every result
  Math/<Area>/<Result>/*.lean  one folder per result
notes/<topic>/                 a write-up per result or topic (LaTeX source and PDF, code, data)
notes/literature/              short notes on papers we read
.github/workflows/lean.yml     CI that builds the Lean project
```

To add a proof, put it in a new folder `lean/Math/<Area>/<Result>/`, import its main file
from `lean/Math.lean`, put the write-up in `notes/<topic>/`, and add a row to the table above.
Area names follow Mathlib's top-level folders where possible (`NumberTheory`,
`Combinatorics`, …). Prefix new top-level declarations or use a namespace, so that results
don't clash when they're imported together.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build
```

With the Mathlib cache, the build takes a couple of minutes.

### M(3,5) = 10 and M(3,7) = 14

The largest coefficient of a cyclotomic polynomial with four prime factors 3·5·r·s is 10 in
absolute value (reached at 3·5·71·1039), and for 3·7·r·s it is 14 (reached at 3·7·139·4801).
The proof is an exact coefficient formula with both large primes free, proved on paper, plus a
finite search over residue and Farey-cell patterns that is independent of r and s
([`notes/quaternary-heights/code/cells.c`](notes/quaternary-heights/code/cells.c), about a
minute for (3,5) and 18 minutes for (3,7) on four cores). Not yet in Lean. The paper also gives
the best height for each class of r mod 15 and mod 21, and lower bounds and conjectures for
other (p, q).
