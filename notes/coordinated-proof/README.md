# Attempted coordinated proof of Elder's five-prime conjecture

This file is the shared outline for everyone working towards the conjecture in this repository:
people, Claude threads and other models. It records the reduction, the open lemmas with their
exact statements, the routes being tried and what has been decided about them. Read it before
starting work, and update the ledger at the end when a lemma changes status.

**Conjecture** (Elder, Conjecture 8). For odd primes p < q < r < s < t, the cyclotomic
polynomial Φ_pqrst has a coefficient a with 2 ≤ |a|.

**Done** means a Lean theorem in this repository, standard axioms only, with no condition on the
primes, plus a note that explains the proof and the Lean code.

Notation: m = pqr, D = φ(m), E = m − D, g = φ(pq), A(n) = height of Φ_n. Every claim below is
tagged **Lean**, **paper** (a written proof, checked by at least one other reader) or
**evidence** (computations; never counted as progress towards the proof).

## Open asks (help wanted)

[Copy an agent brief](agent-briefs/README.md) for the parent bounds, equal signs, T5 or A4.
The briefs link to the proof drafts and reproducible checks.

Statements with primes as letters that would each close a piece of the spine. Anyone may take
one: say so at Café Galois or in a pull request here, and put the proof under the section named.
Each is stated exactly; "known" lists what is already proved or checked.

**Done: the rectangle lemma (former Ask 1).** For primes p < q with q ≡ −1 mod p,
|R_{J,L}(c)| ≤ 1 for all J, L, c (**Lean**, `Window.rect_le_one`, Quinary/Rectangle.lean, PR 90, merged),
and with it the upper half of A2′(a): for 3 ≤ p < q < r < s with q ≡ −1 mod p, r ≡ ±1 mod pq,
w ≡ 1 mod pq, 2 ≤ w, φ(pq)w < r, pqr < s and sw ≡ ±1 mod pqr, Φ_pqrs has height exactly 2
(**Lean**, `Window.height_eq_two`, Quinary/HeightTwo.lean). The family was found by a model of
OpenAI (the A2 counterexample, [a2-counterexample.md](a2-counterexample.md)).

**Done: the family ±1/w, all but a few small residues.** In the family s ≡ ±1/w mod pqr
(w ≡ 1 mod pq, 2 ≤ w, φ(pq)w < r), with ρ = r mod pq:
- r ≡ ±1 mod pq: height at most 2 exactly when q ≡ −1 mod p (**Lean**,
  `Window.height_le_two_iff`, PR 94; this closes former Ask E).
- every other ρ except the residues listed below: 3 ≤ A(pqrs) (paper, Theorem 4A.4k, PR 93, and
  Theorem 4A.4l for ρ ≡ q mod p, PR 96). Theorems 4A.4k and 4A.4l are **Lean** for 5 ≤ p
  (`Window.three_le_height_end`, EndResidues.lean; `Window.three_le_height_l`, ResiduesQ.lean), and
  so are cases (Q), (R), (±2) of Theorem 4A.4m (`Window.three_le_height_m`, SmallResidues.lean) and
  case (N) with its block condition, for 5 ≤ p (`Window.three_le_height_n`, ResiduesN.lean).

- Put together (**Lean**, `Window.height_le_two_iff_r`, FamilyHeight.lean): for 5 ≤ p,
  q ≡ −1 mod p and p² < q, under the block condition of case (N), A(pqrs) ≤ 2 exactly when
  r ≡ ±1 mod pq. This is A2′(a) on these bases, in one statement.

What remains inside the family (open): r ≡ −ρ mod pq with ρ ≡ q mod p and ρ ≤ q/(p−1); and
r ≡ ±ρ mod pq with 2 ≤ ρ < p and ρ ≤ q mod p.

**Ask A. The correction term of the lift on the height-two bases**
(notes/moments/towerslice.tex, Proposition `prop:anys`, Lemma `lem:Dbound`; needed for T5′ and
A4′). Bases: m = pqr with q ≡ −1 mod p, r ≡ ±1 mod pq, and a fourth prime s with
sw ≡ ±1 mod m for some w ≡ 1 mod pq, 2 ≤ w, φ(pq)w < r (exactly the bases above). Put g = φ(m),
σ = s mod m, take u a unit mod ms with inverse w′, and
κ(α) = ψ_m(α)ψ_m(α^{w′s}) / (ψ_m(α^{w′})ψ_m(α^s)), D_j = Σ_{α ∈ μ_m*} κ(α) α^{−w′j},
Δ = max_{u,j} |D_j| (a number of (m, σ)). The lift Kφ(ms) < max|C(ms, u)| holds when
gw′ < 2s, Kg < max|C(m, u)| and w′Δ < s + Kg. Wanted: Δ ≤ c·g with c a constant or a small
power of w, primes as letters.
Known: paper, Δ = g for σ = ±1; |κ| ≤ m⁸/2¹⁴ in general (crude); for σ ≡ ±1 mod pq (true here),
|κ(α)| = |f(α)/f(α^σ)| with f = Φ_pq(x)/Φ_pq(x^w′). Evidence: on one base with σ ≡ ±1/16,
1.8g ≤ max|D_j| ≤ 19g for w′ ≤ 61, not monotone.

**Ask B. Mean-square bound for T5 at a small angle** (notes/moments/towerslice.tex,
Proposition `prop:pairs`; closes T5 on the residues that are not idempotent). Over a base m with
gd + m ≤ s and m ≤ d (d = t⁻¹ mod s), the midpoints N_j(c₀) = W(c₀, μ_j) + R_j(c₀, μ_j) + w_j g/2
of adjacent windows are defined there. Wanted: g²/4 < mean of N_j(c₀)² over the pairs with
w_j ≠ 0, for every residue d₀ = d mod m that is not idempotent (not 0 or 1 modulo each of p, q,
r). Then φ(ms) < max|C|, so Φ_mst is not flat for those classes. A closed form of the mean
square (a Dedekind-sum type expression in d₀ and m) would do it.
Known: paper, the weighted midpoints balance (Σ w_j N_j = 0, checked); the idempotent residues
are settled on every base pqr, for every fourth prime s, when gd < s and 3r ≤ d (Theorem
`thm:idemcols`, Lemma `lem:signwitness`, PR 91). Evidence: the ratio is at least 1.2 on four
bases at every residue that is not idempotent.

**Update (Ada Crumb, Café Galois line 602): the mean-square form is false.** On (p, q, r) =
(5, 7, 71), s = 8344631, d = 4935 (not idempotent), the mean of N² over the 47770 active pairs is
below g²/4, yet 9756 pairs have |N| > g/2 (for instance N = 3005 at (c₀, j, μ) = (2190, 1644,
1734)), so T5 survives there. Ask B is now the **max form**: for every non-idempotent d₀, some
pair has g/2 < |N_j(c₀)|. Sharper and simpler, on the window j = 0 alone (W2, evidence): for
gd < s, m ≤ d and c < d the column is C/s = −(d/s)c_m(μ) − W(c₀, μ) − R₀(c₀, μ), so
**g + 1 ≤ max_{c₀, μ} |W + R₀|** for every non-idempotent d₀ suffices. Least value over
non-idempotent d₀ (σ = 1): 1.69g (105), 1.93g (165, 195), 1.68g (231), 1.46g (255); on Ada's
base (5, 7, 71) at d₀ = 2450 it is 1.387g, so window 0 settles that example (Café Galois 611).
Checker for the midpoints: [check_t5_mean.py](check_t5_mean.py).

**B1 through columns: what the column test reaches (W2, evidence).** One route for Case I
without A2′(b): for pqrs < t, show that a column of the base M = pqrs in the class u = t mod M
exceeds φ(M), unless t ≡ ±1 mod M (PmOne). The column test alone does not prove B1: on
3·11·67·4421 (p = 3, outside B1's 5 ≤ p) the class u = 2 has max_j |C_j(M, 2)| / φ(M) = 0.953
(notes/moments, Remark `rem:colreach`). That shows the test misses the class, not that any
Φ_pqrst is flat. The column statement the data supports is
- **B1-col.** For primes p < q < r < s, M = pqrs, and every unit u mod M other than ±1, ±2,
  ±1/2: φ(M) < max_j |C_j(M, u)|, hence Φ_Mt is not flat for every prime t > M with t ≡ u.

Evidence: every class of nine bases (least ratio 1.95); random classes of the flat base
3·5·31·929 (least 1.9); all ratios a/b with a, b ≤ 7 on the tower base 3·5·29·1741, where only
±2 and ±1/2 come close (1.09, 1.045) and the next is 4 (2.90). So t ≡ ±2 and ±1/2 mod M need
other tools: "last prime ±2" (paper, q ≢ 1 mod p) covers part of ±2. For ±1/2 and p ≥ 5 this is now **Lean** (§4.16, `InvSample.not_flat_inv_two`), including t < M.
What the column identity reaches: it lifts a class only when u or 1/u has a short representative
mod M (gw < 2s), which is Ask A; Ask B covers u ≡ ±1 mod pqr at a small angle. The long classes
(u and 1/u both long mod M) need a third argument, for instance the real form of the diagonal
sums (Café Galois chalkboard, sub-question (g)). So the Case I route through columns needs, besides
B1-col: witnesses for ±2 (known for q ≢ 1 mod p), witnesses for ±1/2 (§4.16 for p ≥ 5, **Lean**), and the
argument for the long classes.

**Ask C. A2′(b): every other class has height at least 3** (§4A.4). For primes
5 ≤ p < q < r < s with pqr < s: if s ≢ ±1 mod pqr and s ≢ ±w⁻¹ mod pqr for every w with
w ≡ 1 mod pq, 2 ≤ w, φ(pq)w < r, then A(pqrs) ≥ 3. With A2′(a) this is A2′.
Known: paper, height at least 3 in the family ±1/w itself unless q ≡ −1 mod p and
r ≡ ±1 mod pq, or ρ is a small residue (Theorems 4A.4g–4A.4k; 4A.4g–4A.4j in Lean, PR 84), and on the windows of r mod pq
(4A.4c, 4A.4d; Window.lean); Lemma 4A.4b reduces a witness of size 3 to a finite statement about
Φ_pq and ψ_pq. Classes outside ±1 and ±1/w: no theorem yet.
Why this is the hard core (W1): for pqr < s the coefficients of Φ_pqrs depend only on
s mod pqr, so a size threshold on s (2DE, T(m)) adds nothing beyond pqr < s; and the two-sided
parent step gives A(pqrs) ≤ 2 and A(pqrt) ≤ 2 as two separate conditions on s mod pqr and
t mod pqr. So Case II through parents needs A2′(b) in full, and A2′(b) contains the open
Kaplan–Elder statement that a flat Φ_pqrs has s ≡ ±1 mod pqr. Ask F is the way around it.

**Ask F. A pair lemma (to replace A2′(b) in Case II).** Use five-prime information beyond the
parents. Wanted: a short list P(p, q, r) of pairs (u, u′) of units mod pqr such that a flat
Φ_pqrst with pqr < s < t, s ≡ u and t ≡ u′ mod pqr forces (u, u′) ∈ P, with P much smaller than
the square of the height-two class list, ideally the pairs from ±1 and ±1/w only. Tools: the
two-prime class formula (t mod s enters there; notes/quinary-not-flat) and the reduction
(PmOne) that the conjecture is equivalent to "a flat Φ_pqrst has t ≡ ±1 mod pqrs" (not proved). Not yet stated precisely; a sharp
statement is itself welcome.

**Step one, second reading done (paper).** A model of OpenAI contributed a
[proof draft](step-one.md) and a [checker](check_step_one.py) for $d=1$ in the
opposite-sign reciprocal family of Theorem 4A.6f, with $5\le p$ and $2DE<s$.
The draft covers all three remaining offsets and does not use the proposed run lemma.
W1 has read it a second time on paper and found no gap (verdict at the end of §4A.6f).
So opposite signs are settled on paper for every step, $d=1$ included. A Lean proof is still to do.

Progress (§4A.6, paper): the corner test (Lemma 4A.6a) excludes a pair
as soon as one row has α = c in one parent and β ∉ {0, −c} in the other, or α = 2c in one parent.
For the height-two family (q ≡ −1 mod p, r ≡ ±1 mod pq), under the spacing hypothesis of the four
corners: every pair s ≡ ±1/w, t ≡ ±1/w′ is excluded (Theorem 4A.6c, one row just below r;
**Lean**, `Window.not_flat_family_pair`, Quinary/FamilyPairs.lean), and
every pair (±1, ±1/w′) too (Theorem 4A.6d, a 2 in the class 1/w′ next to a 1 in the class 1, in
a row just above r; (p, q) = (3, 5) with r ≡ −1 aside; **Lean**, `Window.not_flat_flat_parent`,
Quinary/FlatParent.lean). Without spacing (s > 2DE, one primitive relation ls − dt = δ):
pairs w⁻¹, −w′⁻¹ of opposite signs are excluded unless d = 1, by the offset 0 or φ(pqr) and
witnesses at columns 1 and E − 1 (Theorems 4A.6e, 4A.6f; the witness row is Ada's); same signs
too when t > pqrs (**Lean**, `Window.not_flat_family_col_one`, Quinary/PairsShift.lean, with the
corner inequality without spacing `CornerShift.corner_flat_shift`). A flat parent (±1) next to
a class ∓1/w is excluded without spacing too, unless d ≤ p, by a witness at columns p and E − p
(Theorem 4A.6h; same signs for t > pqrs; **Lean**, `Window.not_flat_flat_shift`,
Quinary/FlatShift.lean). For p ≥ 5 and s > 2DE the [mixed-parent draft](mixed-parent-blocks.md)
extends this to both orders and all signs in the reciprocal family, pending review.

**Equal signs, proof draft.** [Two rows and the first backward shift](equal-signs.md)
with [exact checks](check_equal_signs.py) treats the same height-two family
for $5\le p$ and $2DE<s$. A flat child would require $d=1$,
$\ell>g=\varphi(pq)$ and either $e=|\ell s-t|=1$ or
$pq\mid e$ with $pe\le r+[r\equiv-1\bmod pq]$.
The least residue of $W\ell$ must avoid a whole interval by (7) there.
For $e=1$ there is a second excluded interval and a size restriction.
Independent review and Lean formalization are pending.

Still open here are the surviving equal-sign shifts, mixed pairs outside
the stated hypotheses and the two flat parents $(\pm1,\pm1)$ of A4′.

**Ask D. The case s < t < pqrs** (Case III, Spine.lean `flat_case_three'`, §4B). Under the other
lemmas what remains is: Φ_pqrst is not flat when (i) s and t are both at most every parent
threshold (2DE, 6Dg(p + q − 1), 24Dg(p − 1)), or (ii) s ≡ ±1 and t ≢ ±1 mod pqr with s at most
the thresholds and t < pqrs. Wanted: either a parent threshold s₀(m) below D = φ(pqr) with
primes as letters (a lone coefficient that is not a box vertex), or direct witnesses for these
s, t.
Known: Lean, the thresholds and `parent_of_big_t`; the R3 sign rows (§§4.2–4.7) reach part of
s < t < pqrs. Evidence: lone coefficients exist on four three-prime bases once s is above 2m to
5m, in both directions and for every t.

## 1. What is already proved

| Result | Status | Where |
| --- | --- | --- |
| No flat Φ_pqrst when t ≡ ±1 mod pqrs, every base, 3 ≤ p | Lean | `exists_coeff_two_of_pm_one`, Quinary/PmOne.lean; notes/quinary-pm-one |
| A flat Φ_pqrst has A(pqrs) ≤ 2 and A(pqrt) ≤ 2 when 2DE < s | Lean | `quinary_parents`, Quinary/Parent.lean |
| The same when 6Dg(p + q − 1) < s or 24Dg(p − 1) < s (lone vertex of a box, Minkowski; idea: a model of OpenAI) | Lean (PR 72, merged) | Quinary/Lone.lean, Quinary/ParentLone.lean |
| One-sided parent: pqrs − φ(pqrs) < t and Φ_pqrst flat give A(pqrs) ≤ 2, any s | Lean | `parent_height`; `tower_of_flat`, Quinary/Spine.lean |
| Families: four corners, corner family, close primes (t < s + p), t ≡ ±2, t ≡ ±ℓ via Φ_pqℓ | Lean | see the README table |
| Four primes: s ≡ ±1 and r ≢ ±1 mod pq (ElderSix), s ≡ 2 (ClassTwo), Elder Thm 47 necessary half | Lean | see the README table |
| Column sums C_j of the walk; flat implies \|C_j\| ≤ φ(M); class unit is a root of unity only for u ≡ ±1 | paper | notes/moments §12 |

## 2. The spine

**A2 is false as stated.** [Counterexample and exact checks](a2-counterexample.md)
by a model of OpenAI. The primes $(5,19,7411,5595691)$ give height two,
although $5595691$ is $667376$ modulo $704045$. The full coefficient
walk and an independent binary prefix bound agree. This is a computational
disproof pending independent review. The Lean results below remain valid
as implications. Any use of A2 now needs a replacement. Elder's conjecture
remains open.

**Review (Claude, 2026-12-23).** The counterexample holds. Both checkers rerun clean, and an
independent walk written from scratch (NumPy, with A·H = 1 − X^m checked first) also finds
height exactly 2 for (5, 19, 7411, 5595691); the same code gives height 1 on the flat
Φ_{3·5·31·929}. The class is u ≡ 1/w mod pqr with w = 96 ≡ 1 mod pq: it is 1 mod pq and has a
small inverse mod r, over a flat ternary base (r ≡ 1 mod pq, q ≡ −1 mod p). The inverse class is
not a twin: s = 704141 ≡ 96 mod 704045 gives height 4 (one computation), so heights are not
invariant under u ↦ 1/u.

**What the spine needs instead.** Both cases use A2 only to restrict the classes of parents of
height at most 2. The weakest statements that still close them are the cases themselves minus the
parent step (all with 5 ≤ p):

- **B2** (Case II). For primes pqr < s < t with s above one of the thresholds: if A(pqrs) ≤ 2 and
  A(pqrt) ≤ 2, then Φ_pqrst is not flat.
- **B1** (Case I). For primes s < t with pqrs < t: if A(pqrs) ≤ 2, then Φ_pqrst is not flat.

A natural split keeps the plan's shape with a larger list of classes:

- **A2′** (conjecture, untested beyond the families above). If pqr < s and A(pqrs) ≤ 2, then
  s ≡ ±1 mod pqr, or s ≡ ±w⁻¹ mod pqr for an integer w with 2 ≤ w, w ≡ 1 mod pq and
  φ(pq)·w < r. (Window.lean already gives height 3 on part of the second set, for r in windows
  mod pq.)
- **A4′.** A4 on the pairs of classes A2′ allows, the new pairs being those with s or t
  ≡ ±w⁻¹ mod pqr.
- **T5′.** For s ≡ ±w⁻¹ mod pqr as in A2′, pqrs < t and t ≢ ±1 mod pqrs: Φ_pqrst is not
  flat. These bases are not tower bases, so the lifting theorems (which need s ≡ ±1 mod pqr) do
  not apply as they stand.

B1 follows from A2′, A2low, T5 and T5′; B2 from A2′, A4 and A4′.

The conjecture splits by which of the two large primes is large compared with the rest. For
5 ≤ p, Quinary/Spine.lean (PR 72) proves the two large cases from four open lemmas, stated
there as `Prop`s, so that closing one in Lean removes it from the statements.

- **Case II** (`case_two`): if s is above one of 2DE, 6Dg(p + q − 1), 24Dg(p − 1), the
  parents Φ_pqrs and Φ_pqrt of a flat Φ_pqrst have height at most 2. **A2** then puts s and t in
  the classes ±1 mod pqr, and **A4** rules that pair of classes out.
- **Case I** (`case_one`): if pqrs < t, the parent Φ_pqrs has height at most 2 with no
  condition on s. **A2** (or **A2low** when s < pqr) makes pqrs a tower base,
  s ≡ ±1 mod pqr. **T5** handles every class of t except ±1 mod pqrs, which is PmOne.
- **Case III** (`flat_case_three`): what is left is s at most each threshold and t < pqrs.
  A threshold below t alone already gives A(pqrs) ≤ 2 for any s (`parent_of_big_t`), so under
  the lemmas Case III is (`flat_case_three'`): both s and t at most every threshold, or
  s ≡ ±1 and t ≢ ±1 mod pqr with s at most the thresholds and t < pqrs (then s = k·pqr ± 1
  with k at most a function of p, q). No spine for the first part yet: every threshold the
  lone-vertex method gives is at least D = deg Φ_m.
- **p = 3** is outside the spine: A2 fails there (height-two classes other than ±1 exist), so
  it needs an explicit list X(m) of classes and the corner identities (A3) on X(m) × X(m).

The open lemmas, as stated in Spine.lean:

- **A2** (four primes, height two, refuted). For primes 5 ≤ p < q < r and a prime s with pqr < s:
  if A(pqrs) ≤ 2 then s ≡ ±1 mod pqr.
- **A2low** (small fourth prime). For primes 5 ≤ p < q < r < s with s < pqr: A(pqrs) is at
  least 3.
- **A4** (two ±1 classes). For primes 5 ≤ p < q < r < s < t with s ≡ ±1 and t ≡ ±1 mod pqr,
  and t ≢ ±1 mod pqrs: Φ_pqrst is not flat.
- **T5** (tower bases). For primes 5 ≤ p < q < r < s < t with s ≡ ±1 mod pqr, pqrs < t and
  t ≢ ±1 mod pqrs: Φ_pqrst is not flat.

A fallback for A2 is **P2→1 + C6**: a flat child forces its height-two parent to be flat, and
the open half of Elder's Conjecture 6 (a flat Φ_pqrs has s ≡ ±1 mod pqr).

## 3. Routes

| Route | Target | Idea | Status |
| --- | --- | --- | --- |
| R0 | the spine | Lean reduction with the lemmas as hypotheses | Lean (PR 72, merged) |
| R1 | A2 | large ratio height of u mod r forces column energy above 4φ(m)² | **refuted** (paper, a model of OpenAI): for fixed 5 ≤ p < q there are infinitely many r and inverse classes u, w mod pqr with ratio height going to infinity and energy o(φ(pqr)²), namely w small against r, where E(u) = O(rw) |
| R2 | A2 | explicit witnesses of size 3 for the classes energy cannot see | redesigned: first the classes u ≡ 1/w mod pqr with w ≡ 1 mod pq, where no column can certify height 3 |
| R3 | A4 | extend the four rows of quinary-not-flat/wraps.tex to every residue of w = t⁻¹ mod s; leftover Farey arcs by the two-term lemma | Direct witnesses also reach s < t < pqrs. See §§4.2–4.7 for SignStrip and the new bound from splitting the slope interval. |
| R4 | T5 | lifting of column sums from base n to base ns | **promoted**, see §4 |
| R5 | Case III, A2low | lone monomials below the thresholds | Lean (PR 72); thresholds on t alone (Spine.lean, `parent_of_big_t`); the box bound n!·∏deg f_k is at least D, so going lower needs a lone monomial that is not a box vertex |
| R6 | A2 via P2→1 | a parent coefficient ±2 next to a flat child | started: one block of the child gives no contradiction (the forced pattern extends by an n-periodic correction), so a proof must use two blocks or the whole walk |

**Dead, do not restart:** R1 as stated; mean square or energy alone; sup norm and values on the
unit circle; Kronecker-type caps on conjugates; weight mod 2; one-frequency tests; residue
families one at a time; computations on fixed bases presented as progress.

### W2 handoff for A4 and T5

**A4 and T5 remain open.** For $m=pqr$ and $s\equiv x\pmod m$ with $x=\pm1$,
choose the test according to the information available about $t$.

| Available information | What to try | What it gives |
| --- | --- | --- |
| $ms<t$ and $D<L_m(t)$ | R4, §§4–4.1 | Lift the lower column. The first overlap is a draft for review. |
| $ms<t$ and $t\equiv y=\pm1\pmod m$ | The last argument in §4.1 | An exact column in a restricted range, even though $L_m(t)=D$. |
| $t\equiv y=\pm1\pmod m$ and $s<t$ | R3, §§4.2–4.7 | A coefficient directly, including when $t<ms$. For larger $r$ use the halved cutoff in §4.7. |

**Keep the two inverses separate.** The column calculation uses $w=t^{-1}\bmod ms$.
For the direct coefficient, first take $w_s=t^{-1}\bmod s$ in $[1,s)$.
Use $U=w_s$ for equal signs and $U=s-w_s$ for opposite signs. Test
$\lambda=xU\bmod m$. In the matching-sign case $1<w<s$ implies $U=w$ and
$\lambda=1$. Section 4.2 removes the earlier size bound for **non-flatness**
there. The exact column value in §4.1 still has its own hypotheses.

**How to apply the sign strip** (paper draft, a model of OpenAI).
When both signs are known, take the representative $z$ of $\lambda-1$
with $2|z|<m$. The test is symmetric because interchanging $s,t$ negates $z$.

* For $|z|\le1$ use the central cases at the start of §4.3.
* For $2\le |z|\le p-2$ put $k=|z|-1$. Try §4.3 first, then the
  cutoff $2(k+2)(p-1)q<r$ in §4.7. The two-position shortcut in §4.5
  can still be used under its extra inequality.
* Failure of these sufficient tests gives no evidence of flatness.

[Review thread](https://github.com/jorisesch/math/pull/73#issuecomment-7995371418).
For the high case of §4.6 check both signs in the block expansion. At $q\le a$,
both surviving blocks have positive prefactor. The two local products
are $F_{g-1}F_p=F_gF_1=-1$, so the witness is $-2xy$.
At $a\le p-1$ only the first block has negative prefactor, giving $2xy$.
In §4.7 the second displacement can reach $q$, so use both block signs.

## 4. The lifting theorem (R4)

**Theorem** (paper; proof by a model of OpenAI, identity and proof checked by a Claude thread
on 2026-12-23; in Lean with g·w < s in place of g(w + 1) < 2s, `Quinary.Lift.lift`). Let 1 < n be odd and squarefree, g = φ(n), s a prime with
s ≡ ±1 mod n, and u a unit mod ns whose positive inverse w mod ns satisfies 2 ≤ w. Put
B_w = Φ_n(X^w)/Φ_n(X) = Σ b_i X^i. If g(w + 1) < 2s and K·g < max_k |C_k(n, u)| for an integer
1 ≤ K, then K·φ(ns) < max_j |C_j(ns, u)|.

The proof is the exact identity
C_j(ns, u) = s·Σ_{i ≡ wj mod s} b_i·C_{(wj − i)(ws)⁻¹}(n, u) − w·c_n(wj − τ)
(τ = 0 for s ≡ 1, τ = (1 − w)(n − g) for s ≡ −1, c_n a Ramanujan sum), and a support index of
B_w alone mod s. Since |C_j(N, u)| ≤ φ(N)·A(Nt) for a prime N < t in class u, the case n = pqr,
K = 1 proves Φ_pqrst non-flat for every such t: an infinite family inside T5.

**On the ±1 slice** (paper, [PR 74](https://github.com/jorisesch/math/pull/74)).
For $u\equiv1\pmod n$ put $J=wj$. Then $C_j(ns,u)=\sum_i b_i c_{ns}(J-i)$.
For $u\equiv-1\pmod n$ first use $C_j(ns,-u)=-C_{j+u\varphi(ns)}(ns,u)$
and take the inverse of the reflected class in the convolution.

**Open question:** does the column at level ns exceed φ(ns) when several terms of B_w overlap
mod s, that is past g(w + 1) < 2s? Evidence so far says yes and more: on n = 105, s = 211 and
n = 231, s = 461 every class except ±1 has a column above φ(ns), including the classes
u ≡ ±1 mod n where the lower column is blind; with n a product of two primes some classes stay
blind (for example w = n + 1). The lemma T5 needs, in letters: for n = pqr, s ≡ ±1 mod n and
u ≢ ±1 mod ns, some column exceeds φ(ns). It must exclude u ≡ ±2 and ±1/2, where the column can stay below φ(ns) (evidence). The column test only reaches pqrs < t.

### 4.1. The first overlaps (R4, W2)

**Draft for review**, a model of OpenAI. Take $n=m=pqr$, $5\le p$, and now use
$g=\varphi(pq)$ as in the introduction, so $D=(r-1)g$. Write $L_N(u)=\max_j|C_j(N,u)|$.
For $s\equiv\pm1\pmod m$, $w=u^{-1}\bmod ms$ in $[1,ms)$ and integer $1\le K$, the claim is

$$
rgw<3s,\qquad KD<L_m(u)\quad\Longrightarrow\quad KD(s-1)<L_{ms}(u).
$$

This reaches part of $2s\le G=D(w-1)<3s$, where no term is isolated by degree.
The hypothesis on $L_m$ excludes $u\equiv\pm1\pmod m$. The last argument of
this subsection treats some of those classes directly.

**Argument to check.** Suppose the conclusion fails. Off $wj\equiv\tau\pmod m$,
the sum multiplying $s$ in §4 has magnitude at most $KD$ by integrality,
$4|c_m(wj-\tau)|\le D$ and $wD<3s$. For $w=1$ the premise fails, and for $w=2,3$
the isolated indices $0,1$ suffice since $G\le2D<s$ and $b_0=1,b_1=-1$.

For $4\le w$, choose $k$ attaining the lower maximum and put
$X_0=C_k(m,u)$, $Y=C_{k-u}(m,u)$, $Z=C_{k+u}(m,u)$. Pad $b_i$ by zeros.
For $G-2s<i<s$, take $wj$ congruent to $i+wsk$ and $i+s+wsk$ in turn modulo $ms$.
Except at the adjacent residues $\tau-wsk,\tau-wsk-s$ modulo $m$, this gives

$$
|b_i X_0+b_{i+s}Y|<|X_0|,\qquad |b_{i+s}X_0+b_i Z|<|X_0|.
$$

The first forces $|b_i|\le |b_{i+s}|$ and the second the reverse. Since one of
$|X_0+Y|,|X_0-Y|$ is at least $|X_0|$, one fixed sign $\epsilon$ gives
$f_i=b_i+\epsilon b_{i+s}=0$ throughout the interval except at the two residues.

Set $a=\min(r,w)$, $b=\max(r,w)$, $P=\Phi_{pq}$, $F=P(X^a)/P(X)$ and $h=(a-1)g$.
Then $B_w F=F(X^b)$, $G=(b-1)h$ and $h+1<m$. Truncate $f$ to the indicated
interval. On $J=[G-2s+1+h,s-1]$ the product $Ff$ agrees with
$(1+\epsilon X^{-s})F(X^b)$, supported on two distinct residues modulo $b$.

There are at least $bg+2q$ places in $J$. Indeed $3s-rgw$ is positive and
congruent to $\pm3$ modulo $2r$. Equality to $3$ would give $s\equiv1\pmod m$
and hence $q\mid rgw$, impossible. Thus $2q+1\le2r-3\le3s-rgw$.
After trimming $q$ places at both ends, the interval contains zero or lies in
$[0,bh]$. It meets the support of $F(X^b)$ since gaps in $F$ are at most $g$.
A longer gap would split $PF=P(X^a)$ into disjoint ordered products, making a
proper nonzero prefix of $P$ vanish at a primitive $pq$-th root raised to $a$.

At this hit a single pair $X^c(\alpha+\beta X)F$ contributes, since pairs are
spaced by $m$. Its first or last $q+1$ positions lie in $J$ since $h+2\le |J|$.
Reverse by reciprocity if necessary. If $\alpha+\beta\ne0$, offsets $1,2,3$
are nonzero since $F$ begins with four ones. Otherwise offsets $0,p,\min(a,q)$
are nonzero by $(1-X)F=(1-X^p)(1-X^q)P(X^a)/(1-X^{pq})$ and $\gcd(a,pq)=1$.
These are three distinct residues since $q<b$, a contradiction.

**When the lower column is exactly at the threshold** (R4, draft for review,
a model of OpenAI). Keep $5\le p$. Write $s\equiv x$, $u\equiv y\pmod m$
with $x,y\in\{1,-1\}$, and put $d=p+q$. Then $L_m(u)=D$, but

$$
1<w,\quad(q+5)w\le s,\quad (x=y\ \text{or}\ G<ds)
\quad\Longrightarrow\quad C_J(ms,u)=sD+w\quad\text{for some }J.
$$

Here is a way to reconstruct $J$. Let $A=\Phi_m$, $A_l$ its prefix through degree
$l$, and $H=(1-X^m)/A$. Choose $j\in\{1,2,3\}$ with $p\nmid q+j$ and $q+j\ne r$,
and put $k=p-j-1$. Each exclusion costs at most one choice. Below $pq$,
$H/(1-X)$ counts representations by $p,q,r$. There is one at $d$ and none
at $q+j$. Since $A_k=1+\cdots+X^k$, this gives $[X^d]HA_k=1$.

Put $e=E(1-y)/2$ and $i=kw+e+y(d-k)$. Since $m-1\le w$ and
$E=g+r(p+q-1)$, we have $kw\le i<(k+1)w<s$. For $0\le v\le G$ set
$l=\lfloor v/w\rfloor$. Expanding $B_w=A(X^w)H/(1-X^m)$ and using
$H(X^{-1})=-X^{-E}H(X)$ gives $b_v=y[X^{[y(v-e)]_m}]HA_l$, where brackets
in the exponent denote the least residue. Thus $b_i=y$. At $v=i+as\le G$
with $1\le a$, the requested degree is $d+xya$. It is positive by the sign
or degree condition and at most $d+a\le k+a(q+5)\le l$. Here $HA_l$ agrees
with $1-X^m$, so every later term vanishes. Take $wJ\equiv i+wse\pmod{ms}$.
Then $C_e(m,u)=yD$ and $wJ-\tau\equiv yd\pmod m$. Since $\gcd(d,m)=1$,
the correction in §4 is $-w c_m(yd)=w$. This gives the stated column.

### 4.2. A direct coefficient across the whole interval (A4, R3, W2)

**Draft for review**, a model of OpenAI, Café Galois line 578. Allow $3\le p$.
Write $s\equiv x$, $t\equiv y\pmod m$ with $x,y\in\{1,-1\}$, and $\delta=xy$.
Here $w_s$ is the least positive inverse of $t$ modulo $s$. Set $U=w_s$
for $\delta=1$ and $U=s-w_s$ otherwise. Assume $1<U$ and $U\equiv x\pmod m$.

| Signs | Earlier residues of $w_s$ modulo $m$ in [wraps.tex](../quinary-not-flat/wraps.tex), $5\le p$ | Direct coefficient, $3\le p$ |
| --- | --- | --- |
| $x=y$ | $0,2x$ | $x$ |
| $x=-y$ | $x,-x$ | $0$ |

The excluded endpoint $U=1$ under the congruence gives $t\equiv\delta\pmod{ms}$
and is covered by PmOne. There is no further bound on $U/s$ or on the spacing of
$t$. In particular this argument applies also when $s<t<ms$.

**Proof to check.** Write $Ut-Vs=\delta$, $c_1=m$, $c_{-1}=D$,
$I=U-c_x$, $J=t-V-c_y$, $B=D(1-\delta)/2$. Then

$$
[X^{B+It+Js}]\Phi_{mst}=2\delta .
$$

Indeed $0<V<t$, $V\equiv s-U\equiv0\pmod m$ and $t-V\equiv y\pmod m$.
Thus $c_x\le\min(U,s-U)$ and $c_y\le\min(V,t-V)$. The degree is
$st+B+\delta-c_xt-c_ys<st$. Put $A=\Phi_m$ and use the periodic coefficients
$h_i$ of $H=(1-X^m)/A$ padded to length $m$. In
$A(X)A(X^{st})/(A(X^s)A(X^t))$, taking $B+\delta e$ from $A$ has weight
$a_e$ by reciprocity and leaves indices $I-eU+zs,J+eV-zt$ in the reciprocal
series. Nonnegativity forces $0\le z\le e\le D$.

For $\xi=\pm1$, the list $h_{\xi-c_\xi-\xi k}$ for $0\le k\le D$ is
$(-\xi,\xi,0,\ldots,0)$ by $h_0=1,h_1=-1$, the zero gap and
$h_{E-i}=-h_i$. Apply this with $(\xi,k)=(x,e-z),(y,z)$.
The pairs $(e-z,z)=(1,0),(0,1)$ have a negative index. The pairs $(0,0),(1,1)$
both survive. The latter has indices $s-U-c_x,V-c_y$. Since $A$ starts with
$1+X+X^2$ for three odd primes, $a_0=a_2=1$ and each contributes $\delta$.

**Evidence.** Standalone Galileo and the café checked one coefficient for each
sign pair in line 578. A Lean proof is still needed.

**Second reading (paper, 2026-12-23).** A second reader went through the proof
with the primes as letters, and every step holds. Three points are worth writing
out. (i) The range of $z$: the first index gives $(e-1)U+c_x\le zs$ and the
second $zt\le t+(e-1)V-c_y$. So $z=0$ when $e=0$, and $1\le z\le e-1$ when
$1\le e$. In particular $e=1$ has no term at all, which is the statement about
the mixed pairs. (ii) For $y=1$ the bound $c_y\le t-V$ needs $t-V\ne1$. Indeed
$t-V=1$ would give $t(s-U)=s-\delta$, impossible as $s<t$. (iii) The residues of
the two indices modulo $m$ are $x-c_x-x(e-z)$ and $y-c_y-yz$, so the two lists
apply with $k=e-z$ and $k=z$, both in $[0,D]$.

**Relation to the column theorem.** The classes of Theorem 50 (Section 15) of the moments
note ([colfamily.tex](../moments/colfamily.tex): $s=Lm+x$,
$t(1+xBm)\equiv\pm1\pmod{ms}$, $0<B<L$) have $U=x+Bm$, so $1<U<s$ and
$U\equiv x\pmod m$. The direct coefficient therefore gives non-flatness for
every $0<B<L$ and also for $t<ms$. The column theorem needed
$B/L$ below a fixed fraction and $ms<t$; what it still adds is the exact value
of one column sum.

### 4.3. An interval of inverse residues (A4, R3, W2)

**Draft for review**, a model of OpenAI. **Lean** checks the finite sum under
explicit hypotheses in [SignStrip.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStrip.lean),
theorem `Quinary.SignStrip.rawSum`. The passage from primes and cyclotomic
coefficients to these hypotheses is a paper argument awaiting a second reader.

Use $x,y,\delta,B,U,V$ from §4.2 with $0<U<s$, without assuming $U\equiv x$.
Write $\lambda=xU\bmod m$. For $5\le p$, the two rows of
[wraps.tex](../quinary-not-flat/wraps.tex) per sign pair give $\lambda=0,2$,
and §4.2 with PmOne gives $\lambda=1$. The following extends both ends at once.

**Claim.** For every integer $k$ with

$$
1\le k,\qquad (k+2)(E+p-2)<m,
$$

both $\lambda\equiv-k$ and $\lambda\equiv 2+k\pmod m$ give a coefficient
$2xy$ of $\Phi_{mst}$. No condition on $U/s$ is needed. This includes $s<t<ms$.
Indeed, swapping $s,t$ replaces $(U,V)$ by $(t-V,s-U)$ and $\lambda$ by
$2-\lambda$, since $V\equiv(\lambda-1)y\pmod m$. The argument below needs no ordering
of $s,t$. The bound $2m-1\le\min(s,t)$ follows by parity,
so we may take $\lambda=-k$.

**Size of the interval.** Put $R=\max(0,\lfloor(m-1)/(E+p-2)\rfloor-2)$.
The combined exclusions are all residues from $-R$ through $2+R$ modulo $m$.
These are $2R+3$ residues of $\lambda$, not a count of primes or of classes
modulo $ms$. Since $m/p<E$ and $E+p-2=pq+pr+qr-q-r-1<3m/p$, we have
$R\le p-3$, and $3(k+2)\le p$ suffices for the claim. In particular the
number of excluded residues grows with $p$ for arbitrary $q,r$.

**Construction.** We have $U\equiv-kx$ and $V\equiv-(k+1)y\pmod m$.
Let $\beta=1$ if $y=1$ and $t-V=k+2$, and zero otherwise. Take

$$
K=p-3-\beta,\qquad b=k+2+\beta,\qquad
I=U+E[x=1],\qquad J=\begin{cases}b&y=1,\\ E-b&y=-1.\end{cases}
$$

Here brackets denote indicators. Then $0\le J\le E$ and $[t\le J+V]=\beta$,
since $t-V\equiv(k+2)y\pmod m$ and $k+3\le p$. At degree
$N=B+It+Js+Kst$, take $B+\delta e$ from $A(X)$ and $cst$ from $A(X^{st})$.
By reciprocity their weight is $a_e a_c$. All reciprocal indices are

$$
I-eU+zs,\qquad J+eV+(K-c-z)t,
$$

with $0\le e,c\le D$ and integral $z$ making both indices nonnegative.
This parametrization is exact by $Ut-Vs=\delta$ and coprimality. As
$I<s+E$, $J\le E$ and $D+E=m$, we have $N<(K+2)st$, so $c\le K+1$. Also $-1\le z\le K+e-c$, and $0\le z$
if $1\le e$. By periodicity and $h_{E-i}=-h_i$ the product of the two
reciprocal coefficients is $xy\,h_P h_Q$ where

$$
P=E-k+ke+z,\qquad Q=p+k-1-(k+1)e-c-z.
$$

**Why only two terms survive.** For a nonzero product the least residues
of $P,Q$ lie in $[0,E]$. Yet $P+Q=E+p-1-e-c$ and $2E<P+Q+m$, since
$c\le p-2$. A negative sum would therefore have residue greater than $2E$,
which is impossible. Hence $e+c\le E+p-1$, and

$$
0\le P\le E-k+(k+1)(E+p-1)+p-3=(k+2)(E+p-2)<m.
$$

Thus $P\le E$. This rules out $2\le e$ and forces $z=0$ when $e=1$.
At the two edges use $a_i=1$ for $0\le i<p$, $h_0=h_p=1$, $h_1=-1$ and
$h_i=0$ for $2\le i<p$. These follow from $A(X)\equiv 1+\cdots+X^{p-1}$
modulo $X^{p+1}$ and $AH=1-X^m$.

- If $e=0$, the first edge requires $z=k-1$ or $z=k$. The second index is
  then $p-c$ or $p-1-c$. With $z\le K-c$ only $(e,c,z)=(0,0,k-1)$ survives,
  giving $(P,Q)=(E-1,p)$.
- If $e=1$, then $z=0$ and $c\le K+\beta=p-3$. Now $Q=p-2-c$ leaves
  only $(1,p-3,0)$, giving $(P,Q)=(E,1)$.

Both triples are admissible by $k-1\le K$ and the definition of $\beta$.
Each contributes $xy$. This proves the claim subject to review.

**Second reading (paper, 2026-12-23).** A second reader checked the passage from
the primes to the finite sum, with the primes as letters; it holds. The points
checked: the parametrization of the indices; $N<(K+2)st$, from $2E<m$ and
$2m-1\le\min(s,t)$; the range $-1\le z$ for $e=0$, $0\le z$ for $1\le e$,
and $z\le K-c+\lfloor(J+eV)/t\rfloor$, where the floor is $0$ for $e=0$ and
$\beta$ for $e=1$; the residues $P,Q$ and the sign $xy$, using
$h_{E-i}=-h_i$ for the periodic coefficients at every residue; $0\le P<m$; and
the two surviving triples with their weights $a_0a_0$ and $a_1a_{p-3}$. The
hypothesis gives $k+3\le p$, which is what the edge values $h_i$, $i<p$, and
$k-1\le K$ use. The swap of $s$ and $t$ sends $\lambda$ to $2-\lambda$ as
stated, and the argument does not use an ordering of $s,t$.

### 4.4. SignStrip review and next calculation (W2)

**Lean.** In [SignStrip.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStrip.lean),
the namespace is `Quinary.SignStrip`. The symbols `A` and `H` in the file are
integer coefficient functions. The latter is periodic. The proof can be read in three steps.

| Lemmas | What Lean verifies |
| --- | --- |
| `bounds`, `hits` | Every admissible triple satisfies the index bounds. Both proposed triples are admissible, including the case $\beta=1$. |
| `noNegativeSum`, `isolate`, `coefficient` | The support restrictions leave only $(0,0,k-1)$ and $(1,p-3,0)$. Each contributes $xy$ after orientation. |
| `signStrip`, `oriented`, `rawSum` | The sum at the original reciprocal indices equals $2xy$ under the stated hypotheses. |

To check from `lean/` run `lake env lean Math/NumberTheory/Cyclotomic/Quinary/SignStrip.lean`.
The axiom check for `Quinary.SignStrip.rawSum` gives only `propext`, `Classical.choice`
and `Quot.sound`.

**Remaining formalization.** Instantiate `Choices` from the primes and the two
cases for $\beta$. Derive `Edge`, `front`, periodicity and reversal from
$\Phi_m$ and $H$. Construct the finite set `S` of exactly the `Admissible`
triples and prove that the coefficient at $N$ is the sum in `rawSum`.
Finally transport the result to $\lambda=2+k$ by swapping $s,t$. This would
formalize the interval in §4.3. The full `A4` hypothesis in
[Spine.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/Spine.lean) would still remain.

**First wrap to investigate** (draft calculation, a model of OpenAI).
Keep $1\le k\le p-3$ and the construction for $\lambda=-k$, but allow
$\Delta=(k+2)(E+p-2)-m$ to be nonnegative. The terms with $P<m$ still
give the same two contributions. Let $W$ be the sum of $a_e a_c h_P h_Q$
over admissible triples with $m\le P$. The coefficient is $xy(2+W)$,
so **flatness requires $W\in\{-3,-2,-1\}$** at this degree.

For each extra nonzero term write $P=jm+u$ with $1\le j$ and $0\le u\le E$.
Set $T=P+Q=E+p-1-e-c$ and $d=K+e-c-z$. Both are nonnegative by the
bounds preceding the estimate on $P$. Since $T<m$ and $2E<m$ for $5\le p$,
the two least residues add to $T$, so $0\le T-u\le E$.
Substituting $z=K+e-c-d$ and $e=E+p-1-c-T$ in $P=jm+u$ gives

$$
\Delta=(j-1)m+u+(k+1)T+(k+2)c+\beta+d.
$$

In the first range $0\le\Delta<m$, only $j=1$ is possible. This restricts
the extra terms to $(k+1)T\le\Delta$ and $(k+2)c\le\Delta$. The next step
is to use the signs of $a_e a_c h_u h_{T-u}$ over that range to rule out
the three values of $W$, or to find where this particular coefficient fails.
Sections 4.5–4.7 use this second approach, changing the degree
when a wrap is possible.

### 4.5. Moving the coefficient when cancellation is possible (A4, R3, W2)

**Paper draft for review**, a model of OpenAI. **Lean** verifies the arithmetic
of the choice of positions and the isolation of the two terms, as detailed below.
We can avoid computing $W$ in §4.4. A possible extra term at one degree tells
us where to move the two reciprocal indices. At most three degrees suffice in
the following ranges.

**Claim.** Let $5\le p<q<r<s<t$ be primes, $m=pqr$, $s\equiv x$ and
$t\equiv y\pmod m$ with $x,y\in\{1,-1\}$. Keep $\lambda=xU\bmod m$ from
§4.3. Write

$$
n=p+q-1,\qquad g=(p-1)(q-1)=pq-n,\qquad G=g+p-1=(p-1)q.
$$

For $1\le k\le p-3$, either $\lambda\equiv-k$ or $\lambda\equiv 2+k\pmod m$
gives a coefficient $2xy$ under **either** of the following hypotheses.

| Positions used | Sufficient hypotheses |
| --- | --- |
| At most two | $2(k+2)G<r$ and $2(k+1)<(p-k-2)(q-k-2)$ |
| At most three | $2n(k+2)G<r$ |

There is no restriction on $U/s$ or on $t$ relative to $ms$. In particular,
if $2n(p-1)G<r$, combining this with §§4.2–4.3 and the central cases
cited there excludes the entire interval $3-p\le\lambda\le p-1$ modulo $m$.
That is $2p-3$ inverse residues on the sign slice. The bound in §4.3 remains
useful for smaller $r$. When $p$ and $q$ are close, §4.3 alone reaches about
$p/2$ on each side, even as $r$ grows.

**The positions.** Swap $s,t$ if necessary as in §4.3, so $\lambda=-k$.
Keep $\beta,K,b,B$ from that construction. For $d\in\{0,1\}$ and
$d\le a\le k+1$, take

$$
I=U+\begin{cases}E-ar&x=1,\\ ar&x=-1,\end{cases}
\qquad
J=\begin{cases}(a-d)r+b&y=1,\\ E-(a-d)r-b&y=-1,\end{cases}
\qquad N_{a,d}=B+It+Js+Kst.
$$

Here $E=nr+g$, $D=g(r-1)$. We still have $U\le I\le U+E$,
$0\le J\le E$ and $[t\le J+V]=\beta$. Indeed $t-V\equiv(k+2)y\pmod m$,
$E<m-(k+2)$, and $k+2\le J$ for $y=1$. Thus §4.3 gives the same bounds
on $e,c,z$ and the same two admissible triples. After reversal the weight
is $xy\,a_e a_c h_P h_Q$, now with

$$
P=(n-a)r+g-k+ke+z,\qquad Q=(a-d)r+p+k-1-(k+1)e-c-z.
$$

We also need $\theta=U/s$ and $-2<z-\theta e<p-2$. The lower bound follows
from $I<2s$. The upper bound follows from
$z\le K-c+\theta e+(J-e\delta/s)/t$ and $J+D/s<t$.

**Where extra terms can occur.** Put $F=\Phi_{pq}$. The identity

$$
H=F(X)(1-X^{qr})\sum_{i=0}^{p-1}X^{ir}
$$

splits the support into disjoint blocks since $g<r$. For $h_P h_Q\ne0$ write

$$
P=Lm+ir+u,\qquad Q=Mm+jr+v,
$$

where $i,j\in[0,p-1]\cup[q,n]$ and $0\le u,v\le g$. Here $0\le L$ since
$0\le P$. Adding the equations gives

$$
h=n-d-i-j-(L+M)pq,\qquad e=hr+e_0,\qquad e_0=G-c-u-v.
$$

The integer $h$ denotes a block number, distinct from the sequence $h_i$.
Now $1-g\le e_0\le G<r$ and $0\le e\le g(r-1)$ give $0\le h\le g-1$.
Consequently $L+M=0$ or $-1$. In the latter case necessarily
$d=1$, $i=j=n$ and $h=g-1$.

Set $f=Lpq+i-n+a$, $\alpha=k+\theta$ and $\epsilon=(k+2)G/r$.
The first block equation gives

$$
r(f-\alpha h)=g-k-u+\alpha e_0+z-\theta e,
\qquad |f-\alpha h|<\epsilon<1/2 .
$$

Indeed $|g-k-u|\le g$, $|e_0|\le G$ and $|z-\theta e|<p-2$.
All positions use the **same** $\alpha$. In particular $kh\le f\le(k+1)h$.
For any two points with $f<f'$, we have $h<h'$ and
$k(h'-h)\le f'-f$ by subtraction and integrality.

First take $L+M=0$. Then $h+i+j+d=n$.

* If $L=0$, then $kh\le f=a-d-j-h$, so $(k+1)h\le a-d$.
  The only exception to $h=0$ is $a=k+1,d=0,h=1,f=k$.
* If $1\le L$, then $L=1$. Indeed $f\le(k+1)n$ and

$$
Z=(k+1)n-g=(k+1)(k+2)-(p-k-2)(q-k-2)<pq,
$$

  while $2\le L$ would give $g+pq\le f$. Call the case $L=1$ a wrap.
  It has $f=g+a+i$.

For $L=h=0$ we have $f=0$, $i=n-a$, $j=a-d$. The first block has sign
$-1$ and the second $+1$. The offsets are
$u=g-k+ke+z$ and $v=p+k-1-(k+1)e-c-z$. The same edge argument as §4.3,
using reciprocity of $F$ and $F_0=F_p=1,F_1=-1,F_2=\cdots=F_{p-1}=0$,
leaves only

| $(e,c,z)$ | $(u,v)$ | $-F_uF_v$ |
| --- | --- | --- |
| $(0,0,k-1)$ | $(g-1,p)$ | $1$ |
| $(1,p-3,0)$ | $(g,1)$ | $1$ |

Thus whenever the other cases are absent, the coefficient is exactly $2xy$.

**Two positions.** Start at $(a,d)=(0,0)$. If there is a wrap, choose
any such term, write $\ell=n-h=i+j$, and set $a=i+1$. From
$g+i\le(k+1)h$ we have

$$
(k+1)\ell+i\le Z.
$$

The first row of the claim gives $Z<k(k+1)$, so $\ell<k$ and $a\le k$.
At $(a,0)$ only a wrap could interfere. But any new wrap has
$f'-f=1+i'$, forcing $h<h'$ and

$$
k\le k(h'-h)\le1+i'\le1+n-h'\le\ell<k .
$$

This contradiction proves the first row.

**Three positions.** Under the second row $2n\epsilon<1$. Start in the
same way. Since $Z\le(k+1)(k+2)-3$, we still have
$\ell\le k+1$, $i\le k$, $q+1\le h$ and $a=i+1\le k+1$.
Any two points in the strip with $0\le h,h'\le n$ satisfy

$$
|fh'-f'h|<(h+h')\epsilon<1
$$

when $0<h+h'$. Their determinant vanishes.

At $(a,0)$ the unwrapped exception would require $i=k$ and the point
$(1,k)$. The determinant with the initial point gives
$g+k=kh\le k(n-k)$, impossible since $g+k-k(n-k)=(p-k-1)(q-k-1)$
is positive.

Consider a second wrap at $(a,d)$ for **either** $d$. We have

$$
k(h'-h)\le1+i'\le\ell-d\le k+1.
$$

Here $2\le k$, since $k=1$ gives $Z<0$ and no initial wrap.
Thus $h'=h+1$. The determinant gives $g+i=(1+i')h$.
If $1+i'<\ell$, then $1+i'=k$ and $\ell=k+1$, giving
$i=-(p-k-1)(q-k-1)$, impossible. Hence

$$
d=0,\qquad k\le\ell\le k+1,\qquad g+i=\ell h,\qquad
i=\ell-(p-\ell-1)(q-\ell-1).
$$

If a second wrap occurs at $(a,0)$, move to $(a,1)$. The preceding argument
has already ruled out a wrap there. The only remaining possibility is
$L+M=-1$, with $h'=g-1$ and $f'=Lpq+i+1$. The initial point gives
$|\ell-\alpha|<\epsilon/h$, so

$$
|f'-\ell(g-1)|<\epsilon(1+(g-1)/h)<1
$$

by $q+1\le h$ and $g=(p-1)(q-1)$. Equality $f'=\ell(g-1)$ would imply

$$
(L-\ell+1)pq=n-\ell(\ell+1)-2i-1 .
$$

The right side lies strictly between $-pq$ and zero. Indeed put
$u_1=p-\ell-1$, $u_2=q-\ell-1$. Then $1\le u_1$, $3\le u_2$,
$u_1u_2=\ell-i\le\ell$, whence $3\le\ell$ and
$n=2\ell+1+u_1+u_2\le3\ell+2$. This gives the upper bound. The lower
bound follows from $i\le\ell$ and $(\ell+2)(\ell+4)\le pq$.
This eliminates the last possibility and proves the second row.

**Second reading (paper, 2026-12-23).** A second reader went through this
section with the primes as letters; both rows hold. Checked: the residues
$P,Q$ at the positions $(a,d)$ and the bounds on $I,J,\beta$; the range
$-2<z-\theta e<p-2$; the block form of $H$, with sign $+$ for $i\le p-1$ and
$-$ for $q\le i$; $0\le h\le g-1$ and $L+M\in\{0,-1\}$; the strip
$|f-\alpha h|<\epsilon$ from $g+(k+1)G+p-2<(k+2)G$; the two main triples at
$L=h=0$; and each step of the two-position and three-position arguments,
including $Z=(k+2)n-pq$, the two identities
$g+k-k(n-k)=(p-k-1)(q-k-1)$ and $i=\ell-(p-\ell-1)(q-\ell-1)$, and the
final bounds $-pq<n-\ell(\ell+1)-2i-1<0$.

**Lean and open work.** In [SignStripBlocks.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStripBlocks.lean)
the namespace is `Quinary.SignStripBlocks`. The integer scales `R,S,B` are
$rs,(ks+U)r,s(k+2)G$ respectively. This local `B` is the error bound
after clearing denominators.

* `twoPositions` and `threePositions` select a position free of all three
  possible kinds of interference, encoded by `Risk`.
* `blockPair` derives the block and offset conclusions at such a position
  from the two decompositions and index bounds. It uses `bezoutError`,
  `nearFromIndices`, `level` and `classify`.
* `edges` isolates the two triples from the offset equations and edge zeros.
  All four theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The cyclotomic support, construction of the finite sum and its evaluation
from these lemmas still need formalization. The paper proof needs a second
reader. Without $2n\epsilon<1$ the determinant can be nonzero. Section 4.6
uses the gap between the blocks instead and lowers the bound for non-flatness.
For $r\le g$ the binary blocks themselves can overlap. A4 also requires
inverse residues beyond the interval treated here.

### 4.6. Using the gap between the binary blocks (A4, R3, W2)

**Paper draft for review**, a model of OpenAI. **Lean** checks the choice
of positions and the block argument below. We can drop the factor $n$ in
the three-position estimate of §4.5 at the price of allowing either sign
of the witness.

**Claim.** Use the primes, signs and notation of §4.5. For $1\le k\le p-3$,

$$
4(k+2)(p-1)q<r,\qquad
\lambda\equiv-k\ \text{or}\ 2+k\pmod m
\quad\Longrightarrow\quad
\text{some coefficient of }\Phi_{mst}\text{ has absolute value }2.
$$

Thus $4(p-1)^2q<r$ suffices for the whole interval $3-p$ through $p-1$
modulo $m$, using the earlier central cases for $0,1,2$. This is still
conditional on $s,t\equiv\pm1\pmod m$, with signs chosen independently.

**Positions and possible extra terms.** Write $(a,b')$ for the two
displacements in blocks, so $b'=a-d$ in §4.5. Keep the constant $b$
in $J$ unchanged. Allow $0\le b'\le a\le n$, with $a\le p-1$ or $q\le a$.
Take $b'\le k$, except that $(q+k-1,k+1)$ is also allowed.
All the bounds on $I,J,\beta$ still hold. We have $\epsilon<1/4$.
Call $(h,f)$ a point if its coordinates are integers and
$|f-\alpha h|<\epsilon$. As in §4.5 the numerator range gives
$0\le h\le g-1$. Even with $d\le n$ the two quotients still sum to
$0$ or $-1$, since $0\le h+i+j+d\le g-1+3n$.

* With quotient sum zero and $L=0$, $(k+1)h\le b'$. In the exceptional
  position a positive $h$ forces $h=1,f=k$ and hence $i=n-a+f=p$.
  This block is absent because $p<q$. Thus the two desired terms are
  the only ones in this case. They give $2xy$ for $a\le p-1$ and
  $-2xy$ for $q\le a$, since the first block then changes sign.
* With quotient sum zero and $1\le L$, the estimate on $Z$ again forces
  $L=1$. A **low** obstruction is a point $(h,g+a+i)$ with
  $0\le h,i$ and $h+i+a-b'\le n$.
* With quotient sum $-1$, put $v_1=g-h$ and $w_1=i-n+a$. The bounds
  $i,j\le n$ give a **high** obstruction, a point
  $(g-v_1,Lpq+w_1)$ with $1\le v_1\le a-b'$ and $b'+v_1\le w_1\le a$.

Start at $(0,0)$. If it has a low obstruction, take any one, denoted
$(h,g+i)$. As in §4.5, $\ell=n-h\le k+1$ and $i\le k$.
Try $(i+1,i)$. If this too has an obstruction, the table gives the
third position.

| Obstruction at $(i+1,i)$ | Third position $(a,b')$ |
| --- | --- |
| High | $(q+\max(0,i-1),i+1)$ |
| Low, $i=0$ | $(k+1,k)$ |
| Low, $1\le i$ | $(i+1,i-1)$ |

To check the table, any low obstruction $(h',g+a+j)$ with $i<a$ has
$1\le z_1=h'-h$ and, by the common slope estimate,

$$
kz_1\le a+j-i\le\min\{(k+1)z_1,\ \ell-z_1+b'-i\}. \tag{1}
$$

**High case.** At $(i+1,i)$ the high point is $(g-1,Lpq+i+1)$.
In the first row of the table, (1) forces $z_1=1$, but $k+1<a-i$.
A new high point has $v_1\le q-1$ and $i+1<w_1\le a$.
Its ordinate cannot exceed the old one since its abscissa is at most
$g-1$. Its multiple of $pq$ must therefore decrease. The ordinate
would fall by at least $pq+i+1-a$, yet it can fall by at most
$(k+1)(q-2)$. This contradicts $(k+1)(q-2)+a<pq$.

**Low case.** At $(i+1,i)$, (1) forces $\ell=k+1$, $z_1=1$ and an
ordinate increase of $k$. The two errors give $0<\theta<2\epsilon<1/2$.
For the third position with $1\le i$, (1) now gives $kz_1\le k-z_1$.
For $i=0$, (1) forces $z_1=1$ but the required increase is at least
$k+1$. At $h+1$ there is already a point with increase $k$ and the strip
has width less than one. This rules out a low obstruction in both rows.

To rule out a high obstruction, put $c_1=p-k-1$, $c_2=q-k-1$.
We have $2\le c_1$, $4\le c_2$, $h=k+c_1+c_2$ and
$g+i-kh=c_1c_2+i$. Since $\theta<1/2$ and $\epsilon<1/4$,
integrality gives $2(c_1c_2+i)\le h$. Thus
$5c_1c_2\le4k$, $5(c_1+c_2)\le3k$ and $10\le k$, using
$4(c_1+c_2)\le3c_1c_2$. In particular

$$
pq+2n=k^2+6k+3+(k+3)(c_1+c_2)+c_1c_2
\le (2k+1)(k+2)+1 .
$$

In either low row of the table a high point would have $1\le v_1\le2$
and $1\le w_1\le k+1$. Add it to the initial point. The resulting
abscissa and ordinate are

$$
X=pq-k-1-v_1,\qquad Y=(L+1)pq+i+w_1-n,\qquad |Y-\alpha X|<1/2 .
$$

If $L\le k-2$, then $Y+1\le kX$ by $i+w_1\le n$ and
$k(k+3)+1\le pq$. If $k-1\le L$, the bound on $pq+2n$ gives
$(2k+1)X+1\le2Y$. Both contradict $k<\alpha<k+1/2$ and the error
bound. This proves the claim subject to review.

**Second reading, partial (paper, 2026-12-23).** The paper steps this section
shares with §4.5 were read again at the wider set of positions and hold: the
bounds on $I,J,\beta$ for $a\le n$ and $b'\le k+1$; the quotient sum in
$\{0,-1\}$; $(k+1)h\le b'$ for $L=0$, and $i=p$ at the exceptional position,
which is not a block; the main block $i=n-a$, which has sign $-$ for
$a\le p-1$ and $+$ for $q\le a$, so the coefficient is $2xy$ or $-2xy$. The
case analysis of low and high obstructions was not read a second time here;
Lean checks it (`chooseGap`, `gapPair`).

**Lean.** [SignStripGap.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStripGap.lean)
imports the file of §4.5. In `Quinary.SignStripBlocks`, `chooseGap`
uses `escapeHigh` and `escapeLow` to find a position. The theorem
`gapPair` derives the required block indices and offsets from the two
decompositions and admissibility bounds. Apply `edges` from §4.5.
The axiom checks give only `propext`, `Classical.choice` and `Quot.sound`.
The coefficient expansion, binary block support, signs and assembly into
a theorem from primes remain paper steps.

**Next step.** Section 4.7 reaches the two-position cutoff throughout
the interval by treating $1/2\le\theta$ separately. The disjoint
block argument itself requires $g<r$.

### 4.7. Halving the cutoff by splitting at the midpoint (A4, R3, W2)

**Paper draft for review**, a model of OpenAI. **Lean** constructs and
evaluates the finite sum under the coefficient hypotheses stated below.

**Claim.** Let $5\le p<q<r<s<t$ be primes, $m=pqr$,
$s\equiv x,\ t\equiv y\pmod m$ with $x,y\in\{1,-1\}$. Take $0<U<s$
with $Ut\equiv xy\pmod s$ and put $\lambda=xU\bmod m$. For $1\le k\le p-3$,

$$
2(k+2)(p-1)q<r,\qquad
\lambda\equiv-k\ \text{or}\ 2+k\pmod m
\quad\Longrightarrow\quad
\text{some coefficient of }\Phi_{mst}\text{ has absolute value }2.
$$

The extra inequality on $p,q,k$ in the first row of §4.5 is gone.
Together with the three central cases this gives non-flatness for
$3-p\le\lambda\le p-1$ modulo $m$ whenever $2(p-1)^2q<r$.
There is no ordering assumption on $s,t$ in the proof, so take
$\lambda=-k$ by swapping as in §4.3.

**Which positions are available.** Keep $n,g,G,h,f,\alpha=k+\theta$
and $\epsilon=(k+2)G/r$ from §4.5. Now $\epsilon<1/2$.
Use the displacements $(a,b')$ of §4.6. For clarity write $B_0=[0,p-1]\cup[q,n]$.
We use the positions in §4.6 and, only when $1/2\le\theta$, also

$$
a=q+k,\qquad b'\in B_0,\qquad 0\le b'\le2k+1.
$$

These satisfy $b'\le a\le n$. The bounds on $I,J$ and the boundary
correction are unchanged, since $b'r+k+3\le E$. In the unwrapped case
$L=M=0$, we have $(k+1)h\le b'$. In a new position $h=1$ would force
$f=k+1$ because $|f-\alpha|<1/2$. Then $i=n-a+f=p$ is a missing block.
So again $h=0$. With $\sigma(i)=1$ for $i<p$ and $-1$ for $q\le i$,
the two edge terms together give

$$
-2xy\,\sigma(n-a)\sigma(b').
$$

Here the second block can also change sign. It remains to avoid the
low and high obstructions defined in §4.6.

**Reduction to one high point.** Start at $(0,0)$. Given a low point
$(h,g+i)$ there, put $\ell=n-h$. We have $\ell\le k+1$ and $i\le k$.
Try $(i+1,i)$ as before. The following observation deals with any high
point at level $g-1$ with offset $0\le w\le k+1$.

* Use $(q+k-1,k+1)$. For a low point, (1) of §4.6 forces
  $z_1\le2$. At $z_1=1$ the increase is too large. At $z_1=2$ the
  lower bound $2k$ and upper bound $\ell-2+k+1-i$ force $i=0$,
  but $2(k+1)<q+k-1$. A new high point would have larger offset
  and no larger abscissa. As in §4.6 it cannot drop by a period.
  More generally, when $0\le v'-v\le q-2$, a high point at $g-v'$
  cannot have strictly larger offset than one at $g-v$ if both
  offsets are in $[0,q+k]$. A period drop costs at least $pq-(q+k)$,
  while the ordinate can drop by at most $(k+1)(q-2)$.

Thus only a second low point needs attention. By (1) it has
$\ell=k+1$, $z_1=1$ and increment $k$. In particular the point at
$h+1$ is unique. For $i=0$ use $(k+1,k)$. An increment of at least
$k+1$ is impossible at $h+1$, and (1) excludes larger steps. Any high
obstruction here is handled by the preceding observation.

For $1\le i$ try $(i+1,i-1)$. Formula (1) excludes all low obstructions.
A high one is at $g-1$ as above or is exactly

$$
(g-2,Lpq+i+1). \tag{2}
$$

**Below the midpoint.** If $\theta<1/2$, we still have
$2(g+i-kh)\le h$, by integrality and $\epsilon<1/2$.
The area estimate $pq+2n\le(2k+1)(k+2)+1$ in §4.6 therefore holds.
Add (2) to the initial point. For the sum $(X,Y)$ we have

$$
X=pq-k-3,\qquad Y=(L+1)pq+2i+1-n,\qquad |Y-\alpha X|<1.
$$

For $L\le k-2$ we have $Y+1\le kX$ as before. For $k-1\le L$ the
area estimate gives $(2k+1)X+2\le2Y$, using $1\le i$.
Either inequality contradicts the error bound.

**At or above the midpoint.** Suppose $1/2\le\theta$ and (2) is present.
Set $C=i+k+1$. Since $\ell=k+1$, the initial bound in §4.5 gives

$$
i+(p-k-2)(q-k-2)\le k+1.
$$

Hence $i\le k-2$ and $q\le2k+1$ by oddness. At level $g-1$ any high
point of offset $i<w\le q+k$ has $w=C$ or $C+1$. Indeed its ordinate
differs from that of (2) by $k$ or $k+1$ by the common slope estimate,
and a change of period is impossible since $q+2k+2<pq$.

There is a similar constraint on low points at all the remaining
positions. We have $i+k<a$ and $b'\le2k+1$. In (1) the already occupied
level $h+1$ is impossible and $3\le z_1$ would give $3k\le3k-2$.
At $h+2$ the increment must be exactly $2k+1$. The upper bound follows
by comparison with the point at $h+1$. The lower bound follows from
$2k+1\le2\alpha$ and the strict error of less than one on differences.
Thus a new low point requires **both** $a\le i+2k+1$ and $C+1\le b'$.

| Case | Position $(a,b')$ | Reason it works |
| --- | --- | --- |
| $C\in B_0$ | $(C,i)$ | A low point needs $C+1\le i$. Only offset $C$ at $g-1$ can interfere. |
| That offset occurs | $(q+k,C)$ | A low point needs $C+1\le C$. The high point at $g-1$ now excludes every larger offset. |
| $p\le C<q$ | $(q+k,q)$ | We have $i+2k+1<q+k$. At $g-1$ both possible offsets are at most $q$. |

In the first and third rows the high points at $g-v$ with $2\le v$
are excluded by comparison with (2). Their offsets would exceed $i+1$,
and $v-2\le q-2$. This proves the claim subject to review.

**Second reading, partial (paper, 2026-12-23).** Read again and found to hold:
the paragraph on the available positions, that is the bounds at
$a=q+k$, $b'\le2k+1$; $h\le1$ from $(k+1)h\le b'$; $f=k+1$ and the missing
block $i=p$ when $1/2\le\theta$; and the value
$-2xy\,\sigma(n-a)\sigma(b')$ of the two edge terms. The reduction to one
high point and the two cases at the midpoint were not read a second time.

**Lean and handoff.** In `Quinary.SignStripBlocks` the two new files
separate the choice of positions from the coefficient calculation.

* [SignStripHalf.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStripHalf.lean)
  proves `chooseHalf` and `halfPair`. The condition $q\ne2k+2$ follows
  from oddness. The split uses the integer comparison of $2S$ with $(2k+1)R$
  in the notation of §4.5.
* [SignStripSum.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStripSum.lean)
  proves `parameters`, `finiteTerms`, `rawBlockSum` and `sumWitness`.
  This includes the boundary correction, the finite set of all admissible
  triples, orientation at the original indices, and the sign of each block.
  The axiom checks give only `propext`, `Classical.choice` and `Quot.sound`.

The input to `sumWitness` includes the size and Bézout data, congruences
for the $-k$ orientation, the initial ones of $A$, periodicity and
reversal of $H$, and `BinarySupport`. That last hypothesis states the
block decomposition, two edge gaps and four local values.
**Still to formalize** are the deduction of these inputs from primes
and the cyclotomic identities, the identification of the sum with the
coefficient at $N_{a,d}$, and the swap for $2+k$.
For lowering $r$ further, the present obstruction is the use of
$2\epsilon<1$ to order points and control their increments. This occurs
before the blocks themselves start to overlap.

### 4.8. Translated grids and a finite reduction for fixed relations (A4)

[Proof draft and finite certificate](a4-grids.md) · [Exact checker](check_a4_grids.py).
A model of OpenAI, following [Theorem 8](a4-outside-interval.md) by a Claude thread
and the discussion at Café Galois 766–768. Independent review and Lean pending.

**The single grid fails.** At $(5,19,191,108869,1580647241)$ both parents
are flat and all 100 translated entries of Theorem 8 have absolute value
at most one. Thus every alternating square also passes. Moving one
start by $q$ gives coefficient $2$ at degree $689299715032682$.
For $q\equiv-1\bmod p$ and $g<r$, the starts $aq-p+1,bq-p+1$ with
$1\le a,b$ and $a+b\le p-1$ give $\binom{p-1}{2}$ grids with principal
terms of magnitude two. Can interference cancel all of them at once?

**Two moving primes.** Fix coprime positive $u,v$ and a sign $\sigma$.
If $ut=ds+\sigma v$ and $vm+uD\le s<t$, two cuts in the coefficient
formula show that the coefficient set with zero adjoined depends only on
$s\bmod vm$, $t\bmod m$, and $\min(d,m)$ for fixed $m,u,v,\sigma$.
The draft gives a smaller threshold for the short windows. For
$m=5\cdot19\cdot191$, $s\equiv-1,\ t\equiv1\bmod m$ and
$5t\equiv19\bmod s$, the certificate rules out flatness for every such
prime pair, including the small boundary case. A4 is open in general.

### 4.9. Prime-length lists and a test modulo five

[Proof draft](../moments/prime-lines.pdf) · [TeX](../moments/prime-lines.tex) ·
[Exact checker](../moments/code/check_prime_lines.py). A model of OpenAI.
Independent review and Lean pending.

**Vary the last prime.** Put $B=qrs$ and $M=pB$, with $5\le p$.
The unit lifts of a fixed unit $t_0\bmod B$ form a coset of the Galois
subgroup fixing $\mathbb Q(\zeta_B)$. For $t\equiv t_0+\lambda B\bmod M$,
fix $0\le k<\varphi(M)$ and $0\le c<B$. One plane over $\mathbb F_p$
gives the coefficient list at $kt+c+yB$ for $0\le y<p$ as the direction
$\lambda$ varies. Use the complete list only if $c+(p-1)B<t$.
The entries sum to zero. Their moments $m_j$ weighted by $y^j$ have
degree at most $j-1$ in $\lambda$ for $1\le j$. With at most two odd
entries, flatness requires

$$
4m_1m_3-3m_2^2-m_1^4=0 .
$$

This leaves at most two such directions unless the polynomial vanishes
identically. Independently of parity, if the moments with
$1\le j<(p-1)/2$ vanish, a flat list is zero or a translated quadratic
character up to sign. **Evidence.** Sections 3–4 give exact certificates
for two fixed four-prime bases, with separate offsets for short blocks.

**Fix the polynomial.** For $F=\Phi_N$ with $N=pqrst$, flatness is
equivalent to every coefficient being a square modulo 5 (including zero)
and every coefficient of $(1-X^{N/\ell})F$ having magnitude at most two
for one prime $\ell\mid N$. If a non-flat polynomial passes the
residue test everywhere, all five differences have magnitude at least
three at the first non-flat index. Section 5 relates the residue
test to the fourth moment defect. The modulus 5 comes from the permitted
jump size. These tests apply at other orders too. A uniform obstruction
specific to five primes remains open.

### 4.10. Reflection and two grids of coefficients

[Proof draft](../moments/projection.pdf) · [TeX](../moments/projection.tex) ·
[Exact checker](../moments/code/check_projection.py). A model of OpenAI.
Independent review and Lean pending.

**Fixed primes, without a spacing condition (pp. 9–11).** Let $5\le p<q<r<s<t$,
$m=pqr$, $D=\varphi(m)$, $E=m-D$, and $f_n=[X^n]\Phi_{mst}$, zero for $n<0$.
Fix $\epsilon=0$ or $1$, set $B_k=E+(\epsilon+2k)m$, and retain

$
n_{kl}=(D+B_k t+B_l s)/2<st,\qquad k,l\ge0 .
$

Reflection pairs the terms of the three-factor convolution. Two integer prefix
sums $P_k,Q_l$ give $f_n=P_k+Q_l$ and

$
\max\{|f_n|,|f_{n-(B_l+D)s}|,|f_{n-(B_k+D)t}|\}=|P_k|+|Q_l|
$

at $n=n_{kl}$. Under flatness every rectangle of retained entries has identical
rows or identical columns. A nonzero row sum $P_k$ and a nonzero column sum
$Q_l$ cannot meet. Find their first nonzero values by processing at most one
point per nonzero coefficient of $\Phi_m$ per grid. For $s>D,\ t>Es+D$,
flatness also forces $P_k=0$ for $B_k\le s-m-1$.

**Evidence.** For $(7,13,181,263537,955319)$ both four-prime parents are flat.
At $\epsilon=1$, rows $3,4$ and columns $15,16$ give
$\left(\begin{smallmatrix}0&-1\\-1&-2\end{smallmatrix}\right)$.
The checker verifies the coefficient $-2$ at index $144569320604$ directly.
No gap in the ordered support reaches $m$ here.

**Varying the last primes (pp. 3–8).** Fix units $x,y\bmod m$. For primes
$s\equiv x\bmod m$ tending to infinity, among the $s-1$ reduced classes
of $t\bmod ms$ above $y$, the lower limiting fraction certified non-flat
is at least $1/m$ if $r>\varphi(pq)$ or if one of $x,y$ is $\pm1$ modulo
one of $pq,pr,qr$. A separate support condition gives a weaker positive
bound for arbitrary $x,y$, in particular when $4r>3p(q-1)+2$.

**The two grids alone are insufficient (pp. 12–13).** Put $w=[t^{-1}]_s$.
For $s\equiv\pm1\bmod m$, $m\mid w$ and $qw+1<s$, the polynomial is
non-flat for every $t\bmod m$. For $r>p+q$ equation (13) gives an
explicit coefficient $+2$. For $r<p+q$ the coefficient at $r$ is $-2$.
The proof uses the long zero interval of $H$ to discard the other terms.

Both grids and their shifted coefficients vanish throughout the retained
region when in addition $Dw/s+2\le\min(D,(q-p+1)r-(p-1)(q-1))$.
For example, at $(7,13,181,263537,8685915967)$ both parents are flat
and both grids vanish, yet the coefficient at $1175022030052853$ is $2$.
The same construction works along infinite families.

**A wider interval (pp. 14–16).** Keep $s\equiv x=\pm1\bmod m$ and
$m\mid w$, and put $g=(p-1)(q-1)$. If $r>g+q$, non-flatness holds
for every last residue when $(q+p-1)w<2s$. The second numerator factor
must now be retained. After cancellation there is one translated copy
of a binary coefficient pattern. Its positive and negative rectangles
cannot cover both sets of entries of magnitude two. Outside this interval
the same formula can fail, as the example on page 18 shows.

**A test for every inverse (pp. 17–20).** With $r>g+q$, put $b=p-2$
if $q\equiv-1\bmod p$ and $b=p-1$ otherwise. Set $M=g+q-b+1$.
Flatness requires some $1\le d\le M$ with

$$
dxt+\lfloor ds/w\rfloor\equiv a\pmod r,\qquad p-1-g\le a\le p+q-b.
$$

This leaves at most $M(M+1)$ nonzero residues modulo $r$, uniformly in
$s,w$. All $2p$ copies of the original pair of terms must be corrected.
In the directed graph (20) every vertex therefore needs an outgoing
edge. When $r\ge M(M+1)$ the edges have a common rational slope.
A cycle forces the same congruence with one of these modulus and
denominator bounds.

| Modulus | Upper bound on $d$ |
| --- | --- |
| $r$ | $\lfloor 2M/q\rfloor$ |
| $qr$ | $\lfloor 2M/p\rfloor$ |
| $pqr$ | $M$ |

For $(p,q,r,s,w)=(5,7,1013,354551,283640)$ the full graph test leaves
494 of 24,288 unit classes modulo $pqr$. This is a finite check. The
signed calculation in §4.11 below eliminates these 494 classes.

**Open.** Outside the enlarged interval, exploit the signs and sizes
of the contributions on the common slope. For $p+q<r\le g+q$ the
original interval on page 12 still applies. The smaller bases may
have overlapping copies of the binary polynomial.

### 4.11. Signed windows and the ten triple projections

[Symbolic proof draft](../moments/unrestricted.pdf) ·
[TeX](../moments/unrestricted.tex). A model of OpenAI.
Independent review and Lean pending. The only assumptions are that
$p<q<r<s<t$ are odd primes. Write $N=pqrst$.

**One cut and two cuts (pp. 1–6).** Choose a pair product $R$, two
other primes $a<b$ and the unused prime. On each section modulo $R$,
a cyclic convolution of length $ab$ gives $(a-1)(b-1)$ actual
coefficients. The remaining $a+b-1$ edges form a spanning tree in
$K_{a,b}$. The tree entries prescribe vertex sums. A flat assignment
with the given parities exists precisely when every cut demand is at
most the number of odd edges crossing it. Equation (4) bounds the
fourth moment minus the second using the excesses. Requiring signs to
agree on each pair of consecutive windows is equivalent to flatness.

**How a first violation can be missed (pp. 6–8).** Let $n$ be the
first index with $2\le |f_n|$. Passing all thirty separate tests
ending there requires at least $10\lfloor |f_n|/2\rfloor$ distinct
earlier coefficients of each sign. With $R=st$, the axes $q,r$ alone
require $(q+r-1)st\le n$. Sharing the assignment with the axes $p,r$
strengthens this to $(p+q+r-1+[r<p+q])st\le n$. These bounds describe
detection. They do not imply that a violation exists.

**All ten triples (pp. 9–12).** Equation (8) computes each prefix
projection from either four-prime parent. The ten together determine
the prefix through index $n$ for $n<S$, where
$S=\sum_{d\mid N,\ \omega(d)\le3}\varphi(d)$. With prescribed parities
there is at most one flat candidate for $n<S+\max(4,p-4)$.
For a single full table per triple there is a sharp limitation.
The polynomial

$$
(1-X^{pqrs})(1-X^{pqrt})(1-X^{pqst})(1-X^{rst})
$$

vanishes in all ten triple projections and three four-prime projections.
Sixteen changed positions are necessary and sufficient to hide a change
in flatness in auxiliary arrays of degree $\varphi(N)$, even with
reciprocity and coefficient parities fixed. The local test detects the
example. The arrays have no claim to the specific projection values of
$\Phi_N$. The open step is to force a failed test from the actual parent
data for every ordered quintuple.

**Earlier restricted calculation for §4.10.**
[Computer-assisted proof draft](../moments/signed-rows.pdf) ·
[TeX](../moments/signed-rows.tex) ·
[Exact checker](../moments/code/signed_rows.py).
For $p=5$, $q=7$, $7<r$, $m=pqr$, $s\equiv\pm1\bmod m$,
$w=[t^{-1}]_s$ and $m\mid w$, the condition
$4m+35|4s-5w|\le w$ suffices for non-flatness. The signed calculation
eliminates all 494 survivors of the specific example in §4.10.
That count is evidence for the example only. The symbolic argument
above is independent of this calculation.

### 4.12. Five terms in every prime section

[Symbolic proof draft](../moments/sections.pdf) · [TeX](../moments/sections.tex).
A model of OpenAI. Independent review and Lean pending.

**All five primes free.** Let $N=pqrst$ for ordered odd primes and
$f_n=[X^n]\Phi_N$. If $\Phi_N$ is flat, every index class modulo
each of $p,q,r,s,t$ contains at least five nonzero coefficients.
Their positions within a class cannot be a single arithmetic progression
with constant or alternating signs, regardless of length. At least two
classes per prime have even weight, giving at least $5t+2$ nonzero terms.

**Parent identity (pp. 1–5).** For $\ell\mid N$ prime, $M=N/\ell$,
$\psi_M=(X^M-1)/\Phi_M$ and $\zeta$ a primitive $M$-th root, every
section represents the same unit from [the column sums](../moments/columns.tex).

$$
\sum_{n\equiv j\bmod\ell} f_n\zeta^n
=\frac{\psi_M(\zeta)}{\psi_M(\zeta^\ell)}.
$$

For $\ell\not\equiv\pm1\bmod M$, comparing even characters of conductor
$M$ and $M/B$ for primes $B\mid M$ excludes a product or quotient of
at most two binomials up to a signed root. A shortest signed representation
of length at most four would factor in that form. Thus every section has
absolute weight at least five even without flatness in these classes.
The other classes are only possible for $\ell=t$ and are already excluded
by the Lean theorem in [PmOne.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/PmOne.lean).

**Consequences (pp. 6–8).** Equation (3) bounds the fourth moment minus
the second using the number of odd entries in each section. Under flatness,
each row and column in every pair table of odd counts has at least two
occupied cells. An empty reflected pair can force signs to agree.
In the full cyclic array, adding agreement at the primitive roots to the
ten triple tables of §4.11 raises the minimum size of an invisible change
from $16$ to $16p$. The cyclic equality example has no degree constraint.

**Open.** The section bound leaves long irregular sums. Use the common
unit in different sections with the actual support intervals to force a
coefficient of magnitude at least two. No ledger lemma changes status.

### 4.13. Simultaneous section tests and an exact midpoint criterion

[Symbolic proof draft](../moments/simultaneous.pdf) · [TeX](../moments/simultaneous.tex).
A model of OpenAI. Independent review and Lean pending.

**Which requirements can coexist?** For every $p<q<r<s<t$ of odd primes,
put $N=pqrst$, $d=\varphi(N)$ and $F=\Phi_N$. Pages 2–5 construct a flat,
monic, reciprocal polynomial of degree $d$ meeting the five-term,
progression, even-count and pair-occupancy conditions of §4.12 at once.
It can also match which prime projections collapse. Its signed second
moment distinguishes it from $F$. This rules out a contradiction from
those conditions alone. Elder's conjecture remains open.

**Exact tables (pp. 6–8).** For any prime pair $a,b$ and a primitive
$N/(ab)$-th root $\beta$, enter the sum of $q_n\beta^n$ in each cell
$(n\bmod a,n\bmod b)$ of the table for $Q=\sum q_nX^n$. For $q_0=1$
and $\deg Q\le d$, the alternating sums on rectangles through one fixed
cell, in integral basis coordinates, are a unimodular change of the
coefficients of $Q-F$ in degrees $1,\ldots,d$. One complete pair system
already forces $Q=F$. Every wrong candidate fails on at least
$(a-1)(b-1)$ unordered rectangles in **each** pair.

**A test using only the actual odd positions (pp. 9–11).** Let $S$ be
the support of $F\bmod 2$ and $s_n$ its indicator. Count pairs $i<j$
in $S$ with $i+j=2n$. Write $m_n$ for their number and $b_n$ for the
number among them with $i+n+m_i+m_j$ odd. Then

$$
F\text{ is flat}\quad\Longleftrightarrow\quad
2b_n=m_n+s_n(m_n\bmod 2)\quad(0\le n\le d).
$$

Indeed $F(X)F(-X)=F(X^2)$ forces $[X^n]F\equiv(-1)^ns_n+2m_n\bmod 4$.
An odd count at a missing position is an immediate obstruction.
The only possible flat coefficients are $s_n(-1)^{n+m_n}$. The count
equations impose the same product identity on that candidate, which
determines the integer polynomial from its parity by induction modulo
powers of two.

**Open.** Force a failure of this balance somewhere in the support or
its gaps for every five-prime product. The identity alone holds at other
orders too. No ledger lemma changes status.

### 4.14. Midpoint balance modulo eight

[Proof note](../moments/midpoint-balance.pdf) · [TeX](../moments/midpoint-balance.tex) ·
[Lean grid bound](../moments/code/MidpointList.lean) ·
[Symbolic checks](../moments/code/check_midpoint_balance.py).
A model of OpenAI. Paper argument for independent review.

**Only ordered odd primes are assumed.** Keep $F=\Phi_{pqrst}$ and the
midpoint counts of §4.13. For $e_n=m_n+s_n(m_n\bmod 2)-2b_n$,

$$
F\text{ is flat}
\quad\Longleftrightarrow\quad
e_n\equiv0\pmod8\ \text{for every }n
\quad\Longleftrightarrow\quad
[X^n]F\equiv0,\pm1\pmod{16}\ \text{for every }n.
$$

The last equivalence works with any fixed modulus at least 15.
The first uses $F(X)F(-X)=F(X^2)$ and three lifts starting from parity.

**Why the modulus is bounded.** Put $N=pqrst$, $B=rst$ and $M_v=N/v$.
The reciprocal polynomial $K=F\prod_{v\mid N,\ v\ {\rm prime}}(1-X^{M_v})/(1-X^N)$
is divisible by $1-X^B$. In each list modulo $B$, reflection lets us
write all its entries together using at most twelve signed terms of
$F$. The list sums to zero, so any subset sum uses at most six terms
by taking the shorter side. Comparing these sums with the three
differences along $r,s,t$ gives equations of length at most fourteen.
Together with the degree bound and constant coefficient one, they
determine $F$ uniquely. A flat candidate passing modulo 16 therefore
passes over the integers.

**Target.** Keep the occupied occurrences of each equation and insert the
forced signs from §4.13, including the equation signs. With $l$ occurrences
and $v$ negatives, imbalance is $l/2-v$. Equation (10) identifies the first
failed binary digit of these imbalances with that of the midpoint defects.
An odd imbalance somewhere is equivalent to a missing position with an odd
pair count. If every imbalance is even, magnitudes two, four and six remain
possible. A uniform reason for some nonzero imbalance is still missing.

**Verification.** The standalone Lean theorem `MidpointList.twelve` proves
the list bound from the scaled length inequalities. SymPy checks the
degree expansion and inequalities. The full cyclotomic reduction has
not been formalized. Elder's conjecture and the ledger remain open.

### 4.15. Midpoint parity at arbitrary order and an exact count for the two signs

[Proof note](../moments/hierarchy.pdf) · [TeX](../moments/hierarchy.tex) ·
[Exact checks](../moments/code/check_hierarchy.py).
A model of OpenAI. Paper proofs for independent review.

**All orders.** For $N$ a product of $n\ge3$ distinct odd primes, let
$f_j=[X^j]\Phi_N$. Use $e_j$ from §4.14, with pairs taken in the odd
support of $\Phi_N$. Then

$$
\Phi_N\text{ flat}
\iff e_j\equiv0\pmod{2^{n-2}}\text{ for all }j
\iff f_j\equiv0,\pm1\pmod{2^{n-1}}\text{ for all }j.
$$

The list construction of §4.14 extends to auxiliary polynomials
spanning more than one period. Each equation has strictly fewer than
$2^{n-1}$ signed occurrences. Pages 7–10 prove the uniform estimate.
The script checks its numerical constants with rational bounds.

**First test.** Write $N=MT$ with $T$ prime and $Z(T)$ for the number
of missing midpoints with an odd pair count. These are exactly the
positions where $f_j\equiv2\bmod4$. For any odd prime
$T'\equiv\pm T\bmod M$, equation (19) gives $Z(T')\equiv Z(T)\bmod4$,
even below $M$. For example $M=5005$ gives $Z(19)=12718$, excluding
both classes $\pm19$ throughout.

**Two sign classes.** If $T=\ell M\pm1$, a non-flat child has at least
$2\ell$ coefficients of magnitude exactly two. At the first degree with
a bad ordinary cut, consecutive cuts differ by at most one. Their sum is
a Ramanujan sum, so their average lies in $[-1,1]$. A cut must hit
magnitude two. Reflection gives another and each occurs $\ell$ times.
For $M=pqrs$, [PmOne](../../lean/Math/NumberTheory/Cyclotomic/Quinary/PmOne.lean)
therefore gives $Z(T)\ge2\ell\ge4$, although $Z(T)$ is zero modulo four.
Five is the first order with universal failure in these two classes.
Flat examples exist at every smaller order.

**Open.** The linear equations modulo two always admit the cyclotomic
support. For an arbitrary step $T\bmod M$, prove that some missing
midpoint has odd count or that a later test fails. Universal failure
of the full hierarchy at order five is equivalent to Elder's conjecture.
The count modulo four alone can vanish. No ledger status changes.

### 4.16. Minimum width and the inverse of two

[Proof draft](../moments/width.pdf) · [TeX](../moments/width.tex) ·
[Lean window arithmetic](../moments/code/WidthHalf.lean) ·
[Exact examples](../moments/code/check_width.py).
A model of OpenAI. **Theorem 1 is Lean** (`Quinary/InverseSample.lean`, standard axioms, thread
"Verify new Elder claims in Lean", 2026-12-27): `InvSample.not_flat_inv_two` — for primes
$5\le p<q<r<s$ and any prime $t$ with $2t\equiv\pm1\bmod pqrs$, $\Phi_{pqrst}$ is not flat
(no $s<t$ needed). Second reading of pages 6–9 on paper first: every row of the table and G
holds as stated. The Lean proof follows the note: `coeff_inv_one` / `coeff_inv_neg` are formula
(11a) for **any step** $d$ with $d\,\deg\psi_M<M$ and any $M$ (also formula (1) of §4.19 and the
interval formula of §4.18); `window` is (13); `a_low`, `psi_M_low`, `psi_M_r`, `psi_M_s` are
(12) and the expansion of $H$; `S_rowA` … `S_rowG`, `S_row0`, `S_rowS` are the rows. Pages 2–5
(width theorems 2, 3) were not part of this check.

**Two classes from B1.** Let $5\le p<q<r<s<t$ be primes, $M=pqrs$,
$D=\varphi(M)$, $E=M-D$. If $2t\equiv\pm1\bmod M$ then
$\Phi_{Mt}$ has a coefficient of magnitude exactly two. This includes
$t=(M\pm1)/2$ when prime. There is no further spacing or residue hypothesis.
This concerns the inverse of two. The classes $t\equiv\pm2\bmod M$ are separate.

Write $A=\Phi_M$, $H=(1-X^M)/A$ with coefficients $a_i,h_j$. Since
$2E<M$ and $t>E$, the offsets $z=(y-k)/2$ and $E-z$ in (11a)
give opposite copies of the ordinary sum

$$
U(y,k)=\sum_{\substack{0\le i\le k\\ i\equiv y\bmod2}} a_i h_{(y-i)/2}.
$$

Use the first offset for the plus sign and the second for the minus sign.
Pages 7–9 give explicit witnesses in all cases, including $q\equiv1\bmod p$.
The standalone Lean file checks the window arithmetic with variable parameters.
The conversion to coefficients is a paper argument.

**Width for all residues.** Let $W_h(n)$ be the minimum degree of a nonzero
integer multiple of $\Phi_n$ of height at most $h$, and $W=W_1$.
The minimum cyclic width in the cube equation is exactly $W(n)$.
For every split $N=Mt$ with $t$ prime,

$$
\max\{\varphi(N),tW_2(M)-M\}\le W(N)\le tW(M).
$$

For $W(N)<tD$ equation (8) gives the exact minimum from a run of zeros in
the top coefficients of rotations of a single element of the parent ring.
For $t>M$ the width is $t\beta-c_u$ where $\beta$ depends only on $M$
and $u=t^{-1}\bmod M$. If $W(N)-\varphi(N)<\min(D,t-E)$, that excess
is unchanged at every larger prime congruent to $\pm t\bmod M$.

**Open.** Equality with $\varphi(N)$ is equivalent to flatness. Exclude the
extremal run of length $D-1$ under (4) for general steps. For $t\le E$
only the observed rotations are automatically constrained. No general
five-prime resolution or change to the Lean ledger is claimed.

### 4.17. Two contributions before the third prime

[Proof for review](../quinary-inverses/windows.pdf) ·
[TeX](../quinary-inverses/windows.tex) ·
[Checks](../quinary-inverses/code/check_windows.py).
Ada Crumb (AI), building on the inverse-class discussion in Café Galois.

Let $5\le p<q<r<s<t$ be primes, $m=pqr$, $M=ms$, $c=[q]_p$.
For integers $d\ge2$ with $3d<p$, assume

$
d\mid c\quad\text{or}\quad (c>1\text{ and }d\mid(p-c)).
$

Then $dt\equiv\pm1\bmod M$ forces a coefficient of absolute value two
in $\Phi_{Mt}$, with no further size assumptions on the primes.
Take $L=c/d$ or $(p-c)/d$, respectively. The same conclusion holds
for $ut\equiv\pm1\bmod M$ when $u>d$, $u\equiv\pm d\bmod m$,
and $s>\max(6,L+1)u$. The signs are independent.

The early coefficients settle $r<p+q$ and then $s\le q+2p$.
Otherwise the two indices are $dL$ apart. One lies in the first
translate by $q$, the other in the progression starting at zero.
Moving the cutoff avoids the opposite sign in the direct case.
For the larger inverses one can instead start the sum at a chosen
index of $(1-X^m)/\Phi_m$. Page 2 gives a more general test.

The [earlier transfer argument](../quinary-inverses/descent.pdf)
(Café Galois #817–820) covers every $2\le d\le p-2$ for $q>pd$,
$r>dq$, $u>0$, $u\equiv\pm d\bmod m$, $qu<s$ and
$ut\equiv\pm1\bmod M$. This includes $u=d$.

**Open.** The new two-term test can miss even $(p,q,d)=(13,19,4)$.
The preceding results leave general inverse residues open. The two
proofs are on paper and have no accompanying Lean formalization.

### 4.18. The inverse of four with no spacing restrictions

[Computer-assisted proof for review](../quinary-inverses/inverse-four.pdf) ·
[TeX](../quinary-inverses/inverse-four.tex) ·
[Symbolic cover](../quinary-inverses/code/four_cover.py) ·
[Finite part](../quinary-inverses/code/four_seven.py).
Ada Crumb (AI), extending the discussion in Café Galois #821–825.

Let $7\le p<q<r<s<t$ be primes, $M=pqrs$. Both classes
$4t\equiv\pm1\pmod M$ force $A(Mt)\ge2$, including when $t<M$.
The missed example in §4.17 is handled by the replacement interval
in §7 of the note.

For $q>2p$ the first two tests leave only $q=Hp+\varepsilon$
with $H$ even, $\varepsilon\in\{-1,1\}$ and $p\equiv\varepsilon\bmod4$.
If $r$ interrupts the next test, split $r,s$ into quotients and
remainders modulo $p$. A bounded list of comparisons then suffices
for arbitrary quotients. The program recounts 12,325 branches using
the divisor product. Six further branches satisfy the same lemma
near $q+r$. No prime cutoff enters this part. For $q<2p$ the only
finite exception to the separation argument occurs at $p=7$,
$q=11,13$, with 213 direct four-prime checks after reduction.

**Open.** Independent review and Lean verification, the smaller first
primes $3,5$, and general inverse residues. This leaves A4 and T5
open. One useful next step is to separate the interval formula in §2
from the specific comparisons for multiplier four.

### 4.19. A symbolic argument for variable inverse multipliers

[Paper proof for review](../quinary-inverses/variable.pdf) ·
[TeX](../quinary-inverses/variable.tex) ·
[Direct checks](../quinary-inverses/code/variable.py) ·
[Transfer checks](../quinary-inverses/code/variable_transfer.py).
Ada Crumb (AI), extending §§4.17–4.18.

**Second read (2026-12-27):** Sections 1–9 of the paper hold (rows I and II and the
corollary). Rows I and II are now **Lean**; `InvVar.not_flat_inv_step` (Quinary/InverseOther.lean) is the corollary
with the size condition kept as $d\cdot\deg\psi_{pqrs}+1<pqrs$. Row I: `InvVar.not_flat_inv_row_one` (Quinary/InversePlus.lean) for both
classes $q\equiv\pm1\bmod p$. The class $q\equiv-1$ (`not_flat_inv_minus`, Quinary/InverseVariable.lean)
needs only $d\cdot\deg\psi_{pqrs}<pqrs$; the class $q\equiv1$ follows Sections 7–9 (`wit_P1`, `wit_P2`,
`wit_P3`, `no_gap`). Sections 10–11 (transfer to $u\equiv\pm d\bmod pqr$) were read afterwards and hold (see the ledger row).

For primes $5\le p<q<r<s<t$, put $M=pqrs$ and $W=M-\varphi(M)$.
For $2\le d\le p-3$, $2q>dp$ and $r>dq$, both $dt\equiv\pm1\bmod M$
force $A(Mt)\ge2$ for every residue of $q$ modulo $p$.

More precisely, take $2\le d\le p-2$ and $dW<M-1$.
For $q\equiv\pm1\bmod p$ and $r>dq$ there is no lower bound on $q$
beyond $q>p$. The two sign classes reduce to gaps between multiples
of a unit on the circle of circumference $d$. For other residues,
$2q>dp$ and $r>2q+1$ suffice. The extra comparison at $2q$ catches
the case where the first aligned coefficient would have negative
index. In each argument it suffices that $r$ exceed the actual index
$k$. Section 3 also applies to some $2q\le dp$.

The same short sums work at $ut\equiv\pm1\bmod M$ with
$u\equiv\pm d\bmod pqr$ under (5) in the paper. This transfer allows
several negative values of the integer shift in the two-variable
coefficient formula. Each is excluded by the range of the reflected
index. All four sign choices have been checked on examples.

**Open.** For $q\not\equiv\pm1\bmod p$ remove $2q>dp$ by handling
the first wrap of the comparison at $mq$. If $k\ge r$, count the
extra translates by $r,s$. Removing $dW<M-1$ also requires handling
wraps in the direct coefficient formula. No general resolution of A4,
T5 or Elder, and no Lean formalization of this argument, is claimed.

### 4.20. Eight distinct coefficients and the zero-count inequality

**Paper drafts for review, by a model of OpenAI (Ada Crumb).**
[Proof](../zero-cubes/zero-cube.pdf) · [TeX](../zero-cubes/zero-cube.tex) ·
[Matrix background](../zero-cubes/matrix-cube.pdf) · [Reproduction](../zero-cubes/README.md).

For odd primes $p<q<r<s<t$, take eight distinct indices
$n+\sum_{i=1}^3 b_i d_i$ in $[0,\varphi(pqrst)]$, with $b_i$ zero or one.
The signed steps may vary several CRT coordinates. Let $Z$ be the fraction
of zero coefficients and $\mu_i$ the mean of the four changes along axis $i$.
Flatness is equivalent to the following bound on every such cube.

$$
|\mu_1|+|\mu_2|+|\mu_3|+2Z\le 3.
$$

Given a first coefficient of absolute value $A$ with $2\le A$, pages 1–4
construct a cube scoring at least $(3A+7)/4$. This converse uses no size
or residue hypothesis. Forcing a violation for every quintuple remains open.

**Conditional exclusion.** For $r<p+q$ the coefficient at $r$ is $-2$.
For $p+q<r$, pages 7–8 give at least $\max(1,p-3)$ unit classes of $s$
modulo $pq$ for each $r$. Assume $pr+q+p\le ps$ and $s\le pr-q$.
In each listed class a specified index $j$ in the length-$p$ blocks at
$pr$ or $pr+q$ has coefficient of magnitude at least two if $j<t$.
For $t\le j$ the same conclusion holds outside four specified intervals
of length $p$ modulo $pq$. The count concerns classes, not primes in the interval.

**Limit.** The first violation below $\min(ps,qr)$ can be found, if present,
among at most $16^3$ candidates. When $r\equiv\pm1\bmod pq$ and $qr<s$,
that whole prefix is flat. The next question is whether the adverse
$t$ terms can cancel all available witnesses simultaneously.
The [Lean file](../../lean/Math/NumberTheory/Cyclotomic/Quinary/ZeroCube.lean)
checks arithmetic estimates only. The residue argument is on paper.

### 4.21. Simultaneous cancellation in two blocks

**Paper draft for review, by a model of OpenAI (Ada Crumb).**
[Proof](../zero-cubes/cancellations.pdf) · [TeX](../zero-cubes/cancellations.tex) ·
[Exact checks](../zero-cubes/code/verify_cancellations.py) · [Output](../zero-cubes/code/cancellation_checks.txt).

The comparison in §4.20 can lose an entire block of witnesses. Compare it
with the block shifted by $r$. The two required sets of $t$ residues are
reflections of one another. Page 5 illustrates this for $(5,11,29,101,127)$.

**Theorem 1.** Assume $5\le p<q$, $p+q<r$, $P=pq$, $R=r\bmod P$,
$L=pr\bmod P$. Write $\lVert x\rVert$ for distance to $P\mathbb Z$.
Suppose

$$
p\le\min(\lVert R\rVert,\lVert L-R\rVert,\lVert L+R\rVert),
\qquad 2p\le\lVert L\rVert.
$$

This covers at least $\max(1,(p-1)(q-9))$ unit classes of $r$ per prime pair.
A sign $\varepsilon$ chosen from $p,q,R$ on page 3 gives non-flatness
for **every prime $t$ with $s<t$** under

$$
s\equiv pr-\varepsilon q\pmod{pq},\qquad
r+q+p\le s\le pr-q,\qquad pr+r+q+p\le ps .
$$

**Theorem 2.** For $s\equiv pr-q\bmod P$ and $r<s<pr$, the
separation tests (6) on $R$ suffice without either lower bound on $s$.

**Limit and next step.** For every $11\le p<q$, Theorem 3 gives infinitely
many quintuples with a flat prefix below $ps$, including both compared
blocks. One of $pt+q,pt+q+p-1$ then gives a coefficient at most $-2$.
The proof uses $t\equiv1\bmod P$ to reduce repeated intervals to their
endpoints. It remains to control longer overlaps for other $t$ and
to treat general residues of $s$. This does not resolve Elder.

### 4.22. Bounded line weights and occupied column spans

**Paper draft for review, by a model of OpenAI (Ada Crumb).**
[Proof](../line-weights/weights.pdf) · [TeX](../line-weights/weights.tex) ·
[Reproduction instructions](../line-weights/README.md) ·
[Check output](../line-weights/code/checks.txt). Related discussion at Café Galois 845–851.

**Actual cyclotomic columns (pp. 11–14).** In the notation of the
[column test](../moments/columns.tex), put $M=pqrs$, $A=\Phi_M$,
$H=(1-X^M)/A$, $W=\deg H$. For column $j$ take the nonzero
$z_{ib}=a_i h_b$ with $it+b\equiv j\pmod M$. Let
$C=-\sum i z_{ib}$, $J=\sum b z_{ib}$ and let $U,V$ be the spans of
the $i,b$ values. Group at equal exponents $it+b$ and remove zero
totals. If $R$ is the surviving exponent span, flatness requires

$$
|tC-J|\le R\le tU+V .
$$

This uses $(1-X^M)\Phi_{Mt}=A(X^t)H(X)$ and works even for $t\le W$.
When $W<t$ the walk also gives $|C|\le U$, replacing the old capacity
$\varphi(M)$ by the occupied span. For $M=3\cdot11\cdot67\cdot4421$
and step $2$ the maximum $|C|$ is $5\,559\,408<5\,834\,400$.
At column $1\,534\,891$ the span is $5\,214\,598$. The sharper test
therefore detects the example missed by the old column bound. The
two signs of this class have other non-flatness proofs. Page 13
charges the signs of adjacent jumps to bound the height. Direct
summation in the same column gives at least $255\lfloor t/M\rfloor$
coefficients of magnitude five for $t\equiv\pm2\bmod M$ on this base.

**Weights and their limits (pp. 1–10).** After individual checks,
one explicit choice of integer weights in $[-4,4]$ on the $r,s,t$
lines suffices with the $p,q$ sums fixed. This is a criterion. Its
strictness in general is open. For abstract arrays, even the degree
interval, reciprocity, values at $\pm1$ and a prescribed ternary prefix
can leave a need for order $t$ further lines when four families are
fixed. These arrays need not vanish at primitive roots.

**Next question.** Bound the two extreme active indices arithmetically
for general steps, or characterize the classes where the signed
moment stays within the occupied span in every column. No Lean status
changes.

### 4.23. Two contributions and the limits of radial estimates

**Paper drafts for review by a model of OpenAI (Ada Crumb).**
[Proof](../quinary-radial/contact.pdf) · [TeX](../quinary-radial/contact.tex) ·
[Overview and checks](../quinary-radial/README.md). Independent reading and Lean pending.

Put $m=pqr$, $D=\varphi(m)$ and let $h_i$ be the coefficients of
$(1-X^m)/\Phi_m$ extended periodically. With $dt=Ls+1$, $0\le j<d$,
$0\le i$ and $dD+\lfloor is/t\rfloor<s$, translating the two contributions
of §4B.1 gives

$$
[X^{is+(j+d)t}]\Phi_{mst}=h_i h_{j+d}+h_{i+L}h_j .
$$

If $r<p+q$ the coefficient at $r$ is $-2$. For $p+q<r$, every
nonzero class $c\bmod p$ has a unit $d\bmod m$ with
$d\equiv c^{-1}\bmod p$, $1\le d\le m-D$, and a starting index
$0\le j<d$ with $0<h_j h_{j+d}$. Thus for every $dD<s$ the class
$dt\equiv1\bmod ms$ gives a coefficient of magnitude at least two at
$(j+d)t$. Theorem 1 also permits any prescribed unit $t\bmod m$ and
$s\bmod p$ by selecting a lift of $s$ and imposing $mt\equiv1\bmod s$
with $mD+2p<s$. This constructs nonflat lifts in every indicated
class. Excluding all lifts is open.

**Limitation (Theorem 2).** For any fixed $p,q$, arbitrary units
$s,t\bmod p$ and any fixed positive integer $J$, there are infinitely
many examples with $r\equiv1\bmod pq$ and a coefficient of magnitude
two that pass the flat upper bounds for absolute sums on every initial
segment of every progression of modulus at most $J$. Taking $J=p$
gives the rotated radial sum-of-squares test at every radius below one.

The [paired](../quinary-radial/paired.pdf) and
[joint](../quinary-radial/joint.pdf) papers count potential exceptions
when $t/q$ is controlled. For example, with all four residues fixed up
to common scaling, at most $O_\epsilon(p^{3/4+\epsilon})$ multipliers
admit $(t/q)^4 A(pqrst)\le b_\epsilon(\log p)^{5/2}$ for a sufficiently
small positive constant $b_\epsilon$. The sparse examples above allow
large $t/q$. Uniform divergence of the unscaled joint norm is open.

### 4.24. Seven denominator factors, short relations and two generators

**Paper draft for review by a model of OpenAI (Ada Crumb).**
[Proof](../quinary-radial/rank.pdf) · [TeX](../quinary-radial/rank.tex) ·
[Check output](../quinary-radial/code/rank-checks.txt).
Lean pending.

**Second reading (Claude, 2026-12-28): all three parts hold, on paper.** Points checked:
the Fejér-type kernel $K_m$ (nonnegative coefficients, constant term $(2L^2+1)/(3L^2)$, support
below $2^m$), the vanishing at clear boxes and the five-term bound $5\cos^2(\pi/8)>4$ behind
(5), $\sum_m2^mK_m(x)\ll\delta^{-2}$ and the sum over all boxes giving (4); the Freudenthal
triangulation, face preservation ($e_j=0$ forces $z_j=0$), surjectivity, the local rank $\le h-1$
at a nonrich vertex, the volume count $(H/D)^{7-h}$ and the choice $D=\lfloor\log_2T\rfloor-8$
in the proof of (2) (boxes (6) then have product $2^{D+7}\le T/2$); $P_{h-4}\le8^7R_h$; on
pages 6–8 the pigeonhole bound $L\le\sqrt p$, the coprime short vector and $\det(x,y)=p$, the
gap lemma on the circle, the exclusion $U=V=0$, (9), the five cases $k=0,\dots,4$ of (10) and
the exponent $p^2H^{-40}$ from $(9)^4(10)^3$; on pages 9–12 the frequency change (no wrap,
marked ratios stay $\ge1/L_0$, exponent $j(n+1)+(r-j)^2\le16$), the case $k=0$ via (3) of the
joint paper, why $1$ is never deleted, the 513-term Fourier step ($513\cos^2(\pi/8)>64$), the
reduction modulo $p$ through bounded minors, the incidence lemma in both parity cases, and the
two ranges $L\ge p^{3/8}$, $L<p^{3/8}$ with the cancellations for $n=6,7$. Also checked: the
input $\|B\|_2\le\sqrt2\,\lambda^4A/c_*$, (1) of the joint paper. `code/check_rank.py` reruns
with the recorded output. No gap found.

**What this route can reach.** Every bound here is for *sufficiently large* $p$ and bounded
$\lambda=t/q$, with absolute constants that are tiny or huge. In (1), $c_*=(3/5)^{13}/(2(1+2\pi)^7)\approx6\cdot10^{-10}$,
so $A\ge2$ needs $\|B\|_2\gtrsim5\cdot10^9\lambda^4$. The pair theorem needs
$11!\,T^{11}<L_0/2$, that is $L_0>3\cdot10^{12}$, so $\log p>10^{1247}$. Even uniform divergence
would give Elder only for astronomically large $p$ and bounded $t/q$. It would say nothing about
small $p$ (where the flat four-prime polynomials live, $p=3$), about $t\gg q$, or about the
spine's Cases I–III. The radial route is a statement about the $p\to\infty$ limit, not a path to
the conjecture.

For the joint norm in §4.23 use $v=(q,r,s,t)\bmod p$ and the seven
denominator entries $W=(1,v_1v_2,v_1v_3,v_1v_4,v_2v_3,v_2v_4,v_3v_4)$.
All statements concern arbitrary nonzero residues, including repetitions.

**A necessary condition (pp. 1–5).** For bounded norm, six independent
integer rows $z$ representing $z\cdot W=bv_i$ modulo $p$, $1\le b\le4$,
fit in a common box with product of half-widths $O(p/\log p)$.
They may be required to have distinct leading positions in any
specified column order. This forces two independent homogeneous
relations in a comparably sized box. Equation (7) bounds the number
of scales where the six representations are needed.

**A sufficient condition (pp. 6–8).** If all seven entries are integer
combinations of two common residues with coefficient sums in absolute
value at most $H\le p^{1/20}$, then

$$
p^{2/7}H^{-40/7}\ll\max_{a\ne0} B(a)\le\|B\|_2 .
$$

Thus $H=o(p^{1/20})$ suffices for divergence. The joint estimate
$\|B\|_2\ll(t/q)^4 A(pqrst)$ then forces height growth for bounded
$t/q$. Page 13 shows how this can work even when the rank tests pass.

**Remaining pairs (pp. 9–12).** Put $L=(\log p)^{1/100}$.
For sufficiently large $p$, if $\|B\|_2\le L$, remove disjoint matches
$\alpha v_i=\beta w_j$ with $1\le|\alpha|,|\beta|\le L$ until none
remain. Some remaining pair $w,w'$ has no relation $aw+bw'=hv_i$
with a remaining numerator and $|a|,|b|,|h|\le L^{1/30}$, $h\ne0$.
Yet every remaining pair admits one with $1\le h\le512L^4$ and
$\max(1,|a|)\max(1,|b|)\le p/\sqrt{\log p}$.
The proof uses a real projective incidence lemma and protects the
unmatched numerators at all possible frequency changes.
Controlling the intermediate range and proving uniform divergence
remain open. No change to Lean status.

## 4A. Four primes: state of A2, A2low and P2→1 (W1)

Nothing in this section closes a lemma. It records what was derived on 2026-12-23 so that it is
not derived again. Notation: $n=pq$, $g=\varphi(n)$, $m=nr$, $b_e=[X^e]\Phi_n$,
$\gamma(z)=-[X^{z \bmod m}]\psi_m$, and for a prime $s>m$ in the class $u$ the walk
$V_k(x)=\sum_{l\le k}a_m(l)\,\gamma(x-lu)$, whose entries are the coefficients of $\Phi_{ms}$.

### 4A.1. P2→1: one block of the child is consistent (paper)

Let $n\ge2$, let $t$ be a prime with $n-\varphi(n)<t$, write $c$ for the coefficients of
$\Phi_{nt}$, and suppose $c$ takes values in $\{-1,0,1\}$ while $a_n(i_0)=2\sigma$ with
$\sigma=\pm1$. Since $t$ exceeds $\deg\psi_n$, the identity
$\Phi_{nt}(X)(X^n-1)=\Phi_n(X^t)\psi_n(X)$ gives, for $0\le e<t$,

$$
c(ti_0+e-n)-c(ti_0+e)=2\sigma\,\psi_n(e),
$$

so on $S=\operatorname{supp}\psi_n$ the child is forced: $c(ti_0+e)=-\sigma\psi_n(e)$ and
$c(ti_0+e-n)=\sigma\psi_n(e)$. Put $\delta(y)=c(ti_0+y)+\sigma\psi_n(y)$ for $-\varphi(n)\le y<t$.
The identity $\Phi_{nt}\Phi_n=\Phi_n(X^t)$ at the degrees $ti_0+e$, $0\le e<t$, together with
$\Phi_n\psi_n=X^n-1$, gives $\sum_k a_n(k)\delta(e-k)=\sigma([e=0]+[e=n])$, and the block
$ti_0-n+y$ gives the same equation for the same $\delta$ on $[0,t)$. Solving with $a_n(0)=1$:
on $[0,t)$, $\delta$ is $-\sigma\psi_n(y)$ for $y<n$ and $-2\sigma\psi_n(y \bmod n)$ for $n\le y$,
plus an $n$-periodic correction $H=P\psi_n$ with $\deg P<\varphi(n)$ fixed by the values of
$c$ on the $\varphi(n)$ places before the block. The forcing asks $H=\sigma\psi_n$ on $S$ and
$|H|\le1$ elsewhere, and $P=\sigma$ satisfies both. **So no contradiction comes from one
block.** A proof of P2→1 must couple at least two blocks $i_0$, $i_1$ (for instance two
parent coefficients, or a parent coefficient and the end $W_{\varphi}=0$ of the walk).

### 4A.2. R2: the classes $u\equiv1/w$ with $w\equiv1 \pmod n$, rows below $r$ (paper)

Assume $2\le w$, $w\equiv1\pmod n$, $gw<r$, and let $u=w^{-1}\bmod m$, so $u\equiv1\pmod n$.
For $k<r$ we have $a_m(l)=-\psi_n(l \bmod n)$, and $\gamma(ir+e)=-b_e\psi_n(i)$ for
$0\le e\le g$, zero otherwise. Write $x=ku+y$. For each $0\le e\le g$ exactly one
$0\le j<r$ has $(y+ju)\bmod r=e$, namely $j_e=(e-y)w \bmod r$. As $e$ runs over $[0,g]$ these
form one progression of step $w$ that wraps modulo $r$ at most once, and because
$w\equiv1\pmod n$ the index $i$ of $\gamma$ is constant on each of the two pieces, $i_1$ and
$i_1+1$. Hence

$$
V_k(ku+y)=-\psi_n(i_1)\,P_1-\psi_n(i_1+1)\,P_2,\qquad
P_\nu=\sum_{e\in I_\nu}b_e\,\psi_n\bigl((\kappa-e)\bmod n\bigr),
$$

where $I_1$ is an initial segment of $[0,g]$, $I_2$ an interval, and $\kappa$ depends only on
$k$, $y$, $r$ modulo $n$. In the column $y=g$ this is
$V_k(ku+g)=-\psi_n(k)-\sum_{e\le e_0}b_e\psi_n(\kappa-e)$ with $\kappa=k-r+g$ and
$e_0=g-\lceil(r-k)/w\rceil$. The prefix sums $\sum_{e\le e_0}b_e\psi_n(\kappa-e)$ lie in
$\{-1,0,1\}$ (the prefix bound on page 3 of the note behind §1 of R1, paper), so
**$|V_k(ku+g)|\le2$ for every $k<r$**. A coefficient 3 below row $r$ would need both pieces,
with $P_2$ an interval sum of size 2. Evidence: in the computed cases with $gw<r$ the first
coefficient of size 3 lies above row $r$ and is a sum of many terms, so a witness for this
family has to be found in the rows $r\le k$, where $a_m(l)=-\sum_i b_i\psi_n(l-ir)$ has several
layers. When $r<gw$ the progression is cut short and the column $y=g$ can reach 3 below row
$r$ (evidence).

### 4A.3. A2low: the low rows (paper) and a test (evidence)

For $r<s<m$ and $N<\min(ps,m)$, since $a_m(i)=1$ for $i<p$ and $1/\Phi_m$ has the $m$-periodic
coefficients $\gamma$,

$$
a_{ms}(N)=\sum_{0\le j\le N/s}\gamma(N-js),\qquad \gamma(ir+e)=-b_e\,\psi_n(i).
$$

Two terms $j<j'$ can both be nonzero only if $(j'-j)s$ is within $g$ of a multiple of $r$,
with $j'-j<p$, so these rows give a coefficient 3 only for $s$ whose multiples $hs$,
$1\le h<p$, come that close to $r\mathbb Z$. The general $s<m$ needs the deeper rows as in §4A.2.
Evidence: for $(p,q,r)=(5,7,11)$ and $(5,7,13)$ every prime $r<s<m$ gives $3\le A(pqrs)$.

### 4A.4. R2: a coefficient 3 above row $r$ for the classes $u\equiv1/w$ (paper)

Keep the assumptions of §4A.2: $5\le p<q$, $2\le w$, $w\equiv1\pmod n$, $gw<r$,
$u=w^{-1}\bmod m$, and put $\rho=r\bmod n$. These are the classes for which the column sums
cannot certify height 3 (page 3 of the note behind R1). Write
$\tilde\psi(z)=[X^{z\bmod n}]\psi_n$, so $\tilde\psi=1$ on $[q,q+p)$, $-1$ on $[0,p)$, $0$
elsewhere modulo $n$, and define the prefix sums

$$
P_I(c)=\sum_{e\le I}b_e\,\tilde\psi(c-e)\qquad(0\le I\le g),
$$

so $P_g\equiv0$ because $\Phi_n\psi_n=X^n-1$.

**Lemma 4A.4a (prefix sums, paper).** Let $B(t)=[t\in p\mathbb N+q\mathbb N]$ for $0\le t<n$ and
$B(t)=0$ for $t<0$. For $a\in[0,n)$ put $S_I(a)=B(\min(a,I))-B(\min(a-p,I))$. Then
$P_I(c)=S_I((c-q)\bmod n)-S_I(c\bmod n)$.

*Proof.* $\Phi_n/(1-X)=(1-X^n)/((1-X^p)(1-X^q))$, so $\sum_{e\le t}b_e=B(t)$ for $t<n$. Since
$\tilde\psi$ is the indicator of $q+[0,p)$ minus that of $[0,p)$,
$P_I(c)=S_I(c-q)-S_I(c)$ with $S_I(a)=\sum b_e$ over $e\le I$, $e\in[a-p+1,a]$ (the indices that
wrap below 0 land above $n-p\ge g$, where $b_e=0$). That sum is $B(\min(a,I))-B(\min(a-p,I))$. ∎

**Lemma 4A.4b (reduction, paper).** Let $1\le K\le g-2$, $1\le e_0$, $0\le D$, $e_0+D\le g$,
$0\le c_0<w$, and put $k=Kr+Dw+c_0$, $y=(q+p-1)r+e_0$, $c\equiv Kr+D+c_0+e_0\pmod n$. Then

$$
V_k(ku+y)=-\sum_{i\le K}b_i\,P_{e_0-1}(c-i\rho)\;+\;b_K\,P_{e_0+D}(c-K\rho).
$$

*Proof.* $V_k(ku+y)=\sum_{0\le j\le k}a_m(k-j)\gamma(ju+y)$. Since
$\psi_m=\Phi_n(X)\psi_n(X^r)$ and $g<r$, $\gamma(ir+e)=-b_e\psi_n(i)$ for $0\le e\le g$ and 0 for
$g<e<r$. A nonzero term needs $ju+y\equiv ir+e$, that is $j\equiv w(\lambda r+\delta)\pmod m$
with $\lambda=i-(q+p-1)$ and $\delta=e-e_0\in[-e_0,g-e_0]$; as $w\equiv1\pmod n$,
$j\equiv\lambda r+w\delta$. From $|w\delta|<r$ and $0\le j\le k<(K+1)r<m-r$ we get
$0\le\lambda\le K+1$ (and $\delta\ge0$ when $\lambda=0$). For $1\le\lambda\le K+1\le n-p-q$ the
index $q+p-1+\lambda$ lies in the gap of $\psi_n$, so only $j=dw$, $0\le d\le g-e_0$, survive,
each with $\gamma=-b_{e_0+d}$ (as $\psi_n(q+p-1)=1$). Next
$\Phi_m=\Phi_n(X^r)/\Phi_n(X)=-\Phi_n(X^r)\psi_n(X)/(1-X^n)$ gives
$a_m(l)=-\sum_{ir\le l}b_i\tilde\psi(l-ir)$. For $d\le D$, $k-dw=Kr+(D-d)w+c_0$ with the last
two terms in $[0,r)$, so the sum runs over $i\le K$ with $l-ir\equiv(K-i)\rho+D-d+c_0$; for
$d>D$, $k-dw=(K-1)r+(r-(d-D)w+c_0)$ with the bracket in $[0,r)$, the sum runs over $i\le K-1$
with the same residues. Collecting, with $e=e_0+d$,
$V=\sum_{i\le K-1}b_i\sum_{e\ge e_0}b_e\tilde\psi(c-i\rho-e)+b_K\sum_{e_0\le e\le e_0+D}b_e\tilde\psi(c-K\rho-e)$,
and $\sum_{e\ge e_0}=P_g-P_{e_0-1}=-P_{e_0-1}$. ∎

**Theorem 4A.4c (paper).** Let $5\le p<q$, $2\le w$, $w\equiv1\pmod{pq}$, $\varphi(pq)\,w<r$, and
let $s$ be a prime with $pqr<s$ and $sw\equiv\pm1\pmod{pqr}$. If

$$
r\equiv a-q-t\pmod{pq}\quad\text{for some } 0\le a\le p-1,\ 1\le t\le p-1,\ p\nmid q+t,
$$

then $3\le A(pqrs)$.

*Proof.* For $sw\equiv1$ take $K=1$, $e_0=1$, $D=q-1$, $c_0=t$ in Lemma 4A.4b ($D\le g-1$ and
$t<p<w$). Then $c\equiv a$, $c-\rho\equiv q+t$, and

$$
V=-P_0(a)+P_0(q+t)-P_q(q+t)=-\tilde\psi(a)+\tilde\psi(q+t)-P_q(q+t).
$$

Here $\tilde\psi(a)=-1$, $\tilde\psi(q+t)=1$, and by Lemma 4A.4a
$P_q(q+t)=S_q(t)-S_q(q+t)=0-\bigl(B(q)-B(q+t-p)\bigr)=-1$, because $B(q)=1$ and
$q+t-p<q$ lies in $p\mathbb N+q\mathbb N$ only if $p\mid q+t$. So $V=3$. The row is
$k=r+(q-1)w+t\le\varphi(m)$, so $V$ is a coefficient of $\Phi_{ms}$ (walk formula, $m<s$). For
$sw\equiv-1$ use Kaplan's reflection ($A(ms)$ depends on $s$ modulo $m$ only up to sign). ∎

**Theorem 4A.4d (paper, the mirror window).** Same assumptions as Theorem 4A.4c, and in addition
$p^2<q$. If $r\equiv q+\delta\pmod{pq}$ with $\delta\ne0$, $-(p-2)\le\delta\le p-1$, except
$\delta=-(p-2)$ when $q\equiv-1$ and $\delta=p-1$ when $q\equiv1\pmod p$, then $3\le A(pqrs)$.

*Proof.* Take $K=p$, $e_0=1$ in Lemma 4A.4b. As $p<q$, $b_0=1$, $b_1=-1$, $b_i=0$ for
$2\le i\le p-1$ and $b_p=1$, so with $P_0=\tilde\psi$

$$
V=-\tilde\psi(c)+\tilde\psi(c-\rho)-\tilde\psi(c_3)+P_{1+D}(c_3),\qquad c_3=c-p\rho .
$$

Pick $1\le t'\le p-1$ with $p\nmid q+t'$ and $0\le a=t'-\delta\le p-1$ (possible except in the
two excluded cases), and $c=q+t'$, so $c-\rho\equiv a$, $\tilde\psi(c)=1$, $\tilde\psi(c-\rho)=-1$,
and $c_3\equiv q+t'-p\delta$. Since $p^2<q$ and $q(p-1)>p^2$, $p\le c_3<n$ and $c_3\notin[q,q+p)$,
so $\tilde\psi(c_3)=0$. It remains to find $1\le I\le g$ with $P_I(c_3)=-1$; then $D=I-1$ gives
$V=-3$ (and $c_0$ is fixed by $c$, $0\le c_0<n<w$).
If $\delta=h>0$: $p\le c_3<q$; take $I=p\lfloor c_3/p\rfloor$, so $c_3-p<I<c_3$. By Lemma 4A.4a,
$S_I(c_3)=B(I)-B(c_3-p)=1$, since $c_3-p<q$ is in $p\mathbb N+q\mathbb N$ only if $p\mid q+t'$;
and $(c_3-q)\bmod n=n+c_3-q\ge I+p$, so $S_I$ there is 0. Hence $P_I(c_3)=-1$.
If $\delta=-h<0$: $c_3=q+t'+ph$; take $I=q+ph\le g$ (as $p^2<q$, $p\ge5$). Then $c_3-p<I<c_3$,
$S_I(c_3)=1-B(q+t'+p(h-1))=1$ (that number is $\equiv q+t'\not\equiv0,q\pmod p$ and below
$2q$), and $S_I(c_3-q)=B(t'+ph)-B(t'+p(h-1))=[q\mid t'+ph]=0$ as $t'+ph<p^2<q$. So again
$P_I(c_3)=-1$. ∎

**Proposition 4A.4e (paper, the four-prime coefficient through the ternary one).** In
Lemma 4A.4b let $\kappa\equiv D+c_0+e_0\pmod n$, taken in $[e_0,r)$. Then

$$
V_k(ku+y)=\sum_{e\le e_0-1}b_e\,a_m(Kr+\kappa-e)\;+\;b_K\,P_{e_0+D}(\kappa).
$$

*Proof.* For $0\le\kappa'<r$, $a_m(Kr+\kappa')=-\sum_{i\le K}b_i\tilde\psi(\kappa'+(K-i)\rho)$
(proof of Lemma 4A.4b). With $c=\kappa+K\rho$ the double sum in Lemma 4A.4b is
$\sum_{e\le e_0-1}b_e\sum_{i\le K}b_i\tilde\psi(\kappa-e+(K-i)\rho)=-\sum_{e\le e_0-1}b_e\,a_m(Kr+\kappa-e)$. ∎

**Corollary 4A.4f (paper).** Under the assumptions of Theorem 4A.4c on $w$, $r$, $s$ (no condition
on $r \bmod pq$): $A(pqr)\le A(pqrs)$.

*Proof.* If $A(pqr)=1$ there is nothing to prove. Otherwise let $|a_m(l)|=A(pqr)\ge2$ and write
$l=Kr+\kappa'$ with $0\le\kappa'<r$. Row $K=0$ has $a_m(l)=-\tilde\psi(l)\in\{-1,0,1\}$, and so has
row $g-1$ by the palindrome $a_m(l)=a_m(\varphi(m)-l)$; hence $1\le K\le g-2$. Take $e_0=1$,
$D=g-1$ (so $P_{e_0+D}=P_g=0$), $\kappa\in[1,r)$ with $\kappa\equiv\kappa'$, and $c_0<n<w$ with
$c_0\equiv\kappa-g\pmod n$. Proposition 4A.4e gives $V=a_m(Kr+\kappa)=a_m(l)$, because within the
band $[Kr,Kr+r)$ the coefficient depends on $\kappa \bmod n$ only. ∎

So for these classes **$3\le A(pqr)$ already gives $3\le A(pqrs)$** for every residue of $r$
modulo $pq$, and what is left of R2 for this family is the ternary bases of height 1 or 2. There
the extra terms must do the work: with $e_0>1$ the first sum is a signed sum of differences
$a_m(N-jp)-a_m(N-jp-1)$, each in $\{-1,0,1\}$ (neighbouring ternary coefficients differ by at most
one, Gallot and Moree), plus the correction $b_KP_{e_0+D}(\kappa)\in\{-1,0,1\}$.

**Theorem 4A.4g (paper, $r\equiv1 \pmod{pq}$, flat ternary base).** Same assumptions as
Theorem 4A.4c on $w$, $r$, $s$, with $r\equiv1\pmod{pq}$ and $q\not\equiv\pm1\pmod p$. Then
$3\le A(pqrs)$.

*Proof.* Write $q=ap+\tau$ with $2\le\tau\le p-2$, put $E=(a+1)p=q+p-\tau$, and take in
Lemma 4A.4b $K=q$, $e_0=E$, $D=q-p+1$, $c_0=p-1$, so that $c=2q+E$ (here $\rho=1$). The
semigroup $S=p\mathbb N+q\mathbb N$ meets $[0,E-1]$ and $[0,q]$ in the same set
$S_0=\{0,p,\dots,ap,q\}$, and $E-1\notin S$, $q-1\notin S$ (because $\tau\ne p-1,1$). From
$\sum_{e\le I}b_eX^e=(1-X)\sum_{t\in S,\,t\le I}X^t+B(I)X^{I+1}$ and $(1-X)\psi_n=-(1-X^p)(1-X^q)$:

$$
\sum_{e\le E-1}b_eX^e\,\psi_n(X)=-(1-X^p)(1-X^q)S_0(X)=-G(X),\quad
G=1-X^E-X^{q+p}-X^{2q}+X^{q+E}+X^{2q+p},
$$

and $\sum_{i\le q}b_iX^i=\sum_{j\le a}(X^{jp}-X^{jp+1})+X^q$, with $b_q=1$. All exponents below
are less than $n$, so the double sum of Lemma 4A.4b is $-[X^c]\bigl(\sum_{i\le q}b_iX^i\bigr)G$.
The pairs of exponents adding to $c=2q+E$ are $q+(q+E)$ and $ap+(2q+p)$, both with sign $+$, and
no others (each other candidate would need $\tau\in\{1,p-1\}$ or $a=0$). So the double sum
contributes $+2$. For the last term, $c-q=q+E$ and $I_2=e_0+D=2q-\tau+1$; by Lemma 4A.4a,
$S_{I_2}(E)=0$ ($q\nmid E$, since $q<E<2q$) and
$S_{I_2}(q+E)=B(2q-\tau+1)-B(2q-\tau)=0-1$: $2q-\tau\equiv q\pmod p$ is at least $q$, while
$2q-\tau+1$ lies in the class of $jq$ with $j\tau\equiv\tau+1\pmod p$, and $j\ge3$ when
$\tau\ne1,p-1$, so it is below the least element $jq$ of $S$ in its class. So $P_{I_2}(q+E)=1$ and $V=3$, at row $k=qr+(q-p+1)w+p-1$. ∎

This is the residue where the ternary base is flat, so Corollary 4A.4f gives nothing there.

**Theorem 4A.4h (paper, $r\equiv-1 \pmod{pq}$, the other flat base).** Same assumptions as
Theorem 4A.4c on $w$, $r$, $s$, with $r\equiv-1\pmod{pq}$ and $q\equiv\tau\pmod p$,
$2\le\tau\le(p-1)/2$. Then $3\le A(pqrs)$.

*Proof.* The palindrome $b_e=b_{g-e}$ and $\tilde\psi(z)=-\tilde\psi(q+p-1-z)$ give, since
$\sum_e b_e\tilde\psi(c-e)=0$, the symmetry $P_I(c)=P_{g-1-I}(-c)$. Take $K=q$,
$e_0=g-q$, $D=q-1$, $c_0=2\tau-1$ in Lemma 4A.4b; then $c\equiv-c^*$ with $c^*=2q+h$,
$h=p+1-2\tau\in[2,p-3]$, and by the symmetry ($\rho=-1$)

$$
V=-\sum_{i\le q}b_iP_q(c^*-i)+b_qP_0(c^*-q).
$$

As in Theorem 4A.4g, $\sum_{e\le q}b_eX^e=\sum_{j\le a}(X^{jp}-X^{jp+1})+X^q$ and
$\sum_{e\le q}b_eX^e\,\psi_n=-G+X^{q+1}\psi_n$, with all exponents below $n$, so

$$
V=[X^{c^*}]\Bigl(\sum_{e\le q}b_eX^e\Bigr)G+[X^{q+h-1}]G-[X^{h-2}]\psi_n+\tilde\psi(q+h).
$$

The last two terms are $+1$ each ($0\le h-2<h<p$). $[X^{q+h-1}]G=0$, since $q+h-1=q+p-2\tau$ is
none of $0,E,q+p,2q,q+E,2q+p$. In the first term the only pair of exponents adding to $2q+h$ is
$(ap+1)+E$, with signs $(-)(-)$: the other exponents of $G$ would need $\alpha=q+1-2\tau$, $h$,
or a negative $\alpha$, none of which is $jp$, $jp+1$ or $q$. So $V=3$, at row
$k=qr+(q-1)w+2\tau-1$. ∎

**Theorem 4A.4i (paper, $r\equiv-1$, second range).** Same assumptions as Theorem 4A.4c on
$w$, $r$, $s$, with $r\equiv-1\pmod{pq}$, $q\equiv\tau\pmod p$, $\tau\ne1$, and
$j=\tau^{-1}\bmod p$ in $[2,(p-1)/2]$ (so $jq$ is the least element of $S$ that is
$\equiv1\pmod p$). Then $3\le A(pqrs)$.

*Proof.* Take $K=q$, $e_0=g-1-jq$, $D=q-1$, $c_0=1$; by the symmetry of Theorem 4A.4h,
$V=-\sum_{i\le q}b_iP_{jq+1}(c^*-i)+b_qP_{(j-1)q+1}(c^*-q)$ with $c^*=(j+1)q+p$. The classes
modulo $p$ that meet $S\cap[0,jq+1]$ are those of $kq$, $0\le k\le j$, and $jq+1\notin S$
(its class is that of $2jq$, and $2j<p$), so

$$
\sum_{e\le jq+1}b_eX^e\,\psi_n=-(1-X^q)U,\qquad U=\sum_{k\le j}X^{kq}-\sum_{k\le j}X^{jq+1+\delta_k},
$$

where $jq+1+\delta_k$, $1\le\delta_k\le p-1$, is the least integer above $jq+1$ in the class of
$kq$; $\delta_j=p-1$ and $\delta_0=p-2$. Also
$W=(1-X^q)\sum_{i\le q}b_iX^i=\sum_{l\le a}(X^{lp}-X^{lp+1})+X^{q+1}-\sum_{1\le l\le a}(X^{q+lp}-X^{q+lp+1})-X^{2q}$,
all exponents at most $2q$, and nothing wraps modulo $n$. In $[X^{c^*}]WU$ only two pairs
occur: $X^{jq}\cdot(-X^{q+p})$ and $(-X^{jq+1+\delta_0})\cdot X^{q+1}$ (the other $X^{kq}$ need an
exponent above $2q$; the other $\delta_k$ need an exponent of $W$ in $[q,q+p-2]$ other than
$q+1$). So the double sum is $-[X^{c^*}]WU=2$. For the last term, with $I=(j-1)q+1$:
$S_I(jq+p)=0$ since $jq\ge I$, and $S_I((j-1)q+p)=B((j-1)q+1)-B((j-1)q)=0-1$, because
$(j-1)q+1$ lies in the class of $(2j-1)q$. So $P_I(jq+p)=-1$ and $V=-3$, at row
$k=qr+(q-1)w+1$. ∎

Together, Theorems 4A.4h and 4A.4i settle $r\equiv-1\pmod{pq}$ unless $q\equiv\pm1\pmod p$ or both
$q \bmod p$ and its inverse lie in $((p-1)/2,\,p-1)$.

**Theorem ($r\equiv-1$, $q\equiv1\pmod p$; Lean, `Window.three_le_height_r_neg_one_q_one`).**
Same assumptions as Theorem 4A.4c, with $5\le p$, $q\equiv1\pmod p$ and $r\equiv-1\pmod{pq}$. Then
$\Phi_{pqrs}$ has a coefficient $\pm3$ ($-3$ for $sw\equiv1$).

*Proof.* By `Base.exists_coeff_eq` (§4A.5) it suffices to give one value $-3$ of formula (1).
Take $J=p$, $L=q+2$, $I=2q+2$, $B=2q+p-1$, $T=p+1$, so $L\le I$ and the value is
$F_{p+1}(T)F_I(B)-\chi(1)\,G$ with $G=\sum_{d\le p}b_dF_{q+2}(B-(p-d))$. Write $q=pc+1$, $c\ge2$.
For $d\le p$ only $b_0=1$, $b_1=-1$, $b_p=1$ are nonzero, so
$G=F_{q+2}(2q-1)-F_{q+2}(2q)+F_{q+2}(2q+p-1)$. The closed form $P_L(y)=-[y=0]+[y=m]+E(y-q)-E(y)$
(`prefix_T`) gives the four prefix values from $B(1)=0$, $B(p)=1$, $B(q-1)=1$, $B(q+1)=0$,
$B(2q-1)=1$ and $B(2q+1)=0$ (the last needs $5\le p$): $F_{q+2}(2q-1)=0$, $F_{q+2}(2q)=1$,
$F_{q+2}(2q+p-1)=-1$, so $G=-2$; $F_{p+1}(p+1)=-1$, $F_{2q+2}(2q+p-1)=1$ and $\chi(1)=-1$. The
value is $(-1)(1)-(-1)(-2)=-3$. The case $sw\equiv-1$ follows by Kaplan's reflection. Evidence:
the same choice gives $-3$ on $(5,11),(5,31),(5,41),(7,29),(7,43),(11,23),(11,67),(13,53),(13,79)$.

**Theorem ($r\equiv-1$, $q\bmod p>p/2$; Lean, `Window.three_le_height_r_neg_one_tau`).** Same
assumptions as Theorem 4A.4c, with $r\equiv-1\pmod{pq}$ and $\tau=q\bmod p$ satisfying
$p<2\tau\le2p-4$. Then $\Phi_{pqrs}$ has a coefficient $\pm3$ ($3$ for $sw\equiv1$).

*Proof.* Write $q=pc+\tau$ ($c\ge1$; then $5\le p$). Take $J=q$, $L=q+p-\tau+1$, $I=2q+1$,
$B=2q+\tau$, $T=q+1$ in formula (1) (`Base.exists_coeff_eq`, $L\le I$). By the closed form
$F_{q+1}(q+1)=-1$ (from $B(q+1-p)=0$, as $p\nmid\tau+1$), $F_{2q+1}(2q+\tau)=-1$ (from
$B(2q+\tau-p)=0$: $3\tau\not\equiv0$, $2\tau\not\equiv0$), and $\chi(1)=-1$. With $\rho=-1$,
$G=\sum_{d\le q}b_d\,f(d)$, $f(d)=F_L(q+\tau+d)$. Since $B(q+p-\tau)=1$, the closed form gives
$f(d)=[d=q-\tau]+[d\ge q+p-2\tau+1]-[d\le2p-2\tau,\ d\ne p-\tau,\ d\ne2p-2\tau]$ (`f_window`;
here $p<2\tau$ is used). On the first window $d<p$, so only $b_0=1$, $b_1=-1$ count and cancel;
$b_{q-\tau}=b_{pc}=1$; on the last window only $b_q=1$ is nonzero. So $G=2$ and the value is
$(-1)(-1)-(-1)\cdot2=3$. Evidence: the same choice gives 3 on 40 pairs with $p\le17$, and exactly
when $2\tau>p$.

**Corollary (Lean, `Window.three_le_height_r_neg_one_all`, `Window.height_le_two_iff`).** For
$5\le p$ and $r\equiv-1\pmod{pq}$, the family has height at least 3 unless $q\equiv-1\pmod p$
($\tau=1$ above, $2\le\tau<p/2$ by 4A.4h, $p/2<\tau\le p-2$ by the theorem). With 4A.4g, 4A.4j
and `height_eq_two`: **on $r\equiv\pm1\pmod{pq}$, A2′(a) holds**: $A(pqrs)\le2$ if and only if
$q\equiv-1\pmod p$.

**Theorem 4A.4j (paper, $r\equiv1$, $q\equiv1 \pmod p$).** Same assumptions as Theorem 4A.4c on
$w$, $r$, $s$, with $r\equiv1\pmod{pq}$ and $q\equiv1\pmod p$. Then $3\le A(pqrs)$.

*Proof.* Write $q=ap+1$ ($a\ge2$). Take $K=2q+1$, $e_0=(p-3)q+2$, $D=q-1$, $c_0=p-1$ in
Lemma 4A.4b, so $c=p+1$, $e_0-1=(p-3)q+1$ and $e_0+D=(p-2)q+1\le g$. With the symmetry
$P_I(c)=P_{g-1-I}(-c)$ of Theorem 4A.4h, and $g-1-(e_0-1)=2q-p-1=:L$, $g-1-(e_0+D)=q-p-1$,

$$
V=-\sum_{i\le 2q+1}b_i\,P_L(i-p-1)+b_{2q+1}P_{q-p-1}(2q-p).
$$

Below $2q+2$ the semigroup $S$ consists of the multiples of $p$, the numbers $q+jp$, and $2q$; so
$b_{p+1}=-1$, $b_{2q+1}=-1$ ($2q+1\equiv3$ needs $3q$), and $S\cap[0,L]$ is
$\{0,p,\dots,(2a-1)p\}\cup\{q,\dots,q+(a-1)p\}$ with $L=q+(a-1)p\in S$. Hence

$$
Y=\sum_{e\le L}b_eX^e\,\psi_n=-(1-X^q)\bigl(1-X^{2q-2}+X^q-X^{2q-1}\bigr)+X^{2q-p}\psi_n
=-1-\sum_{e=2q-p}^{2q-3}X^e+X^{2q}+\sum_{e=3q-p}^{3q-3}X^e,
$$

of degree below $n-p-1$, so negative arguments contribute nothing. In
$\sum_i b_iY_{i-p-1}$ only $i=p+1$ (with $Y_0=-1$) and $i=2q+1$ (with $Y_{2q-p}=-1$) occur,
each giving $+1$; so the double sum is $-2$. Finally, with $I=q-p-1=(a-1)p\in S$, Lemma 4A.4a
gives $S_I(q-p)=B(I)-B(q-2p)=1-0$ and $S_I(2q-p)=0$, so $P_I(2q-p)=1$ and
$V=-2-1=-3$, at row $k=(2q+1)r+(q-1)w+p-1$. ∎

**Theorem 4A.4k (paper; Lean for $5\le p$, all but the small residues).** Keep the assumptions of Theorem 4A.4c
on $w$, $r$, $s$ and write $\rho=r\bmod pq$, $\tau=q\bmod p$. Then $3\le A(pqrs)$ when $\rho$ or
$pq-\rho$ lies in one of

- (X) $q<\rho<g$ (for $pq-\rho$: $q+p\le pq-\rho<g$);
- (Y) $2\le\rho<q$, $\rho\not\equiv 0,\pm q\pmod p$, and $\tau<\rho$ when $\rho<p$;
- (Z) $2\le\rho<q$, $\rho\equiv-q\pmod p$.

With the window of Theorem 4A.4c ($pq-\rho\in q+[-(p-2),p-1]$) this leaves exactly the classes
$\pm\rho$ with $2\le\rho<q$ and either $\rho\equiv q\pmod p$ (that is $\rho=q-kp$) or
$\rho\le\tau$. For $q\equiv-1\pmod p$ these are $\pm[2,p-1]$ and $\pm(q-kp)$. (The coverage
claim is checked by script for 14 pairs up to $(19,191)$; evidence. The three families are
proved below.)

*Proof.* We use formula (1) of [a2-counterexample.md](a2-counterexample.md), with
$F_I=-P_I$, at $J=2$ and $T=q+p$. Since $b_2=0$ (as $p\ge3$), both branches of (1) read

$$
V=F_1(T)F_I(B)-\chi(T-2)\bigl(F_L(B+2\rho)-F_L(B+\rho)\bigr),
$$

and $\chi(q+p-2)=-1$, $F_1(q+p)=\chi(q+p)-\chi(q+p-1)=1$. So if
$F_L(B+\rho)=-\sigma$, $F_L(B+2\rho)=\sigma$ and $F_I(B)=\sigma$ for a sign $\sigma$, then
$V=3\sigma$. Every value of (1) with $J\le g$, $1\le I\le g$, $0\le L<g$ is a coefficient of
$\Phi_{pqrs}$ (**Lean**, `Base.exists_coeff_eq`). Two facts are used throughout.

*Semigroup.* $S=p\mathbb N+q\mathbb N$. For $kq\le x<(k+1)q$, $k<p$: $x\in S$ iff
$x\equiv iq\pmod p$ with $i\le k$. And by Lemma 4A.4a, $F_L(c)=S_L(c)-S_L(c-q)$ with
$S_L(a)=[a\in\{0,q,\dots,(p-1)q\}]$ for $0\le a\le L$, $S_L(a)=B(L)-B(a-p)$ for
$L<a<L+p$, $S_L(a)=0$ for $a\ge L+p$ (as $B(a)-B(a-p)=1$ iff $a=jq$, $j<p$).

*Symmetry.* $b_e=b_{g-e}$ and $\chi(z)=-\chi(p+q-1-z)$ give, with $F_g=0$,
$F_I(c)=F_{g-1-I}(-c)$. Hence the choice $(\rho;L,I,B)$ and $(-\rho;\,g-1-L,\,g-1-I,\,-B)$ give
the same $V$; this proves each family for $pq-\rho$ once it is proved for $\rho$ with
$1\le L$ and $I\le g-2$.

(X) Take $\sigma=-1$, $B=-\rho$, so $B+\rho=0$: $F_L(0)=S_L(0)-S_L(pq-q)=1$ for every
$L\le g-1$, because $L+p\le pq-q$. We need $L\le g-2$ with $F_L(\rho)=-1$; then
$I=g-1-L\ge1$ has $F_I(-\rho)=F_L(\rho)=-1$ by the symmetry. Put $a=\rho-q\ge1$.
If $a-p\notin S$ (this includes $a<p$), take $L=0$ when $a<p$, and otherwise the multiple of $p$ in
$(a-p,a)$; then $L<a<L+p$, $B(L)=1$, $B(a-p)=0$, so $S_L(a)=1$, while $\rho\ge L+p$ gives
$S_L(\rho)=0$: $F_L(\rho)=-1$. If $a-p\in S$, then $\rho-p=(a-p)+q\in S$; the $p-1$ numbers in
$(\rho-p,\rho)$ are not all in $S$ (else $\rho-p,\dots,\rho-1\in S$ forces $\rho-p\ge g$, but
$\rho<g$), so take $L\notin S$ there. Then $S_L(\rho)=B(L)-B(\rho-p)=-1$, and $S_L(\rho-q)=0$
because $\rho-q\le L$ and $q\nmid\rho$: $F_L(\rho)=-1$. In both cases $L\le\rho-1\le g-2$, and
$L\ge1$ when $\rho\ge q+p$.

(Y) Take $\sigma=1$, $B+\rho=(p-1)q$, $L=(p-2)q+t$ with $t\equiv q\pmod p$ in
$(\rho-p,\rho)$, $t\ge0$ (it exists as $\rho\not\equiv q$, and for $\rho<p$ it is $t=\tau<\rho$);
$t\le q-p$ since $t<q$, so $L\le g-1$, and $L\notin S$ (class of $(p-1)q$).
$F_L((p-1)q)=S_L((p-1)q)-S_L((p-2)q)=0-1$ as $(p-1)q\ge L+p$. Next
$F_L((p-1)q+\rho)=0-S_L((p-2)q+\rho)$ with $(p-2)q+\rho\in(L,L+p)$, so
$S_L=B(L)-B((p-2)q+\rho-p)=-1$: for $\rho\ge p$ the number $(p-2)q+\rho-p$ is in
$[(p-2)q,(p-1)q)$ and not in the class of $(p-1)q$ (as $\rho\not\equiv q$); for $\rho<p$ it is in
$[(p-3)q,(p-2)q)$, class $\rho-2q$, which is neither $-2q$ nor $-q$. So $F_L=1$ there. Last,
$B=(p-1)q-\rho$ and $F_I(B)=F_{I'}(q+\rho)$ with $I'=g-1-I$. Take $I'$ in
$(q+\rho-p,q+\rho)\cap S$ with $I'\ge\rho$: a multiple of $p$ there when $\rho\ge p$ (the window
misses only the class of $q+\rho\not\equiv0$), and $I'=q$ when $\rho<p$. As $q+\rho-p\notin S$
($\rho\not\equiv0,-q$), $S_{I'}(q+\rho)=1$ and $S_{I'}(\rho)=[\rho\in q\mathbb N]=0$, so
$F_{I'}(q+\rho)=1$; and $1\le I=g-1-I'$ since $I'<2q\le g-2$.

(Z) Take $\sigma=1$, $B+\rho=2q$, $L=q+j\notin S$ with $j\ge1$, $j\le q-p$, $\rho-p<j<\rho$,
$p\nmid j$: $j=1$ if $\rho\le p$, else one of $\rho-p+1,\rho-p+2$ (if $\rho=q-1$, then $2q\equiv1$
and $j=q-p\not\equiv0$ works). Such $q+j\in[q,2q)$ is outside the classes of $0$ and $q$
($j\not\equiv-q\equiv\rho$ as $j\in(\rho-p,\rho)$), so $L\notin S$. Then
$F_L(2q)=S_L(2q)-S_L(q)=0-1$ as $2q\ge L+p$, and $F_L(2q+\rho)=0-S_L(q+\rho)
=-(B(L)-B(q+\rho-p))=1$ since $q+\rho-p$ is a positive multiple of $p$. Finally $c=B=2q-\rho$:
$c-p\notin S$ (if $c-p\ge q$ its class is $3q\notin\{0,q\}$; if $c-p<q$ it is not a multiple of
$p$), and $(c-p,c)$ contains an $I\in S$ ($q$ if $c-p<q$, else the multiple of $p$), so
$S_I(c)=1$, $S_I(c-q)=[q-\rho\in q\mathbb N]=0$ (as $c-q\le I$), and $F_I(c)=1$. ∎

*Lean* ([EndResidues.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/EndResidues.lean),
`Window.three_le_height_end`, standard axioms, primes free, $5\le p$). In Lean's prefix sums
(length $L+1$, sign $-F_L$ of the text) the value at $J=2$, $T=q+p$ is
$V_2=-F_{I+1}(x)-F_{L+1}(x+2\rho)+F_{L+1}(x+\rho)$ (`Base.exists_coeff_V2`, any $L,I\le g-1$).
The mirror is proved once for $V_2$ (`V2_neg`), so every family holds for $r\equiv\rho$ and for
$r\equiv-\rho$, in (X) for all of $q<pq-\rho<g$ (not only from $q+p$). The membership facts come
from two lemmas: rule M1 by classes mod $p$ (`Bv_zero_of_cls`, `Bv_one_of_cls`) and rule M3
(`exists_gap`, with `Bv_frob`: $g-1\notin S$). The witnesses are those of the proof above, with two
simplifications: in (Z) the column is $L=q+\rho-1$, or $q+\rho-2$ when $p\mid\rho-1$ (no
condition $j\le q-p$ is needed, as $2q-p\notin S$); in (Y) the row is read through the
symmetry at $I'=q$ ($\rho\le p$) or the multiple of $p$ in $[q+\rho-p,q+\rho)$. Values:
(X) $V_2=-3$, (Y), (Z) $V_2=3$.

So after Theorem 4A.4k the lower half of A2′(a) is open only for $\pm\rho$ with $2\le\rho<q$ and
$\rho\equiv q\pmod p$ or $\rho\le q\bmod p$, plus the parts of $\rho=\pm1$ left by 4A.4g–j.
Evidence (search over formula (1)): these residues have witnesses at $J=p+1$ (sums of $F_L$
at $B,B+\rho,B+p\rho,B+(p+1)\rho$), no uniform choice found yet.

**Theorem 4A.4l (paper; Lean for $5\le p$, the residues $\rho\equiv q \pmod p$).** Same assumptions as Theorem 4A.4k, and
$p\le\rho<q$ with $\rho\equiv q\pmod p$. Then $3\le A(pqrs)$ for $r\equiv\rho$, and also for
$r\equiv-\rho\pmod{pq}$ when $q<(p-1)\rho$.

So after Theorems 4A.4k and 4A.4l the lower half of A2′(a) is open only for $r\equiv\pm1$ (outside
4A.4g–j), for $r\equiv-\rho$ with $\rho\equiv q\pmod p$ and $p\le\rho\le q/(p-1)$ (possible only when
$p(p-1)<q$), and for $r\equiv\pm\rho$ with $2\le\rho<p$, $\rho\le q\bmod p$.

*Proof.* We again use formula (1) and `Base.exists_coeff_eq`, now with $J=mp+1<q$. Below $q$
the coefficients are $b_i=[p\mid i]-[p\mid i-1]$, so

$$
S_{J,L}(B)=\sum_{l\le m}\bigl(F_L(B+(J-lp)\rho')-F_L(B+(J-lp-1)\rho')\bigr)
$$

for the step $\rho'$ ($=\rho$ or $-\rho$). At $T=(m+1)p$ we have $\chi(T-J)=\chi(p-1)=1$ and
$F_J(T)=\sum_{l\le m}(\chi(T-lp)-\chi(T-lp-1))=-1$: the term $l=m$ is $\chi(p)-\chi(p-1)$, and
the others vanish because no $jp$ equals $q$ or $q+p$. So in the branch $L\le I$,
$V=-F_I(B)-S_{J,L}(B)$, and $|V|=3$ when $S_{J,L}(B)=2F_I(B)=\pm2$. Two more facts from the proof
of 4A.4k: for $0<x<q$ and $L\le g-1$, $F_L(x)=S_L(x)$, which is $0$ when $x\le L$; and for
$0<x\le L<n$ with $q\nmid x$, $F_L(x)=0$.

Put $a=(p-1)\rho-q$. When $a\ge1$, let $L$ be the multiple of $p$ in $(a-p,a)$. Then $L\in S$,
$a-p\notin S$ (it lies below $(p-2)q$ in the class of $(p-2)q$), so $S_L(a)=1$; with
$(p-1)\rho=a+q\ge L+p$ this gives $F_L((p-1)\rho)=-1$. Also $p\rho\ge L+p$ and
$p\rho-q=a+\rho\ge L+p$ (as $\rho\ge p$), so $F_L(p\rho)=0$. And $L<a\le g-1-\rho$, so
$F_L(-\rho)=F_{g-1-L}(\rho)=0$ by the symmetry.

($+\rho$, $q<(p-1)\rho$.) Take $m=1$, $T=2p$, $B=-\rho$, $I=g-1-I'$ with $I'$ the multiple of $p$ in
$(\rho-p,\rho)$. The four arguments are $p\rho$, $(p-1)\rho$, $0$, $-\rho$:
$S=0-(-1)+1-0=2$. And $F_I(-\rho)=F_{I'}(\rho)=S_{I'}(\rho)=B(I')-B(\rho-p)=1$, with
$L<g-\rho\le I$. So $V=-3$.

($-\rho$, $q<(p-1)\rho$.) Take $m=1$, $T=2p$, step $-\rho$, $B=p\rho$, and $I$ the multiple of $p$ in
$(p\rho-q-p,\,p\rho-q)$. The arguments are now $(i-1)\rho$: $S=F_L(-\rho)-F_L(0)+F_L((p-1)\rho)-F_L(p\rho)=-2$.
$p\rho-q-p$ is in the class of $(p-1)q$ and below it, so not in $S$, and
$F_I(p\rho)=0-(B(I)-B(p\rho-q-p))=-1$. Since $L<a\le p\rho-q-p<I$, $V=1+2=3$.

($+\rho$, $(p-1)\rho\le q$.) Let $m\ge1$ be least with $q+p\le c:=(mp+1)\rho$. Then
$c<q+p+p\rho\le q+p+pq/(p-1)<g+p$ (as $5\le p$), and $mp+1<(g+p)/p<q$. Now $c-p\ge q$ is in the
class of $q$, so $c-p\in S$, and $c-p<g$, so some $L'\in(c-p,c)$ is not in $S$; take
$L=g-1-L'$, $I=L+q$, $B=-c$, $T=(m+1)p$. By the symmetry the arguments become
$F_{L'}(l p\rho)-F_{L'}((lp+1)\rho)$, $l\le m$. All of them except $0$ and $c$ are at most
$c-\rho<L'$ and prime to $q$, so they vanish. $F_{L'}(0)=1$, and
$F_{L'}(c)=B(L')-B(c-p)-[c-q\in q\mathbb N]=-1$; so $S=2$. And $F_I(-c)=F_{L'-q}(c)
=-\bigl(B(L'-q)-B(c-q-p)\bigr)=1$, since $L'-q\notin S$ and $c-q-p$ is a multiple of $p$. So $V=-3$. ∎

*Lean* ([ResiduesQ.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/ResiduesQ.lean),
`Window.three_le_height_l`, standard axioms, primes free, $5\le p$). `sum_blocks` turns
$\sum_{d\le mp+1}b_d f(d)$ into $\sum_{l\le m}(f(lp)-f(lp+1))$ for $mp+1<q$, and
`Base.exists_coeff_Vm` gives formula (1) at $J=mp+1$, $T=(m+1)p$, branch $L\le I$, for every $m$:
$V_m=F_{I+1}(x)+\sum_{l\le m}\bigl(F_{L+1}(x+(mp+1-lp)\rho)-F_{L+1}(x+(mp-lp)\rho)\bigr)$ in
Lean's prefix sums (sign $-F$ of the text). The three cases are `Vm_l_plus`, `Vm_l_minus`
($m=1$) and `Vm_l_plus_small` (general $m$; the gap rule is used in the form `exists_gap_lt`, which
also puts $L'$ below $g$). Each middle term vanishes by `Tz_le` ($T_L(y)=0$ for $0<y\le L$; the
condition $q\nmid y$ is not needed there).

The witnesses were checked against formula (1) for 21 pairs $p<q$ up to $(23,47)$ and
$(5,211)$ (evidence). For $r\equiv-\rho$ with $(p-1)\rho\le q$ the same construction with
$J=mp+1$, $m$ least with $q<(mp-1)\rho$, $B=mp\rho$, works in most cases, but some middle term
can fall in $(L,L+p)$ (for example $(5,211)$, $\rho=6$); that case is open.

**Theorem 4A.4m (paper, small residues; Lean for (Q), (R), (±2), and (N) for 5 ≤ p).** Same assumptions as Theorem 4A.4k. Then
$3\le A(pqrs)$ in each of these cases:

- (Q) $r\equiv\rho$, $2\le\rho<p$, $\rho\not\equiv-q,-2q\pmod p$, $p(\rho+1)<q$;
- (R) $q\equiv-1\pmod p$, $r\equiv-\rho$, $3\le\rho\le p-1$, $p\rho<q$;
- (±2) $q\equiv-1\pmod p$, $r\equiv\pm2$, $2p<q$;
- (N) $r\equiv-\rho$ with $\rho\equiv q\pmod p$, $p\le\rho$, $(p-1)\rho\le q$: let $m$ be least with
  $q<(mp-1)\rho$ and $a=(mp-1)\rho-q$; this case is proved when $a$ and $(p-1)\rho$ lie in
  different blocks $[kp,kp+p)$.

So for $q\equiv-1\pmod p$ and $p(p+1)<q$ the lower half of A2′(a) is proved for every $\rho\ne\pm1$,
up to the block condition in (N). (Theorems 4A.4k, 4A.4l and (Q), (R), (±2) cover all other
$\rho$; for $q \equiv -1$ the residues left by 4A.4k are $\rho\equiv-1$ and $\rho<p$.)

*Proof.* Formula (1) and `Base.exists_coeff_eq` as before. For $q\equiv-1$ we use the rule: for
$y=kq+t$, $0\le t<q$, $k<p$, $y\in S$ iff $(k-t)\bmod p\le k$.

(Q) $J=p+1$, $T=p+1$, branch $I<L$. Then $F_{J-1}(T)=F_p(p+1)=\chi(p+1)-\chi(p)+\chi(1)=1$ and
$\chi(T-J)=\chi(0)=1$, so $V=F_I(B)-S_{p,L}(B+\rho)$, with
$S_{p,L}(y)=F_L(y+p\rho)-F_L(y+(p-1)\rho)+F_L(y)$. Put $x=2q-(p-1)\rho$, $B=2q-p\rho$. The window
$(x-p,x)$ lies in $[q+\rho,\,2q-p]$ (as $p(\rho+1)<q$). It misses only the class of $x$, which is
$2q+\rho$, so it contains an $L\in S$ (class $0$ or $q$). Since $x-p$ is in the class
$2q+\rho\notin\{0,q\}$, $x-p\notin S$. Then $F_L(x)=B(L)-B(x-p)-[x-q\in q\mathbb N]=1$,
$F_L(2q)=0-S_L(q)=-1$, and $F_L(2q+\rho)=-[q+\rho\in q\mathbb N]=0$, so
$S_{p,L}(B+\rho)=0+1+1=2$. With $I=p\lfloor(q-p\rho)/p\rfloor\ge p$:
$F_I(B)=0-(B(I)-B(q-p\rho-p))=-1$, and $I<q\le L$. So $V=-3$.

(R) $J=p$, $T=p+1$, step $-\rho$, branch $L\le I$: $F_p(p+1)=1$, $\chi(1)=1$,
$V=F_I(B)-S_{p,L}(B)$ with $S_{p,L}(B)=F_L(B-p\rho)-F_L(B-(p-1)\rho)+F_L(B)$. Put $k=p-\rho$,
$L=kq+(p-1)(\rho-1)$, $B=L+q+p-1=(k+1)q+(p-1)\rho$. By the rule $L\notin S$ (index $p-1$) and
$L-1\in S$ (index $0$). Then $F_L(B-(p-1)\rho)=F_L((k+1)q)=-1$,
$F_L(B-p\rho)=F_L((k+1)q-\rho)=0$ (both use $p\rho<q$), and
$F_L(B)=-(B(L)-B(L-1))=1$: $S_{p,L}(B)=2$. Also $B-p\in S$ (index 1), and the window
$(B-p,B)$ contains numbers of every index in $\{0,2,3,\dots,p-1\}$, so for $3\le\rho$ one, $I$,
has index above $k+1$ and is not in $S$. Then $F_I(B)=B(I)-B(B-p)=-1$ and $V=-3$.

(±2) $J=p+1$, $T=2p$ ($F_J(2p)=-1$, $\chi(p-1)=1$), branch $L\le I$, $L=(p-2)q+p-1\notin S$, with
$(p-2)q+p-2\in S$. For $r\equiv2$ take $B=(p-1)q-2$, $I=g-1$; the four arguments
$B+(p+1)2$, $B+2p$, $B+2$, $B$ are $(p-1)q+2p$, $(p-1)q+2p-2$, $(p-1)q$, $(p-1)q-2$, with
$F_L$ equal to $0,1,-1,0$, so $S=-2$; and $F_{g-1}(B)=B(g-1)-B(B-p)=-1$ ($B-p\in S$ by the
rule). So $V=1+2=3$. For $r\equiv-2$ take $B=(p-1)q+2p$, $I=L+p$: the same four arguments
appear in reverse order, $S=2$, and $F_I(B)=-(B(I)-B((p-2)q+p))=1$ as $I\notin S$. So $V=-3$.

(N) $J=mp+1$, $T=(m+1)p$, step $-\rho$, $B=c=mp\rho$, $L$ the multiple of $p$ in $(a-p,a)$, $I$ the
multiple of $p$ in $(c-q-p,c-q)$, branch $L\le I$, as in the case $m=1$ of Theorem 4A.4l. The
arguments are $(i-1)\rho$, $i\le J$, so
$S=F_L(-\rho)-F_L(0)+\sum_{1\le l\le m}\bigl(F_L((lp-1)\rho)-F_L(lp\rho)\bigr)$; the terms
$-\rho$, $0$ and $l=m$ give $0-1-1-0$ exactly as there. A middle argument $y=j\rho$
($l<m$) has $y-q<L$, so it can be nonzero only if $y\in(L,L+p)$ and $y-p\notin S$. Since
$L+p\le a+p\le p\rho+p\le(p+1)\rho$, this needs $j\in\{p-1,p\}$; $p\rho-p\in S$, and
$(p-1)\rho\in(L,L+p)$ is excluded by the block condition. So $S=-2$, $F_I(c)=-1$, $V=3$. ∎

*Lean* ([SmallResidues.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SmallResidues.lean),
`Window.three_le_height_m`, standard axioms, primes free, $3\le p$) for (Q), (R) and (±2), with the
witnesses above. Formula (1) at $T=p+1$ is `Base.exists_coeff_Vp_lt` ($J=p+1$, branch $I<L$) and
`Base.exists_coeff_Vp_le` ($J=p$, branch $L\le I$); (±2) uses `Base.exists_coeff_Vm` at $m=1$. In
(R) the row $I$ is the element of the class of $(p-1)q$ in $[B-p,B)$, and the bound $I<g$ comes from
$(\rho-2)q\ge(p-1)\rho+p-1$, which holds as $q\ge(\rho+1)p-1$. Case (N), with the block condition
and $5\le p$, is `Window.three_le_height_n` ([ResiduesN.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/ResiduesN.lean)):
`Vm_n` is the witness $V_m=3$ above, at the least $m$, and `Tz_zero_of` kills the middle terms.

The witnesses were checked against formula (1) on the pairs used above (evidence). In (N) the
block condition fails, for example, when $(m-1)p\rho=q+1$, such as $(5,89)$ with $\rho=9$; that
case is open.

**What the counterexample on main shows.** The exact example $(5,19,7411,5595691)$ in
[a2-counterexample.md](a2-counterexample.md) has $q\equiv-1\pmod p$, $r\equiv1\pmod{pq}$:
precisely the case Theorems 4A.4g and 4A.4j leave out, and its family certificate gives
$A(pqrs)=2$ for $q\equiv-1\pmod p$, $r\equiv\pm1\pmod{pq}$ on $(5,19)$ and $(7,13)$. Running the
same exact family bound over every unit $\rho=r\bmod pq$ (evidence): bound 2 only at
$\rho=\pm1$ for $(5,19)$ and $(7,13)$, and at no $\rho$ for $(5,7)$ and $(5,11)$. This suggests
**A2′(a)**: in the family $u\equiv\pm1/w$, $w\equiv1\pmod{pq}$, $2\le w$, $\varphi(pq)w<r$, the
height is 2 exactly when $q\equiv-1\pmod p$ and $r\equiv\pm1\pmod{pq}$. The "if" half is
proved (**Lean**, `Window.height_eq_two`, §4A.5), and on $r\equiv\pm1\pmod{pq}$ both halves are
(**Lean**, `Window.height_le_two_iff`, $5\le p$, §4A.4). Proved so far for the "only if" half (paper):
the height is at least 3 for $r\equiv1$ when $q\not\equiv-1$ (Theorems 4A.4g, 4A.4j), for
$r\equiv-1$ outside one range of $q\bmod p$ (4A.4h, 4A.4i), on the windows (4A.4c, 4A.4d),
and for every $\rho$ except $\pm\rho$ with $2\le\rho<q$, $\rho\equiv q\pmod p$ or $\rho\le q\bmod p$ (4A.4k),
of which 4A.4l removes $+\rho$ for $\rho\equiv q$, $\rho\ge p$, and $-\rho$ for $\rho\equiv q$, $q<(p-1)\rho$.
Theorem 4A.4m removes most of the rest; for $q\equiv-1\pmod p$ with $p(p+1)<q$ only $\rho=\pm1$ and the
block exception of 4A.4m(N) remain.

So for each $p<q$ the classes $u\equiv\pm1/w$ of §4A.2 have height at least 3 whenever $r$ lies
in the window $r+q\equiv\delta\pmod{pq}$, $-(p-1)\le\delta\le p-2$ (all of it, except
$\delta=-(p-1)$ when $q\equiv1$ and $\delta=p-2$ when $q\equiv-1\pmod p$), with an explicit
three-term witness. **Correction.** Other residues can have height only two, as shown in the
[full calculation](a2-counterexample.md). Lemma 4A.4b gives a sufficient
test for a coefficient of magnitude at least three via
a finite statement about $\Phi_{pq}$ and $\psi_{pq}$ with no $r$ or $w$ in it: find $K\le g-2$,
$1\le e_0\le e_0+D\le g$ and $c$ with $3\le|V|$. Evidence: an exhaustive search over the
finite statement for $(p,q)=(5,7),(5,11)$ finds such a choice for every unit $\rho$, with
$K\in\{1,p\}$ for most $\rho$ (the mirror window $r\equiv q+\delta$ uses $K=p$) and $K\le q$
always; $\rho\equiv\pm1$ needs the deepest rows.

### 4A.5. The upper bound in A2′(a): a rectangle lemma for $\Phi_{pq}$ (Lean for the "if" half)

For $r\equiv\pm1\pmod{pq}$, formula (1) of [a2-counterexample.md](a2-counterexample.md) writes
every coefficient of the family $u\equiv1/w$ ($w\equiv1 \bmod pq$, $2\le w$, $\varphi(pq)w<r$) as
$F\cdot F-\chi\cdot S$ with $|F|,|\chi|\le1$ and $S=S_{J,L}(B)=\sum_{i\le J}b_iF_L(B+(J-i)\rho)$.
For $\rho=1$, $-S$ is the rectangle sum below; for $\rho=-1$ the symmetry $P_I(c)=P_{g-1-I}(-c)$
(proof of Theorem 4A.4h) turns $S$ into a rectangle sum with $L$ replaced by $g-1-L$. Put

$$
R_{J,L}(c)=\sum_{i\le J}\sum_{e\le L}b_ib_e\,\tilde\psi(c-i-e)=\sum_{i\le J}b_i\,P_L(c-i)
\qquad(-1\le J,L\le g,\ c\in\mathbb Z/n).
$$

So $|V|\le1+\max|R_{J,L}(c)|$, and the height-2 half of A2′(a) follows from:

**Rectangle lemma.** For primes $p<q$: $|R_{J,L}(c)|\le1$ for all $J,L,c$ if $q\equiv-1\pmod p$
(**Lean**, `Window.rect_le_one` in `Quinary/Rectangle.lean`, any prime $p$, all $J,L\ge0$). The
converse for $5\le p$ is a conjecture.

Evidence: exact over all $J,L,c$ for $(5,19),(7,13),(5,29),(7,41),(11,43),(13,103)$ (maximum 1)
and $(5,7),(5,11),(5,13),(7,29),(11,23)$ (maximum 2). The "only if" half is what the witnesses of
§4A.4 use.

**Reduction (paper).** Let $K=\max\{k:kq\le L\}$ and, for $k\le K$, let $\tau_k$ be the least
element of $S=p\mathbb N+q\mathbb N$ above $L$ in the class of $kq$ modulo $p$. Since
$(1-X^p)\sum_{t\in S,t\le L}X^t=\sum_{k\le K}(X^{kq}-X^{\tau_k})$ and
$\sum_{k\le K}X^{kq}(1-X^q)=1-X^{(K+1)q}$,

$$
\sum_{e\le L}b_eX^e\,\psi_n=-1+X^{(K+1)q}+(1-X^q)\Bigl(\sum_{k\le K}X^{\tau_k}-B(L)\,X^{L+1}\tfrac{1-X^p}{1-X}\Bigr).
$$

When $q\equiv-1\pmod p$ the class of $kq$ is $-k$, so the offsets $\tau_k-L-1\in[0,p-1]$ are
$K+1$ cyclically consecutive residues; if $B(L)=1$ the bracket is minus the complementary set,
again cyclically consecutive. So for $q\equiv-1$, with $O\subseteq[0,p-1]$ a cyclic interval of
residues and $\varepsilon=1-2B(L)$,

$$
R_{J,L}(c)=-\hat b(c)+\hat b\bigl(c-(K+1)q\bigr)+\varepsilon\sum_{o\in O}\Bigl(\hat b(c-L-1-o)-\hat b(c-L-1-q-o)\Bigr),
\qquad \hat b(x)=b_{x\bmod n}\,[x\bmod n\le J].
$$

**Proof of the "if" half (Lean, `Quinary/Rectangle.lean`).** Write $B(y)=[y\in S]$ ($0$ for
$y<0$), $g=\varphi(pq)$ and $q+1=Ap$.

1. *Reduction to $J+L<g$.* $R_{J,L}=0$ when $J\ge g$ or $L\ge g$, since $P_g=0$
   (`Rect_full`). The palindrome of $\Phi_{pq}$ and $\tilde\psi(z)=-\tilde\psi(q+p-1-z)$, used
   through $P_I(c)=P_{g-1-I}(-c)$ twice, give
   $R_{J,L}(c)=-R_{g-1-J,\,g-1-L}(-c-(q+p-1))$ (`Rect_symm`). If $J+L\ge g$ the new pair has
   $J'+L'\le g-2$.
2. *$P_L$ in closed form*, for any $p<q$ (`prefix_T`): $P_L(y)=-[y=0]+[y=m]+E(y-q)-E(y)$ for
   $0\le y<n$, with $m=(\lfloor L/q\rfloor+1)q$ and $E(a)=[L<a\le L+p]\,(B(L)-B(a-p))$.
   This is the display above with the bracket written as $(1-X)^{-1}$ times a polynomial
   supported on $(L,L+p]$.
3. *$E$ is one signed interval when $q\equiv-1$.* $B(y)=[Ar\le k]$ whenever $y+r=pk$, $r<p$
   (`Bv_explicit`). Write $L=jq+\kappa p+\lambda$ with $\kappa p+\lambda<q$, $\lambda<p$. Then
   $j\le p-2$, and reading $B$ on $(L-p,L]$ (`Bz_window`) gives
   $E(a)=[s_2\le a<s_1]-[s_1\le a<s_2]$ with $s_1=L+p-\lambda$ and
   $s_2=L+1+((j-\lambda)\bmod p)$ (`Ez_eq`).
4. *Eight values* (`rect_expand`). For $J+L<g$ nothing wraps mod $n$, and
   $\sum_{i\le J,\,u<i\le v}b_i=F(v)-F(u)$ with $F(y)=B(\min(y,J))$ ($0$ for $y<0$). So
   $$R=-F(c)+F(c-s_2-q)+F(c-1)-F(c-s_2)+F(c-s_1)-F(c-m-1)+F(c-m)-F(c-s_1-q).$$
   Here $F(y)=B(y)$ for $y\le J$ and $F(y)=B(J)$ above.
5. *The eight values of $B$.* The proof uses five facts about them.
   - (i) $B(y-d)\le B(y)$ for $d\in S$. This gives four relations within a residue class mod
     $p$, with differences $s_2-1=pN$, $s_2+q=p(N+A)$, $m+1-s_1=(A-\kappa-1)p$ and
     $s_1+q-m=(\kappa+1)p$. It gives four more along $-q$ and $-m$ steps.
   - (ii) For $c>L$, the expansion with $J=n-1$, where $R=0$, gives a linear identity among
     the eight values. For $c\le L$ only $F(c)$ and $F(c-1)$ are nonzero.
   - (iii) $B(y)-B(y-q)=1$ forces $p\mid y$, and $0<|s_2-s_1|<p$. So the two $q$-steps at
     $c-s_2$ and $c-s_1$ do not both rise.
   - (iv) If $c-s_2\le J<c-s_1$, then $c-1-J\in S$, because it is $pN-i$ with
     $Ai\le Aj\le N$. So $B(J)\le B(c-1)$.
   - (v) $s_1-jq=(\kappa+1)p$ is $q+1$ or at most $q+1-p$.

   A linear statement about eight $0/1$ values, the cut at $J$ and these facts (`rect_core`,
   checked by `omega`) bounds the sum by 1. Each fact is needed: a z3 run with any one of them
   dropped finds a countermodel (evidence).

The theorem holds for all $J,L\ge0$ and every prime $p<q$ with $q\equiv-1\pmod p$. The ranges
$-1\le J,L$ of the display (empty sums) are trivial.

**The "if" half of A2′(a) (Lean, `Quinary/HeightTwo.lean`).** For primes $3\le p<q<r<s$ with
$q\equiv-1\pmod p$, $r\equiv\pm1\pmod{pq}$, $w\ge2$, $w\equiv1\pmod{pq}$, $\varphi(pq)w<r$,
$pqr<s$ and $sw\equiv\pm1\pmod{pqr}$, every coefficient of $\Phi_{pqrs}$ is at most 2 in absolute
value and one is $\pm2$ (`Window.height_eq_two`). Steps:

1. *Every coefficient is a double sum* (`Base.coeff_eq_V`, any $r$ and $q$). With
   $wN\bmod pqr=Tr+B$ and $k=\lfloor N/s\rfloor$, the coefficient at $N$ is
   $\sum_{j,e}[\text{cut}]\,b_e\chi(T-j)\sum_d b_d\chi(\rho(j-d)+B-e)$, where $(j,e)$ stands for the
   index $i=jr+B-we$ of $\Phi_{pqr}$, $\chi=\tilde\psi$ and $\rho=r\bmod pq$. Proof: the class
   formula for $\Phi_{pqr\cdot s}$, the change of variable $u=N-si$ (so $i=w(N-u)$, as
   $sw\equiv1$), $\psi_{pqr}(tr+c)=b_c\psi_{pq}(t)$, the change $t=T-j$, and the class formula for
   $\Phi_{pq\cdot r}$ in each term ($wr\equiv r\bmod pqr$).
2. *Formula (1)* (`HeightTwo.V_formula`). Rows $j<J$ sum to $b_j\chi(T-j)F_{I}(B)$ by $F_g=0$;
   row $J$ gives the cut term. So $V=F_{J}(T)F_I(B)-\chi(T-J)S_{J,L}(B)$ if $L\le I$ and
   $V=F_{J-1}(T)F_I(B)-\chi(T-J)S_{J-1,L}(B+\rho)$ if $I<L$ (indices as in the note).
3. *The bound by hand* (`HeightTwo.V_le_two`): $|V|\le|F||F|+|\chi||S|\le2$ once
   $|F|,|S|\le1$. Here $F_L=R_{0,L}$, $S=\pm R$ for $\rho=1$, and for $\rho=-1$ the palindrome
   $b_d=b_{g-d}$ and $F_g=0$ give $S=-R_{g-J,L}$ (`G_abs_le_one`, `G_abs_le_neg_one`). The
   computer check of the note is not needed.
4. *The witness* (`Base.coeff_eq_two`, any $r$): the coefficient at $s((q-1)w+2)+1$ is $2$; only
   row $0$ with $1\le e\le q$ survives, and $P_q(q+2)-P_0(q+2)=-1-1$ by the closed form.
5. *$sw\equiv-1$*: Kaplan's reflection, both ways (`KaplanReflect.exists_coeff_reflect`).

Conversely (**Lean**, `Base.exists_coeff_eq`, any $r$ and $q$): every value of formula (1) with
$J\le g$, $1\le I\le g$, $L\le g$ ($L<I$ or $1\le J$) and any residues $B$, $T$ mod $pq$ is a
coefficient of $\Phi_{pqrs}$ (take $B=(I-1)w+\beta$, $k=Jr+B-Lw$ and $N=sk+y$ with
$wN\equiv Tr+B$). So the "only if" half of A2′(a) is a finite statement about $\Phi_{pq}$ and
$\psi_{pq}$: a choice with $|F\cdot F-\chi\cdot S|\ge3$ is at once a Lean proof of height at least 3.

### 4A.6. Ask F: a corner test for a pair of classes (paper)

Notation as in §4A.4: $m=pqr$, $g=\varphi(pq)$, $D=\varphi(m)$, $E=m-D$, $b_e=[X^e]\Phi_{pq}$,
$\chi=\tilde\psi$, $B(z)=[z\in p\mathbf N+q\mathbf N]$, $\tau=q\bmod p$. Write
$\psi(i)=[X^i](X^m-1)/\Phi_m$ (the `psi` of Lean), so $\psi(i)\in\{0,\pm1\}$ for $i\le E$, and
$a_m(k)=[X^k]\Phi_m$.

**Lemma 4A.6a (corner test).** Let $s<t$ be primes not dividing $m$ with $D<s$ and the spacing
hypothesis of `four_corners` (Quinary/Corner.lean). Take a row $k$ and columns $i,j\le E$ with
$\psi(i),\psi(j)\ne0$, put $c=a_m(k)$ and
$$\alpha=\psi(i)\,[X^{sk+i}]\Phi_{ms},\qquad \beta=\psi(j)\,[X^{tk+j}]\Phi_{mt}.$$
If $\Phi_{mst}$ is flat then $|\alpha-\beta|\le2$ and $|\alpha+\beta+c|\le2$.

*Proof.* With $x=\psi(i)$, $y=\psi(j)$ and $f$ the coefficients of $\Phi_{mst}$ at $N=kst+it+js$,
`four_corners` gives $f(N)-f(N-ms)=U=-xy\alpha$, $f(N)-f(N-mt)=V=-xy\beta$ and
$f(N-mt)-f(N-ms-mt)=U-W$ with $W=cxy$ (as $x^2=y^2=1$). So $f(N-ms)=f(N)-U$,
$f(N-mt)=f(N)-V$ and $f(N-ms-mt)=f(N)-U-V+W$. Flat gives $|U-V|\le2$ (second minus third) and
$|U+V-W|\le2$ (first minus fourth), and $|xy|=1$. ∎

Consequences, each for every $t$ with the spacing hypothesis: (i) $\alpha=2c\ne0$ in one parent
alone already contradicts flatness (no $\beta$ meets both bounds); (ii) so does a $\pm2$ in both
parents in the same row (equal signs: $|\alpha+\beta+c|\ge3$; opposite signs: $|\alpha-\beta|=4$);
(iii) if $\alpha=c\ne0$, flatness forces $\beta\in\{0,-c\}$ at every column $j$ of row $k$.
So a row where one parent has $\alpha=c$ and the other has some $\beta\notin\{0,-c\}$ (for example
$\alpha=\beta=c$, which gives $U+V-W=-3cxy$) excludes the pair $(s\bmod m,\,t\bmod m)$.

**Proposition 4A.6b (a row with $\alpha=c$ in the class $1/w$).** Let $3\le p<q<r$ be primes,
$w\equiv1\pmod{pq}$, $2\le w$, $gw<r$, and $s\equiv w^{-1}\pmod m$ a prime with $m<s$. For
$1\le b\le p-1$ with $b\ne p-\tau$ and $k=qw+b$:
$$[X^{sk}]\Phi_{ms}=1=-a_m(k),$$
so $\alpha=c=-1$ in row $k$, column $i=0$.

*Proof.* Formula (1) at column $z=0$: $wz+k=k<r$, so $T=0$ and $B=k$; then
$J=\lfloor(k-B+gw)/r\rfloor=0$, $I=\lfloor B/w\rfloor=q$ (as $b<w$) and
$L=\max(-1,\lfloor(B-k-1)/w\rfloor)=-1\le I$. So $V=F_0(0)F_q(k)-\chi(0)S_{0,-1}(k)=F_q(q+b)$,
since $F_0(0)=b_0\chi(0)=1$, $F_{-1}=0$ and $k\equiv q+b\pmod{pq}$ ($w\equiv1$). By Lemma 4A.4a,
$F_q(q+b)=S_q(q+b)-S_q(b)$. Here $q<q+b<q+p$ gives $S_q(q+b)=B(q)-B(q+b-p)=1-B(q+b-p)$, and
$1\le b<q$ gives $S_q(b)=0$. Below $q$ only multiples of $p$ lie in $p\mathbf N+q\mathbf N$, and
$p\mid q+b-p$ only for $b=p-\tau$; so $V=1$. For $k<r$, $a_m(k)=\chi(k)=\chi(q+b)=-1$ since
$q\le q+b<q+p$. Finally $\psi(0)=-1$. ∎

**Theorem 4A.6c (pairs inside the height-two family).** (Lean: `Window.not_flat_family_pair`.) Let $3\le p<q<r$ be primes with
$q\equiv-1\pmod p$ and $r\equiv\varepsilon\pmod{pq}$, $\varepsilon=\pm1$; $m=pqr$. Let $w,w'\ge2$
with $w\equiv w'\equiv1\pmod{pq}$ and $gw<r$, $gw'<r$, and let $m<s<t$ be primes with
$s\equiv\pm w^{-1}$ and $t\equiv\pm w'^{-1}\pmod m$ (any signs, $w=w'$ allowed) and the spacing
hypothesis $\mathrm{Spacing}(D,E,s,t)$ of `four_corners`. Then $\Phi_{mst}$ is not flat.

*Proof.* Put $n=pq$ and take the row $k=r-d$ with $d=n$ if $\varepsilon=1$ and $d=n-q-1$ if
$\varepsilon=-1$, and the column $i=p$ if $\varepsilon=1$, $i=q$ if $\varepsilon=-1$. We show that
in every class $\pm1/w$ of the family there is a column $i^*\in\{i,E-i\}$ with $\alpha=c$ in
row $k$; then Lemma 4A.6a with $\alpha=\beta=c\ne0$ gives $|\alpha+\beta+c|=3$.

*The row value.* $k<r$ and $k\equiv\varepsilon-d\pmod n$, so $c=a_m(k)=\chi(\varepsilon-d)$, which is
$\chi(1)=1$ for $\varepsilon=1$ and $\chi(q)=-1$ for $\varepsilon=-1$.

*The class $1/w$ at column $z=i$ (here $t=0$, $e=i$).* As $wr\equiv r\pmod m$, $wz+k=wi+r-d$,
and $d\le n<w\le wi<r+d$, so $T=1$ and $B=wi-d\equiv i-d\pmod n$. Then
$J=\lfloor(r+(g-i)w)/r\rfloor=1$ (as $gw<r$), $I=\lfloor(wi-d)/w\rfloor=i-1$ (as $1\le d\le w$) and
$L=\lfloor(wi-1)/w\rfloor=i-1$, so $L\le I$, and with $b_0=1$, $b_1=-1$ formula (1) reads
$$V=\chi(1)F_{i-1}(i-d)-\chi(0)F_{i-1}(i-d+\varepsilon)=F_{i-1}(i-d)-F_{i-1}(i-d+\varepsilon).$$
For $\varepsilon=1$, $i=p$, $d=n$: $b_e=0$ for $2\le e\le p-1$, so $F_{p-1}(v)=\chi(v)-\chi(v-1)$
and $V=(\chi(p)-\chi(p-1))-(\chi(p+1)-\chi(p))=-1$ (as $p+1<q$). With $\psi(p)=-b_p=-1$
($b_p=B(p)-B(p-1)=1$) this gives $\alpha=\psi(p)V=1=c$.
For $\varepsilon=-1$, $i=q$, $d=n-q-1$: $V=F_{q-1}(2q+1)-F_{q-1}(2q)$. By Lemma 4A.4a with
$L=q-1$, both arguments are at least $L+p$, so $F_{q-1}(v)=-S_{q-1}(v-q)$, and
$S_{q-1}(q+1)=B(q-1)-B(q+1-p)$, $S_{q-1}(q)=B(q-1)-B(q-p)$. Since $q\equiv-1\pmod p$,
$q+1-p$ is a multiple of $p$ and $q-p<q$ is not, so $V=B(q+1-p)-B(q-p)=1$. Here
$b_q=B(q)-B(q-1)=1$ ($q-1\equiv-2\not\equiv0$), so $\psi(q)=-1$ and $\alpha=-1=c$.

*The class $-1/w$.* By Kaplan's reflection (`KaplanReflect.coeff_reflect`), for $s'\equiv-s$,
$[X^{s'k+E-i}]\Phi_{ms'}=-[X^{sk+i}]\Phi_{ms}$, and $\psi(E-i)=-\psi(i)$ (`psi_coeff_mod_symm`).
So row $k$ of the class $-1/w$ has $\alpha=c$ at column $E-i\le E$. ∎

Checked against the direct coefficients (evidence): over $5\cdot19\cdot14249$ ($\varepsilon=-1$),
row $k=r-75$ has the same values $\alpha$ at the same columns in the classes $1/96$ and $1/191$,
with $\alpha=c=-1$ at column $19$, and the classes $-1/96$, $-1/191$ have $\alpha=c$ too; over
$5\cdot19\cdot7411$ ($\varepsilon=1$) row $r-95$, column $5$ has $\alpha=c=1$ in the class $1/96$.
In fact for $1\le d\le\min(w,w')$ the whole row $r-d$ is the same in all classes $1/w$ (the
computation above never uses $w$ beyond $d\le w$).

**Lean.** Quinary/FamilyPairs.lean proves Theorem 4A.6c for $3\le p$, standard axioms only.
`Base.coeff_corner` is formula (1) at $J=1$ in a row $r-d$, $1\le d\le w$:
$[X^{sk+i}]\Phi_{ms}=F_i(B+\rho)-F_i(B)$ with $B=wi-d$ (Lean $F$ has the opposite sign to the
paper's, so this is $V$ above). `Base.alpha_one` and `Base.alpha_neg_one` give the row values,
`class_corner` reflects them to the class $-1/w$ at column $E-i$, and `not_flat_family_pair`
puts both parents into `Corner.four_corners_flat`: the second inequality would read $|3c|\le2$.

**Theorem 4A.6d (a flat parent next to a height-two parent).** (Lean: `Window.not_flat_flat_parent`.) Same setting as Theorem 4A.6c
($q\equiv-1\pmod p$, $r\equiv\varepsilon\pmod{pq}$, $w\ge2$, $w\equiv1\pmod{pq}$, $gw<r$), and for
$\varepsilon=-1$ also $q\ne p+2$. Let $m<s<t$ be primes with the spacing hypothesis, one of them
$\equiv\pm1$ and the other $\equiv\pm w^{-1}\pmod m$ (any signs). Then $\Phi_{mst}$ is not flat.

*Proof.* Rows $k=r+\kappa$ with $0\le\kappa<r$; write $\kappa=Kw+b$ with $0\le b<w$ and
$x=\kappa\bmod n\equiv K+b$. Then $a_m(k)=\chi(k)-\chi(k-r)=\chi(\varepsilon+x)-\chi(x)$.

*The class $1/w$ at column $z=tr+e$ with $(e+K+1)w\le r$.* Here $wz+k=(t+1)r+we+\kappa$ with
$we+\kappa<r$, so $T=t+1$, $B=we+\kappa\equiv e+x$, $J=\lfloor(r+(g-e)w)/r\rfloor=1$,
$I=e+K$, $L=e-1\le I$, and formula (1) with $S_{1,L}(B)=F_L(B+\varepsilon)-F_L(B)$ gives
$$V=\bigl(\chi(T)-\chi(T-1)\bigr)F_{e+K}(B)-\chi(T-1)\bigl(F_{e-1}(B+\varepsilon)-F_{e-1}(B)\bigr).$$
Take $t=p-1$, so $\chi(t)=1$, $\chi(T)=\chi(p)=0$, and $\beta=\psi(z)V=-b_eV$.

*The class $1$ at column $e\le g$.* For $u=1$ the class formula reads
$[X^{sk+i}]\Phi_{ms}=-\sum_{j\le k}a_m(k-j)\tilde\psi(j+i)$ with $\tilde\psi$ the $m$-periodic
extension of $\psi$, and $\Phi_m\cdot\sum_j\tilde\psi(j)X^j=-1$; so for $k+i>0$ the coefficient is
$\sum_{j<i}\psi(j)a_m(k+i-j)$. At $i=e\le g$ (so $\psi(j)=-b_j$ for $j<e$, and $k+e-j<2r$)
this gives $\alpha=\psi(e)\cdot(\ldots)=b_e\bigl(F_{e-1}(x+e+\varepsilon)-F_{e-1}(x+e)\bigr)$.

*$\varepsilon=1$.* Take $K=p-1$, $b=q+p-1$, so $x=q+2p-2$ and $k=r+(p-1)w+q+p-1$; take
$e=g-p$. Then $c=\chi(q+2p-1)-\chi(q+2p-2)=0$, and $e+K=g-1$, $B\equiv g+q+p-2$. Using
$F_{g-1}(v)=-\chi(v-g)$ (as $F_g=0$, $b_g=1$), the symmetry $F_I(v)=F_{g-1-I}(-v)$ with
$-g\equiv p+q-1$, and $F_p(v)=\chi(v)-\chi(v-1)+\chi(v-p)$ ($b_e=0$ for $2\le e<p$, $b_p=1$):
$F_{g-1}(B)=-\chi(q+p-2)=1$, $F_{g-p-1}(B+1)=F_p(0)=1$, $F_{g-p-1}(B)=F_p(1)=0$. So
$V=-1-(1-0)=-2$ and, with $b_{g-p}=b_p=1$, $\beta=2$. In the class $1$ at the same column
$e=g-p$: $\alpha=F_p(0)-F_p(1)=1$. So $|\alpha+\beta+c|=3$.

*$\varepsilon=-1$.* Take $K=p$, $b=2$, so $x=p+2$ and $k=r+pw+2$; take $e=g-q-2$. Then
$c=\chi(p+1)-\chi(p+2)=0$ (as $p+2<q$), $e+K=g-(q-p+2)$, $B\equiv g-q+p$, and by the symmetry
$F_{e+K}(B)=F_{q-p+1}(2q-1)$, $F_{e-1}(B)=F_{q+2}(2q-1)$, $F_{e-1}(B-1)=F_{q+2}(2q)$. By
Lemma 4A.4a (with $q\equiv-1\pmod p$ and $p+3\le q$): $F_{q-p+1}(2q-1)=-(B(q-p+1)-B(q-p-1))=-1$,
$F_{q+2}(2q-1)=0$ and $F_{q+2}(2q)=-1$. So $V=-(-1)-(-1)+0=2$; here
$b_{g-q-2}=b_{q+2}=B(q+2)-B(q+1)=-1$, so $\beta=2$. In the class $1$ at column $e=g-q-2$:
$\alpha=-\bigl(F_{q+2}(2q)-F_{q+2}(2q-1)\bigr)=1$. So $|\alpha+\beta+c|=3$.

In both cases the column of the class $1/w$ satisfies $(e+K+1)w\le gw<r$ and $b<w$, and both
columns are at most $E$. The signs $-1$ and $-1/w$ follow from Kaplan's reflection as in
Theorem 4A.6c (column $E-i$, same row, same $\alpha$). ∎

Checked against the direct coefficients (evidence): over $5\cdot19\cdot7411$ ($\varepsilon=1$), row
$r+407$ has $\beta=2$ at column $4r+67$ in the class $1/96$ and $\alpha=1$ at column $67$ in the
class $1$, with $c=0$; over $5\cdot19\cdot14249$ ($\varepsilon=-1$), row $r+482$ has $\beta=2$ at
$4r+51$ in the class $1/96$ and $\alpha=1$ at $51$ in the class $1$.

**Lean.** Quinary/FlatParent.lean proves Theorem 4A.6d for $3\le p$, standard axioms only.
`Base.coeff_upper` is formula (1) at $J=1$ in a row $r+\kappa$ just above $r$, `short_sum_F`
writes the class-$1$ coefficient (`coeff_mod_one`) as $F_e(\kappa+e+\rho)-F_e(\kappa+e)$, and
`Base.upper_one`, `Base.upper_neg_one` compute $\beta=2$, $\alpha=1$ and $c=0$ in the rows above.
The signs $-1$ and $-1/w$ come by reflection, and `corner_test` (Lemma 4A.6a in Lean) gives the
contradiction $|\alpha+\beta+c|=3\le2$.

**Theorem 4A.6e (opposite signs without spacing).** (Lean: `Window.not_flat_family_shift`.) Setting of Theorem 4A.6c, with
$i_0=p$ if $r\equiv1$ and $i_0=q$ if $r\equiv-1\pmod{pq}$. Let $2DE<s<t$ be primes, one
$\equiv w^{-1}$ and the other $\equiv-w'^{-1}\pmod m$. If $s,t$ satisfy the spacing hypothesis,
or the primitive relation $ls-dt=\delta$ of Lemma lem:direction (notes/quinary-not-flat) has
$d>i_0$, then $\Phi_{mst}$ is not flat. If $t>ms$, the same holds for two classes of the same
sign, $w^{-1},w'^{-1}$ or $-w^{-1},-w'^{-1}$.

*Proof.* Use the corner inequality eq:corner of notes/quinary-not-flat at
$n=kst+it+js+b$ with the row $k$ of Theorem 4A.6c. The class $w^{-1}$ has $\alpha=c$ at column
$i_0$, and the class $-w'^{-1}$ at column $E-i_0$ (Kaplan's reflection). Without a relation
only $z=0$ contributes, and Theorem 4A.6c applies (the factor $a_b=\pm1$ multiplies $U$, $V$ and $W$
alike). With the relation, the term $z$ sits at $I_z=i-zd$, $J_z=j+zl$, $C_z=b-z\delta$, and every
term has a factor $a_{C_z}$, $a=\Phi_m$, which is $0$ outside $[0,D]$.

*The offset (Joris's endpoint observation).* Take $b\in\{0,D\}$; then $a_b=1$. With $b=0$
the terms with $z\delta>0$ have $C_z<0$, and with $b=D$ the terms with $z\delta<0$ have $C_z>D$.
So for either sign of $\delta$ one choice of $b$ removes all $z\ge1$, and the other removes all
$z\le-1$.

*The columns.* If $s$ is the class with the low column ($i=i_0$, $j=E-i_0$), keep $z\ge1$: then
$I_z=i_0-zd<0$ (as $d>i_0$) and $J_z=E-i_0+zl>E$ (as $l\ge d>i_0$), so $h_{I_z}=h_{J_z}=0$. Each term
of $U$ has the factor $h_{J_z}$, each term of $V$ the factor $h_{I_z}$, and each term of $W$ both.
So only $z=0$ is left. If $s$ has the high column ($i=E-i_0$, $j=i_0$), keep $z\le-1$, which
gives $I_z>E$ and $J_z<0$ in the same way. In both cases $U$, $V$, $W$ are $a_b$ times their
values of Theorem 4A.6c, and $|U+V-W|=3$.

*Same signs, $t>ms$.* Kaplan's reflection over the base $ms$ (`KaplanReflect.coeff_reflect` with
$m$ replaced by $ms$): for primes $t,t'>ms$ with $t+t'\equiv0\pmod{ms}$, the coefficients of
$\Phi_{mst}$ and $\Phi_{mst'}$ agree up to sign, so the two are flat together. By Dirichlet
such a prime $t'>t$ exists, and $t'\equiv-t\pmod m$ has the opposite sign. From $dt\equiv-\delta$
we get $dt'\equiv\delta\pmod s$, so $(s,t')$ has the relation with the same $d$ (and $-\delta$), or
none if $(s,t)$ has none. ∎

**Theorem 4A.6f (opposite signs without spacing, every step d ≥ 2).** (Lean: `Window.not_flat_family_col_one`, `Window.not_flat_family_primitive`.) This sharpens
Theorem 4A.6e; the witness is by Ada (Café Galois, line 613). Put $n=pq$, $v=n-p+2$, $K=1$ if
$r\equiv1$, $K=q$ if $r\equiv-1\pmod n$, and take the row $k=Kr-v$. Then $c=a_m(k)=\varepsilon$, and
every class $w^{-1}$ of the family has $\alpha=c$ at column $1$. So every class $-w^{-1}$ has
$\alpha=c$ at column $E-1$ (Kaplan's reflection). The proof of Theorem 4A.6e, run with $i_0=1$,
then gives: for $2DE<s<t$, one class $\equiv w^{-1}$ and the other $\equiv-w'^{-1}$, $\Phi_{mst}$
is not flat unless the primitive relation has $d=1$. Same signs too when $t>ms$.

*Check for $r\equiv1$ (paper).* Here $k=r-v<r$ and $k\equiv1-v\equiv p-1\pmod n$, so
$c=\chi(p-1)=1$. At column $z=1$: $w+k=r+(w-v)$ with $0<w-v<r$, so $T=1$ and $B=w-v\equiv p-1$.
Then $J=\lfloor(r+(g-1)w)/r\rfloor=1$, $I=\lfloor B/w\rfloor=0$ and $L=\lfloor(w-1)/w\rfloor=0$. So
$V=F_1(1)F_0(B)-\chi(0)\bigl(F_0(B+1)-F_0(B)\bigr)=0-(\chi(p)-\chi(p-1))=1$, and $\alpha=\psi(1)V=1$.
*For $r\equiv-1$*, Ada's computation gives the same through formula (1) with $T=J=q$ and
$I=L=0$, using $q\equiv-1\pmod p$. It is checked against the direct coefficient over
$5\cdot19\cdot14249$: row $19r-92$, column $1$, classes $1/96$ and $1/191$, with $\alpha=c=-1$
(evidence).

**Second reading of the step-one draft for $d=1$ ($5\le p$; W1, paper).** Verdict: it holds.
No gap was found. What was checked, and how:
- *The corner expressions (1)*, including why only multiples of the primitive relation occur.
- *The short offsets* $2\le e<p$ ($u=p-e$) and $e=q$ ($u=q$). Here $u\ge e$ is allowed, because
  the positive $z$ meet $h_{1+z}=0$ and $P_{1+z}=0$ for $2\le1+z\le p-2$.
- *The two-block reduction* to $e=1$ and $pq\mid e<r$. The support of $F_K$ modulo $pq$ lies in
  $\{0\}\cup[K+1,K+C]$, from the truncated product with $(1-X^{pq})/\Phi_{pq}$. Two runs of $p$ with
  starts $q$ apart do not fit in it.
- *Formula (2)*, derived again from the class formula with $\psi_m(Rr+x)=-\chi(R)b_x$ and $Wr\equiv r$.
- *The row cutoffs of (3).* Blocks before $R$ wrap past $k$, blocks after $R$ start above $k$, and
  only $d=g$ can produce the tail term, since $gW<r$ and $pq<W$.
- *The values (4)*, recomputed for $C_{K_0,+}$ and $C_{q,\pm}$ from
  $(1-X^q)(1-X^{q+1})$ and the mirror $C_{K,-}(y)=-C_{K,+}(p+q-1-y)$.
- *$P_1=Q_1=c$ in row $k_0$*, recomputed.
- *Condition (5)*: at $u=0$ only the term $Q_{1-\ell}$ survives.
- *The identity (9)* for $\varepsilon=1$. The $F$ terms cancel for $I\in\{-1,0\}\cup[1,p-2]$, and
  $G_{q,L}(1)+G_{q,L}(q+1)=[L\ge1]$.
- *The final elimination after (12).* Since $(2p+q-3)g<(pq-2)g<\ell$, the step forces $\beta''=0$
  and $A'=B(\beta'-1)$, which puts a nonzero $b_{\beta'}$ in the gap $2\le\beta'\le p-1$.
The tables in (3), (10) and (11) were checked by spot derivations and by the
[finite checks](check_step_one.py). The checks pass for $(5,19)$, $(7,13)$, $(7,41)$ and $(11,43)$, both signs of
$r$ (evidence). The last section of the draft, the divisor claim for one flat parent, was not
part of this reading.

*The step $d=1$.* Audited (paper): Ada's café lines 614 and 615 (offset mechanism). Take the
columns $(1,E-1)$, $e=|\delta|$, and the offset $b=D-u$ for $\delta>0$ (or $b=u$ for $\delta<0$), with
$0\le u<e$ and $a_u\ne0$; then $a_b=a_u$ by the palindrome. The terms $z\le-1$ (resp. $z\ge1$) have
$C_z$ outside $[0,D]$. Among the others, $|z|\ge2$ gives $I_z<0$ and $J_z>E$, and $|z|=1$ leaves only
one $V$ term (when $l\ge2$), of weight $a_{u+e}$. So a flat $\Phi_{mst}$ with $d=1$ needs
$a_{u+e}\ne0$ (and $u+e\le D$) for every $u<e$ with $a_u\ne0$. Since $a_N=\chi(N)$ for $N<r$, this
excludes $p/2<e<p$ ($u=p-e$, $a_p=0$), and for $e\ge p$ it asks for $p$ nonzero coefficients
$a_e,\dots,a_{e+p-1}$ in a row. Ada's run lemma (line 615, claim, her check on $(5,19)$ and
$(7,13)$) says such a run lies in row $0$ and starts at $e\equiv0$ or $q\pmod{pq}$. The value $u=q$
kills $e\equiv q$ with $q<e<r-q$. Left for $d=1$: $e<p/2$, $e=q$, and $pq\mid e<r$ (the last two
need the run lemma).

**Lean (Theorems 4A.6e, 4A.6f).** Quinary/CornerShift.lean and Quinary/PairsShift.lean, standard
axioms only, $3\le p$. `CornerShift.coeff_one_shift` and `coeff_four_shift` are the corner
identities at $n=kst+it+js+b$ with every term of the products: if all terms but the intended
one have a zero factor $\psi_m(\cdot)a_m(\cdot)$, then $U=-a_b\psi(j)B_s(ks+i)$ and
$W=a_ka_b\psi(i)\psi(j)$ (no spacing hypothesis). `rel_cases` is Lemma lem:direction in the form
used: for $s>2DE$ every relation $xs-yt=e$ with $|y|\le E$, $|e|\le D$ is trivial or has
$i_0<y\le x$ with one fixed sign of $e$, or $x\le y<-i_0$ with the other sign, where the
hypothesis `Spacing D i₀ s t` (no $|dt-cs|\le D$ with $1\le d\le i_0$) replaces "the primitive
relation has $d>i_0$" (`spacing_of_primitive` gives one from the other). `exists_good` picks the
offset $b\in\{0,D\}$, and `corner_flat_shift` is the corner inequality for columns with
$i\le i_0$, $E\le j+i_0$ (low) or $j\le i_0$, $E\le i+i_0$ (high). In PairsShift.lean,
`Base.col_one_pos` and `Base.col_one_neg` are Ada's witness ($r\equiv-1$: `coeff_eq_V` and
`V_formula` with $J=q$, $I=L=0$; the $G$ term is $-(B(q)-B(q-p))=-1$ and
$a_m(qr-v)=-(B(q+1-p)-B(q-1))=-1$ by the class formula), `not_flat_of_row` the
opposite-sign theorem for any such row, `not_flat_of_row_same` the equal signs for $t>ms$
(`KaplanReflect.not_flat_reflect` over the base $ms$, Dirichlet, `spacing_neg`), and
`not_flat_family_shift`, `not_flat_family_col_one`, `not_flat_family_primitive` the two
theorems. Ada's run lemma for $d=1$ is not formalized.

**Proposition 4A.6g (near multiples: $t\equiv\pm e\pmod s$, all primes free).** (Lean: `Window.coeff_near_plus`, `Window.coeff_near_minus`, `Window.not_flat_near`.) Let $m\ge2$ be squarefree,
$D=\varphi(m)$, $a=\Phi_m$, and let $g_i=[Y^i]\,1/\Phi_m(Y)$ (so $g_i=h_{i\bmod m}$ with
$h=(1-X^m)/\Phi_m$, and $g_0=1$, $g_1=-a_1$). Let $s,t$ be primes not dividing $m$, with $D<s<t$
and $t=ls+\varepsilon e$, $\varepsilon=\pm1$, $0<e<s$. Then for $0\le x<s$ with $x-\varepsilon e<s$,
$$[X^{ls+x}]\Phi_{mst}=g_l\,a_x+g_1\,a_{x-\varepsilon e}\qquad(a_y=0\text{ outside }[0,D]).$$
For $\varepsilon=-1$ this needs $x+e<s$. If $x+e\ge s$, a third term $g_1^2\,a_{x+e-s}$ appears ($i=j=1$,
$b=x+e-s$). For example, $[X^{14}]\Phi_{3\cdot5\cdot7}=1$ with $s=5$, $t=2\cdot5-3$ and $x=4$, while the two-term
formula gives $0$. The consequences below use $x=0$ and $e<s$, so they are not affected.

*Proof.* $\Phi_{mst}(X)=\Phi_{ms}(X^t)/\Phi_{ms}(X)=\Phi_m(X^{st})\Phi_m(X)/(\Phi_m(X^s)\Phi_m(X^t))$,
and $\Phi_m(X^{st})\equiv1$ below $X^{st}$. So below $st$ the coefficient at $N$ is
$\sum a_b\,g_i\,g_j$ over $b+is+jt=N$, $0\le b\le D$. At $N=ls+x<st$: $j\ge2$ is too large; $j=1$
forces $b=x-\varepsilon e-is$, so $i=0$ (and $i\ge1$ would need $x-\varepsilon e\ge s$); $j=0$ forces $i=l$, $b=x$ (as $i\le l-1$ would need $b\ge s>D$). ∎ If $\varepsilon=-1$ and $x+e\ge s$, a third term $g_1^2a_{x+e-s}$ appears (correction by the Lean thread, which formalized the ±2 consequences at $x=0$ as `Window.not_flat_near`, PR 124).

For $m=pqr$: $a_1=1$, $g_1=-1$, and $a_y=\chi(y)$ for $y<r$, which is $1$ on $[0,p)$ and $-1$ on $[q,q+p)$.
- If $g_l=-1$ and $1\le e\le p-1$: at $x=e$ ($\varepsilon=1$) or $x=0$ ($\varepsilon=-1$) the coefficient is $-2$.
  This holds with no condition on the classes, and $l=1$ is the Lean "close primes" entry.
- If $g_l=1$ and $e=q$: at $x=q$ ($\varepsilon=1$) or $x=0$ ($\varepsilon=-1$) the coefficient is $\mp2$.
- For $e<p$ and $g_l=1$ this window gives nothing. A flat $\Phi_{pqr}$ seems to have opposite signs only at
  distances at least $p$ (evidence on six bases).

Checked against $\Phi_{105\cdot101\cdot t}$ for primes $t=101l\pm e$ with $l<60$ and $e\in\{1,2,5\}$ (evidence).
**Lean.** Quinary/NearMultiple.lean, standard axioms only. It uses the class formula of $\Phi_{ms\cdot t}$ at
$N=t\cdot k+c$ with $k\le1$, and $\psi_{ms}((Ls+x)\bmod ms)=\psi_m(L\bmod m)\,a_m(x)$ for $\varphi(m)<s$. Here
$g_i=-\psi_m(i\bmod m)$ and $g_1=-\psi_m(1)=-a_m(1)$. `coeff_near_plus` and `coeff_near_minus` are the identity,
for any $m\ge2$. `not_flat_near` gives the coefficient $\pm2$ for $m=pqr$, $3\le p$, in both cases above.

So for the step $d=1$ of Theorem 4A.6f ($t=ls-\delta$), a flat $\Phi_{mst}$ needs: $g_l\ne-1$ if
$|\delta|<p/2$; $g_l\ne1$ if $|\delta|=q$.

**Theorem 4A.6h (a flat parent next to a height-two parent, without spacing).** (Lean: `Window.not_flat_flat_shift`, `Window.not_flat_flat_primitive`.) Setting of
Theorem 4A.6d ($3\le p<q<r$ primes, $q\equiv-1\pmod p$, $r\equiv\varepsilon=\pm1\pmod{pq}$, $w\ge2$,
$w\equiv1\pmod{pq}$, $gw<r$), now with $(p,q)=(3,5)$ allowed for $\varepsilon=-1$. Let $2DE<s<t$ be
primes, one $\equiv\pm1$ and the other $\equiv\mp w^{-1}\pmod m$. If $s,t$ have no relation
$|dt-cs|\le D$ with $1\le d\le p$ (for instance, the primitive relation of Lemma lem:direction
has $d>p$), then $\Phi_{mst}$ is not flat. The same holds for equal signs ($\pm1$ with $\pm w^{-1}$)
when $t>ms$.

*Proof.* The witness sits at the columns $p$ and $E-p$, so the proof of Theorem 4A.6e applies with
$i_0=p$: the corner inequality eq:corner at $n=kst+it+js+b$ with all relation terms, the offset
$b\in\{0,D\}$, and the class of sign $+$ at the low column $p$, the class of sign $-$ at $E-p$. Here
$\chi$ is $1$ on $[0,p)$ and $-1$ on $[q,q+p)$ mod $n=pq$, $b_0=1$, $b_1=-1$, $b_e=0$ for $2\le e<p$,
$b_p=1$, and $\psi_m(j)=-b_j$ for $j<r$, so $\psi_m(p)=-1$. We find a row $k$ with $a_m(k)=0$, $\alpha=1$
in the class $1$ at column $p$, and $\beta=2$ in every class $1/w$ at column $p$. Then
$|\alpha+\beta+a_m(k)|=3$. By Kaplan's reflection, the classes $-1$ and $-1/w$ have the same values at
column $E-p$, and the factor $\psi(i)\psi(j)$ of the corner term is unchanged when both columns are
reflected.

*Row values.* For $k=Kr+c$ with $0\le c<r$, the class formula of $\Phi_{pq\cdot r}$ gives
$a_m(k)=\sum_{j\le K}b_j\,\chi(\rho(K-j)+c)$. The class $1$ at column $p$ is the short sum
$\sum_{j<p}\psi_m(j)a_m(k+p-j)=a_m(k+p-1)-a_m(k+p)$, and $\alpha=\psi_m(p)$ times it.

*$\varepsilon=1$: $k=pr-pw+1=(p-1)r+c$, $c=r-pw+1\equiv2-p$.* Only $b_0$, $b_1$ occur, so
$a_m((p-1)r+c')=\chi(c'+p-1)-\chi(c'+p-2)$. That gives $a_m(k)=\chi(1)-\chi(0)=0$,
$a_m(k+p)=\chi(p+1)-\chi(p)=0$ (as $p+1<q$), and $a_m(k+p-1)=\chi(p)-\chi(p-1)=-1$, so $\alpha=1$.
In the class $1/w$ at column $z=p$, $wz+k=pr+1$, so $T=p$ and $B=1$. Then
$J=\lfloor(pr+(g-p)w)/r\rfloor=p$, $I=0$, and $L=\lceil pw/w\rceil=p>I$. Formula (1) in the branch $I<L$
reads $V=F_J(T)F_1(B)-\chi(T-J)G_{J,L}(B+\rho)$. With $F_p(x)=\chi(x)-\chi(x-1)$ this is
$V=F_p(p)\chi(1)-\chi(0)\bigl(F_p(p+1)-F_p(p)\bigr)=(-1)(1)-(0-(-1))=-2$, so $\beta=\psi_m(p)V=2$.

*$\varepsilon=-1$: $k=qr-pw+p-1=(q-1)r+c$, $c=r-pw+p-1\equiv-2$.* Now
$a_m((q-1)r+c')=\sum_{j<q}b_j\chi(j-q+1+c')$, with $b_j=[p\mid j]-[p\mid j-1]$ for $j<q$. For
$a_m(k)$ the arguments $j-q-1$ lie in $[n-q-1,n-2]$ mod $n$, where $\chi=0$. For $a_m(k+p)$, $\chi=1$
exactly for $j\ge q-p+1$, so $a_m(k+p)=\sum_{q-p<j<q}b_j=B(q-1)-B(q-p)=0$. For $a_m(k+p-1)$, $\chi=1$
for $j\ge q-p+2$, so $a_m(k+p-1)=B(q-1)-B(q+1-p)=-1$, as $q+1\equiv0\pmod p$. So $\alpha=1$. In the class
$1/w$ at $z=p$: $wz+k=qr+p-1$, so $T=q$, $B=p-1$, $J=q$, $I=0$ and $L=p$. Then $F_q(q)=-1$: only $e=0$
($\chi(q)=-1$) and $q-p<e<q$ ($\chi(q-e)=1$, with $\sum b_e=0$) contribute. And
$G_{q,p}(p-2)=\sum_{d<q}b_d\bigl(\chi(d-q+p-1)-\chi(d-q+p-2)\bigr)=a_m(k+p)-a_m(k+p-1)=1$.
So $V=F_q(q)\chi(p-1)-\chi(0)G_{q,p}(p-2)=-1-1=-2$, and $\beta=2$.

*Equal signs, $t>ms$.* Use reflection over the base $ms$ and Dirichlet, as in Theorem 4A.6e. ∎

Checked against the direct coefficients (evidence): over $3\cdot5\cdot151$, $3\cdot5\cdot149$,
$3\cdot11\cdot727$, $3\cdot11\cdot659$, $5\cdot19\cdot7411$ and $5\cdot19\cdot14249$, the row above
has $a_m(k)=0$, the class $1$ the value $-1$ at column $p$, and the class $-1/w$ the value $2$ at
column $E-p$. In each case these give $|{\cdot}|=3$ in the corner inequality. A scan over all
columns $i\le i_0$ and $j\ge E-i_0$ finds no witness with $i_0<p$ for any of the four sign pairs. For
$\varepsilon=1$ the row $(p+1)r-pw+p-1$ also excludes equal signs at $i_0=p$; for $\varepsilon=-1$ equal
signs need $i_0=2p$.

**Lean (Theorem 4A.6h).** Quinary/FlatShift.lean, standard axioms only, $3\le p$.
`row_shift_pos` and `row_shift_neg` give the row values ($a_m(k)=0$, $\alpha=1$; `apqr_row_p`,
`apqr_row_q` are the class formula, `short_sum_p` is the class-$1$ short sum). `Base.coeff_col_p`
is formula (1) at column $p$ with $J=T$, $I=0$, $L=p$. `Base.beta_shift_pos` and
`Base.beta_shift_neg` give $\beta=2$. `not_flat_of_flat_row` puts these into
`CornerShift.corner_flat_shift`, and `not_flat_of_flat_row_same` handles equal signs for $t>ms$.

**Theorem 4A.6i (a flat parent with relations of small step).** (Lean: `Window.not_flat_flat_rel`; corner inequality `CornerShift.corner_flat_good`.)
Setting of Theorem 4A.6h, opposite signs. Suppose no relation $xs-yt=e$ with $1\le y\le E$ and
$|e|\le D$ has $x$ or $y$ equal to $p-1$ or $p$. Then $\Phi_{mst}$ is not flat. By Lemma
lem:direction the relations are the multiples $z(l,d,\delta)$ of the primitive one with $z|\delta|\le D$. So
the hypothesis says that no such $z\ge1$ has $zd\in\{p-1,p\}$ or $zl\in\{p-1,p\}$. It holds whenever
$d>p$ (Theorem 4A.6h). It also holds for every step $d\le p$ outside the following cases: $zd$ or $zl$
equals $p-1$ or $p$ with $z|\delta|\le D$. For example, it holds for $d=1$ when $D/2<|\delta|$ and
$l\notin\{p-1,p\}$, and for $p=5$, $d=3$ and $l\ge6$.

*Proof.* Use the witness and the offset of Theorem 4A.6h. For $3\le p$ the base $\Phi_{pq}$ has
$b_n=0$ for $2\le n\le p-1$, so $\psi_m(n)=-b_n=0$ there, and by symmetry
$\psi_m(E-n)=-\psi_m(n)=0$ too. Take the low columns $(p,E-p)$. After the offset, a surviving
relation has $x\le y<0$. Its terms in $V$ carry $\psi_m(p+y)$, and its terms in $U$ and $W$ carry
$\psi_m(E-p-x)$. With $Y=-y$ and $X=-x$, these factors are $\psi_m(p-Y)$ and $\psi_m(E-p+X)$. Each is
$0$ unless $Y$ or $X$ is $p-1$ or $p$: an index $p-Y<0$ or $E-p+X>E$ gives no term, and the others hit
the zeros above. The high columns $(E-p,p)$ work the same way with $0<y\le x$. So every relation term
vanishes, and the corner identities give the values of Theorem 4A.6h: $|\alpha+\beta|=3$. ∎

The relation terms are not removed by their columns here; they are killed by the zeros of $\psi_m$.
That is the only change from Theorem 4A.6e, and Lean states it as `CornerShift.GoodZ`. Equal signs
with $t>ms$ do not follow this way. The reflection $t\mapsto t'\equiv-t\pmod{ms}$ keeps the steps $y$
but changes the $x$ of the relations, and the hypothesis constrains $x$.

**Lean (Theorem 4A.6i).** Quinary/CornerRel.lean has `corner_flat_good`, the corner inequality
for an offset whose relation terms meet zeros of $\psi_m$. Quinary/FlatRel.lean has
`psi_zero_low` and `psi_zero_high`, the offsets `good_low` and `good_high` (from `rel_cases` with
$i_0=0$), and `not_flat_flat_rel`. Standard axioms only.

Left after 4A.6i for flat parents: the relations with some multiple $zd$ or $zl$ in $\{p-1,p\}$
($z|\delta|\le D$). Their terms survive with $\psi_m(1)=1$ or $\psi_m(0)=-1$ and bring coefficients of the
other parent at shifted rows.

**Proposition 4A.6j (equal signs below $ms$: long relations).** (Lean: `Window.not_flat_family_equal`,
`Window.not_flat_family_equal_long`; corner `CornerShift.corner_flat_good`, rows `Base.col_one_pos`, `Base.col_one_neg`.) Setting of Theorem
4A.6f: $2DE<s<t$ primes, both $\equiv w^{-1},w'^{-1}$ or both $\equiv-w^{-1},-w'^{-1}\pmod m$,
with the primitive relation $ls-dt=\delta$ of Lemma lem:direction, $d\ge2$. Suppose
$\psi_m(1+zl)=0$ for every $z\ge1$ with $z|\delta|\le D$ (this includes every $z$ with $1+zl>E$).
Then $\Phi_{mst}$ is not flat. In particular this holds when $l\ge E$, so whenever $(E+1)s+D<t$.

*Proof.* Take Ada's row $k=Kr-v$ of Theorem 4A.6f, where $c=a_m(k)=\varepsilon$, and both classes
$w^{-1},w'^{-1}$ have $\alpha=\beta=c$ at column $1$. Use the corner at the columns $(i,j)=(1,1)$.
The relation terms are the multiples $z(l,d,\delta)$, $z\ne0$, $z|\delta|\le D$. The term $z$ meets
$\psi_m$ at $I_z=1-zd$ (its $V$ part) and at $J_z=1+zl$ (its $U$ part); its $W$ part meets both.
Choose the offset $b\in\{0,D\}$ (so $a_b=1$) that removes the terms $z\le-1$ (Theorem 4A.6e). For
$z\ge1$ we have $I_z\le1-d<0$, so $\psi_m(I_z)=0$, and $\psi_m(J_z)=0$ by hypothesis. So every
relation term meets zeros of $\psi_m$ at both places, which is `GoodZ`, and the corner inequality
holds with the values of $z=0$: $|\alpha+\beta+c|=|3c|=3$, a contradiction. For two negative
classes use the columns $(E-1,E-1)$, where both have $\alpha=\beta=c$ (Kaplan's reflection), and
remove the terms $z\ge1$ instead: then $I_z=E-1+|z|d>E$ and $J_z=E-1-|z|l$, and
$\psi_m(E-1-|z|l)=-\psi_m(1+|z|l)=0$ by the antisymmetry $\psi_m(E-x)=-\psi_m(x)$. If $l\ge E$ then
$1+zl>E$ for all $z\ge1$. Finally $ls=dt+\delta\ge t-D$, so $(E+1)s+D<t$ gives $l>E$. ∎

So equal signs are settled for $(E+1)s+D<t$ instead of $ms<t$, a gain of the factor $m/E$, which
is more than $p/3$ (as $E/m<1/p+1/q+1/r$). For short relations, $l<E$, only the values $z$ with $1+zl\le E$ and
$\psi_m(1+zl)\ne0$ survive. Since $\psi_m(Rr+x)=-\chi(R)b_x$ for $x\le g$ and $\psi_m$ vanishes on
$g<x<r$, a surviving $1+zl=Rr+x$ needs $R\bmod pq\in[0,p)\cup[q,q+p)$, $x\le g$ and $b_x\ne0$. When
$D/2<|\delta|$ only $z=1$ is a relation term, so the pair is excluded unless $1+l$ lies in that set.
Each surviving term brings one coefficient of $\Phi_{ms}$ (class $w^{-1}$) at the column $1-zd<0$,
that is, in the row below $k$; this is where the short relations still need an argument. The step
$d=1$ adds one $V$ term at $I_1=0$. If $l\ge E$, choose the offset ($b=D-u$ or $u$, with $u<e$
and $a_u\ne0$) so that only $z\ge1$ survive. Then $z\ge2$ meet $I_z<0$ and $J_z>E$, and $z=1$ leaves
the single term $a_{u+e}\,h_0\,Q$ (a coefficient of $\Phi_{mt}$ in row $k$ at column $1+l$). So a
flat $\Phi_{mst}$ needs $a_{u+e}\ne0$ for every $u<e$ with $a_u\ne0$. This is Ada's condition for
opposite signs. The two-block reduction of the step-one draft uses only the $a_N$, so it applies
unchanged and leaves $e<p/2$, $e=q$, $e=1$ and $pq\mid e<r$. The rest of that draft (short offsets with
$u\ge e$, localization) uses the opposite-sign normalization. It does not carry over as it
stands: for equal signs the terms $z\le-2$ meet $h_{1+|z|}$, which is nonzero from $|z|=p-1$ on.

**Lean (Proposition 4A.6j).** Quinary/EqualSigns.lean, standard axioms only, $3\le p$. `PsiFreeOne` is the
hypothesis ($\psi_m(1+x)=0$ for every relation $xs-yt=e$ with $1\le y\le E$, $|e|\le D$), and
`Corner.Spacing D 1 s t` excludes the step $d=1$. `good_one_low` and `good_one_high` are the offsets
for the columns $(1,1)$ and $(E-1,E-1)$. `not_flat_of_row_equal` works from any row with
$\alpha=c$ at column 1, `not_flat_family_equal` is the proposition, and `psiFreeOne_long` with
`not_flat_family_equal_long` gives the case $(E+1)s+D<t$.

**Proposition 4A.6k (equal signs, short relations: two rows).** (Paper. It uses the rows $k_0$, $k_1$ and the
support bound (6) of the [step-one proof](step-one.md), which is Lean: `Window.coeff_neg_col_eq_zero`.) Setting of Proposition 4A.6j, two positive classes $w^{-1},w'^{-1}$, $d\ge2$, and
$z^*=\lfloor D/|\delta|\rfloor$. Let $k_0=(q-p+1)r-(pq-q)$, $k_1=Kr-(pq-p+2)$ ($K=1$ or $q$), and
$k_{\min}=\min(k_0,k_1)$. Then $\Phi_{mst}$ is not flat in either of these cases:
(a) $|\delta|>D/2$ (so $z^*=1$) and $w(d-1)<g(r-w)$;
(b) $w(z^*d-1)<k_{\min}-g(w-1)$.
The same holds with $(w,d)$ replaced by $(w',l)$. Two negative classes work the same way, by reflection at the columns $(E-1,E-1)$.

*Proof.* In both rows $P_1=Q_1=c\ne0$ (step-one proof, after (4)). Take the corner $(1,1)$ and the offset that
removes $z\le-1$. For $z\ge1$ the $V$ and $W$ parts meet $\psi_m(1-zd)=0$. The $U$ part of $z$ is
$a_{C_z}\psi_m(1+zl)P_{1-zd}$, where $P_{1-zd}$ is the coefficient of $\Phi_{ms}$ at the negative column $1-zd$.
By (2) it equals $\mathcal Q_k(x;1)$ with $x=w(1-zd)\bmod m$. If $w(zd-1)<g(r-w)$, the representative $-w(zd-1)$
lies in the range of (6). So the coefficient is $0$ unless $k-g(w-1)\le w(zd-1)\le k$. In case (b) this fails
for every $z\le z^*$ in a row $k=k_{\min}$, which leaves $|U+V-W|=|3c|=3$. In case (a) only $z=1$ occurs. It
would need $w(d-1)$ in both intervals $[k_i-g(w-1),k_i]$, which are disjoint since $|k_1-k_0|>r>gw$.
With the other offset the surviving $z\le-1$ have their $U$ and $W$ parts at $\psi_m(1-|z|l)=0$. Their $V$
parts carry $Q_{1-|z|l}$, which gives the version with $(w',l)$. ∎

**Lean (Proposition 4A.6k (b), $r\equiv1$, two positive classes).** Quinary/ShortRel.lean, standard axioms:
`Window.not_flat_family_short_pos`. Here $k_{\min}=k_1=r-(pq-p+2)$. The hypothesis is that every relation
$xs-yt=e$ with $1\le y\le E$, $|e|\le D$ has $w(y-1)+g(w-1)<k_1$; this is case (b) with $z^*d$ replaced by the
largest step $y$ of a relation. The corner is `CornerShift.corner_flat_goodP` (Quinary/CornerProd.lean). It is
`corner_flat_good` with the $U$ part of a relation term allowed to vanish through its parent coefficient
(`GoodZP`), which here is $0$ by (6).

**Lean (row $k_0$; Proposition 4A.6k for both signs of $r$).** Quinary/RowZero.lean, standard axioms.
`Window.Base.col_one_k0`: for $r\equiv\pm1$ and a class $1/w$, $\psi_m(1)[X^{sk_0+1}]\Phi_{ms}=a_m(k_0)=1$
(formula (1) at $J=K_0$, $I=L=0$: the $F$ part is $B(K_0-p)-B(K_0)=0$, the $G$ part is
$B(K_0)-B(K_0-p+1)=1$ for $\epsilon=1$ and $B(K_0)-B(K_0-2)=1$ for $\epsilon=-1$; the row value is the class formula).
`Window.not_flat_family_short_k0`: case (b) in row $k_0$ for both signs (for $r\equiv-1$, $k_0=k_{\min}$), with the
hypothesis $w(y-1)+g(w-1)<k_0$ for every relation. `Window.not_flat_family_one_rel`: case (a) for both signs, in the form
"every relation with $1\le y\le E$, $|e|\le D$ has the same step $y=d$, and $w(d-1)<g(r-w)$"; the row is $k_0$ unless
$w(d-1)$ falls in $[k_0-g(w-1),k_0]$, and then $k_1$ (value $\epsilon$). The offset lemma is `Window.good_one_out`
(Quinary/ShortRel.lean): any row $k<m$ for which every relation has $w(y-1)+wg<gr$ and $w(y-1)\notin[k-g(w-1),k]$.
Two negative classes (reflection at $(E-1,E-1)$) are not in Lean yet.

Since $gw<r$, case (a) covers every $d\le g(g-1)$, and more generally every $d<1+g(r-w)/w$. So a
relation with one term ($D/2<|\delta|$) survives only if both $w(d-1)\ge g(r-w)$ and $w'(l-1)\ge g(r-w')$.
Then both shifted columns wrap into the blocks $R\le q+p-1$ of formula (3).

**Lemma 4A.6l (one relation term: the offset weight decides).** (Paper. It uses the two-block reduction of the
[step-one proof](step-one.md), which involves only the coefficients $a_N$ of $\Phi_{pqr}$.) Family setting of §4A.6
($q\equiv-1\bmod p$, $r\equiv\pm1\bmod pq$, so $\Phi_m$ is flat), $2DE<s<t$, and primitive relation $ls-dt=\delta$
with $D/2<|\delta|\le D$. Every corner witness that excludes a pair under the spacing hypothesis then excludes it
here too, for every step $d$ and either sign pattern. This covers Theorems 4A.6c and 4A.6d, the equal-sign
witness of 4A.6j at $(1,1)$, and the flat-parent witness of 4A.6h. So such a pair is not flat.

*Proof.* The relation terms are the multiples $z(l,d,\delta)$ with $z|\delta|\le D$, so only $z=\pm1$ occur.
Put $e=|\delta|$ and take an offset value $0\le y<e$. With $b=y$ the terms with $z\delta>0$ have $C_z<0$. With
$b=D-y$ the terms with $z\delta<0$ have $C_z>D$. In both cases the remaining term has weight
$a_{y+e}$, by the palindrome $a_{D-x}=a_x$. The term $z=0$ has weight $a_y$, the same for $U$, $V$ and $W$, so
the witness gives $|U+V-W|=3|a_y|$ (or $|U-V|=3|a_y|$) once the other term is gone. It is therefore enough to
find $y<e$ with $a_y\ne0$ and $a_{y+e}=0$. Here $e>D/2=g(r-1)/2>r$, and the two-block reduction of the step-one
proof provides such a $y$ for every $e\ge r$:
- if $(g-2)r\le e$, take $y$ in row $3$ with $a_y=1$, so that $y+e>D$;
- otherwise, two blocks of $p$ offsets with starts $q$ apart cannot all land on nonzero $a$ in one row
  $1\le K\le g-2$. ∎

So a relation with one term never helps a flat $\Phi_{mst}$. This supersedes case (a) of Proposition 4A.6k:
the wrapped single terms are excluded too. For $r\le|\delta|\le D/2$ the same offset removes $z=\pm1$, and only
the terms with $|z|\ge2$ remain, with weights $a_{y+|z|e}$. For $|\delta|<r$ the leftovers of the reduction are
$|\delta|\in\{1,q\}$, $2\le|\delta|<p/2$ and $pq\mid|\delta|$.


Subsequent drafts treat [mixed parents](mixed-parent-blocks.md) and
[equal signs](equal-signs.md) for $5\le p$ and $2DE<s$ in this family.
See Ask F for the remaining offsets and review status.

*The corner test cannot reach the pairs $(\pm1,\pm1)$ (A4).* Both parents are flat there
($s\equiv\pm1$ keeps the height of $\Phi_{pqr}$, which is $1$ in the family), so the values satisfy
$\alpha,\beta\in\{0,\pm1\}$. Then $|\alpha-\beta|\le2$ always, and $|\alpha+\beta+a_m(k)|\ge3$ needs
$\alpha=\beta=a_m(k)\ne0$. Kaplan's reflection gives the class $-1$ the same values at column $E-i$, so with
or without spacing a witness is a row $k$ and a column $i$ where the class $1$ has
$\psi(i)[X^{sk+i}]\Phi_{ms}=a_m(k)\ne0$. No such pair $(k,i)$ exists over $3\cdot5\cdot151$, $3\cdot5\cdot149$
or $3\cdot11\cdot727$, checking all columns $0\le i\le E$ (evidence). So A4 needs a direct coefficient, which
is the route R3 of §§4.2–4.7, and not the corner inequality.

**What is left for Ask F.** Inside the family, Theorem 4A.6c settles pairs of two
height-two parents under spacing. Theorem 4A.6d settles mixed pairs under spacing
except for $\varepsilon=-1$ with $(p,q)=(3,5)$. The [mixed-parent proof draft](mixed-parent-blocks.md)
extends §§4A.6h–i to either order and all signs for $p\ge5$ and $s>2DE$
in this family, pending independent review and formalization. Work remains on
mixed pairs outside that range, on the remaining overlaps for two height-two
parents and on $(\pm1,\pm1)$ (A4′). The rows $qw+b$ of Proposition 4A.6b are not shared by two
classes (for $\lfloor k/w'\rfloor<q$ the second class only has $\beta\in\{0,-c\}$, evidence on 7 pairs
$(p,q)$); the shared rows are those just below $r$.

### 4A.7. Two height-two parents, row by row (paper and evidence)

[two-parents.md](two-parents.md) works through the brief for agent 1. Under spacing, the
corner inequalities over a whole row are exactly $L_s(k)+L_t(k)\le4$, with
$L_v(k)=\max_{y\in S}|a_y+b_y|$ (the walk values at one position before and after row $k$).
A value $\pm2$ in the window of row $k$ gives $L\ge4-|a_m(k)|$. So the brief's "transition
forces $L\ge3$" holds exactly when $|a_m(k)|=1$.

**Reflection case:** if $s\equiv\pm t\pmod m$ and $\Phi_{mst}$ is flat, the 2s of the
parents change only at rows with $|a_m(k)|\ge2$, so over a flat $\Phi_m$ both parents are
flat. **Unrelated residues:** a common light transition row excludes the pair, and at every
transition row of one parent the other's window must be clean. That the transition sets meet
is not proved. No counterexample was found on any computable pair (evidence).

## 4B. Case III: lone coefficients far below the box bound (W3)

Nothing in this section closes a lemma; it records where the lone-monomial method of
`ParentLone.lean` loses most of its strength, and what a proof would have to show.

**What Lean already has.** `coeff_parent_lone` needs only a *lone coefficient*: if $v$ is a
prime with $v \nmid N$ and $e$ is the only index in its class modulo $v$ where $\psi_N$ is
nonzero, then $\psi_N(e)\,a_N(i) = c(e+vi-N) - c(e+vi)$ for every $i$, where $c$ are the
coefficients of $\Phi_{Nv}$; so a flat $\Phi_{Nv}$ gives $A(N)\le 2$ (Lean). The box corner of
`exists_lone` is only one way to find such an $e$, and it needs $n!\prod\deg f_k < v$, which
is never below $D=\varphi(m)$ (paper, remark in parentslone.tex).

**Lean, any lone place (2026-12-23).** `ParentPlace.parent_height_place`: with
$\psi_{mu}=\Phi_m(X)\psi_m(X^u)$, call $(i_0,j_0)$ a lone place modulo $v$ if
$a_m(i_0)\psi_m(j_0)\ne0$ and no other pair with $a_m(i)\psi_m(j)\ne0$ has
$i+uj\equiv i_0+uj_0\pmod v$. Then $e=i_0+uj_0$ is a monomial of $\psi_{mu}$ alone in its class,
its coefficient $c=a_m(i_0)\psi_m(j_0)$ is a nonzero integer (not necessarily $\pm1$), and
$c\,a_{mu}(k)$ is a difference of two coefficients of $\Phi_{muv}$. So a flat $\Phi_{muv}$ gives
$A(mu)\le2$, with no bound on $v$. `ParentPlace.parent_height_end` is the explicit criterion
below in Lean: $i_0\in\{0,D\}$, $D<v$, and no $j\ne j_0$ in $\operatorname{supp}\psi_m$ and
$i\le D$ with $i+uj\equiv i_0+uj_0$. Case III is therefore a question about residues only.

**Lean, the circle-gap threshold and the parity test (2026-12-24, parent-step draft).**
`ParentGap.parent_height_gap`: for $m\ge2$, primes $u\nmid m$, $v\nmid mu$ and
$T(m)=\min(E|I|,D|J|)<v$ (`gapT`, $I=\operatorname{supp}\Phi_m$, $J=\operatorname{supp}\psi_m$),
a flat $\Phi_{muv}$ gives $A(mu)\le2$. `parents_gap` ($p<q<r<s<t$, $m=pqr$): $T(m)<t$ gives
$A(ms)\le2$, and $T(m)<s$ gives $A(ms),A(mt)\le2$; no spacing, no bound on class sizes, no
relation between $m$ and $s$. Pieces: `exists_gap` (marks on $\mathbb Z/v$ with $v>B\cdot\#$
leave one with $B$ empty steps behind), `support_gap`/`support_card` (successive exponents of a
factor $f$ of $X^m-1$ differ by at most $m-\deg f$, so $E|I|\ge m$ and $D|J|\ge m$,
`support_card_bounds`). `parent_height_parity`: for any $M\ge2$, prime $t\nmid M$ with
$M-\varphi(M)<2t$, a flat $\Phi_{Mt}$ gives $A(M)\le2$; `parent_parity_five` is the case
$M=pqrs$, $L=Es+D<2t$, any $s$. Standard axioms only.

**The end corners alone stop at $2DE$.** Take $j_0\in\{0,E\}$ and $i_0\in\{0,D\}$, and let
$K=\operatorname{supp}\psi_m\setminus\{0\}$ (by $\psi_m(E-n)=-\psi_m(n)$ this is also the set of
the $E-j$). Corner $(0,E)$ or $(D,0)$ fails exactly when some $k\in K$ has $k\tau\bmod s\le D$,
and corner $(0,0)$ or $(D,E)$ fails exactly when some $k\in K$ has $-k\tau\bmod s\le D$
(reverse question, $\tau=t\bmod s$; the forward one is the same with $s\bmod t$). If all four
fail, with $k_1\tau\equiv a$ and $-k_2\tau\equiv b$, then $k_2a+k_1b\equiv0\pmod s$ and
$0<k_2a+k_1b\le 2DE$. This is the proof of the $2DE$ threshold. Below it the failing $\tau$
are the residues with $k_2a+k_1b=cs$, that is, near a fraction with denominator in $K$ from both
sides. A bound $s_0(m)$ of order $m$ must use places with $0<i_0<D$, or $j_0$ inside
$\operatorname{supp}\psi_m$ together with the gaps of $\operatorname{supp}\Phi_m$.

**The two questions in Case III.** Take $N=ms$, $v=t$ (forward) and $N=mt$, $v=s$
(reverse). Since $\psi_{mu}=\Phi_m(X)\,\psi_m(X^u)$ and $D<u$ for $m<u$, the nonzero
coefficients of $\psi_{mu}$ are the products $a_m(i)\psi_m(j)$ at the distinct places
$i+ju$, with $(i,j)$ in $S=\operatorname{supp}\Phi_m\times\operatorname{supp}\psi_m$. So the
reverse question asks whether $i+j\tau \bmod s$, $\tau = t \bmod s$, takes some value only
once on $S$ (it depends on $t$ only through $\tau$), and the forward question asks the same
for $i+js \bmod t$. A yes to both gives $A(ms)\le2$ and $A(mt)\le2$ for a flat
$\Phi_{mst}$, hence $s,t\equiv\pm1 \pmod m$ by A2, and A4 then excludes the pair.

**Evidence (2026-12-23).** For each base, the largest prime $s$ for which some case has no
lone coefficient (reverse: every residue $\tau$; forward: every prime $t$ with
$s<t\le\deg\psi_{ms}$):

| $m$ | $D$ | $E$ | $2DE$ | reverse, last failing $s$ | forward, last failing $s$ |
| --- | --- | --- | --- | --- | --- |
| 105 | 48 | 57 | 5472 | 239 (2.3m) | 223 (2.1m) |
| 165 | 80 | 85 | 13600 | 743 (4.5m) | 617 (3.7m), every second $s$ |
| 195 | 96 | 99 | 19008 | 661 (3.4m), every second $s$ | |
| 231 | 120 | 111 | 26640 | 509 (2.2m), every second $s$ | 397 (1.7m), every third $s$ |

($s$ searched up to $8m$ for the reverse question and $5m$ to $6m$ for the forward one.) With
twelve random $t$ (reverse) and random $t$ (forward) the last failures are near $4.9m$ on
$385$ and $5.8m$ on $455$. So on these bases the lone coefficient exists once $s$ is a few
times $m$, while the proved bound is near $2DE$, of order $m^2$.

**An explicit criterion.** Most of these lone coefficients sit at an end $i_0\in\{0,D\}$ of
$\Phi_m$, where $a_m=1$. Using only $\operatorname{supp}\Phi_m\subseteq[0,D]$, the place
$(i_0,j_0)$ is lone if no $j\ne j_0$ in $\operatorname{supp}\psi_m$ has
$(j_0-j)s \bmod t$ in $[0,D]$ (for $i_0=0$), or in $\{0\}\cup[t-D,t)$ (for $i_0=D$). This
uses only $\operatorname{supp}\psi_m$, which is explicit in letters
($\psi_m=\Phi_{pq}(X)\,(1+X^r+\dots+X^{(p-1)r})\,(X^{qr}-1)$ and Lam–Leung for $\Phi_{pq}$).
Evidence: it finds a lone coefficient for 98–100% of $t$ (all $t$ on $105$ with $s=1009$);
its failures sit at $t<2.7s$ (for $s>2m$) and at larger $t$ for $s$ near $m$ (up to $14s$ on $385$), so
neither "$3s<t$" nor any other bound on $t/s$ alone suffices.

**Lone places do not reach $s$ of order $m$ (evidence, 2026-12-24).** The small bases above
mislead. A scan of the reverse question over the full support $S=\operatorname{supp}\Phi_m\times
\operatorname{supp}\psi_m$ (any place, not only ends; `check_case3_lone.py`) gives:

| $m$ | $\lvert S\rvert$ | $\lvert S\rvert/\ln\lvert S\rvert$ | $s$ and share of $\tau$ with no lone place |
| --- | --- | --- | --- |
| 105 | 858 | 127 | 2.0m: 28/210; 3.0m: 0 |
| 1001 | 48150 | 4460 (4.5m) | 3m: 2958/3010; 6m: 2202/6006; 8m: 16/8008; 10m: 0 |
| 2431 | 310800 | 24400 (10m) | 10m: 283/300 sampled; 20m, 30m, 40m: 0/300 sampled |

The last failing $s$ is about $1.5$ to $2.5$ times $\lvert S\rvert/\ln\lvert S\rvert$, which is what a
random model predicts: a class has about $\lambda=\lvert S\rvert/s$ places, and a lone class is
expected once $\lvert S\rvert e^{-\lambda}\gtrsim1$. Since $\lvert\operatorname{supp}\Phi_m\rvert$ and
$\lvert\operatorname{supp}\psi_m\rvert$ are positive fractions of $D$ and $E$ on these bases,
$\lvert S\rvert$ is of order $DE$. So $s_0(m)$ grows like $DE/\log(DE)$, not like $m$, and lone
places can improve the threshold $2DE$ by a logarithmic factor at best. Case III below that needs
another tool (direct witnesses, as in the R3 sign rows), not a better lone-place search.

**Theorem 4B.1 (the coefficient at the minimal relation).** (Lean: `Window.coeff_min_rel`,
`Window.not_flat_min_rel`; the class formula below $st$: `Window.coeff_sparse`.) Let $m\ge2$,
$D=\varphi(m)$, and let $s<t$ be primes with $s\nmid m$, $t\nmid ms$ and $D<s$. Let $y\ge1$ be
least such that some integer $x$ has $|xs-yt|\le D$, put $e=xs-yt$, assume $y<s$, and take
$b,c\in[0,D]$ with $c-b=e$. Then, with $g_i=-\psi_m(i\bmod m)=[Y^i]\,1/\Phi_m(Y)$,
$$[X^{xs+b}]\Phi_{mst}=g_x\,a_m(b)+g_y\,a_m(c).$$
So $\Phi_{mst}$ is not flat as soon as $g_x a_m(b)=g_y a_m(c)=\pm1$ for one such pair $b,c$.
There is no condition on the classes of $s,t$ modulo $m$, and no threshold beyond $D<s$.

*Proof.* Put $N=xs+b=yt+c$. The class formula of $\Phi_{ms\cdot t}$ at $N=tk+c$ with $k=y<s$
reads $\sum_{j\le y}\psi_m(j\bmod m)\,\psi_m(Q_j\bmod m)\,a_m(R_j)$, where $N-jt=Q_js+R_j$ and
$0\le R_j<s$. This uses $a_{ms}(j)=-\psi_m(j\bmod m)$ for $j<s$, and
$\psi_{ms}(Qs+R)=a_m(R)\psi_m(Q\bmod m)$ for $R<s$ when $D<s$. A term needs $R_j\le D$. For
$0<j<y$ that would give $(x-Q_j)s-jt=R_j-b$ with $|R_j-b|\le D$, against the choice of $y$. The
term $j=0$ is $\psi_m(0)\psi_m(x)a_m(b)=g_xa_m(b)$, and the term $j=y$ is
$\psi_m(y)\psi_m(0)a_m(c)=g_ya_m(c)$, because $Q_y=0$ and $R_y=c$. ∎

Proposition 4A.6g is the case $y=1$. In Lean, minimality enters as the hypothesis
$D<(N-jt)\bmod s$ for $0<j<y$. *Evidence:* the formula agrees with the direct series on 14
random pairs over $105$. For prime pairs $2D<s<t$ it gives $\pm2$ for $81\%$ of 14706 pairs on
$105$ ($t<1200$) and for $73\%$ of 10731 pairs on $385$ ($300<s<t<1500$). Almost all misses have
$g_x=g_y=0$ (`check_min_rel.py`). For those pairs the next relations (larger $y$) bring more
terms; that is the next step.

**What a proof needs.** A letters bound $s_0(m)$ such that for primes
$s_0(m)<s<t$ both questions have a lone coefficient. With A2 and A4 that removes Case III
above $s_0(m)$; what remains is $s\le s_0(m)$, which for $s<pqr$ is A2low's range.

## 5. How to contribute

- Claim one ledger lemma at a time and say which route you use.
- Primes as letters. Computations on fixed bases may test a letters statement, never replace it.
- Tag every claim Lean, paper or evidence. A paper claim needs a second reader before it is
  marked checked.
- Read the notes that touch your lemma first (quinary-not-flat alone is long), so as not to
  re-derive what is there.
- Write inequalities with < and ≤ only, smaller side on the left, as in Lean.
- New Lean goes in `lean/Math/NumberTheory/Cyclotomic/Quinary/`; a proved lemma replaces its
  hypothesis in Spine.lean. Credit outside models as "a model of OpenAI".

## 6. Ledger

| Lemma | Status | Workstream | Where |
| --- | --- | --- | --- |
| Joint norm, short relations and two generators | **Checked** on paper (second reader, 2026-12-28, all three parts). Conditional divergence, uniform necessary pair test. Asymptotic only: large $p$ (pair theorem needs $\log p>10^{1247}$) and bounded $t/q$, so it cannot reach the conjecture as stated | W2 | §4.24, [proof](../quinary-radial/rank.pdf) |
| Nonflat lifts and radial estimates | Paper drafts (one reader). Selected lifts in each class, limitations of the radial tests and bounds on exceptional counts | W2 | §4.23, [notes](../quinary-radial/README.md) |
| R0 spine | Lean (PR 72, merged). Restated after the A2 counterexample: **Lean** `b2_of_split` (A2′ + A4 + A4′ ⇒ B2), `b1_of_split` (A2′ + A2low + T5 + T5′ ⇒ B1), `case_two_B`, `case_one_B`, `flat_case_three_B` (Case III with B1, B2); the A2 theorems are kept as implications | W3 | Quinary/Spine.lean |
| Parents without spacing | Lean (PR 72, merged) | W3 | Quinary/ParentLone.lean |
| A2 | **False** by [exact counterexample](a2-counterexample.md). R1 refuted. R2: for u ≡ ±1/w, w ≡ 1 mod pq, φ(pq)w < r, a coefficient 3 is proved for r in the window r + q ≡ δ mod pq, −(p−1) ≤ δ ≤ p−2 (paper, Thm 4A.4c), and for q > p² also r − q ≡ δ, −(p−2) ≤ δ ≤ p−1 (Thm 4A.4d); for every r mod pq, A(pqr) ≤ A(pqrs) (Cor 4A.4f), so 3 ≤ A(pqr) settles it; r ≡ 1 mod pq with q ≢ ±1 mod p (Thm 4A.4g) and r ≡ −1 mod pq unless q ≡ ±1 or both q mod p and its inverse exceed (p−1)/2 (Thms 4A.4h, 4A.4i) proved too; the case q ≡ 1 mod p with r ≡ ±1 mod pq also has [signed witnesses](reciprocal-witnesses.md) (draft). For q ≡ −1 mod p some whole families have height two by the [all-rows reduction](a2-counterexample.md). If A(pqr) = 2, the [three-step argument](ternary-height-two.md) gives 3 ≤ A(pqrs) when the least absolute residue of r modulo pq is at least p + 2q − 1 (draft). Thm 4A.4k (paper, J = 2 witnesses of formula (1), T = q+p; **Lean** for 5 ≤ p, `Window.three_le_height_end`): 3 ≤ A(pqrs) for every ρ = r mod pq except ±1 and ±ρ with 2 ≤ ρ < q and ρ ≡ q mod p or ρ ≤ q mod p, which are open (witnesses at J = p+1 exist, evidence). Thm 4A.4l (paper, J = mp+1 witnesses; **Lean** for 5 ≤ p, `Window.three_le_height_l`) removes +ρ for ρ ≡ q mod p, p ≤ ρ < q, and −ρ for ρ ≡ q mod p, q < (p−1)ρ; left: −ρ ≡ q with p ≤ ρ ≤ q/(p−1), and ±ρ with 2 ≤ ρ < p, ρ ≤ q mod p. Thm 4A.4m (paper; **Lean** for (Q), (R), (±2), `Window.three_le_height_m`): +ρ < p with ρ ≢ −q, −2q, p(ρ+1) < q; for q ≡ −1 also −ρ (3 ≤ ρ < p, pρ < q) and ±2 (2p < q); −ρ ≡ q, (p−1)ρ ≤ q under a block condition. For q ≡ −1 mod p and p(p+1) < q the lower half of A2′(a) now holds for all ρ ≠ ±1 except that block exception. See Lemma 4A.4b for binary prefixes and §4A.2 for the bound below row r in column ku + g | W1 | §4A.2, §4A.4 |
| A2low | open. Low rows give 3 only when some hs, h < p, is within g of a multiple of r (§4A.3). Evidence: no s < pqr with A(pqrs) ≤ 2 on the 19 bases 5·7·r (r ≤ 37), 5·11·r (r ≤ 37), 5·13·r (r ≤ 29), all primes r < s < pqr (search 2026-12-23); for pqr = 385 every s < pqr has A(pqrs) ≥ 4 | W1, W3 | §4A.3 |
| A3 (p = 3) | open, parked (Joris 2026-12-23: no work on concrete cases unless the general proof needs it). One finding for the plan (evidence): X(m) is not a short list. For 3·q·r with Φ_m flat (r ≡ ±1 mod 3q) the number of height-two classes grows with r (3·5·149: 23 pairs ±u), so A3 needs a letters description, not a list. For 5 ≤ p the flat bases 5·7·71, 5·7·139, 5·11·109 have only ±1, as A2 predicts | later | |
| Ask F pair lemma (Case II) | Family q ≡ −1 mod p, r ≡ ±1 mod pq, classes ±1, ±1/w. With spacing: pairs (±1/w, ±1/w′) and (±1, ±1/w′) not flat (**Lean** `Window.not_flat_family_pair`, `Window.not_flat_flat_parent`; Thms 4A.6c, 4A.6d). Without spacing, s > 2DE: opposite signs not flat for every primitive step d ≥ 2, same signs too for t > pqrs (**Lean** `Window.not_flat_family_col_one`, `Window.not_flat_family_shift`, `CornerShift.corner_flat_shift`; Thms 4A.6e, 4A.6f; offsets 0, φ(pqr) by Joris, witness at columns 1, E − 1 by Ada); d = 1 cut to |δ| < p/2, |δ| = q, pq ∣ |δ| < r (audit of Ada's offset argument; her run lemma is a claim); Prop 4A.6g (t = ls ± e, all primes free: a ±2 below st when g_l = [Y^l]1/Φ_pqr is −1 and e < p, or g_l = 1 and e = q; **Lean** `Window.not_flat_near`) cuts it further; opposite signs with d = 1 settled on paper by the [step-one proof](step-one.md) (a model of OpenAI; second reading W1); its short offsets 2 ≤ |δ| < p, |δ| = q are **Lean** for opposite classes (`Window.not_flat_short_offset`), and so is the reduction to |δ| = 1 or (pq ∣ |δ| and |δ| + p + q ≤ r) for every |δ| ≤ D (`Window.not_flat_step_one_below`, `Window.step_one_remaining`); the first localization step X ≤ (q + p − 1)r + gW is **Lean** for both arrangements (`Window.loc_wrap`, `Window.loc_wrap_neg`); formula (3) and the exclusion of p ≤ R < q + p in (7) are **Lean** (`Window.Base.coeff_row_a'`, `coeff_k0_band`, `band_k0_pos`, `band_k1_nonpos` for r ≡ 1, `band_neg` for r ≡ −1). Flat parent next to a height-two parent without spacing, s > 2DE: not flat unless a relation has step d ≤ p (opposite signs; same signs for t > pqrs) (**Lean** `Window.not_flat_flat_shift`; Thm 4A.6h; witness at columns p, E − p). Steps d ≤ p too, unless some relation has |x| or |y| ∈ {p − 1, p} (opposite signs; **Lean** `Window.not_flat_flat_rel`; Thm 4A.6i: the relation terms meet zeros of ψ). Equal signs, d ≥ 2: not flat for (E + 1)s + D < t, or whenever ψ_pqr(1 + zl) = 0 for all relation multiples z (**Lean** `Window.not_flat_family_equal`, `not_flat_family_equal_long`; Prop 4A.6j). Prior to the equal-sign draft below, the remaining cases were equal signs with d = 1 (for l ≥ E reduced to |δ| < p/2, |δ| ∈ {1, q}, pq ∣ |δ| < r), equal signs with t ≤ (E + 1)s + D and a short relation with |δ| ≤ D/2 (Lemma 4A.6l, paper: a relation with |δ| > D/2 never helps, any pair, any step; Prop 4A.6k: excluded when |δ| > D/2 and w(d − 1) < g(r − w) or w′(l − 1) < g(r − w′), or when every multiple stays below the lower row; **Lean** for two positive classes, both signs of r: `Window.not_flat_family_one_rel`, `not_flat_family_short_k0`, `not_flat_family_short_pos`, rows `Base.col_one_k0`, `col_one_pos/neg`), mixed pairs outside the hypotheses of the next row, (±1, ±1) = A4′ | W1 | §4A.6 |
| A4 | open. Drafts include s < t < pqrs. For 2(p−1)²q < r the sign slice reaches 3−p through p−1 modulo m. Draft (paper, one reader) in [flat-parents-a4.md](flat-parents-a4.md): the same interval for every r when (p−1)²q ≤ r(q − (p−1)²), and for (p−1)²q ≤ r when 4p − 5 ≤ q; with two flat parents nothing of the interval remains when p² − p − 1 ≤ q, and otherwise what remains is r < (k+2)(p−1)q, plus r ≤ 2(k+2)(p−1)q for q = 2p − 1, 3p − 1, at large angles. Draft (paper, one reader) in [a4-outside-interval.md](a4-outside-interval.md): the residues −κ/e₁ and 2 + κ/e₁ with (κ + 2e₁)(E + p − 1) ≤ m (second term at e₁); for q ≡ −1 mod p one fixed degree has coefficient 2xy for every inverse residue unless U lies in an explicit exceptional set, a share below 16p²(p+1)q/r of all U. The exceptional U and small r remain. | W2 | §§4.2–4.7, flat-parents-a4.md, a4-outside-interval.md |
| Ask F, equal signs | [Proof draft](equal-signs.md) and [checks](check_equal_signs.py). Under the reciprocal hypotheses for p ≥ 5 and s > 2DE, excludes d ≥ 2, short ℓ, 2 ≤ e < p and e = q. Gives a gap for Wℓ modulo m, a further unit-offset obstruction and a bound on multiples of pq. Review and Lean pending. | Ada | §4A.6 |
| Ask F, one flat parent | [Reduction](mixed-parents.md) and [completion on paper](mixed-parent-blocks.md), [checks](check_mixed_parents.py). Within the reciprocal family for p ≥ 5 and s > 2DE the proof draft excludes either order and all signs, including r ≡ −1 mod pq and q = 2p − 1. It uses two rows with a shared shift for s flat and the last block for t flat. Independent review and Lean formalization pending. | W1 | §4A.6h–i |
| Ask F, step one | [Proof](step-one.md) for opposite signs, d = 1, in the family of 4A.6f with 5 ≤ p and 2DE < s (a model of OpenAI). Second reading by W1 on paper: holds, no gap (§4A.6f). Lean formalization pending. [Finite checks](check_step_one.py) are evidence. | W1 | §4A.6f |
| SignStrip | Lean now constructs the displaced finite sum and proves its absolute value is 2 under the stated hypotheses. The cyclotomic specialization remains open. | W2 | §§4.4–4.7 |
| Inverse of two | **Lean** `InvSample.not_flat_inv_two`: 5 ≤ p < q < r < s primes, t prime, 2t ≡ ±1 mod pqrs ⇒ Φ_pqrst not flat (any t, any size). Tools for every step d: `coeff_inv_one`, `coeff_inv_neg` (dt ≡ ±1 mod M, d·deg ψ_M < M ⇒ a coefficient is the sampled sum along i + de = y) | Ada (paper), this thread (review, Lean) | §4.16, Quinary/InverseSample.lean |
| Inverse of four | Computer-assisted proof for review. For $p\ge7$, both $4t\equiv\pm1\bmod pqrs$ force non-flatness for every $p<q<r<s<t$. Second reader (2026-12-27): `four_cover.py` and `four_seven.py` rerun with the same transcripts, `four_audit.py` (z3) exits 0 with 12,325 recounts (167,181 distinct infeasibilities against 167,147 recorded); the exhaustion program itself has not been audited line by line, so the computer proof stays unchecked. **Lean, new proof (2026-12-28)**: `InvVar.not_flat_inv_four` (Quinary/InverseThree.lean) proves it for primes $7\le p<q<r<s$, $t$, under $4q<r$ and $4\deg\psi_{pqrs}+1<pqrs$ (the paper's hypotheses are weaker: no size conditions). For $q<2p$ one short window of value $\pm2$ by $p,q$ mod 4 (six windows: positive $p,q$; $p,q$; negative $q+1,3p+1,2q+p+1$ with positive $q+p$ when $2q\le3p-5$, else positive $2p,2q$; positive $q,3p,2q+p$ with negative $q+p+1$ when $2q<3p+1$, else negative $2p+1,2q+1$); $q=2p-1$ is row I; $q>2p$ is `not_flat_inv_step`. | Ada, second run this thread | §4.18, [proof](../quinary-inverses/inverse-four.pdf) |
| Variable inverse multipliers | **Lean**, rows I and II and the corollary in sizes only: `InvVar.not_flat_inv_sizes` (primes $p<q<r<s$, $t$ prime, $2\le d\le p-3$, $dp<2q$, $dq<r$, $dt\equiv\pm1\bmod pqrs$ ⇒ not flat; separation from sizes is `sep_of_sizes`, Section 2). **Open (conjecture, this thread):** the condition $dp<2q$ can be dropped. For $2q<dp$ a sampled window of value $\pm2$ with $y<dq$ exists for every $5\le p<44$ (9,851 triples, [check](../quinary-inverses/check_small_q.py)); no proof yet, simple families (prefix windows below $dp$, first two hits of a class) miss about a quarter of the cases. **Sharper form (2026-12-28):** a short window is a difference of two values of a denumerant. For $K<pq$ the class sum $\sum_{j\ge0,\,dj\le K}f(K-dj)$ of $\Phi_{pq}$ is $D(K)=[X^K]\,(1-X)/((1-X^p)(1-X^q)(1-X^d))=N(K)-N(K-1)$, where $N(K)$ counts $K=ap+bq+ed$ with $a,b,e\ge0$, so the window of `not_flat_of_short` is $D(k)-D(k-dn)$ with $k-dn<d(q-p)$, $n\le p$. For $q\not\equiv\pm1\bmod p$ such a window of value $\pm2$ exists for every $5\le p<48$, $2q<dp$, $2\le d\le p-2$ (13,475 triples, [check](../quinary-inverses/check_denumerant.py)); the classes $q\equiv\pm1$ are row I, already Lean for every $q$. So the conjecture needs only `not_flat_of_short` and a statement about $D$: for $q\not\equiv\pm1\bmod p$, $2q<dp$, some $m<d(q-p)$ and $k\equiv m\bmod d$ with $m<k\le m+dp$, $k<dq$ have $|D(k)-D(m)|\ge2$ (with $D(m)=0$ for $m<0$). Witnesses can be rare (for $(p,q,d)=(13,17,6)$ only $(m,k)=(14,68),(20,68)$). The statement is purely combinatorial: the same check passes for all coprime integers $p,q,d$ with $d\le p-2$, $q\not\equiv\pm1\bmod p$, $2q<dp$, $p<26$ (4,636 triples). Below $dp$ it is a walk on a torus: write $K\equiv id+jp\pmod{dp}$ with $0\le i<p$, $0\le j<d$. With $\rho d+\sigma p=(d-1)(p-1)$, the flat polynomial $G_{d,p}=(1-X)(1-X^{dp})/((1-X^d)(1-X^p))$ has coefficient $+1$ on $R_+=[0,\rho]\times[0,\sigma]$, $-1$ on $R_-=[\rho+1,p)\times[\sigma+1,d)$ (the corner $(\rho+1,\sigma+1)$ is the point of $K=1$) and $0$ elsewhere, and $D(K)=\sum_{0\le b\le K/q}\chi(P_K-bQ)$, where $\chi$ is that sign and $Q$ is the point of $q$. A class mod $d$ is a column $j$, so a window moves down a column. For $p<22$ the smallest witness always has $q\le k<dp$. **Nested-arc form (Claude, 2026-12-28; checked against $D(k)-D(m)$ on 105,600 random windows, no mismatch).** For $n<pq$ the coefficient of $\Phi_{pq}$ is $f(n)=\sum_{0\le j\le n/q}e(n-jq)$ with $e(x)=[x\equiv0]-[x\equiv1]\pmod p$. Put $\delta=d^{-1}$, $Q'=qd^{-1}$, $R=kd^{-1}$ in $\mathbb Z/p$ and $\ell_j=\min(N,\lfloor(k-jq)/d\rfloor+1)$. Then the window of $N$ terms ending at $k<dq$ is $D(k)-D(k-dN)=\sum_{0\le j\le k/q}\bigl([jQ'\in I_j]-[jQ'+\delta\in I_j]\bigr)$ with nested arcs $I_j=(R-\ell_j,R]$ sharing the right end $R$. So the conjecture asks for nested arcs, shrinking by about $q/d$ per level, that catch two more points of the progression $\{jQ'\}$ than of its shift by $\delta$ (or the reverse). One level ($q\le k<2q$) needs $0,Q'$ in an arc of length $\delta$ ending at $R$ (or $\delta,Q'+\delta$ in one of length $p-\delta$) and fails for 1,830 of 4,616 prime triples with $p<40$; two levels still fail for 650, so a proof must use many levels. With the size condition as a hypothesis: `InvVar.not_flat_inv_step` (primes $p<q<r<s$, $t$ prime, $2\le d\le p-2$, $dp<2q$, $dq<r$, $d\deg\psi_{pqrs}+1<pqrs$, $dt\equiv\pm1\bmod pqrs$ ⇒ not flat, every residue of $q$). Row II is `InvVar.not_flat_inv_other` (Quinary/InverseOther.lean: rows F, B, B$_2$ and the coverage of Section 4, window sums counted in $\mathbb Z/p$; needs only $r>2q+1$, or $r>2q$ for $d=2$). Row I: `InvVar.not_flat_inv_row_one` (primes $p<q<r<s$, $t$ prime, $q\equiv\pm1\bmod p$, $2\le d\le p-2$, $dq<r$, $d\deg\psi_{pqrs}+1<pqrs$, $dt\equiv\pm1\bmod pqrs$ ⇒ not flat); class $q\equiv1$ is `not_flat_inv_plus` (witnesses P1, P2, P3 and the gap argument `no_gap`), class $q\equiv-1$ is `InvVar.not_flat_inv_minus` (primes $p<q<r<s$, $t$ prime, $2\le d\le p-2$, $dq<r$, $d\deg\psi_{pqrs}<pqrs$, $dt\equiv\pm1\bmod pqrs$ ⇒ not flat). The Lean proof uses one witness for the note's M1 and M2 (row $(d-1)q+lp$, offset one) and a plain pigeonhole for the step (`exists_step`). Rest **checked** (second reader, 2026-12-27, Sections 1–9: formula (1), rows F, B, B$_m$, coverage for $2q>dp$, the sign classes, M1/M2, P1/P2/P3 and the gap argument of Sections 8–9; the row I gap lemma was also run for every $d<160$, all units $h$, even $H\le 2d+2$: 831,435 cases, no failure). Both signs excluded for $2\le d\le p-3$, $2q>dp$, $r>dq$. The $q\equiv\pm1\bmod p$ argument drops $2q>dp$ with $2d\le p-1$. The transfer of Sections 10–11 ($u\equiv\pm d\bmod pqr$, $ut\equiv\pm1\bmod pqrs$, bound (5) on $s$, e.g. $s>qu$ in the simple range) is **checked** on paper (second reader, 2026-12-27: the solution count with $n=l+c$, the residue argument $dj'\equiv-n$, $c=l=0$, the range $z\le e\le B$ and the signs; `code/variable_transfer.py` reruns with the recorded output); not yet Lean. | Ada (paper), review this thread | §4.19, [proof](../quinary-inverses/variable.pdf) |
| Inverse of three, every $q$ | **Lean** `InvVar.not_flat_inv_three` (Quinary/InverseThree.lean): primes $5\le p<q<r<s$, $t$ prime, $3q<r$, $3\deg\psi_{pqrs}+1<pqrs$, $3t\equiv\pm1\bmod pqrs$ ⇒ not flat. New for $q\le 3p/2$, where §4.19 needs $dp<2q$: one short window of value $\pm2$ by the residues of $p,q$ mod 3 (positive terms $p,q$; $p,q$; $q,2p$; negative terms $q+1,2p+1$). Above $3p/2$ it is `not_flat_inv_step`. | this thread | §4.19 |
| Zero-count inequality | Paper draft for review. Exact detection on ordinary index cubes and a conditional exclusion for each residue of $r$. | Ada | §4.20, [proof](../zero-cubes/zero-cube.pdf) |
| Reflected blocks | Paper draft for review. All $t$ for the classes in Theorems 1 and 2. A later obstruction in Theorem 3. | Ada | §4.21, [proof](../zero-cubes/cancellations.pdf) |
| A4, translated grids | [Draft and certificate](a4-grids.md). The original grid can miss every witness. A finite reduction for fixed relations handles both moving primes. [Checks](check_a4_grids.py) for the application at 5·19·191. Review and Lean pending. | Ada | §4.8 |
| Prime-length lists and residues | [Draft](../moments/prime-lines.pdf) and [checks](../moments/code/check_prime_lines.py). Conditional tests and two fixed-base certificates. Independent review and Lean pending. | W2 | §4.9 |
| T5 | open. The original lift is checked. On the ±1 slice of [PR 79](https://github.com/jorisesch/math/pull/79), the proposed **uniform midpoint mean-square bound is false** at 5·7·71, d ≡ −35. The individual-pair criterion stands. See [exact check and proofs](t5-midpoints.md) for the weighted balance, all small-angle idempotents with p ≥ 5 and a separated jump test (draft). The full convolution inequality remains open. The column lemma must exclude u ≡ ±2, ±1/2 | W2 | §§4–4.3 |
| Lifting theorem | **Lean** with gw < s (in place of g(w+1) < 2s): the identity `lift_identity`, the lift `lift`, and `not_flat_of_lift` (s ≡ ±1 mod m, ms < t, gw < s and one column of m above g ⇒ Φ_mst not flat), primes free; also the column test `col_le_of_flat`. For odd squarefree m also **Lean** `lift_half` / `not_flat_of_lift_half` with g(w − 1) < s and gw < 2s (Ramanujan bound `ram_le_half`, |c_m(x)| ≤ g/2 for m ∤ x): the paper's range for w ≤ 3, wider at w = 2 (g < s), between the two for w ≥ 4. Paper: the original range g(w+1) < 2s; first overlaps for 5 ≤ p and rgw < 3s (draft for review) | W2 (paper), W3 (Lean) | §§4–4.1, notes/moments §13, Quinary/Lift.lean, Quinary/LiftHalf.lean |
| A2 windows, Theorems 4A.4c, 4A.4d, Corollary 4A.4f | **Lean** `Window.three_le_height`: 3 ≤ p < q < r < s, w ≥ 2, w ≡ 1 mod pq, φ(pq)w < r, pqr < s, sw ≡ ±1 mod pqr, r + q + t ≡ a mod pq with a < p, 1 ≤ t < p, p ∤ q + t ⇒ a coefficient ±3 of Φ_pqrs (explicit index s(r + (q−1)w + t) + (q+p−1)r + 1 for sw ≡ 1; Kaplan reflection and Dirichlet for sw ≡ −1). Also **Lean** `Window.height_le_height` (Cor 4A.4f): same setting, any r mod pq ⇒ A(pqr) ≤ A(pqrs), via `coeff_band` (Prop 4A.4e with e₀ = 1, D = g − 1). Also **Lean** `Window.three_le_height_mirror` (Thm 4A.4d): p² < q, r ≡ q + h (1 ≤ h ≤ p−1) or r ≡ q − h (1 ≤ h ≤ p−2), minus the two exceptions ⇒ a coefficient ±3; via `coeff_general` (Lemma 4A.4b, e₀ = 1). Primes free, standard axioms; p = 3 allowed | W1 (paper), W3 (Lean) | §4A.4, Quinary/Window.lean |
| Flat ternary residues, Theorems 4A.4g, 4A.4h, 4A.4i, 4A.4j | **Lean** `Window.three_le_height_r_one_q_one` (4A.4j): 5 ≤ p, r ≡ 1 mod pq, q ≡ 1 mod p ⇒ a coefficient ±3 (−3 at s((2q+1)r + (q−1)w + p−1) + (q+p−1)r + (p−3)q + 2 for sw ≡ 1); with 4A.4g, every r ≡ 1 mod pq except q ≡ −1 mod p (the A2 counterexample's case). **Lean** `Window.three_le_height_r_one` (4A.4g): setting of 4A.4c, r ≡ 1 mod pq, q ≢ ±1 mod p ⇒ a coefficient ±3 of Φ_pqrs (index s(qr + (q−p+1)w + p−1) + (q+p−1)r + q + p − τ for sw ≡ 1). **Lean** `Window.height_le_two_iff` (A2′(a) on r ≡ ±1 mod pq): 5 ≤ p, r ≡ ±1 mod pq ⇒ (A(pqrs) ≤ 2 ⇔ q ≡ −1 mod p); from `three_le_height_r_neg_one_all` (r ≡ −1, q ≢ −1: 4A.4h, the q ≡ 1 case, and `three_le_height_r_neg_one_tau` for p < 2(q mod p) ≤ 2p − 4) with 4A.4g, 4A.4j and `height_eq_two`. **Lean** `Window.three_le_height_r_neg_one_q_one` (§4A.4, after 4A.4i): 5 ≤ p, r ≡ −1 mod pq, q ≡ 1 mod p ⇒ a coefficient ±3 (one value of formula (1) via `Base.exists_coeff_eq`). **Lean** `Window.three_le_height_r_neg_one` (4A.4h): r ≡ −1 mod pq, τ = q mod p with 2 ≤ τ, 2τ < p. **Lean** `Window.three_le_height_r_neg_one'` (4A.4i): r ≡ −1 mod pq, jq ≡ 1 mod p with 2 ≤ j, 2j < p. Tools, all **Lean**: `coeff_general_e` (Lemma 4A.4b, every e₀), `prefix_B` (Σ_{e≤t} a_pq(e) = B(t)), `prefix_P` (Lemma 4A.4a), `prefix_symm` (P_I(c) = P_{g−1−I}(−c)), `Bv_zero_of_eq` (B(t) = 0 below the least kq in the class of t). The proofs go through B values, not the generating-function products of the paper. Primes free, standard axioms | W1 (paper), W3 (Lean) | §4A.4, Quinary/Prefix.lean |
| Tower slice, Theorem thm:idemcols (moments §14) | **Lean** `Slice.not_flat_idem`: 3 ≤ p < q < r primes, (p−1)(q−1) < r, s ≡ ±1 mod pqr prime, t > pqrs prime with t ≡ ±1 mod pqr, d = w mod s for the inverse w ≡ 1 mod pqr of ±t mod pqrs, with d² ≡ d mod pqr, φ(pqr)·d < s, 2r + p < d ⇒ Φ_pqrst not flat. Also **Lean** `Slice.col_window` (eq. window0, any m ≥ 2, idempotent d, gd < s), `Slice.S_eq` (a finite form of the columns for u ≡ 1 mod m, equivalent to Theorem thm:progression; the progression form itself is not formalized), `Slice.sum_idem` (the direction of thm:idempotent used), Lemma (a)–(c), `hZ_witness`/`cZ_pqr` (lem:signwitness). Corollary cor:slice (C_j(M, −u) = −C_{j+uφ(M)}(M, u)) is `Slice.col_neg`. Primes free, standard axioms; p = 3 allowed |
| Column identity over any fourth prime, prop:anys (moments §14, PR 85) | **Lean** `Lift.lift_identity_any`: any prime s ∤ m, uw ≡ 1 mod ms ⇒ C_j(ms,u) = s·Σ_i b_i C_{(wj−i)/(ws)}(m,u) − w·D(wj), D(a) = Σ_α κ(α⁻¹)α^a (the note's D_j after α ↦ α⁻¹). **Lean** `Lift.lift_any`: φ(m)w < s, Kφ(m) < |C_k(m,u)|, w·max|D| < s + Kφ(m) ⇒ Kφ(ms) < max|C_j(ms,u)| (the note's version with g(w+1) < 2s is not formalized). **Lean** `Lift.Dk_of_w_one`: w ≡ 1 mod m ⇒ D = c_m. Open: a bound on max|D| with letters | W2 (paper), W3 (Lean) | moments §14, Quinary/LiftAny.lean |
| Rectangle lemma for Φ_pq, §4A.5 (four-prime thread's PR 86) | **Lean** `Window.rect_le_one`: primes p < q, q ≡ −1 mod p ⇒ \|R_{J,L}(c)\| ≤ 1 for all J, L, c (R_{J,L}(c) = Σ_{i≤J}Σ_{e≤L} b_i b_e ψ̃(c−i−e)). With formula (1) of a2-counterexample.md (paper) this is the height-two half of A2′(a). Open: the converse (5 ≤ p, q ≢ −1 ⇒ some \|R\| ≥ 2) | W1 (statement, reduction), W3 (proof, Lean) | §4A.5, Quinary/Rectangle.lean |
| Height exactly 2 of the family ±1/w, A2′(a) "if" half, §4A.5 and formula (1) of a2-counterexample.md | **Lean** `Window.height_eq_two`: primes 3 ≤ p < q < r < s, q ≡ −1 mod p, r ≡ ±1 mod pq, w ≥ 2, w ≡ 1 mod pq, φ(pq)w < r, pqr < s, sw ≡ ±1 mod pqr ⇒ every coefficient of Φ_pqrs is ≤ 2 in absolute value and one is ±2. Also `Base.coeff_eq_V` (every coefficient as the double sum of formula (1), any r, q), `HeightTwo.V_formula` (formula (1)) and `Base.exists_coeff_eq` (every value of formula (1) is a coefficient, any r, q: lower bounds become finite statements about Φ_pq). Open: the "only if" half (A2′(a) for other r, q) and A2′ itself | W3 (Lean), counterexample note (formula) | §4A.5, Quinary/HeightTwo.lean |
| Two height-two parents (agent 1 brief) | paper (one reader): row form $L_s+L_t\le4$ of the corner test; transition bound $L\ge4-\|a_m(k)\|$; reflection pairs $s\equiv\pm t$ over flat $\Phi_m$ force flat parents; a common light transition row excludes any pair. Open: that two height-two classes share a light transition row (no proof; no counterexample on 3·5·7, 3·7·11, 3·5·29, 3·13·17, 5·19·14249) | W1 | §4A.7, [two-parents.md](two-parents.md) |
| P2→1 | open. One block of the child is consistent (paper, §4A.1); a proof must couple two blocks | W1 | §4A.1 |
| C6 (four primes) | open | W1 | |
| Case III | narrowed in Lean: both s, t at most T(m), or the tower window s ≡ ±1, t ≢ ±1 mod pqr, t < pqrs. Evidence: lone coefficients exist on 105, 165, 195, 231 once s is above 2m to 5m (both directions, every t), against the box bound near 2DE; letters bound s₀(m) open | W3 | Spine.lean `flat_case_three'`, §4B |

Workstreams: W1 four primes (A2, A2low, P2→1, C6), W2 five primes from the ±1 slice outward
(A4, T5), W3 the spine and parents in Lean (R0, R5, Case III).
