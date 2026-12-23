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
  No spine yet.
- **p = 3** is outside the spine: A2 fails there (height-two classes other than ±1 exist), so
  it needs an explicit list X(m) of classes and the corner identities (A3) on X(m) × X(m).

The open lemmas, as stated in Spine.lean:

- **A2** (four primes, height two). For primes 5 ≤ p < q < r and a prime s with pqr < s:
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
| R3 | A4 | extend the four rows of quinary-not-flat/wraps.tex to every residue of w = t⁻¹ mod s; leftover Farey arcs by the two-term lemma | high priority; needed for s < t < pqrs, which columns cannot reach |
| R4 | T5 | lifting of column sums from base n to base ns | **promoted**, see §4 |
| R5 | Case III, A2low | lone monomials below the thresholds | first part in Lean (PR 72); next: lower thresholds |
| R6 | A2 via P2→1 | a parent coefficient ±2 next to a flat child | started: one block of the child gives no contradiction (the forced pattern extends by an n-periodic correction), so a proof must use two blocks or the whole walk |

**Dead, do not restart:** R1 as stated; mean square or energy alone; sup norm and values on the
unit circle; Kronecker-type caps on conjugates; weight mod 2; one-frequency tests; residue
families one at a time; computations on fixed bases presented as progress.

## 4. The lifting theorem (R4)

**Theorem** (paper; proof by a model of OpenAI, identity and proof checked by a Claude thread
on 2026-12-23, no Lean yet). Let 1 < n be odd and squarefree, g = φ(n), s a prime with
s ≡ ±1 mod n, and u a unit mod ns whose positive inverse w mod ns satisfies 2 ≤ w. Put
B_w = Φ_n(X^w)/Φ_n(X) = Σ b_i X^i. If g(w + 1) < 2s and K·g < max_k |C_k(n, u)| for an integer
1 ≤ K, then K·φ(ns) < max_j |C_j(ns, u)|.

The proof is the exact identity
C_j(ns, u) = s·Σ_{i ≡ wj mod s} b_i·C_{(wj − i)(ws)⁻¹}(n, u) − w·c_n(wj − τ)
(τ = 0 for s ≡ 1, τ = (1 − w)(n − g) for s ≡ −1, c_n a Ramanujan sum), and a support index of
B_w alone mod s. Since |C_j(N, u)| ≤ φ(N)·A(Nt) for a prime N < t in class u, the case n = pqr,
K = 1 proves Φ_pqrst non-flat for every such t: an infinite family inside T5.

**On the ±1 slice** (paper, checked for both signs): for u ≡ ±1 mod n and w = u⁻¹ mod ns,
C(J) = Σ_i b_i·c_ns(J − i), so the column depends only on B_w and Ramanujan sums.

**Open question:** does the column at level ns exceed φ(ns) when several terms of B_w overlap
mod s, that is past g(w + 1) < 2s? Evidence so far says yes and more: on n = 105, s = 211 and
n = 231, s = 461 every class except ±1 has a column above φ(ns), including the classes
u ≡ ±1 mod n where the lower column is blind; with n a product of two primes some classes stay
blind (for example w = n + 1). The lemma T5 needs, in letters: for n = pqr, s ≡ ±1 mod n and
u ≢ ±1 mod ns, some column exceeds φ(ns). It must exclude u ≡ ±2 and ±1/2, where the column can stay below φ(ns) (evidence). The column test only reaches pqrs < t.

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
| R0 spine | Lean (PR 72, merged) | W3 | Quinary/Spine.lean |
| Parents without spacing | Lean (PR 72, merged) | W3 | Quinary/ParentLone.lean |
| A2 | open (R1 refuted; R2 redesigned; R6 started) | W1 | |
| A2low | open | W1, W3 | |
| A3 (p = 3) | open | later | |
| A4 | open; column route reduced to one convolution inequality on the ±1 classes (evidence, no proof); s < t < pqrs still needs R3 | W2 | |
| T5 | open; lifting theorem gives an infinite family; column route reduced to one convolution inequality on the ±1 classes (evidence, no proof); the column lemma must exclude u ≡ ±2, ±1/2 | W2 | §4 |
| Lifting theorem | paper, checked; overlap case open | W2 | §4; notes/moments §13 (PR 74, open) |
| P2→1 | open; one-block analysis gives no contradiction | W1 | |
| C6 (four primes) | open | W1 | |
| Case III | no spine | W3 | |

Workstreams: W1 four primes (A2, A2low, P2→1, C6), W2 five primes from the ±1 slice outward
(A4, T5), W3 the spine and parents in Lean (R0, R5, Case III).
