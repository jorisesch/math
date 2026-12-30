# Proof plan: b 3076 3079 < 0 from the kernel certificate

Notation: n = 3076, q = 3079, P = primes ≤ n, for t | n put L = n / t. For a set S of primes,
F_S(y) = ∏_{e | ∏S} (1 − y^e)^{μ(e)} (a polynomial divided by a polynomial, constant term 1, so a unit
power series over ℤ). `cost_t p = 0` if p | t, else p.

## R1. From b to subset sums (cyclotomic algebra)
For d | M n with rad d = s (squarefree, primes S) and d = s·t:
Φ_d(x) = Φ_s(x^t), so [x^n] Φ_d = [y^L] Φ_s if t | n, else 0. Φ_{sq}(y) = Φ_s(y^q)/Φ_s(y) and
q > n ≥ L gives Φ_{sq} ≡ Φ_s(0)·Φ_s^{-1} mod y^{L+1}. Φ_s = F_S^{μ(s)} for s > 1. Hence

  2 b / M = Σ_{t | n} (1/t) Σ_{primes(t) ⊆ S ⊆ P} (1/∏S) [y^L](F_S + F_S^{-1})   (L ≥ 2; t = n has L = 1:
  check the s = 1 term by hand).

Multiply by ∏_{p∈P} p: weight ∏_{p ∉ S} p = ∏_{p∉S} cost_t p (cost 0 forces p ∈ S when p | t).

## R2. Prime 2
For odd S, F_{S∪2}(y) = F_S(−y)^{-1}, so [y^L] F_{S∪2}^z = (−1)^L [y^L] F_S^{−z}; summing z = ±1:
pair weight cost_t 2 + (−1)^L.

## R3. Primes > L
F_{S∪p} ≡ F_S mod y^{p}; for p > L the prime only contributes the factor cost_t p + 1.

## R4. Depth-first evaluation (exact algebra)
Enumerate odd primes ≤ L. At a node with chosen set S and smallest undecided small prime p, every
undecided q with q > L / p (so q² > L) is folded in: F_{V∪q}^z = F_V^z · F_V^{−z}(y^q) and
F_V^{−z} ≡ F_S^{−z} mod y^{⌊L/q⌋+1} for every later V (all later primes exceed L/q). So the sum over
q's two choices is the factor cost_t q + G(y^q) with G = F_S^{−z} truncated (`large`). Branching on p:
exclude = weight p (if cost ≠ 0), include = multiply by F_S^{z}(y^p)^{-1}... i.e. by ∏_{d | ∏S}(1 − y^{pd})^{−z μ(d)}
(`steps` on a, `gsteps` on G, `mkNew`/`keep` on the term list).
Claim: `visit` returns Σ_{S} wt(S) [y^L] F_S^z · (scaling), up to the error bound.

## R5. Fixed point and packing (Packed.lean, Ops.lean)
- Packed slots: N = ofDig (2^W) (bdig h c) (L+1); residues `RepE` in ZMod (2^W)^(L+1):
  sub1/add1/invLoop/binom (done), mulP (done: mulP_repE), floorshift (done), rangeOK_spec (done).
- Exactness: residue + slot bound ⇒ actual digits (digits_of_modEq, done). Slot bounds come from
  `fits a g1`: |a|∞·g1 < h, g1 ≥ ‖multiplier‖₁ (TODO: fits_spec, l1_spec, okb_spec, PG ops).
- Error: invariant |a_i − 2^{F−Σsh} f_i| ≤ E with f the exact series; large step E ← ⌈E g1 / 2^sh⌉ + 1,
  branch E ← E b1 (TODO).
- Stored states: the kernel checks `stateAt … = some (levels, literal)` and `taskFrom … literal path = value`;
  need visit = Σ over depth-d paths of descend-then-visit (TODO, generic).

## R6. Final arithmetic
Σ_t scale_t (S_t ± E_t) < 0 with scale_t = 2^{S−F} L w2 extra / t (exact rationals; decide).

## Order of work
R5 lemmas (mechanical, partly done) → R4 exact identity → R1–R3 → assembly in one file for 4.33.1.

## R4/R5 invariant (decided 2026-12-30)
Exact side lives in PowerSeries ℚ; `Tz S z` (Reduction.lean) is T_S^{±1} = Pos/Neg or Neg/Pos.
Key identity: Tz (insert p S) z = Tz S z * PowerSeries.expand p (Tz S (!z)) (from pos_insert/neg_insert),
and expand_p f ≡ 1 mod X^p when cc f = 1, so adding primes ≥ m does not change Tz mod X^m.
Node of `visit` at level k: included small primes S, remaining primes R (branch primes of levels ≥ k
plus large primes of the batches of levels ≥ k), accumulated exact series A, global exponent e_k = F − Σ sh
of popped batches. Target(node) = Σ_{U ⊆ R} Π_{p ∈ R\U} cost p · [y^L](A · Tz(S∪U) z / Tz S z).
Invariants on the state s: slots of s.a are integers α with |α_i − 2^{e} [y^i]A| ≤ s.E (i ≤ L);
s.G = T_S^{−z} mod y^{len}; s.terms = (d, μ d) for d | ∏S, d ≤ L; s.wt = product of excluded costs.
Large pop q: A ← A·(cost q + expand_q(T_S^{−z})), E ← ⌈E g1 / 2^sh⌉ + 1 (floor rounding, ‖g‖₁ ≤ g1).
Include p: A ← A·expand_p(T_S^{−z}) (binomial steps are exact), E ← E·b1. `fits` gives |α|∞·g1 < h,
so every slot stays in range and the residue lemmas give exact digits. Levels from `setup` must satisfy
a decidable well-formedness predicate (popped q have q·p > L for every later branch prime p, batches
cover all primes with q² > L, branch primes ascending): check it by `decide +kernel`.
