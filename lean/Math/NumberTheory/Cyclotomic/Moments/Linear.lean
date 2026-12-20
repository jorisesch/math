import Math.NumberTheory.Cyclotomic.Quinary.Basic

/-!
# Moments of `Φ_{Mt}` are affine in `t` on each residue class

Let `M ≥ 2` and let `t` be a prime not dividing `M`. The residue-class formula
(`Quinary.class_formula`) writes the coefficient of `X^(t k + c)` of `Φ_{Mt}`, for `c < t`, as a
value `walk M t k c` that depends on `t` and `c` only through their residues mod `M`.
Cutting the coefficient list of `Φ_{Mt}` into the `φ(M)` blocks `[t k, t k + t)` and counting
how often each residue occurs in a block gives, for every function `f : ℤ → ℤ`,

  `∑_{m < φ(M) (t + M d)} f(a_{M(t+Md)}(m)) = ∑_{m < φ(M) t} f(a_{Mt}(m))
      + d · ∑_{k < φ(M)} ∑_{x < M} f(walk M t k x)`

whenever `t` and `t + M d` are both primes not dividing `M` (`moment_shift`).
The range `m < φ(M) t` covers every coefficient: the degree of `Φ_{Mt}` is `φ(M)(t-1)`.
So for `f 0 = 0` the left side is the full moment `∑_m f(a_{Mt}(m))`.

Taking `f a = a^4 - a^2`, the fourth-moment defect `D = ∑ a^4 - ∑ a^2`, which is `0` exactly
when `Φ` is flat, can only grow along a residue class (`defect_mono`).
-/

open Polynomial Finset

namespace Moments

open Quinary

/-- The walk vector: the value of the coefficient of `Φ_{Mt}` at `t k + x` for `t ≡ u (mod M)`. -/
noncomputable def walk (M u k x : ℕ) : ℤ :=
  - ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j * (psi M).coeff ((u * (k - j) + x) % M)

lemma walk_mod (M u k x : ℕ) : walk M u k x = walk M (u % M) k (x % M) := by
  unfold walk
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 2
  conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod]
  simp only [Nat.mod_mod]

/-- The coefficients of `Φ_{Mt}` are the walk values. -/
lemma coeff_eq_walk {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M) (k c : ℕ)
    (hc : c < t) :
    (cyclotomic (M * t) ℤ).coeff (t * k + c) = walk M (t % M) k (c % M) := by
  rw [class_formula hM ht hdiv k c hc, ← walk_mod]
  rfl

/-- A sum over `range (P t)` cut into `P` blocks of length `t`. -/
lemma sum_range_blocks (F : ℕ → ℤ) (t P : ℕ) :
    ∑ m ∈ range (P * t), F m = ∑ k ∈ range P, ∑ c ∈ range t, F (t * k + c) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm t P]

/-- A full window of `M` consecutive residues sums to the sum over all residues. -/
lemma sum_window (G : ℕ → ℤ) (M a : ℕ) :
    ∑ i ∈ range M, G ((a + i) % M) = ∑ x ∈ range M, G x := by
  induction a with
  | zero =>
    refine sum_congr rfl fun i hi => ?_
    rw [zero_add, Nat.mod_eq_of_lt (mem_range.1 hi)]
  | succ a ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun i => G ((a + i) % M)) M
    have h2 := sum_range_succ' (fun i => G ((a + i) % M)) M
    have hM : (a + M) % M = (a + 0) % M := by simp
    rw [hM] at h1
    have : ∑ i ∈ range M, G ((a + (i + 1)) % M) = ∑ i ∈ range M, G ((a + i) % M) := by
      linarith
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- Adding `d` full periods to a range of residues adds `d` times the full sum. -/
lemma sum_range_mod_periods (G : ℕ → ℤ) (M n d : ℕ) :
    ∑ c ∈ range (n + M * d), G (c % M) = ∑ c ∈ range n, G (c % M) + d * ∑ x ∈ range M, G x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, sum_range_add, ih, sum_window G M (n + M * d)]
    push_cast
    ring

/-- One block of `Φ_{Mt}` written through the walk. -/
lemma block_sum {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M) (f : ℤ → ℤ) (k : ℕ) :
    ∑ c ∈ range t, f ((cyclotomic (M * t) ℤ).coeff (t * k + c))
      = ∑ c ∈ range t, f (walk M (t % M) k (c % M)) :=
  sum_congr rfl fun c hc => by rw [coeff_eq_walk hM ht hdiv k c (mem_range.1 hc)]

/-- **Moments are affine along a residue class.** -/
theorem moment_shift {M t d : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (ht' : (t + M * d).Prime) (hdiv' : ¬ (t + M * d) ∣ M) (f : ℤ → ℤ) :
    ∑ m ∈ range (M.totient * (t + M * d)), f ((cyclotomic (M * (t + M * d)) ℤ).coeff m)
      = ∑ m ∈ range (M.totient * t), f ((cyclotomic (M * t) ℤ).coeff m)
        + d * ∑ k ∈ range M.totient, ∑ x ∈ range M, f (walk M t k x) := by
  rw [sum_range_blocks, sum_range_blocks, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [block_sum hM ht' hdiv' f k, block_sum hM ht hdiv f k,
    sum_range_mod_periods (fun x => f (walk M ((t + M * d) % M) k x)) M t d]
  have hmod : (t + M * d) % M = t % M := by simp
  rw [hmod]
  congr 2
  refine sum_congr rfl fun x hx => ?_
  rw [walk_mod M t k x, Nat.mod_eq_of_lt (mem_range.1 hx)]

lemma pow_four_sub_sq_nonneg (a : ℤ) : 0 ≤ a ^ 4 - a ^ 2 := by
  have h : a ^ 4 - a ^ 2 = a ^ 2 * (a ^ 2 - 1) := by ring
  rw [h]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have : 1 ≤ a ^ 2 := by
      have := sq_pos_of_ne_zero ha
      omega
    positivity

/-- **The flatness defect `∑ a⁴ - ∑ a²` can only grow along a residue class.** -/
theorem defect_mono {M t d : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (ht' : (t + M * d).Prime) (hdiv' : ¬ (t + M * d) ∣ M) :
    ∑ m ∈ range (M.totient * t),
        ((cyclotomic (M * t) ℤ).coeff m ^ 4 - (cyclotomic (M * t) ℤ).coeff m ^ 2)
      ≤ ∑ m ∈ range (M.totient * (t + M * d)),
        ((cyclotomic (M * (t + M * d)) ℤ).coeff m ^ 4
          - (cyclotomic (M * (t + M * d)) ℤ).coeff m ^ 2) := by
  rw [moment_shift hM ht hdiv ht' hdiv' (fun a => a ^ 4 - a ^ 2)]
  have : 0 ≤ (d : ℤ) * ∑ k ∈ range M.totient, ∑ x ∈ range M,
      (walk M t k x ^ 4 - walk M t k x ^ 2) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      pow_four_sub_sq_nonneg _)
  linarith

end Moments
