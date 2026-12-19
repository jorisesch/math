import Math.NumberTheory.Cyclotomic.QuaternaryBound.Main

/-!
# The constant 1/3 for four primes, by halving

Main results: `half_step` and `quaternary_bound_third`.

Let Φ·(1 − X^M) = f(X^s)·Ψ with deg f < M and s prime to M. In each residue class modulo M the
coefficients of F = f(X^s)·Ψ sum to zero, because F is a multiple of 1 − X^M. A coefficient of Φ
is a sum of coefficients of F over the part of the class below it, and minus the sum over the
part above it. Each coefficient of Ψ meets a class in at most one nonzero coefficient of f(X^s).
So twice a coefficient of Φ is at most (height of f)·(absolute coefficient sum of Ψ).

For Φ_pqrs this gives 3·|a| ≤ p³·q.
-/

open Polynomial Finset

namespace QuaternaryBound

/-- The polynomial whose coefficients are the absolute values of those of `f`. -/
noncomputable def absPoly (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (f.natDegree + 1), C |f.coeff i| * X ^ i

lemma coeff_absPoly (f : ℤ[X]) (j : ℕ) : (absPoly f).coeff j = |f.coeff j| := by
  rw [absPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : j < f.natDegree + 1
  · rw [sum_eq_single_of_mem j (mem_range.2 hj) (fun i _ hij => by simp [Ne.symm hij])]
    simp
  · rw [sum_eq_zero (fun i hi => by
      have : j ≠ i := by have := mem_range.1 hi; omega
      simp [this])]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma nonneg_absPoly (f : ℤ[X]) : Nonneg (absPoly f) := fun j => by
  rw [coeff_absPoly]; exact abs_nonneg _

lemma natDegree_absPoly_le (f : ℤ[X]) : (absPoly f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_absPoly, coeff_eq_zero_of_natDegree_lt hj]; simp

lemma nonneg_expand {s : ℕ} (hs : 0 < s) {f : ℤ[X]} (hf : Nonneg f) : Nonneg (expand ℤ s f) := by
  intro j
  rw [coeff_expand hs]
  split_ifs
  · exact hf _
  · exact le_rfl

/-- |coefficient of f(X^s)·W| ≤ coefficient of |f|(X^s)·W, for W with nonnegative coefficients. -/
lemma abs_coeff_expand_mul_le {s : ℕ} (hs : 0 < s) (f : ℤ[X]) {W : ℤ[X]} (hW : Nonneg W) (t : ℕ) :
    |(expand ℤ s f * W).coeff t| ≤ (expand ℤ s (absPoly f) * W).coeff t := by
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hW _), coeff_expand hs, coeff_expand hs]
  split_ifs
  · rw [coeff_absPoly]
  · simp

/-- **Halving step.** If Φ·(1 − X^M) = f(X^s)·(P − N) with P, N having nonnegative coefficients,
deg f < M, s prime to M and every coefficient of f at most C in size, then
2·|coefficient of Φ| ≤ C·(P(1) + N(1)). -/
theorem half_step {M s : ℕ} (hM : 0 < M) (hs : 0 < s) (hcop : Nat.Coprime s M) {f Φ P N : ℤ[X]}
    (hdeg : f.natDegree < M) {C : ℤ} (hC : ∀ j, |f.coeff j| ≤ C) (hP : Nonneg P) (hN : Nonneg N)
    (hid : Φ * (1 - X ^ M) = expand ℤ s f * (P - N)) (n : ℕ) :
    2 * |Φ.coeff n| ≤ C * (P.eval 1 + N.eval 1) := by
  set E := expand ℤ s f
  set Ea := expand ℤ s (absPoly f)
  set K := Φ.natDegree + 1
  set L := n + 1
  set b := n + M * K
  -- φ i = coefficient of Φ at b − M·i
  set φ : ℕ → ℤ := fun i => (Φ * X ^ (M * i)).coeff b
  set τ : ℕ → ℤ := fun i => (E * (P - N) * X ^ (M * i)).coeff b
  have hτ : ∀ i, τ i = φ i - φ (i + 1) := by
    intro i
    have h : E * (P - N) * X ^ (M * i) = Φ * X ^ (M * i) - Φ * X ^ (M * (i + 1)) := by
      rw [← hid]; ring
    simp only [τ, φ]
    rw [h, coeff_sub]
  have hK1 : 1 ≤ M * K := Nat.mul_pos hM (Nat.succ_pos _)
  have hKK : K ≤ M * K := Nat.le_mul_of_pos_left K hM
  have hφ0 : φ 0 = 0 := by
    simp only [φ, mul_zero, pow_zero, mul_one]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hφK : φ K = Φ.coeff n := by
    simp only [φ, coeff_mul_X_pow']
    rw [if_pos (by omega : M * K ≤ b)]
    congr 1; omega
  have hφend : φ (K + L) = 0 := by
    simp only [φ, coeff_mul_X_pow']
    rw [if_neg]
    have : L ≤ M * L := Nat.le_mul_of_pos_left L hM
    rw [mul_add]; omega
  have hS1 : ∑ i ∈ range K, τ i = -Φ.coeff n := by
    simp_rw [hτ]
    rw [sum_range_sub', hφ0, hφK]; ring
  have hSall : ∑ i ∈ range (K + L), τ i = 0 := by
    simp_rw [hτ]
    rw [sum_range_sub', hφ0, hφend]; ring
  have hS2 : ∑ i ∈ range L, τ (K + i) = Φ.coeff n := by
    have := sum_range_add τ K L
    rw [hSall, hS1] at this; linarith
  -- bound each term
  have hterm : ∀ i, |τ i| ≤ (Ea * P * X ^ (M * i)).coeff b + (Ea * N * X ^ (M * i)).coeff b := by
    intro i
    simp only [τ, coeff_mul_X_pow']
    split_ifs
    · rw [mul_sub, coeff_sub]
      exact (abs_sub _ _).trans
        (add_le_add (abs_coeff_expand_mul_le hs f hP _) (abs_coeff_expand_mul_le hs f hN _))
    · simp
  -- sum of the bounds
  have hG : ∀ j, |(Ea * geomP M (K + L)).coeff j| ≤ C := by
    intro j
    refine coeff_expand_geom hs hcop ((natDegree_absPoly_le f).trans_lt hdeg) (fun i => ?_) _ j
    rw [coeff_absPoly, abs_abs]; exact hC i
  have hsum : ∀ {W : ℤ[X]}, Nonneg W →
      ∑ i ∈ range (K + L), (Ea * W * X ^ (M * i)).coeff b ≤ C * W.eval 1 := by
    intro W hW
    have e : ∑ i ∈ range (K + L), (Ea * W * X ^ (M * i)).coeff b
        = ((Ea * geomP M (K + L)) * W).coeff b := by
      refine (finsetSum_coeff (range (K + L)) (fun i => Ea * W * X ^ (M * i)) b).symm.trans ?_
      refine congrArg (fun Q : ℤ[X] => Q.coeff b) ?_
      rw [geomP, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [← pow_mul]; ring)
    rw [e]
    exact (le_abs_self _).trans (coeff_mul_le hG hW b)
  have h1 : |∑ i ∈ range K, τ i| + |∑ i ∈ range L, τ (K + i)| ≤ ∑ i ∈ range (K + L), |τ i| := by
    rw [sum_range_add (fun i => |τ i|) K L]
    exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
  have h2 : ∑ i ∈ range (K + L), |τ i| ≤ C * P.eval 1 + C * N.eval 1 := by
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hsum hP) (hsum hN)
  rw [hS1, hS2, abs_neg] at h1
  linarith

/-- **The constant 1/3 for four primes.** For primes p < q < r < s, every coefficient a of
Φ_pqrs satisfies 3·|a| ≤ p³·q, i.e. A(pqrs) ≤ p³·q/3. -/
theorem quaternary_bound_third {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    3 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q := by
  set Φ := cyclotomic (p * q * r * s) ℤ
  set M := p * q * r with hM
  have hM1 : 1 < M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    rw [hM]; omega
  have hcop : Nat.Coprime s M := by
    rw [hM]
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
    all_goals exact (Nat.coprime_primes hs (by assumption)).2 (by omega)
  obtain ⟨a, b, a', b', ha, hb, hab⟩ := exists_lam_leung hp hq (by omega)
  set U := geomP p a * geomP q b
  set V := X * (geomP p a' * geomP q b')
  set Er := geomP r p
  have hU : Nonneg U := (nonneg_geomP _ _).mul (nonneg_geomP _ _)
  have hV : Nonneg V := by
    have := (nonneg_X_pow 1).mul ((nonneg_geomP p a').mul (nonneg_geomP q b'))
    simpa using this
  have hEr : Nonneg Er := nonneg_geomP _ _
  have hXEr : Nonneg ((X : ℤ[X]) ^ (q * r) * Er) := (nonneg_X_pow _).mul hEr
  set P := U * Er + V * (X ^ (q * r) * Er)
  set N := V * Er + U * (X ^ (q * r) * Er)
  have hP : Nonneg P := fun i => by
    simp only [P, coeff_add]; exact add_nonneg ((hU.mul hEr) i) ((hV.mul hXEr) i)
  have hN : Nonneg N := fun i => by
    simp only [N, coeff_add]; exact add_nonneg ((hV.mul hEr) i) ((hU.mul hXEr) i)
  have eP : P.eval 1 = ((a * b : ℕ) + (a' * b' : ℕ)) * p := by
    simp [P, U, V, Er, eval_geomP]; ring
  have eN : N.eval 1 = ((a * b : ℕ) + (a' * b' : ℕ)) * p := by
    simp [N, U, V, Er, eval_geomP]; ring
  have hid : (C 3 * Φ) * (1 - X ^ M) = expand ℤ s (C 3 * cyclotomic M ℤ) * (P - N) := by
    rw [mul_assoc, quaternary_identity hp hq hr hs hpq hqr hrs,
      lam_leung hp hq (by omega) ha hb hab]
    simp only [map_mul, expand_C, P, N, U, V, Er]
    ring
  have hdeg : (C 3 * cyclotomic M ℤ).natDegree < M :=
    calc (C 3 * cyclotomic M ℤ).natDegree ≤ (cyclotomic M ℤ).natDegree := natDegree_C_mul_le _ _
      _ < M := by rw [natDegree_cyclotomic]; exact Nat.totient_lt M hM1
  have hC : ∀ j, |(C 3 * cyclotomic M ℤ).coeff j| ≤ 2 * (p : ℤ) := by
    intro j
    rw [coeff_C_mul, abs_mul]
    simpa using dt_two_thirds hp hq hr hpq hqr j
  have key := half_step (by omega) hs.pos hcop hdeg hC hP hN hid n
  rw [coeff_C_mul, abs_mul, eP, eN] at key
  have hcount := lam_leung_count hp hq ha hb hab
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have h3 : |(3 : ℤ)| = 3 := by norm_num
  rw [h3] at key
  have : 2 * (3 * |Φ.coeff n|) ≤ 2 * (p ^ 3 * q) := by
    calc 2 * (3 * |Φ.coeff n|)
        ≤ 2 * p * (((a * b : ℕ) + (a' * b' : ℕ)) * p + ((a * b : ℕ) + (a' * b' : ℕ)) * p) := key
      _ = 2 * p ^ 2 * (2 * ((a * b : ℕ) + (a' * b' : ℕ) : ℤ)) := by ring
      _ ≤ 2 * p ^ 2 * (p * q) := by gcongr
      _ = 2 * (p ^ 3 * q) := by ring
  linarith

end QuaternaryBound
