import Math.NumberTheory.Cyclotomic.Quinary.SmallFour

/-!
# The tail sums `W_z(d)`

For primes `p < q` put `P = Φ_pq = ∑ b_j X^j`, `g = (p - 1)(q - 1)`, and let `c_z` be the
coefficients of `1/P`. The tail sums are `W_z(d) = ∑_{d ≤ j ≤ z} b_j c_{z - j}`
(`Quinary.SmallFour.Wt`). This file proves

* `Wt_eq_W`: for `z > 0` not divisible by `pq`, `W_z(d)` is the sum `ElderSix.W (z mod pq) d`;
* `Wt_dvd`: `W_z(d) = -1` for `pq ∣ z`, `1 ≤ d ≤ g`;
* `sum_Wt`: `∑_{d = 1}^{g} W_z(d) = λ(z)`, where `λ(z) = -(1 - p[p ∣ z])(1 - q[q ∣ z])` is the
  coefficient of `X P'/P`.
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

variable {p q : ℕ}

lemma Wt_of_lt {z d : ℕ} (h : z < d) : Wt p q z d = 0 := by
  rw [Wt, Ico_eq_empty (by omega), sum_empty]

lemma Wt_of_gt (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z d : ℕ}
    (h : (p - 1) * (q - 1) < d) : Wt p q z d = 0 := by
  rw [Wt]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_Ico] at hj
  rw [b_of_gt hp hq hpq (by omega), zero_mul]

/-- The complete convolution `∑_{j ≤ z} b_j c_{z - j}` vanishes for `z > 0`. -/
lemma conv_zero (hp : p.Prime) (hq : q.Prime) {z : ℕ} (hz : 0 < z) :
    ∑ j ∈ range (z + 1), b p q j * cz p q (z - j) = 0 := by
  have h := periodic_convolution (two_le_mul2 hp hq) (N := z) hz
  rw [← sum_range_reflect] at h
  rw [← neg_eq_zero, ← sum_neg_distrib, ← h]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show z - (z + 1 - 1 - j) = j by omega, show z + 1 - 1 - j = z - j by omega, b, cz]
  ring

/-- A tail is minus the head. -/
lemma Wt_eq_neg_head (hp : p.Prime) (hq : q.Prime) {z d : ℕ} (hz : 0 < z) (hd : d ≤ z + 1) :
    Wt p q z d = - ∑ j ∈ range d, b p q j * cz p q (z - j) := by
  have h := conv_zero hp hq hz
  rw [← sum_range_add_sum_Ico _ hd] at h
  rw [Wt]
  linarith

lemma Wt_eq_W (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z d : ℕ} (hz : 0 < z)
    (hn : ¬ p * q ∣ z) (hd : d ≤ z + 1) (hdg : d ≤ (p - 1) * (q - 1) + 1) :
    Wt p q z d = W p q (z % (p * q)) d := by
  rw [Wt_eq_neg_head hp hq hz hd, W]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [cz, psi_pq_kappa hp hq hpq hn (by omega) (by omega)]

lemma Wt_dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z d : ℕ} (hz : 0 < z)
    (hn : p * q ∣ z) (hd1 : 1 ≤ d) (hdg : d ≤ (p - 1) * (q - 1)) : Wt p q z d = -1 := by
  have hnz : p * q ≤ z := Nat.le_of_dvd hz hn
  have hpq' := pq_eq hp.pos hq.pos
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rw [Wt_eq_neg_head hp hq hz (by omega), sum_eq_single_of_mem 0 (mem_range.2 hd1)]
  · rw [b_zero hp hq, Nat.sub_zero, cz, Nat.mod_eq_zero_of_dvd hn,
      psi_coeff_zero (two_le_mul2 hp hq)]
    norm_num
  · intro j hj hj0
    rw [mem_range] at hj
    obtain ⟨m, rfl⟩ := hn
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e1 : p * q * (m' + 1) - j = (p * q - j) + p * q * m' := by
      rw [Nat.mul_succ]; omega
    rw [cz, e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      psi_pq_coeff hp hq hpq, if_neg (by omega), if_neg (by omega)]
    simp

/-! ### The logarithmic derivative -/

/-- `λ(z)`, the coefficient of `X P'/P` at `z > 0`. -/
def lam (p q z : ℕ) : ℤ :=
  (if p ∣ z then (p : ℤ) else 0) + (if q ∣ z then (q : ℤ) else 0)
    - (if p * q ∣ z then ((p * q : ℕ) : ℤ) else 0) - 1

/-- A convolution with a periodic sequence is one coefficient of a product. -/
lemma conv_mod (F ψ : ℤ[X]) {M : ℕ} (hM : 0 < M) (hψ : ψ.natDegree < M)
    (hF : (F * ψ).natDegree < M) (N : ℕ) :
    ∑ i ∈ range (N + 1), F.coeff (N - i) * ψ.coeff (i % M) = (F * ψ).coeff (N % M) := by
  have h1 : ∀ i ∈ range (N + 1), F.coeff (N - i) * ψ.coeff (i % M)
      = ∑ l ∈ range (N / M + 1),
          if l * M ≤ i then F.coeff (N - i) * ψ.coeff (i - l * M) else 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_shift_eq_mod hM hψ (by omega : i ≤ N), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm, ← sum_shift_eq_mod hM hF (le_refl N)]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have hlN : l * M ≤ N := (Nat.le_div_iff_mul_le hM).1 (Nat.lt_succ_iff.1 hl)
  rw [if_pos hlN, mul_comm F ψ, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => ψ.coeff x * F.coeff y),
    ← sum_range_add_sum_Ico _ (show l * M ≤ N + 1 by omega),
    sum_eq_zero (s := range (l * M)) (fun i hi => by
      rw [mem_range] at hi; rw [if_neg (by omega)]), zero_add, sum_Ico_eq_sum_range,
    show N + 1 - l * M = N - l * M + 1 by omega]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [if_pos (by omega), mul_comm]
  congr 2 <;> omega

/-- `P' ψ_pq` as an explicit polynomial. -/
lemma deriv_mul_psi (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    derivative (cyclotomic (p * q) ℤ) * psi (p * q)
      = C ((p * q : ℕ) : ℤ) * X ^ (p * q - 1)
        - C (p : ℤ) * X ^ (p - 1) * expand ℤ p (cyclotomic q ℤ)
        - C (q : ℤ) * X ^ (q - 1) * expand ℤ q (cyclotomic p ℤ)
        + ∑ y ∈ range (p * q), X ^ y := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hdivq : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have hdivp : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have hψ : psi (p * q) * (X - 1) = (X ^ p - 1) * (X ^ q - 1) := by
    rw [psi_mul_prime hp.pos hq hdivq, psi_prime hp, map_sub, expand_X, map_one,
      ← cyclotomic_prime_mul_X_sub_one ℤ p]
    ring
  have h5 : cyclotomic (p * q) ℤ * psi (p * q) = X ^ (p * q) - 1 :=
    cyclotomic_mul_psi (Nat.mul_pos hp.pos hq.pos)
  have h1 : derivative (cyclotomic (p * q) ℤ) * psi (p * q)
      + cyclotomic (p * q) ℤ * derivative (psi (p * q))
        = C ((p * q : ℕ) : ℤ) * X ^ (p * q - 1) := by
    have h := congrArg derivative h5
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, sub_zero] at h
    exact h
  have h2 : derivative (psi (p * q)) * (X - 1) + psi (p * q)
      = C (p : ℤ) * X ^ (p - 1) * (X ^ q - 1) + (X ^ p - 1) * (C (q : ℤ) * X ^ (q - 1)) := by
    have h := congrArg derivative hψ
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_X_pow,
      sub_zero, mul_one] at h
    exact h
  have h3 : cyclotomic (p * q) ℤ * (X ^ q - 1) = (X - 1) * expand ℤ p (cyclotomic q ℤ) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hp hdivp, mul_comm q p,
      ← cyclotomic_prime_mul_X_sub_one ℤ q]
    ring
  have h4 : cyclotomic (p * q) ℤ * (X ^ p - 1) = (X - 1) * expand ℤ q (cyclotomic p ℤ) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hq hdivq, ← cyclotomic_prime_mul_X_sub_one ℤ p]
    ring
  have h6 : (X - 1 : ℤ[X]) * ∑ y ∈ range (p * q), X ^ y = X ^ (p * q) - 1 := mul_geom_sum _ _
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ hne
  linear_combination (X - 1) * h1 - cyclotomic (p * q) ℤ * h2 + h5 - h6
    - C (p : ℤ) * X ^ (p - 1) * h3 - C (q : ℤ) * X ^ (q - 1) * h4

/-- One block of `p X^{p-1} Φ_q(X^p)`, read at `m < pq`. -/
lemma block_coeff (hp : p.Prime) (hq : q.Prime) {m : ℕ} (hm : m < p * q) :
    (X ^ (p - 1) * expand ℤ p (cyclotomic q ℤ)).coeff m = if p ∣ m + 1 then 1 else 0 := by
  have hp1 := hp.pos
  rw [coeff_X_pow_mul', coeff_expand hp.pos, coeff_cyclotomic_prime hq]
  by_cases hd : p ∣ m + 1
  · obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
    have e1 : m - (p - 1) = p * (k - 1) := by rw [Nat.mul_sub, mul_one]; omega
    have hkq : k ≤ q := by
      by_contra hc
      have : p * (q + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_succ] at this
      omega
    rw [if_pos (Dvd.intro k hk.symm), if_pos (by omega), e1, if_pos (Dvd.intro _ rfl),
      Nat.mul_div_cancel_left _ hp.pos, if_pos (by omega)]
  · rw [if_neg hd]
    by_cases h1 : p - 1 ≤ m
    · rw [if_pos h1, if_neg]
      intro h
      apply hd
      have h2 : p ∣ m - (p - 1) + p := (Nat.dvd_add_right h).2 (dvd_refl p)
      rwa [show m - (p - 1) + p = m + 1 by omega] at h2
    · rw [if_neg h1]

lemma deriv_mul_psi_coeff (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {m : ℕ}
    (hm : m < p * q) :
    (derivative (cyclotomic (p * q) ℤ) * psi (p * q)).coeff m = - lam p q (m + 1) := by
  have h1 := block_coeff hp hq hm
  have h2 := block_coeff hq hp (by rwa [mul_comm] : m < q * p)
  have hn : p * q ∣ m + 1 ↔ m = p * q - 1 := by
    constructor
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    · intro h
      rw [h, Nat.sub_add_cancel (Nat.mul_pos hp.pos hq.pos)]
  rw [deriv_mul_psi hp hq hpq, coeff_add, coeff_sub, coeff_sub, coeff_C_mul_X_pow, mul_assoc,
    coeff_C_mul, h1, mul_assoc, coeff_C_mul, h2, finsetSum_coeff, lam]
  simp only [coeff_X_pow]
  rw [sum_ite_eq, if_pos (mem_range.2 hm)]
  by_cases hmn : m = p * q - 1
  · rw [if_pos hmn, if_pos (hn.2 hmn)]
    split_ifs <;> ring
  · rw [if_neg hmn, if_neg (fun h => hmn (hn.1 h))]
    split_ifs <;> ring

lemma lam_mod (z : ℕ) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) :
    lam p q ((z - 1) % (p * q) + 1) = lam p q z := by
  have hdm := Nat.div_add_mod (z - 1) (p * q)
  have e : z = p * q * ((z - 1) / (p * q)) + ((z - 1) % (p * q) + 1) := by omega
  have key : ∀ d, d ∣ p * q → (d ∣ (z - 1) % (p * q) + 1 ↔ d ∣ z) := by
    intro d hd
    conv_rhs => rw [e]
    exact ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd _))).symm
  rw [lam, lam, if_congr (key p (Dvd.intro q rfl)) rfl rfl,
    if_congr (key q (Dvd.intro_left p rfl)) rfl rfl, if_congr (key (p * q) (dvd_refl _)) rfl rfl]

/-- `∑_{j ≤ z} j b_j c_{z - j} = λ(z)`. -/
lemma lam_sum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z : ℕ} (hz : 0 < z) :
    ∑ j ∈ range (z + 1), (j : ℤ) * (b p q j * cz p q (z - j)) = lam p q z := by
  have hn0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hψ := psi_natDegree_lt hn0
  have hdeg : (derivative (cyclotomic (p * q) ℤ) * psi (p * q)).natDegree < p * q := by
    have h1 := psi_natDegree hn0
    have h2 : (cyclotomic (p * q) ℤ).natDegree = (p * q).totient := natDegree_cyclotomic _ _
    have h3 : 0 < (p * q).totient := Nat.totient_pos.2 hn0
    have h4 := natDegree_derivative_lt (p := cyclotomic (p * q) ℤ) (by omega)
    have h5 := natDegree_mul_le (p := derivative (cyclotomic (p * q) ℤ)) (q := psi (p * q))
    omega
  obtain ⟨N, rfl⟩ : ∃ N, z = N + 1 := ⟨z - 1, by omega⟩
  have h := conv_mod (derivative (cyclotomic (p * q) ℤ)) (psi (p * q)) hn0 hψ hdeg N
  rw [deriv_mul_psi_coeff hp hq hpq (Nat.mod_lt N hn0)] at h
  have hl := lam_mod (p := p) (q := q) (N + 1) (by omega) hp.pos hq.pos
  rw [Nat.add_sub_cancel] at hl
  rw [hl] at h
  rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, ← neg_neg (lam p q (N + 1)), ← h,
    ← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [coeff_derivative, show N + 1 - 1 - i = N - i by omega,
    show N + 1 - (N - i + 1) = i by omega, b, cz]
  push_cast
  ring

/-- **The sum over the tails is the logarithmic derivative.** -/
theorem sum_Wt (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z : ℕ} (hz : 0 < z) :
    ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), Wt p q z d = lam p q z := by
  rw [← lam_sum hp hq hpq hz]
  have h1 : ∀ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), Wt p q z d
      = ∑ j ∈ range (z + 1), if d ≤ j then b p q j * cz p q (z - j) else 0 := by
    intro d _
    rw [Wt, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_Ico, mem_range]
    omega
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ (p - 1) * (q - 1)
  · rw [← sum_filter]
    have hf : (Ico 1 ((p - 1) * (q - 1) + 1)).filter (fun d => d ≤ j) = Ico 1 (j + 1) := by
      ext d
      simp only [mem_filter, mem_Ico]
      omega
    rw [hf, sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  · rw [b_of_gt hp hq hpq (by omega)]
    simp

end Quinary.SmallFour
