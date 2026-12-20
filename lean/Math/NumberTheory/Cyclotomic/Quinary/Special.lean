import Math.NumberTheory.Cyclotomic.Quinary.Witness

/-!
# Witnesses for `p = 3`, `q ≡ 2 (mod 3)`

Here no window of length at most `p` works, and the witness goes one level deeper:
`K = q`. We use `Φ_3 Φ_{3q} = Φ_3(X^q) = 1 + X^q + X^{2q}` and `deg Φ_{3q} = 2q - 2`.

* `s ≡ 1 (mod 3qr)`, `r > 3q`: the short sum with `c = q + 2` at `k = s q + q - 2` is `2`;
* `s ≡ -1 (mod 3qr)`, `r > 4q`: the short sum with `c = 3q + 1` at `k = s q + q - 1` is `2`.
-/

open Polynomial Finset

namespace Quinary

namespace Base

variable {q r s : ℕ} (B : Base 3 q r s) (hq2 : q % 3 = 2)
include B hq2

lemma q5 : 5 ≤ q := by have := B.q_ge; omega

/-- `a(x) + a(x-1) + a(x-2) = [x = q] + [x = 2q]` for `x ≥ 2`, `a = Φ_{3q}`. -/
lemma s3 {x : ℕ} (hx : 2 ≤ x) :
    (cyclotomic (3 * q) ℤ).coeff x + (cyclotomic (3 * q) ℤ).coeff (x - 1)
      + (cyclotomic (3 * q) ℤ).coeff (x - 2)
      = (if x = q then 1 else 0) + (if x = 2 * q then 1 else 0) := by
  have hdiv : ¬ q ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := B.q5 hq2
    omega
  have h := congrArg (fun f => f.coeff x) (cyclotomic_expand_eq_cyclotomic_mul B.hq hdiv ℤ)
  simp only [cyclotomic_three, map_add, map_pow, expand_X, map_one, mul_add, mul_one,
    coeff_add, coeff_X_pow, coeff_one, ← pow_mul] at h
  have e2 : (cyclotomic (3 * q) ℤ * X ^ 2).coeff x = (cyclotomic (3 * q) ℤ).coeff (x - 2) := by
    rw [coeff_mul_X_pow', if_pos hx]
  have e1 : (cyclotomic (3 * q) ℤ * X).coeff x = (cyclotomic (3 * q) ℤ).coeff (x - 1) := by
    rw [← pow_one X, coeff_mul_X_pow', if_pos (by omega)]
  rw [e1, e2, if_neg (by omega : x ≠ 0),
    show (if x = q * 2 then (1 : ℤ) else 0) = if x = 2 * q then 1 else 0 by rw [mul_comm]] at h
  linarith

lemma natDegree_3q : (cyclotomic (3 * q) ℤ).natDegree = 2 * q - 2 := by
  have hcop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three B.hq).2 (by
    have := B.q5 hq2; omega)
  rw [natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three,
    Nat.totient_prime B.hq]
  have := B.q5 hq2
  omega

lemma a3q_top {x : ℕ} (hx : 2 * q - 1 ≤ x) : (cyclotomic (3 * q) ℤ).coeff x = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [B.natDegree_3q hq2]; omega)

lemma a3q_lead : (cyclotomic (3 * q) ℤ).coeff (2 * q - 2) = 1 := by
  rw [← B.natDegree_3q hq2]; exact (cyclotomic.monic _ ℤ).coeff_natDegree

lemma a3q_q : (cyclotomic (3 * q) ℤ).coeff q = 1 := by
  rw [B.apq_q, if_neg (by omega)]; ring

lemma a3q_pred : (cyclotomic (3 * q) ℤ).coeff (q - 1) = -1 := by
  have := B.q5 hq2
  rw [apq_lt_q B.hp B.hq B.pq_ne (by omega)]
  unfold e
  rw [if_neg (by omega), if_pos (by omega)]
  ring

/-- `a_{3qr}(n)` for `n < 3q`. -/
lemma a3qr {n : ℕ} (hn : n < 3 * q) (hr : 3 * q < r) :
    (cyclotomic (3 * q * r) ℤ).coeff n
      = (if n < 3 then 1 else 0) - (if q ≤ n ∧ n < q + 3 then 1 else 0) := by
  rw [apqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega), Nat.mod_eq_of_lt hn,
    psi_pq_coeff B.hp B.hq B.pq_ne]
  ring

lemma a3qr_top (hr : 3 * q < r) : (cyclotomic (3 * q * r) ℤ).coeff (3 * q) = 1 := by
  rw [apqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega), Nat.mod_self,
    psi_pq_coeff B.hp B.hq B.pq_ne, if_neg (by omega), if_pos (by norm_num)]
  ring

/-- Collapse a sum over `range (q + 1)` whose terms vanish on `[3, q)`. -/
lemma sum_collapse (f : ℕ → ℤ) (hf : ∀ J, 3 ≤ J → J < q → f J = 0) :
    ∑ J ∈ range (q + 1), f J = f 0 + f 1 + f 2 + f q := by
  have := B.q5 hq2
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ (show 3 ≤ q by omega),
    sum_eq_zero (s := Ico 3 q) (fun J hJ => by rw [mem_Ico] at hJ; exact hf J hJ.1 hJ.2)]
  simp [sum_range_succ]

/-- Second level for `s ≡ 1`: `a_m(s q + γ) = triple(q + γ) - a_{3q}(γ)`. -/
lemma level_two_special_one (hs1 : s % (3 * q * r) = 1) (hr : 3 * q < r) {γ : ℕ}
    (hγ : γ ≤ 2 * q) :
    (cyclotomic (3 * q * r * s) ℤ).coeff (s * q + γ)
      = (cyclotomic (3 * q) ℤ).coeff (q + γ) + (cyclotomic (3 * q) ℤ).coeff (q - 1 + γ)
        + (cyclotomic (3 * q) ℤ).coeff (q - 2 + γ) - (cyclotomic (3 * q) ℤ).coeff γ := by
  have := B.rs; have := B.r_le_m'; have := B.q5 hq2
  rw [level_two_one B.m'_ge B.hs B.sdiv hs1 q γ (by omega) (by omega)]
  rw [B.sum_collapse hq2 _ (fun J h1 h2 => by
    rw [B.a3qr hq2 (by omega) hr, if_neg (by omega), if_neg (by omega)]; ring)]
  rw [B.a3qr hq2 (by omega) hr, B.a3qr hq2 (by omega) hr, B.a3qr hq2 (by omega) hr,
    B.a3qr hq2 (by omega) hr]
  rw [psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega)]
  simp only [show (0 : ℕ) < 3 from by norm_num, show (1 : ℕ) < 3 from by norm_num,
    show (2 : ℕ) < 3 from by norm_num, if_true, Nat.sub_self, zero_add, Nat.sub_zero]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨le_rfl, by omega⟩]
  ring

/-- Second level for `s ≡ -1`: `a_m(s q + γ) = triple(γ - q + 2) - a_{3q}(γ)`. -/
lemma level_two_special_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hr : 4 * q < r) {γ : ℕ}
    (hγ1 : q ≤ γ) (hγ2 : γ ≤ 4 * q) :
    (cyclotomic (3 * q * r * s) ℤ).coeff (s * q + γ)
      = (cyclotomic (3 * q) ℤ).coeff (γ - q) + (cyclotomic (3 * q) ℤ).coeff (γ - q + 1)
        + (cyclotomic (3 * q) ℤ).coeff (γ - q + 2) - (cyclotomic (3 * q) ℤ).coeff γ := by
  have := B.rs; have := B.r_le_m'; have := B.q5 hq2
  rw [level_two_neg_one B.m'_ge B.hs B.sdiv hs1 q γ (by omega) hγ1 (by omega)]
  rw [B.sum_collapse hq2 _ (fun J h1 h2 => by
    rw [B.a3qr hq2 (by omega) (by omega), if_neg (by omega), if_neg (by omega)]; ring)]
  rw [B.a3qr hq2 (by omega) (by omega), B.a3qr hq2 (by omega) (by omega),
    B.a3qr hq2 (by omega) (by omega), B.a3qr hq2 (by omega) (by omega)]
  rw [psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega)]
  simp only [show (0 : ℕ) < 3 from by norm_num, show (1 : ℕ) < 3 from by norm_num,
    show (2 : ℕ) < 3 from by norm_num, if_true, Nat.sub_self, Nat.sub_zero]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨le_rfl, by omega⟩, show γ - (q - 1) = γ - q + 1 by omega,
    show γ - (q - 2) = γ - q + 2 by omega]
  ring

/-- `ψ_{3qrs}(n) = -a_{3qr}(n)` below `s`. -/
lemma psi_m_eq {n : ℕ} (hn : n < s) :
    (psi (3 * q * r * s)).coeff n = - (cyclotomic (3 * q * r) ℤ).coeff n :=
  psi_pqrs_lt_s B.hp B.hq B.hr B.hs B.sdiv hn

lemma s_ge_one (hs1 : s % (3 * q * r) = 1) : 4 * q < s := by
  have h1 := Nat.mod_add_div s (3 * q * r)
  have hr2 : 3 * q * 2 ≤ 3 * q * r := Nat.mul_le_mul_left _ (by have := B.r_ge; omega)
  have := B.rs; have := B.qr; have := B.q5 hq2
  generalize 3 * q * r = M at *
  rcases Nat.eq_zero_or_pos (s / M) with h0 | h0
  · rw [h0] at h1; omega
  · have : M ≤ M * (s / M) := Nat.le_mul_of_pos_right M h0
    omega

lemma s_ge_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) : 4 * q < s := by
  have h1 := Nat.mod_add_div s (3 * q * r)
  have hr2 : 3 * q * 2 ≤ 3 * q * r := Nat.mul_le_mul_left _ (by have := B.r_ge; omega)
  have := B.q5 hq2
  generalize 3 * q * r = M at *
  omega

/-- The value `A(γ) = a_m(s q + γ)` for `s ≡ 1`. -/
lemma A_one (hs1 : s % (3 * q * r) = 1) (hr : 3 * q < r) {γ : ℕ} (hγ : γ ≤ 2 * q) :
    (cyclotomic (3 * q * r * s) ℤ).coeff (s * q + γ)
      = (if γ = 0 then 1 else 0) + (if γ = q then 1 else 0) - (cyclotomic (3 * q) ℤ).coeff γ := by
  have := B.q5 hq2
  rw [B.level_two_special_one hq2 hs1 hr hγ]
  have h := B.s3 hq2 (x := q + γ) (by omega)
  rw [show q + γ - 1 = q - 1 + γ by omega, show q + γ - 2 = q - 2 + γ by omega] at h
  rw [h]
  have e1 : (if q + γ = q then (1 : ℤ) else 0) = if γ = 0 then 1 else 0 := by
    by_cases h0 : γ = 0 <;> simp [h0]
  have e2 : (if q + γ = 2 * q then (1 : ℤ) else 0) = if γ = q then 1 else 0 := by
    by_cases h0 : γ = q <;> simp [h0] <;> omega
  rw [e1, e2]

/-- The value `A(γ) = a_m(s q + γ)` for `s ≡ -1`. -/
lemma A_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hr : 4 * q < r) {γ : ℕ}
    (hγ0 : q ≤ γ) (hγ1 : γ ≤ 4 * q) :
    (cyclotomic (3 * q * r * s) ℤ).coeff (s * q + γ)
      = (if γ + 2 = 2 * q then 1 else 0) + (if γ + 2 = 3 * q then 1 else 0)
        - (cyclotomic (3 * q) ℤ).coeff γ := by
  have := B.q5 hq2
  rw [B.level_two_special_neg hq2 hs1 hr hγ0 hγ1]
  have h := B.s3 hq2 (x := γ - q + 2) (by omega)
  rw [show γ - q + 2 - 1 = γ - q + 1 by omega, show γ - q + 2 - 2 = γ - q by omega] at h
  have e1 : (if γ - q + 2 = q then (1 : ℤ) else 0) = if γ + 2 = 2 * q then 1 else 0 := by
    by_cases h0 : γ + 2 = 2 * q <;> simp [h0] <;> omega
  have e2 : (if γ - q + 2 = 2 * q then (1 : ℤ) else 0) = if γ + 2 = 3 * q then 1 else 0 := by
    by_cases h0 : γ + 2 = 3 * q <;> simp [h0] <;> omega
  rw [e1, e2] at h
  linarith

/-- Collapse over `range (3q + 1)` when the terms vanish on `[3, q)` and `[q + 3, 3q)`. -/
lemma sum_collapse7 (f : ℕ → ℤ) (hf : ∀ J, 3 ≤ J → J < 3 * q → (J < q ∨ q + 3 ≤ J) → f J = 0) :
    ∑ J ∈ range (3 * q + 1), f J
      = f 0 + f 1 + f 2 + f q + f (q + 1) + f (q + 2) + f (3 * q) := by
  have := B.q5 hq2
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ (show q + 3 ≤ 3 * q by omega),
    sum_eq_zero (s := Ico (q + 3) (3 * q))
      (fun J hJ => by rw [mem_Ico] at hJ; exact hf J (by omega) hJ.2 (Or.inr hJ.1)),
    sum_range_succ, sum_range_succ, sum_range_succ,
    ← sum_range_add_sum_Ico _ (show 3 ≤ q by omega),
    sum_eq_zero (s := Ico 3 q)
      (fun J hJ => by rw [mem_Ico] at hJ; exact hf J hJ.1 (by omega) (Or.inl hJ.2))]
  simp [sum_range_succ]

/-- `ψ_m(n)` for `n < 3q`. -/
lemma psi_small (hr : 3 * q < r) {n : ℕ} (hn : n < 3 * q) (hns : n < s) :
    (psi (3 * q * r * s)).coeff n
      = (if q ≤ n ∧ n < q + 3 then 1 else 0) - (if n < 3 then 1 else 0) := by
  rw [B.psi_m_eq hq2 hns, B.a3qr hq2 hn hr]; ring

/-- The special witness for `s ≡ 1 (mod 3qr)`, `r > 3q`. -/
theorem witness_special_one (hs1 : s % (3 * q * r) = 1) (hr : 3 * q < r) :
    ∑ n ∈ range (q + 2), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s * q + (q - 2) + (q + 2) - n) = 2 := by
  have := B.q5 hq2
  have hs := B.s_ge_one hq2 hs1
  rw [sum_range_succ, B.sum_collapse hq2 _ (fun n h1 h2 => by
    rw [B.psi_small hq2 hr (by omega) (by omega), if_neg (by omega), if_neg (by omega)]; ring)]
  rw [B.psi_small hq2 hr (by omega) (by omega), B.psi_small hq2 hr (by omega) (by omega),
    B.psi_small hq2 hr (by omega) (by omega), B.psi_small hq2 hr (by omega) (by omega),
    B.psi_small hq2 hr (by omega) (by omega)]
  rw [show s * q + (q - 2) + (q + 2) - 0 = s * q + 2 * q by omega,
    show s * q + (q - 2) + (q + 2) - 1 = s * q + (2 * q - 1) by omega,
    show s * q + (q - 2) + (q + 2) - 2 = s * q + (2 * q - 2) by omega,
    show s * q + (q - 2) + (q + 2) - q = s * q + q by omega,
    show s * q + (q - 2) + (q + 2) - (q + 1) = s * q + (q - 1) by omega]
  rw [B.A_one hq2 hs1 hr le_rfl, B.A_one hq2 hs1 hr (by omega), B.A_one hq2 hs1 hr (by omega),
    B.A_one hq2 hs1 hr (by omega), B.A_one hq2 hs1 hr (by omega)]
  rw [B.a3q_top hq2 (by omega), B.a3q_top hq2 (by omega), B.a3q_lead hq2, B.a3q_q hq2,
    B.a3q_pred hq2]
  simp only [show ¬ (2 * q = 0) by omega, show ¬ (2 * q = q) by omega,
    show ¬ (2 * q - 1 = 0) by omega, show ¬ (2 * q - 1 = q) by omega,
    show ¬ (2 * q - 2 = 0) by omega, show ¬ (2 * q - 2 = q) by omega,
    show ¬ (q = 0) by omega, show ¬ (q - 1 = 0) by omega, show ¬ (q - 1 = q) by omega,
    show ¬ (q ≤ 0) by omega, show ¬ (q ≤ 1) by omega, show ¬ (q ≤ 2) by omega,
    show (0 : ℕ) < 3 by norm_num, show (1 : ℕ) < 3 by norm_num, show (2 : ℕ) < 3 by norm_num,
    show ¬ (q < 3) by omega, show ¬ (q + 1 < 3) by omega, show q < q + 3 by omega,
    show q + 1 < q + 3 by omega, le_refl, show q ≤ q + 1 by omega,
    if_true, if_false, false_and, and_self, true_and]
  norm_num [show q ≠ 0 by omega]

/-- The special witness for `s ≡ -1 (mod 3qr)`, `r > 4q`. -/
theorem witness_special_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hr : 4 * q < r) :
    ∑ n ∈ range (3 * q + 1), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s * q + (q - 1) + (3 * q + 1) - n) = 2 := by
  have := B.q5 hq2
  have hs := B.s_ge_neg hq2 hs1
  have hr3 : 3 * q < r := by omega
  rw [B.sum_collapse7 hq2 _ (fun n h1 h2 h3 => by
    rw [B.psi_small hq2 hr3 h2 (by omega), if_neg (by omega), if_neg (by omega)]; ring)]
  rw [B.psi_small hq2 hr3 (by omega) (by omega), B.psi_small hq2 hr3 (by omega) (by omega),
    B.psi_small hq2 hr3 (by omega) (by omega), B.psi_small hq2 hr3 (by omega) (by omega),
    B.psi_small hq2 hr3 (by omega) (by omega), B.psi_small hq2 hr3 (by omega) (by omega),
    B.psi_m_eq hq2 (by omega), B.a3qr_top hq2 hr3]
  rw [show s * q + (q - 1) + (3 * q + 1) - 0 = s * q + 4 * q by omega,
    show s * q + (q - 1) + (3 * q + 1) - 1 = s * q + (4 * q - 1) by omega,
    show s * q + (q - 1) + (3 * q + 1) - 2 = s * q + (4 * q - 2) by omega,
    show s * q + (q - 1) + (3 * q + 1) - q = s * q + 3 * q by omega,
    show s * q + (q - 1) + (3 * q + 1) - (q + 1) = s * q + (3 * q - 1) by omega,
    show s * q + (q - 1) + (3 * q + 1) - (q + 2) = s * q + (3 * q - 2) by omega,
    show s * q + (q - 1) + (3 * q + 1) - 3 * q = s * q + q by omega]
  rw [B.A_neg hq2 hs1 hr (by omega) le_rfl, B.A_neg hq2 hs1 hr (by omega) (by omega),
    B.A_neg hq2 hs1 hr (by omega) (by omega), B.A_neg hq2 hs1 hr (by omega) (by omega),
    B.A_neg hq2 hs1 hr (by omega) (by omega), B.A_neg hq2 hs1 hr (by omega) (by omega),
    B.A_neg hq2 hs1 hr le_rfl (by omega)]
  rw [B.a3q_top hq2 (by omega), B.a3q_top hq2 (by omega), B.a3q_top hq2 (by omega),
    B.a3q_top hq2 (by omega), B.a3q_top hq2 (by omega), B.a3q_top hq2 (by omega), B.a3q_q hq2]
  simp only [show ¬ (4 * q + 2 = 2 * q) by omega, show ¬ (4 * q + 2 = 3 * q) by omega,
    show ¬ (4 * q - 1 + 2 = 2 * q) by omega, show ¬ (4 * q - 1 + 2 = 3 * q) by omega,
    show ¬ (4 * q - 2 + 2 = 2 * q) by omega, show ¬ (4 * q - 2 + 2 = 3 * q) by omega,
    show ¬ (3 * q + 2 = 2 * q) by omega, show ¬ (3 * q + 2 = 3 * q) by omega,
    show ¬ (3 * q - 1 + 2 = 2 * q) by omega, show ¬ (3 * q - 1 + 2 = 3 * q) by omega,
    show (3 * q - 2 + 2 = 3 * q) by omega,
    show ¬ (q + 2 = 2 * q) by omega, show ¬ (q + 2 = 3 * q) by omega,
    show ¬ (q ≤ 0) by omega, show ¬ (q ≤ 1) by omega, show ¬ (q ≤ 2) by omega,
    show (0 : ℕ) < 3 by norm_num, show (1 : ℕ) < 3 by norm_num, show (2 : ℕ) < 3 by norm_num,
    show ¬ (q < 3) by omega, show ¬ (q + 1 < 3) by omega, show ¬ (q + 2 < 3) by omega,
    show q < q + 3 by omega, show q + 1 < q + 3 by omega, show q + 2 < q + 3 by omega,
    le_refl, show q ≤ q + 1 by omega, show q ≤ q + 2 by omega,
    if_true, if_false, false_and, and_self, true_and]
  norm_num [show q ≠ 0 by omega]

end Base

end Quinary
