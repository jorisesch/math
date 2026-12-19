/-
Quaternary cyclotomic polynomials Φ_{pqrs}: the identity
  Φ_{Prs} (1 − X^{Pr}) (1 − X^{Ps}) = f · f(X^{rs}) · g(X^r) · g(X^s),   P = pq, f = Φ_P,
  g = (1 + X + ⋯ + X^{p−1})(1 − X^q),
and the generic summation lemmas used to extract coefficients from it.
-/
import Mathlib

open Polynomial Finset

namespace Quaternary

/-- g = (1 + X + ⋯ + X^{p−1})(1 − X^q), so that Φ_pq · g = 1 − X^{pq}. -/
noncomputable def gpoly (p q : ℕ) : ℤ[X] := (∑ i ∈ range p, (X : ℤ[X]) ^ i) * (1 - X ^ q)

lemma f_mul_g (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * gpoly p q = 1 - X ^ (p * q) := by
  have hnd : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have h1 := cyclotomic_expand_eq_cyclotomic_mul hp.out hnd ℤ
  have h2 := cyclotomic_prime_mul_X_sub_one ℤ q
  have h3 := congrArg (expand ℤ p) h2
  simp only [map_mul, map_sub, map_one, expand_X, map_pow] at h3
  rw [h1] at h3
  -- h3 : Φ_{qp} Φ_q (X^p − 1) = (X^p)^q − 1
  have hg : (X : ℤ[X]) ^ p - 1 = (∑ i ∈ range p, (X : ℤ[X]) ^ i) * (X - 1) := (geom_sum_mul X p).symm
  have hq1 : cyclotomic q ℤ * (X - 1) = X ^ q - 1 := h2
  have hne : (X : ℤ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  have key : cyclotomic (q * p) ℤ * (∑ i ∈ range p, (X : ℤ[X]) ^ i) * (X ^ q - 1) * (X - 1)
      = ((X : ℤ[X]) ^ (p * q) - 1) * (X - 1) := by
    rw [← hq1, ← pow_mul, mul_comm p q] at *
    calc cyclotomic (q * p) ℤ * (∑ i ∈ range p, (X : ℤ[X]) ^ i) * (cyclotomic q ℤ * (X - 1)) * (X - 1)
        = cyclotomic (q * p) ℤ * cyclotomic q ℤ * ((∑ i ∈ range p, (X : ℤ[X]) ^ i) * (X - 1)) * (X - 1) := by ring
      _ = ((X : ℤ[X]) ^ (q * p) - 1) * (X - 1) := by rw [← hg, h3]
  have key2 := mul_right_cancel₀ hne key
  rw [mul_comm q p] at key2
  unfold gpoly
  linear_combination (-1 : ℤ[X]) * key2

lemma not_dvd_of_prime_ne (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (h : a ≠ b) : ¬ a ∣ b :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq ha hb).mp hd)

/-- The basic identity for Φ_{pq r s}. -/
theorem main_identity (p q r s : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    [hs : Fact s.Prime] (hpq : p ≠ q) (hrs : r ≠ s) (hrP : ¬ r ∣ p * q) (hsP : ¬ s ∣ p * q) :
    cyclotomic (p * q * r * s) ℤ * (1 - X ^ (p * q * r)) * (1 - X ^ (p * q * s)) =
      expand ℤ r (gpoly p q) * (expand ℤ s (gpoly p q) *
        (expand ℤ (r * s) (cyclotomic (p * q) ℤ) * cyclotomic (p * q) ℤ)) := by
  set P := p * q with hP
  set f := cyclotomic P ℤ with hf
  have h1 : expand ℤ r f = cyclotomic (P * r) ℤ * f := cyclotomic_expand_eq_cyclotomic_mul hr.out hrP ℤ
  have h2 : expand ℤ s f = cyclotomic (P * s) ℤ * f := cyclotomic_expand_eq_cyclotomic_mul hs.out hsP ℤ
  have hsPr : ¬ s ∣ P * r := by
    intro h
    rcases (Nat.Prime.dvd_mul hs.out).mp h with h | h
    · exact hsP h
    · exact not_dvd_of_prime_ne s r hs.out hr.out (Ne.symm hrs) h
  have h3 : expand ℤ s (cyclotomic (P * r) ℤ) = cyclotomic (P * r * s) ℤ * cyclotomic (P * r) ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hs.out hsPr ℤ
  have h4 : expand ℤ (r * s) f = cyclotomic (P * r * s) ℤ * cyclotomic (P * r) ℤ *
      (cyclotomic (P * s) ℤ * f) := by
    rw [mul_comm r s, expand_mul, h1, map_mul, h3, h2]
  have hfg : f * gpoly p q = 1 - X ^ P := f_mul_g p q hpq
  have h5 : (1 : ℤ[X]) - X ^ (P * r) = expand ℤ r f * expand ℤ r (gpoly p q) := by
    rw [← map_mul, hfg]; simp [pow_mul, mul_comm]
  have h6 : (1 : ℤ[X]) - X ^ (P * s) = expand ℤ s f * expand ℤ s (gpoly p q) := by
    rw [← map_mul, hfg]; simp [pow_mul, mul_comm]
  rw [h5, h6, h4, h1, h2]
  ring

/-! ### Summation lemmas -/

/-- (A): coefficients of `expand k F * V`. -/
lemma coeff_expand_mul (k : ℕ) (hk : 0 < k) (F V : ℤ[X]) (n : ℕ) :
    (expand ℤ k F * V).coeff n = ∑ x ∈ range (n / k + 1), F.coeff x * V.coeff (n - k * x) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand hk, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset : (range n.succ).filter (fun i => k ∣ i) = (range (n / k + 1)).image (k * ·) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi, ⟨x, rfl⟩⟩
      refine ⟨x, ?_, rfl⟩
      have : x ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; omega)
      omega
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      have : x * k ≤ n := (Nat.le_div_iff_mul_le hk).1 (by omega)
      rw [mul_comm]; omega
  rw [hset, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hk hab)]
  apply sum_congr rfl
  intro x _
  rw [Nat.mul_div_cancel_left x hk]

/-- coefficients of `A * (1 − X^M)`. -/
lemma coeff_mul_one_sub (A : ℤ[X]) (M n : ℕ) :
    (A * (1 - X ^ M)).coeff n = A.coeff n - if M ≤ n then A.coeff (n - M) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

/-- (C): a recurrence a(n) = b(n) + a(n − M) determines a. -/
lemma rec_unique (M : ℕ) (hM : 0 < M) (a a' b : ℕ → ℤ)
    (ha : ∀ n, a n = b n + (if M ≤ n then a (n - M) else 0))
    (ha' : ∀ n, a' n = b n + (if M ≤ n then a' (n - M) else 0)) : ∀ n, a n = a' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [ha, ha']
    split_ifs with h
    · rw [ih (n - M) (by omega)]
    · rfl

/-- (B): the periodic sum satisfies the recurrence. -/
lemma per_rec (P k : ℕ) (hP : 0 < P) (hk : 0 < k) (F : ℕ → ℤ) (hF : ∀ x, P ≤ x → F x = 0)
    (V : ℕ → ℤ) (n : ℕ) :
    (∑ x ∈ range (n / k + 1), F (x % P) * V (n - k * x)) =
      (∑ x ∈ range (n / k + 1), F x * V (n - k * x)) +
      (if P * k ≤ n then ∑ x ∈ range ((n - P * k) / k + 1), F (x % P) * V (n - P * k - k * x)
        else 0) := by
  split_ifs with h
  · have hdiv : (n - P * k) / k = n / k - P := by
      rw [show P * k = k * P by ring, Nat.sub_mul_div n k P]
    have hge : P ≤ n / k := (Nat.le_div_iff_mul_le hk).2 h
    have hsplit : n / k + 1 = P + ((n - P * k) / k + 1) := by omega
    have s1 := sum_range_add (fun x => F (x % P) * V (n - k * x)) P ((n - P * k) / k + 1)
    have s2 := sum_range_add (fun x => F x * V (n - k * x)) P ((n - P * k) / k + 1)
    rw [hsplit, s1, s2]
    have e1 : ∑ x ∈ range P, F (x % P) * V (n - k * x) = ∑ x ∈ range P, F x * V (n - k * x) := by
      apply sum_congr rfl; intro x hx; rw [Nat.mod_eq_of_lt (mem_range.1 hx)]
    have e2 : ∑ x ∈ range ((n - P * k) / k + 1), F (P + x) * V (n - P * k - k * x) = 0 := by
      apply sum_eq_zero; intro x _; rw [hF _ (by omega), zero_mul]
    have e3 : ∀ x, (P + x) % P = x % P := fun x => by simp
    have e4 : ∀ x, n - k * (P + x) = n - P * k - k * x := fun x => by
      rw [mul_add, Nat.sub_add_eq, mul_comm k P]
    simp only [e3, e4]
    rw [e1, e2, add_zero]
  · have hlt : n / k < P := by
      by_contra hc; push Not at hc
      exact h ((Nat.le_div_iff_mul_le hk).1 hc)
    rw [add_zero]
    apply sum_congr rfl; intro x hx
    rw [Nat.mod_eq_of_lt (by have := mem_range.1 hx; omega)]

/-- (E): a sum restricted by `M + k x ≤ n`. -/
lemma sum_shift_range (k M n : ℕ) (hk : 0 < k) (h : ℕ → ℤ) :
    (∑ x ∈ range (n / k + 1), if M + k * x ≤ n then h x else 0) =
      if M ≤ n then ∑ x ∈ range ((n - M) / k + 1), h x else 0 := by
  rw [← sum_filter]
  split_ifs with hM
  · congr 1
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hx⟩
      have : x ≤ (n - M) / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; omega)
      omega
    · intro hx
      have h1 : x * k ≤ n - M := (Nat.le_div_iff_mul_le hk).1 (by omega)
      have h2 : x ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by omega)
      refine ⟨by omega, by rw [mul_comm]; omega⟩
  · apply sum_eq_zero
    intro x hx
    simp only [mem_filter] at hx
    omega

end Quaternary
