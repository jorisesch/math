import Math.NumberTheory.Cyclotomic.QuaternaryBound.Quarter

/-!
# Cyclotomic polynomials are palindromic

For n ≥ 2 the polynomial Φ_n is its own reverse, so its coefficients at k and φ(n) − k agree.
-/

open Polynomial Finset

namespace QuaternaryBound

lemma reverse_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (h : ∀ i ∈ s, (f i).reverse = f i) : (∏ i ∈ s, f i).reverse = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : ℤ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, reverse_mul_of_domain, h a (Finset.mem_insert_self a s),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- Φ_n is palindromic for n ≥ 2. -/
theorem cyclotomic_reverse (n : ℕ) (hn : 2 ≤ n) :
    (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  set R := ∏ d ∈ (Nat.properDivisors n).erase 1, cyclotomic d ℤ with hR
  have hRrev : R.reverse = R := by
    apply reverse_finset_prod
    intro d hd
    rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hd.2.1
      omega
    exact ih d hd.2.2 (by omega)
  have h1 : 1 ∈ Nat.properDivisors n := by
    rw [Nat.mem_properDivisors]; exact ⟨one_dvd _, by omega⟩
  have hprod : cyclotomic n ℤ * ((X - 1) * R) = X ^ n - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℤ,
      ← Nat.insert_self_properDivisors (by omega : n ≠ 0),
      Finset.prod_insert (by simp), ← Finset.mul_prod_erase _ _ h1, cyclotomic_one]
  have hrev := congrArg reverse hprod
  rw [reverse_mul_of_domain, reverse_mul_of_domain, hRrev,
    dt_reverse_X_pow_sub_one n (by omega), show (X : ℤ[X]) - 1 = X ^ 1 - 1 by ring,
    dt_reverse_X_pow_sub_one 1 le_rfl, pow_one] at hrev
  have hne : ((X : ℤ[X]) - 1) * R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact X_pow_sub_one_ne_zero' (by omega : n ≠ 0) hprod.symm
  apply mul_right_cancel₀ hne
  rw [hprod]
  linear_combination -hrev

/-- Coefficients of Φ_n at k and φ(n) − k agree. -/
theorem cyclotomic_coeff_symm (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n.totient) :
    (cyclotomic n ℤ).coeff (n.totient - k) = (cyclotomic n ℤ).coeff k := by
  conv_rhs => rw [← cyclotomic_reverse n hn]
  rw [coeff_reverse, natDegree_cyclotomic, revAt_le hk]

end QuaternaryBound
