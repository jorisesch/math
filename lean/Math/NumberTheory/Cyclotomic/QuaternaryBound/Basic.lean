import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Generic coefficient bounds for products of integer polynomials

If every coefficient of `G` is at most `C` in absolute value and `U` has nonnegative
coefficients, then every coefficient of `G * U` is at most `C * U(1)`.
-/

open Polynomial Finset

namespace QuaternaryBound

/-- Polynomials with nonnegative coefficients. -/
def Nonneg (U : ℤ[X]) : Prop := ∀ i, 0 ≤ U.coeff i

lemma Nonneg.mul {U V : ℤ[X]} (hU : Nonneg U) (hV : Nonneg V) : Nonneg (U * V) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hU _) (hV _)

lemma nonneg_X_pow (k : ℕ) : Nonneg ((X : ℤ[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> norm_num

lemma nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∑ i ∈ s, f i) := by
  intro n
  rw [finsetSum_coeff]
  exact sum_nonneg fun i hi => h i hi n

/-- A sum of the first `n + 1` coefficients of a polynomial with nonnegative
coefficients is at most its value at 1. -/
lemma partial_le_eval {U : ℤ[X]} (hU : Nonneg U) (n : ℕ) :
    ∑ j ∈ range (n + 1), U.coeff j ≤ U.eval 1 := by
  rw [eval_eq_sum_range' (n := max (n + 1) (U.natDegree + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
    fun i _ _ => hU i

lemma coeff_mul_le {G U : ℤ[X]} {C : ℤ} (hG : ∀ j, |G.coeff j| ≤ C) (hU : Nonneg U)
    (n : ℕ) : |(G * U).coeff n| ≤ C * U.eval 1 := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hG 0)
  rw [coeff_mul]
  calc |∑ x ∈ antidiagonal n, G.coeff x.1 * U.coeff x.2|
      ≤ ∑ x ∈ antidiagonal n, |G.coeff x.1 * U.coeff x.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ antidiagonal n, C * U.coeff x.2 := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hU _)]
        exact mul_le_mul_of_nonneg_right (hG _) (hU _)
    _ = C * ∑ j ∈ range (n + 1), U.coeff j := by
        rw [← mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j => U.coeff j)]
        congr 1
        exact sum_range_reflect (fun j => U.coeff j) (n + 1)
    _ ≤ C * U.eval 1 := mul_le_mul_of_nonneg_left (partial_le_eval hU n) hC

/-- A sum over a finite set with at most one nonzero term is bounded by a bound on
the terms. -/
lemma abs_sum_le_of_unique {ι : Type*} (s : Finset ι) (f : ι → ℤ) {C : ℤ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, |f i| ≤ C)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) : |∑ i ∈ s, f i| ≤ C := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hne; exact hji (huniq j hj i hi hne hfi)]
    exact hf i hi
  · push Not at h
    rw [sum_eq_zero h]
    simpa using hC

/-- A sum over a finite set with at most one nonzero term, each term being 0 or in the
range of `g`, is itself 0 or in the range of `g`. -/
lemma sum_eq_zero_or_term {ι κ : Type*} (s : Finset ι) (f : ι → ℤ) {g : κ → ℤ}
    (hf : ∀ i ∈ s, f i = 0 ∨ ∃ j, f i = g j)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i ∈ s, f i = 0 ∨ ∃ j, ∑ i ∈ s, f i = g j := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hne; exact hji (huniq j hj i hi hne hfi)]
    exact hf i hi
  · push Not at h
    exact Or.inl (sum_eq_zero h)

end QuaternaryBound
