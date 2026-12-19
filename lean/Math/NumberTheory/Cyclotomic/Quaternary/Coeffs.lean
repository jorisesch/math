/-
The coefficients of Φ_15 and Φ_21, read off from Φ_pq · (1 + x + x²)(1 − x^q) = 1 − x^{pq}.
-/
import QuatChecker
import Math.NumberTheory.Cyclotomic.Quaternary.Basic

open Polynomial Finset

namespace Quaternary

lemma gpoly_ne_zero (p q : ℕ) (hq : 0 < q) (hp : 0 < p) : gpoly p q ≠ 0 := by
  intro h
  have := congrArg (fun P => P.coeff 0) h
  simp only [gpoly, coeff_zero] at this
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', finsetSum_coeff] at this
  simp only [coeff_X_pow] at this
  rw [sum_ite_eq] at this
  simp [hp, show ¬ q ≤ 0 by omega] at this

noncomputable def E15 : ℤ[X] := 1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8
noncomputable def E21 : ℤ[X] := 1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12

lemma phi15 : cyclotomic (3 * 5) ℤ = E15 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 := f_mul_g 3 5 (by norm_num)
  have h2 : E15 * gpoly 3 5 = 1 - X ^ (3 * 5) := by
    unfold E15 gpoly; simp only [sum_range_succ, sum_range_zero]; ring
  exact mul_right_cancel₀ (gpoly_ne_zero 3 5 (by norm_num) (by norm_num)) (h1.trans h2.symm)

lemma phi21 : cyclotomic (3 * 7) ℤ = E21 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 := f_mul_g 3 7 (by norm_num)
  have h2 : E21 * gpoly 3 7 = 1 - X ^ (3 * 7) := by
    unfold E21 gpoly; simp only [sum_range_succ, sum_range_zero]; ring
  exact mul_right_cancel₀ (gpoly_ne_zero 3 7 (by norm_num) (by norm_num)) (h1.trans h2.symm)

lemma fl15_eq (t : ℕ) : QuatC.fl15.getD t 0 = (cyclotomic (3 * 5) ℤ).coeff t := by
  rw [phi15]
  unfold E15
  simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  rcases lt_or_ge t 9 with h | h
  · interval_cases t <;> simp [QuatC.fl15]
  · have h0 : QuatC.fl15.getD t 0 = 0 := by
      simp [QuatC.fl15, Array.getD, show ¬ t < 9 by omega]
    rw [h0]
    split_ifs <;> first | omega | simp

lemma fl21_eq (t : ℕ) : QuatC.fl21.getD t 0 = (cyclotomic (3 * 7) ℤ).coeff t := by
  rw [phi21]
  unfold E21
  simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  rcases lt_or_ge t 13 with h | h
  · interval_cases t <;> simp [QuatC.fl21]
  · have h0 : QuatC.fl21.getD t 0 = 0 := by
      simp [QuatC.fl21, Array.getD, show ¬ t < 13 by omega]
    rw [h0]
    split_ifs <;> first | omega | simp

end Quaternary
