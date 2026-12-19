/-
**M(3,5) = 10.** Every coefficient of Φ_{15 r s} (5 < r < s primes) lies in [−10, 10], and the
value 10 is attained by Φ_{3·5·71·1039}.
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Small
import Math.NumberTheory.Cyclotomic.Quaternary.Coeffs
import Math.NumberTheory.Cyclotomic.Quaternary.Check35

open Polynomial Finset

namespace Quaternary

lemma not_dvd_of_gt (r a b : ℕ) (hr : r.Prime) (ha : a < r) (hb : b < r) (ha0 : 0 < a) (hb0 : 0 < b) :
    ¬ r ∣ a * b := by
  intro h
  rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
  · have := Nat.le_of_dvd ha0 h1; omega
  · have := Nat.le_of_dvd hb0 h1; omega

lemma mod_mem_units (P x : ℕ) (hP : 0 < P) (hx : x.Prime) (hxP : ¬ x ∣ P) : x % P ∈ QuatC.units P := by
  apply mem_units P _ (Nat.mod_lt _ hP)
  have h1 : Nat.Coprime x P := (Nat.Prime.coprime_iff_not_dvd hx).2 hxP
  rw [← Nat.gcd_rec]
  exact h1.symm

/-- the upper bound: |a_{15rs}(n)| ≤ 10. -/
theorem M35_upper (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (h5 : 5 < r) (hrs : r < s) (n : ℕ) :
    |(cyclotomic (3 * 5 * r * s) ℤ).coeff n| ≤ 10 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  have hrP : ¬ r ∣ 3 * 5 := not_dvd_of_gt r 3 5 hr (by omega) (by omega) (by omega) (by omega)
  have hsP : ¬ s ∣ 3 * 5 := not_dvd_of_gt s 3 5 hs (by omega) (by omega) (by omega) (by omega)
  by_cases h8 : 8 < r
  · apply bound_large 3 5 r s (by norm_num) hrs.ne hrP hsP (by norm_num) (by norm_num; omega)
      (by norm_num; omega) 10 (by norm_num) QuatC.fl15 fl15_eq
    have h := check35
    rw [List.all_eq_true] at h
    exact h _ (mod_mem_units 15 r (by norm_num) hr hrP)
  · have hr7 : r = 7 := by
      interval_cases r <;> first | rfl | (exfalso; norm_num at hr)
    subst hr7
    have hs8 : 8 < s := by
      rcases Nat.lt_or_ge 8 s with h | h
      · exact h
      · have : s = 8 := by omega
        subst this; norm_num at hs
    exact bound_small 3 5 7 s (by norm_num) hrs.ne hrP hsP (by norm_num; omega) 10 (by norm_num)
      QuatC.fl15 fl15_eq check35s n

set_option trustEvalAsAxioms true in
/-- the value 10 is attained: a_{3·5·71·1039}(157039) = 10. -/
theorem M35_attained : (cyclotomic (3 * 5 * 71 * 1039) ℤ).coeff 157039 = 10 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 1039) := ⟨by norm_num⟩
  rw [coeff_term 3 5 71 1039 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 157039]
  rw [show (cyclotomic (3 * 5) ℤ).coeff = fun t => QuatC.fl15.getD t 0 from
    funext fun t => (fl15_eq t).symm]
  native_decide

/-- **M(3,5) = 10.** -/
theorem M35 :
    (∀ r s : ℕ, r.Prime → s.Prime → 5 < r → r < s → ∀ n,
      |(cyclotomic (3 * 5 * r * s) ℤ).coeff n| ≤ 10) ∧
    |(cyclotomic (3 * 5 * 71 * 1039) ℤ).coeff 157039| = 10 :=
  ⟨fun r s hr hs h5 hrs n => M35_upper r s hr hs h5 hrs n, by rw [M35_attained]; rfl⟩

end Quaternary
