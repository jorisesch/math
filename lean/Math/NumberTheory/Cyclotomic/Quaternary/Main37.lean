/-
**M(3,7) = 14.** Every coefficient of Φ_{21 r s} (7 < r < s primes) lies in [−14, 14], and the
value 14 is attained by Φ_{3·7·139·4801}.
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Main35
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R1
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R2
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R4
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R5
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R8
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R10
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R11
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R13
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R16
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R17
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R19
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.R20
import Math.NumberTheory.Cyclotomic.Quaternary.Check37.Small

open Polynomial Finset

namespace Quaternary

theorem check37 : ∀ rr ∈ QuatC.units 21, QuatC.checkR 3 7 14 QuatC.fl21 rr = true := by
  intro rr hrr
  have hl : QuatC.units 21 = [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] := by decide
  rw [hl] at hrr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrr
  rcases hrr with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  exacts [check37_1, check37_2, check37_4, check37_5, check37_8, check37_10, check37_11,
    check37_13, check37_16, check37_17, check37_19, check37_20]

/-- the upper bound: |a_{21rs}(n)| ≤ 14. -/
theorem M37_upper (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (h7 : 7 < r) (hrs : r < s) (n : ℕ) :
    |(cyclotomic (3 * 7 * r * s) ℤ).coeff n| ≤ 14 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  have hrP : ¬ r ∣ 3 * 7 := not_dvd_of_gt r 3 7 hr (by omega) (by omega) (by omega) (by omega)
  have hsP : ¬ s ∣ 3 * 7 := not_dvd_of_gt s 3 7 hs (by omega) (by omega) (by omega) (by omega)
  by_cases h12 : 12 < r
  · apply bound_large 3 7 r s (by norm_num) hrs.ne hrP hsP (by norm_num) (by norm_num; omega)
      (by norm_num; omega) 14 (by norm_num) QuatC.fl21 fl21_eq
    exact check37 _ (mod_mem_units 21 r (by norm_num) hr hrP)
  · have hr11 : r = 11 := by
      interval_cases r <;> first | rfl | (exfalso; norm_num at hr)
    subst hr11
    have hs12 : 12 < s := by
      rcases Nat.lt_or_ge 12 s with h | h
      · exact h
      · have : s = 12 := by omega
        subst this; norm_num at hs
    exact bound_small 3 7 11 s (by norm_num) hrs.ne hrP hsP (by norm_num; omega) 14 (by norm_num)
      QuatC.fl21 fl21_eq check37s n

set_option trustEvalAsAxioms true in
/-- the value 14 is attained: a_{3·7·139·4801}(3381155) = 14. -/
theorem M37_attained : (cyclotomic (3 * 7 * 139 * 4801) ℤ).coeff 3381155 = 14 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 4801) := ⟨by norm_num⟩
  rw [coeff_term 3 7 139 4801 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3381155]
  rw [show (cyclotomic (3 * 7) ℤ).coeff = fun t => QuatC.fl21.getD t 0 from
    funext fun t => (fl21_eq t).symm]
  native_decide

/-- **M(3,7) = 14.** -/
theorem M37 :
    (∀ r s : ℕ, r.Prime → s.Prime → 7 < r → r < s → ∀ n,
      |(cyclotomic (3 * 7 * r * s) ℤ).coeff n| ≤ 14) ∧
    |(cyclotomic (3 * 7 * 139 * 4801) ℤ).coeff 3381155| = 14 :=
  ⟨fun r s hr hs h7 hrs n => M37_upper r s hr hs h7 hrs n, by rw [M37_attained]; rfl⟩

end Quaternary
