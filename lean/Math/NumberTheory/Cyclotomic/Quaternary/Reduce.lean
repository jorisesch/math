/-
Reduction of the coefficient formula (`coeff_term`) to data the finite check enumerates, when
the prime s exceeds D = (p-1)(q-1).

With Z = n / (r s), ρ = n mod (r s) and B_e = (n − e) s⁻¹ mod r (as `Bt`), the e-th term is
f_e T(A_e, B_e, Z) when e + s B_e ≤ ρ and f_e T(A_e, B_e, Z − 1) (or 0 if Z = 0) otherwise;
the set U of e with ρ < e + s B_e is an upper set for the order of (B_e, e).
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Term

open Polynomial Finset

namespace Quaternary

/-- B_e = (n − e) s⁻¹ mod r, written with n + (r − 1) e ≡ n − e. -/
def Bt (r s n e : ℕ) : ℕ := Bv r s (n + (r - 1) * e)

lemma Bt_eq (r s n e : ℕ) (hr : 0 < r) (he : e ≤ n) : Bt r s n e = Bv r s (n - e) := by
  unfold Bt Bv
  apply Nat.ModEq.mul_right
  -- n + (r-1) e ≡ n - e (mod r)
  have : n + (r - 1) * e = (n - e) + r * e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp
    · have : (r - 1) * e + e = r * e := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left e hr)]
      omega
  rw [this]
  exact (Nat.add_mul_mod_self_left _ _ _)

section
variable {r s : ℕ} [hr : Fact r.Prime] (hs : s.Prime) (hrs : r ≠ s)
include hs hrs

lemma Bt_lt (n e : ℕ) : Bt r s n e < r := Bv_lt hs hrs _

end

/-- the e-th term of `coeff_term`, rewritten with Z = n / (r s) and ρ = n % (r s). -/
lemma term_eq (p q r s : ℕ) [hr : Fact r.Prime] (hs : s.Prime) (hrs : r ≠ s)
    (fc : ℕ → ℤ) (n e D : ℕ) (he : e ≤ D) (hDs : D < s) :
    (if s * Bv r s (n - e) + e ≤ n then
        fc e * Tv p q fc r s (((n - e - s * Bv r s (n - e)) / r : ℕ) : ℤ)
          (Bv r s (n - e)) ((n - e - s * Bv r s (n - e)) / r / s)
      else 0) =
      if n % (r * s) < e + s * Bt r s n e then
        (if n / (r * s) = 0 then 0 else
          fc e * Tv p q fc r s (((n : ℤ) - e - s * Bt r s n e) / r) (Bt r s n e) (n / (r * s) - 1))
      else fc e * Tv p q fc r s (((n : ℤ) - e - s * Bt r s n e) / r) (Bt r s n e) (n / (r * s)) := by
  have hr0 := hr.out.pos
  have hs0 := hs.pos
  have hBlt := Bt_lt hs hrs n e
  -- e + s B < r s
  have hsm : e + s * Bt r s n e < r * s := by
    have : s * Bt r s n e ≤ s * (r - 1) := Nat.mul_le_mul_left _ (by omega)
    have : s * (r - 1) + s = r * s := by
      rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right s hr0), mul_comm]
    omega
  have hdm := Nat.div_add_mod n (r * s)
  have hml := Nat.mod_lt n (show 0 < r * s by positivity)
  set Z := n / (r * s) with hZ
  set ρ := n % (r * s) with hρ
  set B := Bt r s n e with hB
  by_cases hen : e ≤ n
  · rw [← Bt_eq r s n e hr0 hen, ← hB]
    by_cases hc : s * B + e ≤ n
    · rw [if_pos hc]
      have hdvd := dvd_sB (r := r) hs hrs (n - e) (by rw [← Bt_eq r s n e hr0 hen, ← hB]; omega)
      rw [← Bt_eq r s n e hr0 hen, ← hB] at hdvd
      have hA : (((n - e - s * B) / r : ℕ) : ℤ) = ((n : ℤ) - e - s * B) / r := by
        rw [Int.natCast_div, Nat.cast_sub (by omega), Nat.cast_sub hen]
        push_cast
        rfl
      rw [hA, Nat.div_div_eq_div_mul]
      by_cases hu : ρ < e + s * B
      · rw [if_pos hu]
        have hZ1 : Z ≠ 0 := by
          intro h0; rw [h0] at hdm; simp at hdm; omega
        rw [if_neg hZ1]
        rw [show (n - e - s * B) / (r * s) = Z - 1 from ?_]
        have hZZ : (Z - 1) * (r * s) + r * s = Z * (r * s) := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
          exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hZ1)
        have hZ11 : (Z - 1 + 1) = Z := Nat.sub_add_cancel (Nat.pos_of_ne_zero hZ1)
        rw [mul_comm] at hdm
        apply Nat.div_eq_of_lt_le
        · generalize (Z - 1) * (r * s) = X at *
          generalize Z * (r * s) = Y at *
          generalize r * s = M at *
          omega
        · rw [hZ11]
          generalize (Z - 1) * (r * s) = X at *
          generalize Z * (r * s) = Y at *
          generalize r * s = M at *
          omega
      · rw [if_neg hu]
        rw [show (n - e - s * B) / (r * s) = Z from ?_]
        rw [mul_comm] at hdm
        apply Nat.div_eq_of_lt_le
        · generalize Z * (r * s) = Y at *
          generalize r * s = M at *
          omega
        · rw [add_mul, one_mul]
          generalize Z * (r * s) = Y at *
          generalize r * s = M at *
          omega
    · rw [if_neg hc]
      -- then Z = 0 and ρ = n < e + s B
      have hZ0 : Z = 0 := by
        by_contra h0
        have : r * s ≤ r * s * Z := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
        omega
      have hu : ρ < e + s * B := by
        rw [hZ0] at hdm; simp at hdm; omega
      rw [if_pos hu, if_pos hZ0]
  · -- e > n: the term is 0, Z = 0, and e ∈ U
    rw [if_neg (by omega)]
    have hZ0 : Z = 0 := by
      apply Nat.div_eq_of_lt
      have : D < r * s := by
        have : s ≤ r * s := Nat.le_mul_of_pos_left _ hr0
        omega
      omega
    have hu : ρ < e + s * B := by
      have : ρ ≤ n := Nat.mod_le _ _
      omega
    rw [if_pos hu, if_pos hZ0]

end Quaternary

namespace Quaternary

section
variable {r s : ℕ} [hr : Fact r.Prime] (hs : s.Prime) (hrs : r ≠ s)
include hs hrs

lemma sbar_lt : sbar r s < r := ZMod.val_lt _

lemma sbar_ne_zero : sbar r s ≠ 0 := by
  unfold sbar
  rw [Ne, ZMod.val_eq_zero]
  exact inv_ne_zero (s_ne_zero_mod hs hrs)

/-- B_e = (B_0 − e s̄) mod r, as integers. -/
lemma Bt_int (n e : ℕ) :
    (Bt r s n e : ℤ) = ((Bv r s n : ℤ) - e * sbar r s) % r := by
  unfold Bt Bv
  have hr1 : 1 ≤ r := hr.out.one_lt.le
  push_cast [Nat.cast_sub hr1]
  rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]
  have : ((n : ℤ) + ((r : ℤ) - 1) * e) * sbar r s = ((n : ℤ) * sbar r s - e * sbar r s) + r * (e * sbar r s) := by
    ring
  rw [this, Int.add_mul_emod_self_left]

/-- r divides n − e − s B_e. -/
lemma dvd_Bt (n e : ℕ) : (r : ℤ) ∣ (n : ℤ) - e - s * Bt r s n e := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hB : ((Bt r s n e : ℤ) : ZMod r) = ((n : ZMod r) - e) * (s : ZMod r)⁻¹ := by
    rw [Bt_int hs hrs]
    rw [ZMod.intCast_mod]
    push_cast
    unfold Bv sbar
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
    ring
  push_cast
  rw [show ((Bt r s n e : ℕ) : ZMod r) = ((Bt r s n e : ℤ) : ZMod r) by push_cast; rfl, hB]
  have hsne := s_ne_zero_mod hs hrs
  field_simp
  ring

/-- distinct e, e' ≤ D < r have distinct B_e. -/
lemma Bt_inj (n e e' D : ℕ) (hDr : D < r) (he : e ≤ D) (he' : e' ≤ D)
    (h : Bt r s n e = Bt r s n e') : e = e' := by
  have h1 := Bt_int hs hrs n e
  have h2 := Bt_int hs hrs n e'
  have hz : ((Bv r s n : ℤ) - e * sbar r s) % r = ((Bv r s n : ℤ) - e' * sbar r s) % r := by
    rw [← h1, ← h2, h]
  have hd : (r : ℤ) ∣ ((e' : ℤ) - e) * sbar r s := by
    have := Int.ModEq.dvd hz
    have e2 : ((Bv r s n : ℤ) - e' * sbar r s) - ((Bv r s n : ℤ) - e * sbar r s) =
      -(((e' : ℤ) - e) * sbar r s) := by ring
    rw [e2] at this
    exact (dvd_neg).1 this
  have hpr : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr.out
  rcases hpr.dvd_or_dvd hd with h3 | h3
  · have : (e' : ℤ) - e = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h3
      rw [abs_lt]; constructor <;> push_cast <;> omega
    omega
  · exfalso
    have hlt := sbar_lt (r := r) hs hrs
    have hne := sbar_ne_zero (r := r) hs hrs
    have : (r : ℤ) ≤ sbar r s := Int.le_of_dvd (by omega) h3
    omega

/-- U = {e : ρ < e + s B_e} is an upper set for B. -/
lemma upper (n e e' D : ℕ) (he : e ≤ D) (hDs : D < s)
    (hU : n % (r * s) < e + s * Bt r s n e) (hlt : Bt r s n e < Bt r s n e') :
    n % (r * s) < e' + s * Bt r s n e' := by
  have : s * (Bt r s n e + 1) ≤ s * Bt r s n e' := Nat.mul_le_mul_left _ hlt
  rw [mul_add, mul_one] at this
  omega

end

end Quaternary
