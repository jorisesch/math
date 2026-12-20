import Math.NumberTheory.Cyclotomic.Quinary.Basic

/-!
# Small coefficients of `Φ_p`, `ψ_pq`, `Φ_pq`, `Φ_pqr`, `ψ_pqr` and `ψ_pqrs`

Everything here follows from the residue-class formula and `ψ_{Mℓ} = Φ_M(X) ψ_M(X^ℓ)`.
-/

open Polynomial Finset

namespace Quinary

lemma two_le_mul3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    2 ≤ p * q * r := by
  have h1 : 1 ≤ q * r := Nat.mul_pos hq.pos hr.pos
  calc 2 ≤ p := hp.two_le
    _ ≤ p * (q * r) := Nat.le_mul_of_pos_right _ h1
    _ = p * q * r := (mul_assoc _ _ _).symm

lemma two_le_mul2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : 2 ≤ p * q :=
  le_trans hp.two_le (Nat.le_mul_of_pos_right _ hq.pos)

/-- `e(y) = [y ≡ 0] - [y ≡ 1] (mod p)`: the coefficients of `Φ_pq` below `q`. -/
def e (p y : ℕ) : ℤ := (if y % p = 0 then 1 else 0) - (if y % p = 1 then 1 else 0)

lemma coeff_cyclotomic_prime {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (cyclotomic p ℤ).coeff i = if i < p then 1 else 0 := by
  have := Fact.mk hp
  rw [cyclotomic_prime, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

lemma psi_prime {p : ℕ} (hp : p.Prime) : psi p = X - 1 := by
  rw [psi, hp.properDivisors, prod_singleton, cyclotomic_one]

lemma psi_prime_coeff {p : ℕ} (hp : p.Prime) (y : ℕ) :
    (psi p).coeff y = (if y = 1 then 1 else 0) - (if y = 0 then 1 else 0) := by
  rw [psi_prime hp, coeff_sub, coeff_X, coeff_one]

/-- `ψ_pq = Φ_p (X^q - 1)`. -/
lemma psi_pq_coeff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (J : ℕ) :
    (psi (p * q)).coeff J
      = (if q ≤ J ∧ J < q + p then 1 else 0) - (if J < p then 1 else 0) := by
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  rw [psi_mul_prime hp.pos hq hdiv, psi_prime hp, map_sub, expand_X, map_one, mul_sub,
    mul_one, coeff_sub, coeff_mul_X_pow', coeff_cyclotomic_prime hp,
    coeff_cyclotomic_prime hp]
  split_ifs <;> omega

/-- Coefficients of `Φ_pq` below `2q`. -/
lemma apq_lt_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x : ℕ} (hx : x < q) :
    (cyclotomic (p * q) ℤ).coeff x = e p x := by
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have h := class_formula hp.two_le hq hdiv 0 x hx
  rw [mul_zero, zero_add] at h
  rw [h, sum_range_one, coeff_cyclotomic_prime hp, if_pos hp.pos, one_mul, Nat.sub_zero,
    mul_zero, zero_add, psi_prime_coeff hp, e]
  ring

lemma apq_lt_two_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x : ℕ}
    (hx1 : q ≤ x) (hx2 : x < 2 * q) :
    (cyclotomic (p * q) ℤ).coeff x = e p x + e p (x - q) := by
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have h := class_formula hp.two_le hq hdiv 1 (x - q) (by omega)
  rw [show q * 1 + (x - q) = x by omega] at h
  rw [h, sum_range_succ, sum_range_one, coeff_cyclotomic_prime hp,
    coeff_cyclotomic_prime hp, if_pos hp.pos, if_pos hp.one_lt, psi_prime_coeff hp,
    psi_prime_coeff hp, show q * (1 - 0) + (x - q) = x by omega,
    show q * (1 - 1) + (x - q) = x - q by simp, e, e]
  ring

/-- Below `r`, `Φ_pqr` is `-ψ_pq` repeated with period `pq`. -/
lemma apqr_lt_r {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) {J : ℕ} (hJ : J < r) :
    (cyclotomic (p * q * r) ℤ).coeff J = - (psi (p * q)).coeff (J % (p * q)) := by
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  have h := class_formula (M := p * q) (two_le_mul2 hp hq) hr hdiv 0 J hJ
  rw [mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ (two_le_mul2 hp hq),
    one_mul, Nat.sub_zero, mul_zero, zero_add]

/-- Below `r`, `ψ_pqr = -Φ_pq`. -/
lemma psi_pqr_lt_r {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) {i : ℕ} (hi : i < r) :
    (psi (p * q * r)).coeff i = - (cyclotomic (p * q) ℤ).coeff i := by
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  exact psi_mul_prime_coeff (two_le_mul2 hp hq) hr hdiv hi

/-- Below `s`, `ψ_pqrs = -Φ_pqr`. -/
lemma psi_pqrs_lt_s {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hdiv : ¬ s ∣ p * q * r) {n : ℕ} (hn : n < s) :
    (psi (p * q * r * s)).coeff n = - (cyclotomic (p * q * r) ℤ).coeff n :=
  psi_mul_prime_coeff (two_le_mul3 hp hq hr) hs hdiv hn

/-- The second level: `a_{m s}(s K + γ)` for `s ≡ 1 (mod m)`. -/
lemma level_two_one {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (h1 : s % m = 1)
    (K γ : ℕ) (hγ : γ < s) (hKγ : K + γ < m) :
    (cyclotomic (m * s) ℤ).coeff (s * K + γ)
      = - ∑ J ∈ range (K + 1), (cyclotomic m ℤ).coeff J * (psi m).coeff (K - J + γ) := by
  rw [class_formula hm hs hdiv K γ hγ]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [mem_range] at hJ
  congr 2
  have hsm : s ≡ 1 [MOD m] := by rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
  have := (hsm.mul_right (K - J)).add_right γ
  rw [one_mul] at this
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- The second level for `s ≡ -1 (mod m)`. -/
lemma level_two_neg_one {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m)
    (h1 : s % m = m - 1) (K γ : ℕ) (hγ : γ < s) (hKγ : K ≤ γ) (hγm : γ < m) :
    (cyclotomic (m * s) ℤ).coeff (s * K + γ)
      = - ∑ J ∈ range (K + 1), (cyclotomic m ℤ).coeff J * (psi m).coeff (γ - (K - J)) := by
  rw [class_formula hm hs hdiv K γ hγ]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [mem_range] at hJ
  congr 2
  have hs1 : (s + 1) % m = 0 := by
    rw [Nat.add_mod, h1, Nat.one_mod_eq_one.2 (by omega), Nat.sub_add_cancel (by omega),
      Nat.mod_self]
  have : s * (K - J) + γ = (s + 1) * (K - J) + (γ - (K - J)) := by
    rw [add_one_mul]; omega
  rw [this, Nat.add_mod, Nat.mul_mod, hs1, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega)]

end Quinary
