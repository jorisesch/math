import Math.NumberTheory.Cyclotomic.Quinary.Main

/-!
# Low coefficients are inherited two levels up

For primes `s, t` not dividing `M` and `n < min s t`, the coefficient of `X^n` in
`Φ_{Mst}` equals that of `Φ_M`: one level up the low coefficients are those of `-ψ_M`
(a fact going back to Moree), and two levels up they return to `Φ_M`.

Consequence: if `Φ_pqr` has a coefficient of absolute value at least `2` at an index
below `s`, then `Φ_pqrst` is not flat, for all primes `s < t` whatever their residues.
-/

open Polynomial Finset

namespace Quinary

/-- `a_{Mst}(n) = a_M(n)` for `n < min s t`. -/
theorem coeff_inherit {M s t n : ℕ} (hM : 2 ≤ M) (hs : s.Prime) (hsM : ¬ s ∣ M)
    (ht : t.Prime) (htM : ¬ t ∣ M * s) (hns : n < s) (hnt : n < t) :
    (cyclotomic (M * s * t) ℤ).coeff n = (cyclotomic M ℤ).coeff n := by
  have hMs : 2 ≤ M * s := by
    have := hs.two_le
    calc 2 ≤ M := hM
      _ ≤ M * s := Nat.le_mul_of_pos_right M hs.pos
  have hnMs : n < M * s := by
    have : s ≤ M * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have h := class_formula hMs ht htM 0 n hnt
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h, sum_range_one, Nat.sub_zero, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hnMs,
    cyclotomic_coeff_zero ℤ (by omega), psi_mul_prime_coeff hM hs hsM hns]
  ring

/-- If `Φ_pqr` has a coefficient `≥ 2` in absolute value at an index below `s`, then
`Φ_pqrst` is not flat. No congruence condition on `s` or `t`. -/
theorem not_flat_of_ternary {p q r s t n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hn : n < s) (h2 : 2 ≤ |(cyclotomic (p * q * r) ℤ).coeff n|) :
    ¬ ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1 := by
  intro hflat
  have hsdiv : ¬ s ∣ p * q * r :=
    not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs
  have htdiv : ¬ t ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact not_dvd_of_prime_gt hp hq hr ht (by omega) (by omega) (by omega) h
    · exact absurd (Nat.le_of_dvd hs.pos h) (by omega)
  have hM : 2 ≤ p * q * r := by
    have := hp.two_le; have := hq.pos; have := hr.pos
    calc 2 ≤ p := hp.two_le
      _ ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
  have h := coeff_inherit hM hs hsdiv ht htdiv hn (by omega)
  have := hflat n
  rw [h] at this
  omega

/-- One level up, the low coefficients are those of `-ψ_M` (Moree). -/
theorem coeff_low {M t n : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (htM : ¬ t ∣ M) (hnt : n < t)
    (hnM : n < M) : (cyclotomic (M * t) ℤ).coeff n = - (psi M).coeff n := by
  have h := class_formula hM ht htM 0 n hnt
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h, sum_range_one, Nat.sub_zero, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hnM,
    cyclotomic_coeff_zero ℤ (by omega)]
  ring

/-- If `ψ_M` has a coefficient of absolute value `≥ 2` at an index below `t`, then
`Φ_{Mt}` is not flat. For `M = pqrs` this reduces flatness of `Φ_{pqrst}`, for large `t`, to
flatness of `ψ_{pqrs} = Φ_{pqr}(X) Φ_{pq}(X^s) Φ_p(X^{rs}) (X^{qrs} - 1)`. -/
theorem not_flat_of_psi {M t n : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (htM : ¬ t ∣ M) (hnt : n < t)
    (hnM : n < M) (h2 : 2 ≤ |(psi M).coeff n|) :
    ¬ ∀ k, |(cyclotomic (M * t) ℤ).coeff k| ≤ 1 := by
  intro hflat
  have := hflat n
  rw [coeff_low hM ht htM hnt hnM, abs_neg] at this
  omega

end Quinary
