import Math.NumberTheory.Cyclotomic.Quinary.ElderSix
import Math.NumberTheory.Cyclotomic.Quinary.Setup

/-!
# Short sums pass from four primes to five

For a base `m` write `S_m(k, c) = ∑_{n < c} ψ_m(n) a_m(k + c - n)`, the short sum that ends at
degree `k + c`. In the classes `s ≡ ±1 (mod m)` the short sums with `c ≤ deg ψ_m` are
coefficients of `Φ_{ms}` (`Quinary.coeff_mod_one`, `Quinary.coeff_mod_neg_one`).

The file proves a duality: for a prime `s ∤ m` and `0 < c`, `k + c < min(s, m)`,

  `S_{ms}(k, c) = - S_m(c - 1, k + 1)`.

No congruence on `s` is used. So a short sum of the base `m` of absolute value at least `2`
that ends below `s` is, up to sign, a short sum of the base `ms`, and hence a coefficient of
`Φ_{mst}` for every prime `t ≡ ±1 (mod ms)`.

With the short sums of `Quinary.ElderSix.exists_short` (they end at degree `r` or `p r`) this
gives, for odd primes `p < q < r < s` and a prime `t ≡ ±1 (mod pqrs)`, with no condition on the
class of `s`:

* `exists_coeff_two_of_gt`: if `p r < s` and `r ≢ ±1 (mod pq)`, then `Φ_pqrst` has a coefficient
  of absolute value at least `2`;
* `exists_coeff_two_of_mid`: if `q < r mod pq < pq - q`, the same, for every `s`;
* `r_of_flat`, `r_near_of_flat`, `r_gt_of_flat`: the consequences for a flat `Φ_pqrst`.
-/

open Polynomial Finset

namespace Quinary.Transfer

open ElderSix

/-- Below `s`, `Φ_{ms}` is `-ψ_m` repeated with period `m`. -/
lemma coeff_lt_prime {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) {J : ℕ}
    (hJ : J < s) : (cyclotomic (m * s) ℤ).coeff J = - (psi m).coeff (J % m) := by
  have h := class_formula (M := m) hm hs hdiv 0 J hJ
  rw [mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ hm, one_mul, Nat.sub_zero, mul_zero, zero_add]

/-- **Duality.** A short sum of the base `m s` that ends below `s` and below `m` is minus the
complementary short sum of the base `m`. -/
theorem short_dual {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) {k c : ℕ}
    (hc0 : 0 < c) (hys : k + c < s) (hym : k + c < m) :
    ∑ n ∈ range c, (psi (m * s)).coeff n * (cyclotomic (m * s) ℤ).coeff (k + c - n)
      = - ∑ n ∈ range (k + 1), (psi m).coeff n * (cyclotomic m ℤ).coeff (k + c - n) := by
  have hm0 : 0 < m := by omega
  have hfull : ∑ n ∈ range (k + c + 1),
      (cyclotomic m ℤ).coeff n * (psi m).coeff (k + c - n) = 0 := by
    have h : (cyclotomic m ℤ * psi m).coeff (k + c) = 0 := by
      rw [cyclotomic_mul_psi hm0, coeff_sub, coeff_X_pow, coeff_one, if_neg (by omega),
        if_neg (by omega), sub_zero]
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => (cyclotomic m ℤ).coeff x * (psi m).coeff y)] at h
    exact h
  have hterm : ∀ n ∈ range c,
      (psi (m * s)).coeff n * (cyclotomic (m * s) ℤ).coeff (k + c - n)
        = (cyclotomic m ℤ).coeff n * (psi m).coeff (k + c - n) := by
    intro n hn
    rw [mem_range] at hn
    rw [psi_mul_prime_coeff hm hs hdiv (by omega : n < s),
      coeff_lt_prime hm hs hdiv (by omega : k + c - n < s), Nat.mod_eq_of_lt (by omega)]
    ring
  rw [sum_congr rfl hterm]
  rw [← sum_range_add_sum_Ico _ (show c ≤ k + c + 1 by omega), sum_Ico_eq_sum_range,
    show k + c + 1 - c = k + 1 by omega] at hfull
  rw [eq_neg_iff_add_eq_zero, ← hfull]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show k + c - (k + 1 - 1 - j) = c + j by omega,
    show k + c - (c + j) = k + 1 - 1 - j by omega]
  ring

/-- A short sum of absolute value at least `2` that ends below `s` passes from the base `m` to
the base `m s`, for every prime `s ∤ m`. -/
theorem ShortTwo.lift {m s y : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (hys : y < s)
    (hym : y < m) (h : ShortTwo m y) : ShortTwo (m * s) y := by
  obtain ⟨k, c, hc0, rfl, h2⟩ := h
  refine ⟨c - 1, k + 1, by omega, by omega, ?_⟩
  rw [short_dual hm hs hdiv (k := c - 1) (c := k + 1) (by omega) (by omega) (by omega),
    abs_neg, show c - 1 + 1 = c by omega, show c - 1 + (k + 1) = k + c by omega]
  exact h2

variable {p q r s t : ℕ}

/-- A prime `t ≡ ±1 (mod pqrs)` does not divide `pqrs`. -/
lemma t_ndvd (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ¬ t ∣ p * q * r * s := by
  have h3s : 3 * s ≤ p * q * r * s := Nat.mul_le_mul_right s (by
    have := B.p3; have := Nat.le_mul_of_pos_right p (Nat.mul_pos B.hq.pos B.hr.pos)
    rw [← mul_assoc] at this; omega)
  intro h
  have hts : t ≤ s := by
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
      · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
        · have := Nat.le_of_dvd B.hp.pos h; have := B.pq; have := B.qr; have := B.rs; omega
        · have := Nat.le_of_dvd B.hq.pos h; have := B.qr; have := B.rs; omega
      · have := Nat.le_of_dvd B.hr.pos h; have := B.rs; omega
    · exact Nat.le_of_dvd B.hs.pos h
  have := Nat.mod_le t (p * q * r * s)
  have := ht.two_le
  have := B.hs.pos
  rcases ht1 with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  · omega

/-- **From three primes to five.** A short sum of the base `pqr` of absolute value at least
`2` that ends below `s` gives a coefficient of `Φ_pqrst` of absolute value at least `2`, for
every prime `t ≡ ±1 (mod pqrs)` and every class of `s` modulo `pqr`. -/
theorem exists_coeff_of_short (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) {y : ℕ}
    (hys : y < s) (hym : y < p * q * r) (h : ShortTwo (p * q * r) y) :
    ∃ i, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff i| := by
  have hsm := B.s_le_m
  have hdeg := B.s_le_deg_psi
  exact (ShortTwo.lift B.m'_ge B.hs B.sdiv hys hym h).exists_coeff B.m_ge ht (t_ndvd B ht ht1)
    ht1 (by omega) (by omega)

/-- **The fourth prime above `p r`.** For odd primes `p < q < r < s` with `p r < s` and
`r ≢ ±1 (mod pq)`, and a prime `t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` has a coefficient
of absolute value at least `2`. There is no condition on the class of `s` modulo `pqr`. -/
theorem exists_coeff_two_of_gt (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hprs : p * r < s) (hr1 : r % (p * q) ≠ 1) (hr2 : r % (p * q) ≠ p * q - 1) :
    ∃ i, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff i| := by
  have h1 : r ≤ p * r := Nat.le_mul_of_pos_left r B.hp.pos
  have h2 : p * r < p * q * r := by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by have := B.hr.pos; have := B.hq.two_le; omega : r < 2 * r)
        (Nat.mul_le_mul_right r B.hq.two_le)) B.hp.pos
  rcases exists_short B.hp B.hq B.hr B.p3 B.pq B.qr hr1 hr2 with h | ⟨h, _⟩
  · exact exists_coeff_of_short B ht ht1 (by omega) (by omega) h
  · exact exists_coeff_of_short B ht ht1 hprs h2 h

/-- **The residue of `r` away from `0`.** For odd primes `p < q < r < s` with
`q < r mod pq < pq - q` and a prime `t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` has a
coefficient of absolute value at least `2`, for every `s`. -/
theorem exists_coeff_two_of_mid (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hR1 : q < r % (p * q)) (hR2 : r % (p * q) + q < p * q) :
    ∃ i, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff i| := by
  have hq2 := B.hq.two_le
  have hrs := B.rs
  have h1 := B.r_le_m'
  have h2 : r ≠ p * q * r := by
    intro h
    have h3 : 1 * r < p * q * r :=
      Nat.mul_lt_mul_of_pos_right (by have := Nat.le_mul_of_pos_left q B.hp.pos; omega) B.hr.pos
    omega
  rcases exists_short B.hp B.hq B.hr B.p3 B.pq B.qr (by omega) (by omega) with h | ⟨_, h⟩
  · exact exists_coeff_of_short B ht ht1 hrs (by omega) h
  · omega

/-- A flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` and `p r < s` has `r ≡ ±1 (mod pq)`. -/
theorem r_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ i, |(cyclotomic (p * q * r * s * t) ℤ).coeff i| ≤ 1) (hprs : p * r < s) :
    r % (p * q) = 1 ∨ r % (p * q) = p * q - 1 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨i, hi⟩ := exists_coeff_two_of_gt B ht ht1 hprs hc.1 hc.2
  have := hflat i
  omega

/-- A flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` has `r` within `q` of a multiple of `pq`. -/
theorem r_near_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ i, |(cyclotomic (p * q * r * s * t) ℤ).coeff i| ≤ 1) :
    r % (p * q) < q ∨ p * q < r % (p * q) + q := by
  have hqR : ¬ q ∣ r % (p * q) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hr).1
      ((Nat.dvd_mod_iff (Dvd.intro_left p rfl)).1 h)
    have := B.qr
    omega
  have hne1 : r % (p * q) ≠ q := fun h => hqR (by rw [h])
  have hne2 : r % (p * q) + q ≠ p * q := by
    intro h
    apply hqR
    have h3 : q ∣ r % (p * q) + q := by rw [h]; exact Dvd.intro_left p rfl
    exact (Nat.dvd_add_left (dvd_refl q)).1 h3
  by_contra hc
  rw [not_or] at hc
  obtain ⟨i, hi⟩ := exists_coeff_two_of_mid B ht ht1 (by omega) (by omega)
  have := hflat i
  omega

/-- A flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` has `r > (p - 1) q`. -/
theorem r_gt_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ i, |(cyclotomic (p * q * r * s * t) ℤ).coeff i| ≤ 1) :
    (p - 1) * q < r := by
  have e : (p - 1) * q = p * q - q := Nat.sub_one_mul p q
  have hqr := B.qr
  rcases Nat.lt_or_ge r (p * q) with hlt | hge
  · have h := r_near_of_flat B ht ht1 hflat
    rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have := B.hq.pos
    have : q ≤ p * q := Nat.le_mul_of_pos_left q B.hp.pos
    omega

end Quinary.Transfer
