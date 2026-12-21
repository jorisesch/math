import Math.NumberTheory.Cyclotomic.Quinary.Low

/-!
# Four primes in the residue class of `2`

For odd primes `p < q < r < s` with `s ≡ 2 (mod pqr)`, the residue-class formula turns the
coefficient of `Φ_pqrs` at `s k + (y - 2k)` (for `k < p`, `y < r`) into a window sum of
coefficients of `Φ_pq` taken with step two,

  `a_pqrs(s k + y - 2k) = Σ_{j ≤ k} a_pq(y - 2j)`.

With the right `y` and `k` this sum is `2`:

* `q mod p = 2k` even: `y = q`;
* `q mod p` odd, at least `3`, `p - q mod p = 2k`: `y = q + 2k` (this needs `q + p ≤ r`).

* `q ≡ 1 (mod p)`, `p ≥ 5`, `2k = p + 1`: `y = 2q + 1`, and the sum is `-2`
  (this needs `2q + 1 < r`).

So `Φ_pqrs` is not flat for `s ≡ 2 (mod pqr)` whenever `2q + 1 < r` and (`p ≥ 5` or
`q ≢ 1 (mod p)`). For `p = 3`, `q ≡ 1 (mod 3)` no witness with `k < p` exists.
-/

open Polynomial Finset

namespace Quinary
namespace ClassTwo

/-- The window sum: for `s ≡ 2 (mod pqr)`, `k < p`, `2k ≤ y < r`. -/
theorem coeff_window {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs2 : s % (p * q * r) = 2)
    {k y : ℕ} (hk : k < p) (hy : y < r) (h2k : 2 * k ≤ y) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * k + (y - 2 * k))
      = ∑ j ∈ range (k + 1), (cyclotomic (p * q) ℤ).coeff (y - 2 * j) := by
  have hM := two_le_mul3 hp hq hr
  have hdiv : ¬ s ∣ p * q * r := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
      · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hr.pos h) (by omega)
  have hrM : r ≤ p * q * r := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hq.pos)
  have hppq : p ≤ p * q := Nat.le_mul_of_pos_right _ hq.pos
  rw [class_formula hM hs hdiv k (y - 2 * k) (by omega), ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have ha : (cyclotomic (p * q * r) ℤ).coeff j = 1 := by
    rw [apqr_lt_r hp hq hr hpq hqr (by omega : j < r), Nat.mod_eq_of_lt (by omega : j < p * q),
      psi_pq_coeff hp hq (by omega)]
    rw [if_neg (by omega), if_pos (by omega)]
    norm_num
  have hmod : (s * (k - j) + (y - 2 * k)) % (p * q * r) = y - 2 * j := by
    have h1 : s * (k - j) + (y - 2 * k) ≡ 2 * (k - j) + (y - 2 * k) [MOD p * q * r] := by
      refine Nat.ModEq.add_right _ (Nat.ModEq.mul_right _ ?_)
      rw [Nat.ModEq, hs2, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show 2 * (k - j) + (y - 2 * k) = y - 2 * j by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ha, hmod, psi_pqr_lt_r hp hq hr hpq hqr (by omega : y - 2 * j < r)]
  ring

/-- `(p m + a) mod p = a` for `a < p`. -/
private lemma mod_aux {p m a : ℕ} (ha : a < p) : (p * m + a) % p = a := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

/-- `q mod p = 2k` with `k ≥ 1`: the coefficient at `s k + q - 2k` is `2`. -/
theorem coeff_even {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs2 : s % (p * q * r) = 2)
    {k : ℕ} (hk : 1 ≤ k) (hρ : q % p = 2 * k) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * k + (q - 2 * k)) = 2 := by
  have hρp : q % p < p := Nat.mod_lt _ hp.pos
  have hqd : p * (q / p) + 2 * k = q := by rw [← hρ]; exact Nat.div_add_mod q p
  rw [coeff_window hp hq hr hs hpq hqr hrs hs2 (by omega : k < p) hqr (by omega)]
  have hterm : ∀ j ∈ range (k + 1), (cyclotomic (p * q) ℤ).coeff (q - 2 * j)
      = (if j = 0 then 1 else 0) + (if j = k then 1 else 0) := by
    intro j hj
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [mul_zero, Nat.sub_zero, apq_lt_two_q hp hq (by omega) le_rfl (by omega), e, e,
        hρ, Nat.sub_self, Nat.zero_mod]
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega),
        if_neg (by omega : ¬ 0 = k)]
      norm_num
    · have hmod : (q - 2 * j) % p = 2 * k - 2 * j := by
        rw [show q - 2 * j = p * (q / p) + (2 * k - 2 * j) by omega]
        exact mod_aux (by omega)
      rw [apq_lt_q hp hq (by omega) (by omega : q - 2 * j < q), e, hmod]
      rw [if_neg (by omega : ¬ j = 0), if_neg (by omega : ¬ 2 * k - 2 * j = 1)]
      by_cases h : j = k
      · rw [if_pos (by omega), if_pos h]; norm_num
      · rw [if_neg (by omega), if_neg h]; norm_num
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

/-- `q mod p` odd and at least `3`, `q mod p + 2k = p`: the coefficient at `s k + q` is `2`. -/
theorem coeff_odd {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs2 : s % (p * q * r) = 2)
    {k : ℕ} (hk : 1 ≤ k) (hρ : q % p + 2 * k = p) (hρ3 : 2 ≤ q % p) (hr' : q + p ≤ r) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * k + q) = 2 := by
  have hqd : p * (q / p) + q % p = q := Nat.div_add_mod q p
  have h := coeff_window hp hq hr hs hpq hqr hrs hs2 (k := k) (y := q + 2 * k) (by omega)
    (by omega) (by omega)
  rw [show q + 2 * k - 2 * k = q by omega] at h
  rw [h]
  have hterm : ∀ j ∈ range (k + 1), (cyclotomic (p * q) ℤ).coeff (q + 2 * k - 2 * j)
      = (if j = 0 then 1 else 0) + (if j = k then 1 else 0) := by
    intro j hj
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have hsub : q + 2 * k - 2 * j - q = 2 * k - 2 * j := by omega
    rw [apq_lt_two_q hp hq (by omega) (by omega) (by omega), e, e, hsub,
      Nat.mod_eq_of_lt (by omega : 2 * k - 2 * j < p)]
    by_cases h0 : j = 0
    · subst h0
      have hmod : (q + 2 * k - 2 * 0) % p = 0 := by
        rw [show q + 2 * k - 2 * 0 = p * (q / p + 1) by rw [mul_add]; omega]
        exact Nat.mul_mod_right _ _
      rw [hmod]
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega : ¬ 0 = k)]
      norm_num
    · have hmod : (q + 2 * k - 2 * j) % p = q % p + (2 * k - 2 * j) := by
        rw [show q + 2 * k - 2 * j = p * (q / p) + (q % p + (2 * k - 2 * j)) by omega]
        exact mod_aux (by omega)
      rw [hmod, if_neg (by omega : ¬ q % p + (2 * k - 2 * j) = 0),
        if_neg (by omega : ¬ q % p + (2 * k - 2 * j) = 1),
        if_neg (by omega : ¬ 2 * k - 2 * j = 1), if_neg h0]
      by_cases h : j = k
      · rw [if_pos (by omega), if_pos h]; norm_num
      · rw [if_neg (by omega), if_neg h]; norm_num
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

/-- **Four primes, class of 2.** If `q ≢ 1 (mod p)` and `q + p ≤ r`, then `Φ_pqrs` has a
coefficient `2` for every prime `s ≡ 2 (mod pqr)`. -/
theorem exists_coeff_two {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs2 : s % (p * q * r) = 2) (hq1 : q % p ≠ 1) (hr' : q + p ≤ r) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = 2 := by
  have hρp : q % p < p := Nat.mod_lt _ hp.pos
  have hρ0 : q % p ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  rcases Nat.even_or_odd' (q % p) with ⟨k, hk | hk⟩
  · exact ⟨_, coeff_even hp hq hr hs hpq hqr hrs hs2 (by omega : 1 ≤ k) hk⟩
  · exact ⟨_, coeff_odd hp hq hr hs hpq hqr hrs hs2 (k := (p - q % p) / 2) (by omega)
      (by omega) (by omega) hr'⟩

/-- Coefficients of `Φ_pq` between `2q` and `3q` (for `p ≥ 3`). -/
lemma apq_lt_three_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp3 : 3 ≤ p) {x : ℕ}
    (hx1 : 2 * q ≤ x) (hx2 : x < 3 * q) :
    (cyclotomic (p * q) ℤ).coeff x = e p x + e p (x - q) + e p (x - 2 * q) := by
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have h := class_formula hp.two_le hq hdiv 2 (x - 2 * q) (by omega)
  rw [show q * 2 + (x - 2 * q) = x by omega] at h
  rw [h, sum_range_succ, sum_range_succ, sum_range_one, coeff_cyclotomic_prime hp,
    coeff_cyclotomic_prime hp, coeff_cyclotomic_prime hp, if_pos hp.pos, if_pos hp.one_lt,
    if_pos (by omega : 2 < p), psi_prime_coeff hp, psi_prime_coeff hp, psi_prime_coeff hp,
    show q * (2 - 0) + (x - 2 * q) = x by omega,
    show q * (2 - 1) + (x - 2 * q) = x - q by omega,
    show q * (2 - 2) + (x - 2 * q) = x - 2 * q by simp, e, e, e]
  ring

private lemma mod_two {p m n a t : ℕ} (ha : a < p) (h : n + t * p = 2 * (p * m) + a) :
    n % p = a := by
  have h1 : (n + t * p) % p = a := by
    rw [h, show 2 * (p * m) + a = p * (2 * m) + a by ring]
    exact mod_aux ha
  rwa [Nat.add_mul_mod_self_right] at h1

/-- `q ≡ 1 (mod p)`, `p ≥ 5`, `2k = p + 1`: the coefficient at `s k + 2q - p` is `-2`
(this needs `2q + 1 < r`). -/
theorem coeff_one {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs2 : s % (p * q * r) = 2)
    {k : ℕ} (hk : 2 * k = p + 1) (hρ : q % p = 1) (hr' : 2 * q + 1 < r) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * k + (2 * q - p)) = -2 := by
  have hqd : p * (q / p) + 1 = q := by rw [← hρ]; exact Nat.div_add_mod q p
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hm : 2 * p ≤ p * (q / p) := by
    have h1 : 2 ≤ q / p := by
      by_contra hlt
      have h2 : q / p = 0 ∨ q / p = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt))
      rcases h2 with h2 | h2
      · rw [h2, mul_zero] at hqd; omega
      · rw [h2, mul_one] at hqd; omega
    calc 2 * p = p * 2 := mul_comm _ _
      _ ≤ p * (q / p) := Nat.mul_le_mul_left _ h1
  have h := coeff_window hp hq hr hs hpq hqr hrs hs2 (k := k) (y := 2 * q + 1) (by omega)
    hr' (by omega)
  rw [show 2 * q + 1 - 2 * k = 2 * q - p by omega] at h
  rw [h]
  have hterm : ∀ j ∈ range (k + 1), (cyclotomic (p * q) ℤ).coeff (2 * q + 1 - 2 * j)
      = (if j = 0 then -1 else 0) + (if j = k then -1 else 0) := by
    intro j hj
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    by_cases h0 : j = 0
    · subst h0
      have m1 : (2 * q + 1 - 2 * 0) % p = 3 :=
        mod_two (m := q / p) (t := 0) (by omega) (by omega)
      have m2 : (2 * q + 1 - 2 * 0 - q) % p = 2 := by
        rw [show 2 * q + 1 - 2 * 0 - q = p * (q / p) + 2 by omega]
        exact mod_aux (by omega)
      have m3 : (2 * q + 1 - 2 * 0 - 2 * q) % p = 1 := by
        rw [show 2 * q + 1 - 2 * 0 - 2 * q = 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [apq_lt_three_q hp hq (by omega) (by omega) (by omega) (by omega), e, e, e, m1, m2, m3]
      rw [if_pos rfl, if_neg (by omega : ¬ 0 = k)]
      norm_num
    by_cases h1 : j = 1
    · subst h1
      have m1 : (2 * q + 1 - 2 * 1) % p = 1 :=
        mod_two (m := q / p) (t := 0) (by omega) (by omega)
      have m2 : (2 * q + 1 - 2 * 1 - q) % p = 0 := by
        rw [show 2 * q + 1 - 2 * 1 - q = p * (q / p) by omega]
        exact Nat.mul_mod_right _ _
      rw [apq_lt_two_q hp hq (by omega) (by omega) (by omega), e, e, m1, m2]
      rw [if_neg (by omega : ¬ 1 = 0), if_neg (by omega : ¬ 1 = k)]
      norm_num
    · have m1 : (2 * q + 1 - 2 * j) % p = p + 3 - 2 * j :=
        mod_two (m := q / p) (t := 1) (by omega) (by omega)
      have m2 : (2 * q + 1 - 2 * j - q) % p = p + 2 - 2 * j := by
        have h3 : (2 * q + 1 - 2 * j - q + p) % p = p + 2 - 2 * j := by
          rw [show 2 * q + 1 - 2 * j - q + p = p * (q / p) + (p + 2 - 2 * j) by omega]
          exact mod_aux (by omega)
        rwa [Nat.add_mod_right] at h3
      rw [apq_lt_two_q hp hq (by omega) (by omega) (by omega), e, e, m1, m2]
      rw [if_neg (by omega : ¬ p + 3 - 2 * j = 0), if_neg (by omega : ¬ p + 3 - 2 * j = 1),
        if_neg (by omega : ¬ p + 2 - 2 * j = 0), if_neg h0]
      by_cases hjk' : j = k
      · rw [if_pos (by omega), if_pos hjk']; norm_num
      · rw [if_neg (by omega), if_neg hjk']; norm_num
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

/-- **Four primes, class of 2, all cases.** Let `3 ≤ p < q < r < s` be primes with
`s ≡ 2 (mod pqr)` and `2q + 1 < r`. If `p ≥ 5` or `q ≢ 1 (mod p)`, then `Φ_pqrs` has a
coefficient `±2`. -/
theorem exists_coeff_abs_two {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs2 : s % (p * q * r) = 2) (hcase : 5 ≤ p ∨ q % p ≠ 1) (hr' : 2 * q + 1 < r) :
    ∃ N, |(cyclotomic (p * q * r * s) ℤ).coeff N| = 2 := by
  by_cases hq1 : q % p = 1
  · have hp5 : 5 ≤ p := by
      rcases hcase with h | h
      · exact h
      · exact absurd hq1 h
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨s * ((p + 1) / 2) + (2 * q - p), ?_⟩
    rw [coeff_one hp hq hr hs hp5 hpq hqr hrs hs2 (k := (p + 1) / 2) (by omega) hq1 hr']
    norm_num
  · obtain ⟨N, hN⟩ := exists_coeff_two hp hq hr hs hp3 hpq hqr hrs hs2 hq1 (by omega)
    exact ⟨N, by rw [hN]; norm_num⟩

/-- `Φ_pqrs` is not flat in the class of `2`. -/
theorem not_flat {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs2 : s % (p * q * r) = 2) (hcase : 5 ≤ p ∨ q % p ≠ 1) (hr' : 2 * q + 1 < r) :
    ¬ ∀ N, |(cyclotomic (p * q * r * s) ℤ).coeff N| ≤ 1 := by
  intro h
  obtain ⟨N, hN⟩ := exists_coeff_abs_two hp hq hr hs hp3 hpq hqr hrs hs2 hcase hr'
  have := h N
  rw [hN] at this
  norm_num at this

end ClassTwo
end Quinary
