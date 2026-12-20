import Math.NumberTheory.Cyclotomic.Quinary.Special

/-!
# A family of five-prime cyclotomic polynomials that are not flat

**Theorem.** Let `3 ≤ p < q < r < s < t` be primes with `s ≡ ±1 (mod pqr)` and
`t ≡ ±1 (mod pqrs)`. Unless `p = 3`, `q ≡ 2 (mod 3)` and `r < 4q`, the polynomial
`Φ_{pqrst}` has a coefficient of absolute value `2`; so it is not flat.
(When `s ≡ 1 (mod pqr)`, the weaker condition `r > 3q` is enough in that case.)

Elder's Theorem 50 (arXiv 1207.5811), which assumes in addition `r ≡ ±1 (mod pq)`, is the
special case `elder_theorem_50`: there `r ≥ 2pq - 1 > 4q`.

Proof outline: the class formula for `t ≡ ±1 (mod m)`, `m = pqrs`, reduces a coefficient of
`Φ_{mt}` to a short sum `∑_{n < c} ψ_m(n) a_m(k + c - n)` (`Basic.lean`). For `n < s` and
low indices, `ψ_m` and `a_m` are given by `Φ_{pq}` and `Φ_{pqr}` (`Low.lean`, `Setup.lean`).
Explicit choices of `(k, c)` make the short sum `±2` (`Witness.lean`, `Special.lean`).
-/

open Polynomial Finset

namespace Quinary

lemma not_dvd_of_prime_gt {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hps : p < s) (hqs : q < s) (hrs : r < s) : ¬ s ∣ p * q * r := by
  intro h
  rcases (Nat.Prime.dvd_mul hs).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  · exact absurd (Nat.le_of_dvd hr.pos h) (by omega)

/-- **Main theorem.** -/
theorem exists_coeff_two {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs1 : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hcase : 5 ≤ p ∨ q % 3 = 1 ∨ 4 * q < r ∨ (s % (p * q * r) = 1 ∧ 3 * q < r)) :
    ∃ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| = 2 := by
  have B : Base p q r s := ⟨hp, hq, hr, hs, hp3, hpq, hqr, hrs,
    not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs⟩
  have hρ1 := B.rho_pos
  have hρp : q % p < p := Nat.mod_lt _ (by omega)
  by_cases hsmall : q % p + 2 ≤ p
  · -- `ρ ≤ p - 2`
    rcases hs1 with h1 | h1
    · refine B.lift ht ht1 (s * (q % p) + (q - 2 * (q % p) - 1)) (q % p + 1) (by omega) (by omega) ?_
      rw [B.witness_small_one hsmall h1]; norm_num
    · refine B.lift ht ht1 (s * (q % p) + (q - q % p - 1)) (q % p + 1) (by omega) (by omega) ?_
      rw [B.witness_small_neg hsmall h1]; norm_num
  have hρ : q % p = p - 1 := by omega
  by_cases hp5 : 5 ≤ p
  · -- `ρ = p - 1`, `p ≥ 5`
    rcases hs1 with h1 | h1
    · refine B.lift ht ht1 (s * 1 + (q - 2)) 2 (by omega) (by omega) ?_
      rw [B.witness_big_one hρ hp5 h1]; norm_num
    · refine B.lift ht ht1 (s * 1 + (q - 1)) 2 (by omega) (by omega) ?_
      rw [B.witness_big_neg hρ hp5 h1]; norm_num
  -- `p = 3`, `q ≡ 2 (mod 3)`
  have hp3' : p = 3 := by have := odd_of_prime_ge hp hp3; omega
  subst hp3'
  have hq2 : q % 3 = 2 := by omega
  have hq5 := B.q5 hq2
  rcases hs1 with h1 | h1
  · have hr3 : 3 * q < r := by omega
    refine B.lift ht ht1 (s * q + (q - 2)) (q + 2) (by omega) (by have := B.s_ge_one hq2 h1; omega) ?_
    rw [B.witness_special_one hq2 h1 hr3]; norm_num
  · have hr4 : 4 * q < r := by
      rcases hcase with h | h | h | ⟨h, _⟩
      · omega
      · omega
      · exact h
      · have : 3 * q * r - 1 ≠ 1 := by
          have : 3 * q * 2 ≤ 3 * q * r := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
    refine B.lift ht ht1 (s * q + (q - 1)) (3 * q + 1) (by omega) (by have := B.s_ge_neg hq2 h1; omega) ?_
    rw [B.witness_special_neg hq2 h1 hr4]; norm_num

/-- The same family stated as "not flat". -/
theorem not_flat {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs1 : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hcase : 5 ≤ p ∨ q % 3 = 1 ∨ 4 * q < r ∨ (s % (p * q * r) = 1 ∧ 3 * q < r)) :
    ¬ ∀ n, |(cyclotomic (p * q * r * s * t) ℤ).coeff n| ≤ 1 := by
  intro hflat
  obtain ⟨N, hN⟩ := exists_coeff_two hp hq hr hs ht hp3 hpq hqr hrs hs1 ht1 hcase
  have := hflat N
  omega

/-- A prime `r > q` with `r ≡ ±1 (mod 3q)` satisfies `r > 4q`. -/
lemma four_q_lt {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq5 : 5 ≤ q) (hqr : q < r)
    (hr1 : r % (3 * q) = 1 ∨ r % (3 * q) = 3 * q - 1) : 4 * q < r := by
  have hqo := odd_of_prime_ge hq (by omega)
  have hro := odd_of_prime_ge hr (by omega)
  have h := Nat.mod_add_div r (3 * q)
  rcases Nat.lt_or_ge (r / (3 * q)) 2 with hk | hk
  · interval_cases hk' : r / (3 * q) <;> omega
  · have : 3 * q * 2 ≤ 3 * q * (r / (3 * q)) := Nat.mul_le_mul_left _ hk
    omega

/-- **Elder's Theorem 50** (Elder, arXiv 1207.5811): if `r ≡ ±1 (mod pq)`,
`s ≡ ±1 (mod pqr)` and `t ≡ ±1 (mod pqrs)`, then `Φ_{pqrst}` is not flat. -/
theorem elder_theorem_50 {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hs1 : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ n, |(cyclotomic (p * q * r * s * t) ℤ).coeff n| ≤ 1 := by
  refine not_flat hp hq hr hs ht hp3 hpq hqr hrs hs1 ht1 ?_
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · have hp3' : p = 3 := by have := odd_of_prime_ge hp hp3; omega
    subst hp3'
    have hq5 : 5 ≤ q := by have := odd_of_prime_ge hq (by omega); omega
    exact Or.inr (Or.inr (Or.inl (four_q_lt hq hr hq5 hqr hr1)))
  · exact Or.inl h5

end Quinary
