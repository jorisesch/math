import Math.NumberTheory.Cyclotomic.Quinary.KaplanReflect

/-!
# Five primes, the classes `t ≡ ±ℓ (mod pqrs)` for any prime `ℓ`

Let `p < q < r < s` be primes, `m = pqrs`, and let `ℓ` be a prime not dividing `m`.

* **Low part (`coeff_low`).** For `N > 1` and primes `r < s` with `r ∤ N`, `s ∤ Nr`:
  `Φ_{Nrs} ≡ Φ_N (mod X^r)`. Indeed `Φ_{Nr} Φ_N = Φ_N(X^r) ≡ 1 (mod X^r)` and
  `Φ_{Nrs} Φ_{Nr} = Φ_{Nr}(X^s) ≡ 1 (mod X^s)`, so both `Φ_{Nrs}` and `Φ_N` are inverse to
  `Φ_{Nr}` modulo `X^r`.
* With `N = pqℓ`: below `r`, `Φ_{pqrsℓ}` agrees with the ternary `Φ_{pqℓ}`.
* Sampling (`t ≡ ℓ`) and Kaplan reflection (`t ≡ -ℓ`) then give (`not_flat_of_ternary`):
  **if `Φ_{pqℓ}` has a coefficient of absolute value `≥ 2` below degree `r`, then `Φ_{pqrst}`
  is not flat for every prime `t > pqrs` with `t ≡ ±ℓ (mod pqrs)`.**

So in every prime residue class `±ℓ`, Elder's conjecture reduces to a statement about the
ternary polynomial `Φ_{pqℓ}`.
-/

open Polynomial Finset

namespace Quinary
namespace PrimeClass

/-- `Φ_N(X^r) ≡ 1 (mod X^r)` for `N > 1`. -/
lemma X_pow_dvd_expand_sub_one {N r : ℕ} (hN : 1 < N) :
    (X : ℤ[X]) ^ r ∣ expand ℤ r (cyclotomic N ℤ) - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_expand (by omega), coeff_one]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [cyclotomic_coeff_zero ℤ hN]
  · have : ¬ r ∣ d := fun h => absurd (Nat.le_of_dvd hd0 h) (by omega)
    simp [this, show d ≠ 0 by omega]

/-- `Φ_{Nr} Φ_N ≡ 1 (mod X^r)` for a prime `r ∤ N` and `N > 1`. -/
lemma X_pow_dvd_mul_sub_one {N r : ℕ} (hN : 1 < N) (hr : r.Prime) (hrN : ¬ r ∣ N) :
    (X : ℤ[X]) ^ r ∣ cyclotomic (N * r) ℤ * cyclotomic N ℤ - 1 := by
  rw [← cyclotomic_expand_eq_cyclotomic_mul hr hrN]
  exact X_pow_dvd_expand_sub_one hN

/-- **Low part.** For `N > 1` and primes `r < s` with `r ∤ N` and `s ∤ N r`, the polynomials
`Φ_{Nrs}` and `Φ_N` agree below degree `r`. -/
theorem coeff_low {N r s : ℕ} (hN : 1 < N) (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hrN : ¬ r ∣ N) (hsN : ¬ s ∣ N * r) {n : ℕ} (hn : n < r) :
    (cyclotomic (N * r * s) ℤ).coeff n = (cyclotomic N ℤ).coeff n := by
  set A := cyclotomic N ℤ
  set B := cyclotomic (N * r) ℤ
  set C := cyclotomic (N * r * s) ℤ
  have h1 : (X : ℤ[X]) ^ r ∣ B * A - 1 := X_pow_dvd_mul_sub_one hN hr hrN
  have h2 : (X : ℤ[X]) ^ r ∣ C * B - 1 :=
    dvd_trans (pow_dvd_pow X hrs.le)
      (X_pow_dvd_mul_sub_one (lt_of_lt_of_le hN (Nat.le_mul_of_pos_right N hr.pos)) hs hsN)
  have h3 : (X : ℤ[X]) ^ r ∣ C - A := by
    have : C - A = A * (C * B - 1) - C * (B * A - 1) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have := (X_pow_dvd_iff.1 h3) n hn
  rw [coeff_sub, sub_eq_zero] at this
  exact this

/-- A prime dividing a product of primes is one of them. -/
lemma not_dvd_prime {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) : ¬ a ∣ b :=
  fun h => hab ((Nat.prime_dvd_prime_iff_eq ha hb).1 h)

/-- **Elder's conjecture in the class `t ≡ ±ℓ (mod pqrs)`, reduced to a ternary.** Let
`p < q < r < s` be primes, `ℓ` a prime not dividing `pqrs`, and suppose the ternary
cyclotomic polynomial `Φ_{pqℓ}` has a coefficient of absolute value at least `2` in degree
`n < r`. Then `Φ_{pqrst}` is not flat for every prime `t > pqrs` with `t ≡ ℓ` or
`t ≡ -ℓ (mod pqrs)`. -/
theorem not_flat_of_ternary {p q r s ℓ t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hℓ : ℓ.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hℓm : ¬ ℓ ∣ p * q * r * s) (hℓlt : ℓ < p * q * r * s) (hmt : p * q * r * s < t)
    (hu : t % (p * q * r * s) = ℓ ∨ (t + ℓ) % (p * q * r * s) = 0) {n : ℕ} (hn : n < r)
    (h2 : 2 ≤ |(cyclotomic (p * q * ℓ) ℤ).coeff n|) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  set m := p * q * r * s with hm
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hℓ2 := hℓ.two_le
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hm2 : 2 ≤ m := by
    have : r ≤ m := by
      rw [hm]
      calc r ≤ p * q * r := Nat.le_mul_of_pos_left r hpos
        _ ≤ p * q * r * s := Nat.le_mul_of_pos_right _ hs.pos
    have := hr.two_le
    omega
  have hrm : r ≤ m := by
    rw [hm]
    calc r ≤ p * q * r := Nat.le_mul_of_pos_left r hpos
      _ ≤ p * q * r * s := Nat.le_mul_of_pos_right _ hs.pos
  -- `ℓ` differs from `p, q, r, s`
  have hℓr : ℓ ≠ r := fun h => hℓm ⟨p * q * s, by rw [hm, h]; ring⟩
  have hℓs : ℓ ≠ s := fun h => hℓm ⟨p * q * r, by rw [hm, h]; ring⟩
  -- the low part of `Φ_{mℓ}` is `Φ_{pqℓ}`
  have hrN : ¬ r ∣ p * q * ℓ := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · exact not_dvd_prime hr hp (by omega) h
      · exact not_dvd_prime hr hq (by omega) h
    · exact not_dvd_prime hr hℓ (Ne.symm hℓr) h
  have hsN : ¬ s ∣ p * q * ℓ * r := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
        · exact not_dvd_prime hs hp (by omega) h
        · exact not_dvd_prime hs hq (by omega) h
      · exact not_dvd_prime hs hℓ (Ne.symm hℓs) h
    · exact not_dvd_prime hs hr (by omega) h
  have hN1 : 1 < p * q * ℓ := by
    have : 2 ≤ p * q * ℓ := le_trans hp2 (by
      calc p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
        _ ≤ p * q * ℓ := Nat.le_mul_of_pos_right _ hℓ.pos)
    omega
  have hlow : (cyclotomic (m * ℓ) ℤ).coeff n = (cyclotomic (p * q * ℓ) ℤ).coeff n := by
    rw [← coeff_low hN1 hr hs hrs hrN hsN hn, show m * ℓ = p * q * ℓ * r * s by rw [hm]; ring]
  have h2' : 2 ≤ |(cyclotomic (m * ℓ) ℤ).coeff n| := by rw [hlow]; exact h2
  have hdiv_of : ∀ {x : ℕ}, x.Prime → m < x → ¬ x ∣ m := fun _ hxm h =>
    absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hplus : ∀ {x : ℕ}, x.Prime → m < x → x % m = ℓ →
      ∃ N, 2 ≤ |(cyclotomic (m * x) ℤ).coeff N| := fun hx hxm hxu =>
    Sampling.not_flat_of_sample hm2 hx (hdiv_of hx hxm) hℓ hℓm hxu (by omega) h2'
  show ∃ N, 2 ≤ |(cyclotomic (m * t) ℤ).coeff N|
  rcases hu with hu | hu
  · exact hplus ht hmt hu
  · have hcop : ℓ.Coprime m := (Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓm
    obtain ⟨t₀, ht₀m, ht₀, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m (by omega) hcop
    have hu₀ : t₀ % m = ℓ := by rw [hmod, Nat.mod_eq_of_lt hℓlt]
    refine KaplanReflect.not_flat_reflect hm2 ht₀ ht (hdiv_of ht₀ ht₀m) (hdiv_of ht hmt) ?_
      ht₀m hmt (hplus ht₀ ht₀m hu₀)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hℓlt] at hu
    rw [Nat.add_mod, hu₀, add_comm]
    exact hu

end PrimeClass
end Quinary
