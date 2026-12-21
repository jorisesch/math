import Math.NumberTheory.Cyclotomic.Quinary.Inherit

/-!
# Two large primes that are close

Let `3 ≤ p < q < r < s < t` be primes with `φ(pqr) < s` and `t < s + p` (for example twin
primes `s, t = s + 2` above `φ(pqr)`). Then the coefficient of `X^t` in `Φ_pqrst` is `-2`,
so `Φ_pqrst` is not flat. No congruence condition on any of the five primes.

The proof is the residue-class formula at the index `t = t · 1 + 0`:
`a_{Mt}(t) = -(a_M(0) ψ_M(t) + a_M(1) ψ_M(0))` with `M = pqrs`, where
`ψ_M = Φ_pqr(X) ψ_pqr(X^s)` gives `ψ_M(s + δ) = a_pqr(δ) ψ_pqr(1) = 1` for `δ < p`.
-/

open Polynomial Finset

namespace Quinary

/-- `ψ_{ms}(s + δ) = a_m(δ) ψ_m(1)` for `δ < s`, when `φ(m) < s`. -/
lemma psi_mul_prime_coeff_second {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m)
    (hφ : m.totient < s) {δ : ℕ} (hδ : δ < s) :
    (psi (m * s)).coeff (s + δ) = (cyclotomic m ℤ).coeff δ * (psi m).coeff 1 := by
  have hs0 := hs.pos
  rw [psi_mul_prime (by omega) hs hdiv, mul_comm,
    coeff_expand_mul hs0 (psi m) (cyclotomic m ℤ) (le_refl (s + δ)), sum_eq_single 1]
  · rw [if_pos (by omega), show s + δ - s * 1 = δ by omega]
    ring
  · intro j _ hj
    split_ifs with h
    · have hj0 : j = 0 := by
        by_contra h0
        have : s * 2 ≤ s * j := Nat.mul_le_mul_left s (by omega)
        omega
      subst hj0
      have hz : (cyclotomic m ℤ).coeff (s + δ) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega)
      rw [Nat.mul_zero, Nat.sub_zero, hz, mul_zero]
    · rfl
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- **Close primes.** For primes `3 ≤ p < q < r < s < t` with `φ(pqr) < s` and `t < s + p`,
the coefficient of `X^t` in `Φ_pqrst` is `-2`. -/
theorem coeff_close {p q r s t : ℕ} (B : Base p q r s) (ht : t.Prime) (hst : s < t)
    (hclose : t < s + p) (hφ : (p * q * r).totient < s) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff t = -2 := by
  obtain ⟨δ, rfl⟩ : ∃ δ, t = s + δ := ⟨t - s, by omega⟩
  have hpq := B.pq; have hqr := B.qr; have hrs := B.rs; have hp3 := B.p3
  have hm := B.m'_ge
  have hM := B.m_ge
  have hsM := B.s_le_m
  have hs2 := B.hs.two_le
  -- `t` does not divide `pqrs`
  have htdiv : ¬ (s + δ) ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact not_dvd_of_prime_gt B.hp B.hq B.hr ht (by omega) (by omega) (by omega) h
    · exact absurd (Nat.le_of_dvd B.hs.pos h) (by omega)
  -- `ψ_pqr(1) = 1`
  have hψ1 : (psi (p * q * r)).coeff 1 = 1 := by
    rw [psi_pqr_lt_r B.hp B.hq B.hr hpq hqr (by omega),
      apq_lt_q B.hp B.hq B.pq_ne (by omega), e, Nat.mod_eq_of_lt (by omega)]
    norm_num
  -- `t < pqrs`
  have h2s : 2 * s ≤ p * q * r * s := Nat.mul_le_mul_right s hm
  have htM : s + δ < p * q * r * s := by omega
  have h := (class_formula hM ht htdiv 1 0 ht.pos)
  rw [Nat.mul_one, Nat.add_zero] at h
  have e0 : (s + δ) * (1 - 0) + 0 = s + δ := by omega
  have e1 : (s + δ) * (1 - 1) + 0 = 0 := by simp
  have ha1 : (cyclotomic (p * q * r * s) ℤ).coeff 1 = -1 := by
    rw [coeff_low hm B.hs B.sdiv (by omega) (by omega), hψ1]
  have hψt : (psi (p * q * r * s)).coeff (s + δ) = 1 := by
    rw [psi_mul_prime_coeff_second hm B.hs B.sdiv hφ (by omega), hψ1,
      B.apqr_small (by omega)]
    norm_num
  rw [h, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ (by omega), e0, e1,
    Nat.mod_eq_of_lt htM, Nat.zero_mod, psi_coeff_zero hM, ha1, hψt]
  norm_num

/-- **Close primes are never flat.** For primes `3 ≤ p < q < r < s < t` with `φ(pqr) < s`
and `t < s + p`, the polynomial `Φ_pqrst` is not flat. -/
theorem not_flat_of_close {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (hclose : t < s + p) (hφ : (p * q * r).totient < s) :
    ¬ ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1 := by
  intro hflat
  have B : Base p q r s := ⟨hp, hq, hr, hs, hp3, hpq, hqr, hrs,
    not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs⟩
  have := hflat t
  rw [coeff_close B ht hst hclose hφ] at this
  norm_num at this

end Quinary
