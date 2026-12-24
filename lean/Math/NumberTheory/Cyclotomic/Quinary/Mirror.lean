import Math.NumberTheory.Cyclotomic.Quinary.Cross

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the two signs of `s` are mirror images

The cyclic array of a base `m` is symmetric under the half turn:
`Q_c(-Y) = Q_{φ(m) + 1 - c}(Y)` (`Qc_mirror`). With it the two cases `s ≡ z` and `s ≡ -z` of
`multi_of_flat` give the same statement (`row_of_flat`): for a flat `Φ_pqrst` with
`t ≡ ±1 (mod pqrs)` and `s ≡ ±z (mod pqr)`,
`|∑_{j ≤ k} a_pqr(j) Q_c(j z)| ≤ 1` in every row `0 < c ≤ φ(pqr)`.
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

/-- A whole cyclic column sums to zero. -/
lemma Qc_full {m Y : ℕ} (hm : 2 ≤ m) (hY : Y < m) : Qc m (m.totient + 1) Y = 0 := by
  have hD0 : 0 < m.totient := Nat.totient_pos.2 (by omega)
  have hD : m.totient < m := Nat.totient_lt _ (by omega)
  have hdeg := psi_natDegree (n := m) (by omega)
  rcases Nat.eq_zero_or_pos Y with rfl | hY0
  · have h1 : Qc m m.totient 0 = -1 := Qc_zero hm hD0 le_rfl
    have h2 := cyclotomic_coeff_symm hm (i := 0) (Nat.zero_le _)
    have h3 := psi_coeff_symm hm (i := 0) (Nat.zero_le _)
    rw [Nat.sub_zero] at h2 h3
    rw [Qc, sum_range_succ, ← Qc, h1, zero_add, Nat.mod_eq_of_lt (by omega),
      show m - m.totient = (psi m).natDegree by omega, h2, h3,
      cyclotomic_coeff_zero ℤ hm, psi_coeff_zero hm]
    norm_num
  · have hA0 : ∀ n, m.totient + 1 ≤ n → (cyclotomic m ℤ).coeff n = 0 := fun n hn =>
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega)
    have h1 := column_full hm hY0 hY
    rw [sum_range_trunc _ (fun n hn => by rw [hA0 n hn, zero_mul]) (Y + 1)] at h1
    rw [Qc, ← h1]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    by_cases hnY : n < Y + 1
    · rw [if_pos hnY, show Y + m - n = Y - n + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hnY, Nat.mod_eq_of_lt (by omega), psi_high hm (by omega), mul_zero]

/-- **The half turn.** `Q_c(-Y) = Q_{φ(m) + 1 - c}(Y)`. -/
theorem Qc_mirror {m Y c : ℕ} (hm : 2 ≤ m) (hY : Y < m) (hc : c ≤ m.totient + 1) :
    Qc m c (m - Y) = Qc m (m.totient + 1 - c) Y := by
  have hD0 : 0 < m.totient := Nat.totient_pos.2 (by omega)
  have hD : m.totient < m := Nat.totient_lt _ (by omega)
  have hdeg := psi_natDegree (n := m) (by omega)
  have hfull := Qc_full hm hY
  rw [Qc, ← sum_range_add_sum_Ico _ (show m.totient + 1 - c ≤ m.totient + 1 by omega),
    ← Qc] at hfull
  have h1 : ∑ n ∈ Ico (m.totient + 1 - c) (m.totient + 1),
      (cyclotomic m ℤ).coeff n * (psi m).coeff ((Y + m - n) % m) = - Qc m c (m - Y) := by
    rw [sum_Ico_eq_sum_range, show m.totient + 1 - (m.totient + 1 - c) = c by omega,
      ← sum_range_reflect, Qc, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show m.totient + 1 - c + (c - 1 - j) = m.totient - j by omega,
      cyclotomic_coeff_symm hm (by omega),
      psi_coeff_mod_symm hm (x := Y + m - (m.totient - j)) (y := m - Y + m - j) (by
        rw [show Y + m - (m.totient - j) + (m - Y + m - j) = (m - m.totient) + m * 2 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega)]
    ring
  rw [h1] at hfull
  omega

variable {p q r s t : ℕ}

/-- **Rows of a flat polynomial.** Let `Φ_pqrst` be flat with `t ≡ ±1 (mod pqrs)` and
`s ≡ ±z (mod pqr)`, `0 < z < s`. Then in every row `0 < c ≤ φ(pqr)`, `c ≤ s`, the columns
`j z`, `0 ≤ j ≤ k`, with the weights `a_pqr(j)` sum to at most `1` in absolute value. -/
theorem row_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) {z k c : ℕ}
    (hz0 : 0 < z) (hzs : z < s)
    (hs : s % (p * q * r) = z ∨ s % (p * q * r) = p * q * r - z)
    (hk1 : 1 ≤ k) (hkp : k < p * r) (hkz : (k + 1) * z < p * q * r) (hc0 : 0 < c)
    (hcD : c ≤ (p * q * r).totient) (hcs : c ≤ s) (hms : (p * q * r).totient < s) :
    |∑ j ∈ range (k + 1), (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (j * z)| ≤ 1 := by
  have hm := B.m'_ge
  have hD : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  have hsm := Nat.div_add_mod s (p * q * r)
  rw [add_one_mul] at hkz
  have hjz : ∀ j, j ≤ k → j * z ≤ k * z := fun j hj => Nat.mul_le_mul_right z hj
  rcases hs with hs | hs
  · -- `s ≡ z`: the mirror row
    obtain ⟨A, hA⟩ : ∃ A, s = p * q * r * A + z := ⟨s / (p * q * r), by omega⟩
    have hA1 : 1 ≤ A := by
      rcases Nat.eq_zero_or_pos A with rfl | h
      · rw [mul_zero, zero_add] at hA; omega
      · exact h
    have hmA : p * q * r ≤ p * q * r * A := Nat.le_mul_of_pos_right _ hA1
    have key := multi_of_flat B ht ht1 hflat (k := k) (y0 := p * q * r - k * z)
      (c := (p * q * r).totient + 1 - c) hk1 hkp (by omega) (by omega) (by omega) (by omega)
    have e : ∑ j ∈ range (k + 1), (cyclotomic (p * q * r) ℤ).coeff j
          * Qc (p * q * r) ((p * q * r).totient + 1 - c) (s * (k - j) + (p * q * r - k * z))
        = ∑ j ∈ range (k + 1),
            (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (j * z) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have h1 := hjz j (by omega)
      have h2 : s * (k - j) + (p * q * r - k * z)
          = (p * q * r - j * z) + p * q * r * (A * (k - j)) := by
        obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
        rw [Nat.add_sub_cancel_left, hA]
        have h3 : (j + i) * z = j * z + i * z := add_mul _ _ _
        have h4 : (p * q * r * A + z) * i = p * q * r * (A * i) + i * z := by ring
        omega
      rw [Qc_mod (by omega) _, h2, Nat.add_mul_mod_self_left, ← Qc_mod (by omega),
        Qc_mirror hm (by omega) (by omega),
        show (p * q * r).totient + 1 - ((p * q * r).totient + 1 - c) = c by omega]
    rwa [e] at key
  · -- `s ≡ -z`
    obtain ⟨A, hA⟩ : ∃ A, s + z = p * q * r * A := ⟨s / (p * q * r) + 1, by
      rw [mul_add, mul_one]; omega⟩
    have key := multi_of_flat B ht ht1 hflat (k := k) (y0 := k * z) (c := c) hk1 hkp
      (by omega) hc0 hcs hcD
    have e : ∑ j ∈ range (k + 1), (cyclotomic (p * q * r) ℤ).coeff j
          * Qc (p * q * r) c (s * (k - j) + k * z)
        = ∑ j ∈ range (k + 1),
            (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (j * z) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have h1 := hjz j (by omega)
      have h2 : s * (k - j) + k * z = j * z + p * q * r * (A * (k - j)) := by
        obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
        rw [Nat.add_sub_cancel_left]
        calc s * i + (j + i) * z = j * z + (s + z) * i := by ring
          _ = j * z + p * q * r * (A * i) := by rw [hA]; ring
      rw [Qc_mod (by omega) _, h2, Nat.add_mul_mod_self_left, ← Qc_mod (by omega)]
    rwa [e] at key

end Quinary.Column
