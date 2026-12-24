import Math.NumberTheory.Cyclotomic.Quinary.ResiduesN

/-!
# A2′(a) for `q ≡ -1 (mod p)` in the family `±1/w`

This file puts Theorems 4A.4k, 4A.4l and 4A.4m together with `height_eq_two`
(notes/coordinated-proof §4A.4). Setting: `5 ≤ p < q < r < s` primes with `q ≡ -1 (mod p)` and
`p² < q`, `w ≡ 1 (mod pq)`, `φ(pq) w < r`, and `s w ≡ ±1 (mod pqr)`.

* `three_le_of_rho`: every residue `r ≡ ±ρ (mod pq)` with `2 ≤ ρ ≤ pq/2` (prime to `pq`) gives a
  coefficient `±3`. The cases: `q < ρ` is family (X); `ρ ≡ 1 (mod p)` is (Z); `ρ ≡ -1` is
  Theorem 4A.4l or case (N); other `ρ ≥ p` are (Y); and `ρ < p` are (Q), (R), (±2).
* `height_le_two_iff_r`: `A(pqrs) ≤ 2` if and only if `r ≡ ±1 (mod pq)`, assuming the block
  condition `BlockOK` of case (N).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- The block condition of case (N), for every `ρ, m` where case (N) applies to `r`. -/
def BlockOK (p q r : ℕ) : Prop :=
  ∀ ρ m, r % (p * q) = p * q - ρ → p ≤ ρ → ρ < q → ρ % p = q % p → (p - 1) * ρ ≤ q →
    q < (m * p - 1) * ρ → ((m - 1) * p - 1) * ρ ≤ q →
      ((m * p - 1) * ρ - q) / p ≠ ((p - 1) * ρ) / p

/-- **The lower half of A2′(a) for `q ≡ -1 (mod p)`, one residue `±ρ` at a time.** -/
lemma three_le_of_rho (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hq1 : q % p = p - 1) (hpp : p * p < q) (hblk : BlockOK p q r) {ρ : ℕ}
    (hsign : r % (p * q) = ρ ∨ r % (p * q) = p * q - ρ) (hρ2 : 2 ≤ ρ) (hρn : 2 * ρ ≤ p * q)
    (hpρ : ¬ p ∣ ρ) (hqρ : ¬ q ∣ ρ) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp3 : 3 ≤ p := by omega
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hqd := Nat.div_add_mod q p
  rw [hq1] at hqd
  obtain ⟨k, hk⟩ : ∃ k, k = q / p := ⟨_, rfl⟩
  rw [← hk] at hqd
  have hρq : ρ ≠ q := fun h => hqρ (h ▸ dvd_refl q)
  rcases Nat.lt_or_gt_of_ne hρq with hlt | hgt
  · rcases Nat.lt_or_ge ρ p with hρp | hρp
    · -- `2 ≤ ρ < p`: Theorem 4A.4m (Q), (R), (±2)
      have hpρ1 : p * (ρ + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
      have hpρ2 : p * ρ ≤ p * p := Nat.mul_le_mul_left p (by omega)
      refine three_le_height_m hp hq hr hs hp3 hpq hqr hms hw hwn hgw hsw ?_
      rcases Nat.eq_or_lt_of_le hρ2 with h2 | h3
      · subst h2
        exact Or.inr (Or.inr ⟨hq1, by omega, hsign⟩)
      · rcases hsign with h | h
        · refine Or.inl ⟨ρ, h, hρ2, hρp, ?_, ?_, by omega⟩
          · intro hd
            have : p ∣ (ρ - 1) + p * (k + 1) := by
              rw [show ρ - 1 + p * (k + 1) = ρ + q by rw [mul_add, mul_one]; omega]; exact hd
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (dvd_mul_right p _)).1 this)
            omega
          · intro hd
            have : p ∣ (ρ - 2) + p * (2 * k + 2) := by
              rw [show ρ - 2 + p * (2 * k + 2) = ρ + 2 * q by
                rw [mul_add, show p * (2 * k) = 2 * (p * k) by ring]; omega]; exact hd
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (dvd_mul_right p _)).1 this)
            omega
        · exact Or.inr (Or.inl ⟨hq1, ρ, h, by omega, hρp, by omega⟩)
    · -- `p ≤ ρ < q`
      have hρd := Nat.div_add_mod ρ p
      have hρm := Nat.mod_lt ρ hp.pos
      have hρm0 : 0 < ρ % p := Nat.pos_of_ne_zero (fun h => hpρ (Nat.dvd_of_mod_eq_zero h))
      obtain ⟨j, hj⟩ : ∃ j, j = ρ / p := ⟨_, rfl⟩
      rw [← hj] at hρd
      by_cases hx1 : ρ % p = 1
      · -- family (Z)
        refine three_le_height_end hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hsign
          (Or.inr (Or.inr ⟨hρ2, hlt, ?_⟩))
        exact ⟨j + k + 1, by rw [mul_add, mul_add, mul_one]; omega⟩
      · by_cases hxq : ρ % p = p - 1
        · -- Theorem 4A.4l or case (N)
          have hτ : ρ % p = q % p := by rw [hxq, hq1]
          rcases hsign with h | h
          · exact three_le_height_l hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hρp hlt hτ (Or.inl h)
          · by_cases hA : q < (p - 1) * ρ
            · exact three_le_height_l hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hρp hlt hτ
                (Or.inr ⟨h, hA⟩)
            · push_neg at hA
              classical
              have hex : ∃ m, q < (m * p - 1) * ρ := ⟨q + 1, by
                have h1 : 2 * q + 1 ≤ (q + 1) * p - 1 := by
                  have : (q + 1) * 2 ≤ (q + 1) * p := Nat.mul_le_mul_left _ (by omega)
                  omega
                have h2 : ((q + 1) * p - 1) * 1 ≤ ((q + 1) * p - 1) * ρ :=
                  Nat.mul_le_mul_left _ (by omega)
                omega⟩
              obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
              have hm1 : q < (m * p - 1) * ρ := hm ▸ Nat.find_spec hex
              have hm0 : ((m - 1) * p - 1) * ρ ≤ q := by
                have hmpos : 0 < m := by
                  rcases Nat.eq_zero_or_pos m with h0 | h0
                  · rw [h0] at hm1; simp at hm1
                  · exact h0
                have := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
                push_neg at this
                exact this
              exact three_le_height_n hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw
                ⟨ρ, m, h, hρp, hlt, hτ, hA, hm1, hm0, hblk ρ m h hρp hlt hτ hA hm1 hm0⟩
        · -- family (Y)
          refine three_le_height_end hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hsign
            (Or.inr (Or.inl ⟨hρ2, hlt, hpρ, ?_, by rw [hq1]; exact hxq, fun h => by omega⟩))
          intro hd
          have : p ∣ (ρ % p - 1) + p * (j + k + 1) := by
            rw [show ρ % p - 1 + p * (j + k + 1) = ρ + q by rw [mul_add, mul_add, mul_one]; omega]
            exact hd
          have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (dvd_mul_right p _)).1 this)
          omega
  · -- `q < ρ`: family (X)
    exact three_le_height_end hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hsign
      (Or.inl ⟨hgt, by omega⟩)

/-- **A2′(a) for `q ≡ -1 (mod p)` in the family `±1/w`.** Let `5 ≤ p < q < r < s` be primes with
`q ≡ -1 (mod p)` and `p² < q`, `w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s`
with `s w ≡ ±1 (mod pqr)`, and assume the block condition of case (N) of Theorem 4A.4m. Then
every coefficient of `Φ_pqrs` is at most `2` in absolute value if and only if
`r ≡ ±1 (mod pq)`. -/
theorem height_le_two_iff_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hq1 : q % p = p - 1) (hpp : p * p < q) (hblk : BlockOK p q r) :
    (∀ N, |(cyclotomic (p * q * r * s) ℤ).coeff N| ≤ 2)
      ↔ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) := by
  constructor
  · intro h
    by_contra hr1
    push_neg at hr1
    have hn0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    obtain ⟨ρ0, hρ0⟩ : ∃ ρ0, ρ0 = r % (p * q) := ⟨_, rfl⟩
    have hρ0n : ρ0 < p * q := hρ0 ▸ Nat.mod_lt r hn0
    have hrd := Nat.div_add_mod r (p * q)
    rw [← hρ0] at hrd hr1
    have hdvd : ∀ {x : ℕ}, x.Prime → x < r → x ∣ p * q → ¬ x ∣ ρ0 := by
      intro x hx hxr hxn hxρ
      have : x ∣ r := by
        rw [← hrd]; exact dvd_add (dvd_mul_of_dvd_left hxn _) hxρ
      exact absurd ((Nat.prime_dvd_prime_iff_eq hx hr).1 this) (by omega)
    have hp0 := hdvd hp (by omega) (dvd_mul_right p q)
    have hq0 := hdvd hq hqr (dvd_mul_left q p)
    have hρ00 : ρ0 ≠ 0 := fun h0 => hp0 (h0 ▸ dvd_zero p)
    obtain ⟨N, hN⟩ : ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
      by_cases h2 : 2 * ρ0 ≤ p * q
      · exact three_le_of_rho hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hq1 hpp hblk
          (Or.inl hρ0.symm) (by omega) h2 hp0 hq0
      · refine three_le_of_rho hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hq1 hpp hblk
          (ρ := p * q - ρ0) (Or.inr (by omega)) (by omega) (by omega) ?_ ?_
        · intro hd
          exact hp0 (by have := Nat.dvd_sub (dvd_mul_right p q) hd; rwa [Nat.sub_sub_self hρ0n.le] at this)
        · intro hd
          exact hq0 (by have := Nat.dvd_sub (dvd_mul_left q p) hd; rwa [Nat.sub_sub_self hρ0n.le] at this)
    have := h N
    omega
  · intro hr1
    exact (height_eq_two hp hq hr hs (by omega) hpq hqr hms hw hwn hgw hsw hq1 hr1).1

end Quinary.Window
