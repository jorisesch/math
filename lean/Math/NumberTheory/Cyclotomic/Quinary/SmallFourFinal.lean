import Math.NumberTheory.Cyclotomic.Quinary.SmallFourMono

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`, `p ≥ 5`, `s < p r`: never flat

For primes `5 ≤ p < q < r < s < p r` and a prime `t ≡ ±1 (mod pqrs)`, the polynomial
`Φ_pqrst` has a coefficient of absolute value at least `2` (`exists_coeff_two_of_lt`).

The proof assumes flat prefixes. Let `A r ≡ s (mod p)`, `1 ≤ A ≤ p - 1`; then `A r > s`
(`exists_A`). Let `(ℓ, B₀)` be the first pair with `|ℓ r - B₀ s| ≤ (p - 1) q`
(`exists_pair_data`); then `ℓ > p/2`. With `b = ⌊(p - ℓ)/A⌋ + 1`, `a = b A` and
`Y = a r - b s`, the monotonicity inequality at the degrees `Y + s + r`, `Y + s`,
`Y + s - r` and `Y` is contradictory (`final_contra`).
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

variable {p q r s : ℕ}

lemma ndvd_add {m a c : ℕ} (h1 : m ∣ a) (h2 : ¬ m ∣ c) : ¬ m ∣ a + c :=
  fun h => h2 ((Nat.dvd_add_right h1).1 h)

lemma ndvd_sub {m a c : ℕ} (h1 : m ∣ a - c) (h2 : ¬ m ∣ c) (hle : c ≤ a) : ¬ m ∣ a := by
  intro h
  apply h2
  rw [← Nat.sub_add_cancel hle] at h
  exact (Nat.dvd_add_right h1).1 h

lemma ndvd_sub' {m a c : ℕ} (h1 : m ∣ a) (h2 : ¬ m ∣ c) (hle : c ≤ a) : ¬ m ∣ a - c := by
  intro h
  apply h2
  rw [← Nat.sub_add_cancel hle] at h1
  exact (Nat.dvd_add_right h).1 h1

lemma cast_ne_zero_of_lt {m : ℕ} (h1 : 0 < m) (h2 : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h1 h) (by omega)

/-- The residue `A` of `s / r` modulo `p` satisfies `A r > s`. -/
lemma exists_A (B : Base p q r s) (hPF : PrefixFlat p q r s) (hsp : s < p * r) :
    ∃ A, 2 ≤ A ∧ A ≤ p - 1 ∧ s < A * r ∧ p ∣ A * r - s := by
  haveI := Fact.mk B.hp
  have hpq := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hp3 := B.p3
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hr).1 h
    omega
  have hs0 : (s : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hs).1 h
    omega
  obtain ⟨A, hAp, hA⟩ : ∃ A, A < p ∧ (A : ZMod p) * (r : ZMod p) = (s : ZMod p) := by
    refine ⟨((s : ZMod p) * (r : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hA
      exact absurd hA.symm hs0
    · exact h
  have hne : A * r ≠ s := by
    intro h
    rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left A h) with h1 | h1
    · have := B.hr.two_le
      omega
    · omega
  have hgt : s < A * r := by
    by_contra hc
    have hlt : A * r < s := by omega
    apply p_ndvd B hPF hsp hA1 hlt
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub hlt.le]
    push_cast
    rw [hA, sub_self]
  refine ⟨A, ?_, by omega, hgt, ?_⟩
  · by_contra hc
    have hA' : A = 1 := by omega
    rw [hA', one_mul] at hgt
    omega
  · refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub hgt.le]
    push_cast
    rw [hA, sub_self]

/-- The first nearby pair `(ℓ, B₀)`, or `ℓ = B₀ = p` if there is none. -/
lemma exists_pair_data (B : Base p q r s) (hPF : PrefixFlat p q r s) (hp5 : 5 ≤ p) {A : ℕ}
    (hA1 : 1 ≤ A) (hAr : s < A * r) :
    ∃ ℓ B0, p + 1 ≤ 2 * ℓ ∧ ℓ ≤ p ∧ 1 ≤ B0 ∧ ℓ ≤ B0 * A ∧
      ∀ j k, 1 ≤ j → j ≤ p - 1 → 1 ≤ k → (j < ℓ ∨ k < B0) →
        j * r + (p - 1) * q < k * s ∨ k * s + (p - 1) * q < j * r := by
  classical
  have hrH := r_gt B hPF
  have hrs := B.rs
  by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ p - 1 ∧ ∃ k, 1 ≤ k ∧ k * s ≤ j * r + (p - 1) * q
      ∧ j * r ≤ k * s + (p - 1) * q
  · obtain ⟨hℓ1, hℓp, hk⟩ := Nat.find_spec hex
    have hminℓ := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
    generalize Nat.find hex = ℓ at hℓ1 hℓp hk hminℓ
    obtain ⟨hB1, hc1, hc2⟩ := Nat.find_spec hk
    have hminB := fun k (hk' : k < Nat.find hk) => Nat.find_min hk hk'
    generalize Nat.find hk = B0 at hB1 hc1 hc2 hminB
    have hodd : p % 2 = 1 := (B.hp.eq_two_or_odd).resolve_left (by omega)
    have h2ℓ : p + 1 ≤ 2 * ℓ := by
      by_contra hc
      have := no_close_pair B hPF hp5 ℓ hℓ1 (by omega) B0 hB1
      omega
    refine ⟨ℓ, B0, h2ℓ, by omega, hB1, ?_, ?_⟩
    · by_contra hc
      have h1 : B0 * A * r ≤ (ℓ - 1) * r := Nat.mul_le_mul_right r (by omega)
      have e1 : (ℓ - 1) * r = ℓ * r - r := Nat.sub_one_mul ℓ r
      have h2 : B0 * s < B0 * (A * r) := Nat.mul_lt_mul_of_pos_left hAr hB1
      rw [← mul_assoc] at h2
      omega
    · intro j k hj1 hjp hk1 hor
      by_contra hfar
      rw [not_or, not_lt, not_lt] at hfar
      rcases Nat.lt_or_ge j ℓ with hjℓ | hjℓ
      · exact hminℓ j hjℓ ⟨hj1, hjp, k, hk1, hfar.1, hfar.2⟩
      · have hkB : k < B0 := by omega
        have h4 : (k + 1) * s ≤ B0 * s := Nat.mul_le_mul_right s hkB
        rw [add_one_mul] at h4
        have h5 : ℓ * r ≤ j * r := Nat.mul_le_mul_right r hjℓ
        exact hminB k hkB ⟨hk1, by omega, by omega⟩
  · refine ⟨p, p, by omega, le_rfl, by omega, Nat.le_mul_of_pos_right p hA1, ?_⟩
    intro j k hj1 hjp hk1 _
    by_contra hfar
    rw [not_or, not_lt, not_lt] at hfar
    exact hex ⟨j, hj1, hjp, k, hk1, hfar.1, hfar.2⟩

/-! ### The four centers used in the final step -/

lemma ctr_x {a b Y : ℕ} (hY : a * r = Y + b * s) (hap : a ≤ p) (hb1 : 1 ≤ b) :
    Y + s + ((p - a) * r + (b - 1) * s) = p * r := by
  have e1 : (p - a) * r = p * r - a * r := Nat.sub_mul p a r
  have e2 : (b - 1) * s = b * s - s := Nat.sub_one_mul b s
  have h1 : a * r ≤ p * r := Nat.mul_le_mul_right r hap
  have h2 : s ≤ b * s := Nat.le_mul_of_pos_left s hb1
  omega

lemma ctr_xr {a b Y : ℕ} (hY : a * r = Y + b * s) (hap : a + 1 ≤ p) (hb1 : 1 ≤ b) :
    Y + s + r + ((p - (a + 1)) * r + (b - 1) * s) = p * r := by
  have e1 : (p - (a + 1)) * r = p * r - (a + 1) * r := Nat.sub_mul p (a + 1) r
  have e2 : (b - 1) * s = b * s - s := Nat.sub_one_mul b s
  have h1 : (a + 1) * r ≤ p * r := Nat.mul_le_mul_right r hap
  have h2 : s ≤ b * s := Nat.le_mul_of_pos_left s hb1
  rw [add_one_mul] at e1 h1
  omega

lemma ctr_xmr {a b Y : ℕ} (hY : a * r = Y + b * s) (hap : a ≤ p) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hrs : r ≤ s) :
    Y + s - r + ((p - (a - 1)) * r + (b - 1) * s) = p * r := by
  have e1 : (p - (a - 1)) * r = p * r - (a - 1) * r := Nat.sub_mul p (a - 1) r
  have e2 : (b - 1) * s = b * s - s := Nat.sub_one_mul b s
  have e3 : (a - 1) * r = a * r - r := Nat.sub_one_mul a r
  have h1 : a * r ≤ p * r := Nat.mul_le_mul_right r hap
  have h2 : s ≤ b * s := Nat.le_mul_of_pos_left s hb1
  have h3 : r ≤ a * r := Nat.le_mul_of_pos_left r ha1
  omega

lemma ctr_Y {a b Y : ℕ} (hY : a * r = Y + b * s) (hap : a ≤ p) :
    Y + ((p - a) * r + b * s) = p * r := by
  have e1 : (p - a) * r = p * r - a * r := Nat.sub_mul p a r
  have h1 : a * r ≤ p * r := Nat.mul_le_mul_right r hap
  omega

/-- **The final contradiction.** -/
theorem final_contra (B : Base p q r s) (hPF : PrefixFlat p q r s) (hp5 : 5 ≤ p)
    {ℓ B0 A : ℕ} (hℓ2 : p + 1 ≤ 2 * ℓ) (hℓp : ℓ ≤ p) (hBA : ℓ ≤ B0 * A)
    (P7 : ∀ j k, 1 ≤ j → j ≤ p - 1 → 1 ≤ k → (j < ℓ ∨ k < B0) →
      j * r + (p - 1) * q < k * s ∨ k * s + (p - 1) * q < j * r)
    (hA2 : 2 ≤ A) (hAp : A ≤ p - 1) (hAr : s < A * r) (hAd : p ∣ A * r - s) : False := by
  haveI := Fact.mk B.hp
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hrpos := B.hr.pos
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hlt' : (p : ℤ) < q := by exact_mod_cast hlt
  -- the indices `b` and `a = b A`
  obtain ⟨E, hE⟩ : ∃ E, E + ℓ = p := ⟨p - ℓ, by omega⟩
  have hAp' : A + 1 ≤ p := by omega
  have hp5'' : 5 ≤ p := hp5
  obtain ⟨c, hc⟩ : ∃ c, c = E / A := ⟨_, rfl⟩
  have hc1 : E < A * (c + 1) := by rw [hc]; exact Nat.lt_mul_div_succ E (by omega)
  have hc2 : c * A ≤ E := by rw [hc]; exact Nat.div_mul_le_self E A
  have hc3 : c ≤ E := by rw [hc]; exact Nat.div_le_self E A
  have hc4 : c < B0 := by rw [hc]; exact (Nat.div_lt_iff_lt_mul (by omega : 0 < A)).2 (by omega)
  have hc5 : E < A → c = 0 := fun h => by rw [hc, Nat.div_eq_of_lt h]
  obtain ⟨b, hb⟩ : ∃ b, b = c + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hbB : b ≤ B0 := by omega
  have hbp : b + 2 ≤ p := by omega
  have hbA : b * A = c * A + A := by rw [hb, add_one_mul]
  have hEa : E < b * A := by rw [hb, mul_comm]; exact hc1
  have haE : b * A ≤ E + A := by omega
  have hap : b * A + 1 ≤ p := by
    rcases Nat.lt_or_ge E A with h | h
    · rw [hbA, hc5 h, zero_mul, zero_add]; exact hAp'
    · omega
  have hAa : A ≤ b * A := Nat.le_mul_of_pos_left A hb1
  have hb' : A + 1 = p → b = 1 := fun h => by rw [hb, hc5 (by omega)]
  clear hc1 hc2 hc3 hc4 hc5 hbA hc
  obtain ⟨a, ha⟩ : ∃ a, a = b * A := ⟨_, rfl⟩
  rw [← ha] at hEa haE hap hAa
  -- the degree `Y = a r - b s`
  obtain ⟨D, hDdef⟩ : ∃ D, D = A * r - s := ⟨_, rfl⟩
  rw [← hDdef] at hAd
  have hD0 : 0 < D := by omega
  have hDs : A * r = D + s := by omega
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = b * D := ⟨_, rfl⟩
  have hY : a * r = Y + b * s := by rw [ha, hYdef, mul_assoc, hDs, mul_add]
  have hY0 : 0 < Y := by rw [hYdef]; exact Nat.mul_pos hb1 hD0
  have hpY : p ∣ Y := by rw [hYdef]; exact Dvd.dvd.mul_left hAd b
  -- divisibility
  have hpr : ¬ p ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hr).1 h; omega
  have hps : ¬ p ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hs).1 h; omega
  have hqr' : ¬ q ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hr).1 h; omega
  have hqs : ¬ q ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hs).1 h; omega
  have hp2r : ¬ p ∣ 2 * r := fun h => by
    rcases (Nat.Prime.dvd_mul B.hp).1 h with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact hpr h1
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpr
  have hYp : (Y : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpY
  have hDp : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hAd
  have hsA : (s : ZMod p) = (A : ZMod p) * (r : ZMod p) := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hDs
    simp only [Nat.cast_mul, Nat.cast_add] at h
    rw [hDp, zero_add] at h
    exact h.symm
  have f1 : ¬ p ∣ Y + s - r := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub (by omega), Nat.cast_add, hYp, hsA] at h0
    have h1 : ((A - 1 : ℕ) : ZMod p) * (r : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact cast_ne_zero_of_lt (by omega) (by omega) h2
    · exact hr0 h2
  have f2 : A ≠ p - 1 → ¬ p ∣ Y + s + r := by
    intro hA' h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_add, Nat.cast_add, hYp, hsA] at h0
    have h1 : ((A + 1 : ℕ) : ZMod p) * (r : ZMod p) = 0 := by
      push_cast; linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact cast_ne_zero_of_lt (by omega) (by omega) h2
    · exact hr0 h2
  have f3 : A ≠ p - 1 → r + s ≤ Y → ¬ p ∣ Y - r - s := by
    intro hA' hle h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hYp, hsA] at h0
    have h1 : ((A + 1 : ℕ) : ZMod p) * (r : ZMod p) = 0 := by
      push_cast; linear_combination (-1 : ZMod p) * h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact cast_ne_zero_of_lt (by omega) (by omega) h2
    · exact hr0 h2
  have f4 : r < Y → p ∣ Y + s - r - r → A = 2 := by
    intro hrY h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, hYp, hsA] at h0
    have h1 : ((A - 2 : ℕ) : ZMod p) * (r : ZMod p) = 0 := by
      rw [Nat.cast_sub hA2]; push_cast; linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h2) (by omega)
      omega
    · exact absurd h2 hr0
  -- the inequality at `Y + s + r` and at `Y + s`
  have M_xr : 0 ≤ Lam p q (Y + s + r) - Lam p q (Y + s) - Lam p q (Y + r) + Lam p q Y := by
    have h := mono_at B hPF P7 (α0 := p - (a + 1)) (β0 := b - 1) (x := Y + s + r)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (ctr_xr hY hap hb1) (by omega)
    rwa [show Y + s + r - r = Y + s by omega, show Y + s + r - s = Y + r by omega,
      show Y + s - s = Y by omega] at h
  have M_x : 0 ≤ Lam p q (Y + s) - Lam p q (Y + s - r) - Lam p q Y + Lam p q (Y - r) := by
    have h := mono_at B hPF P7 (α0 := p - a) (β0 := b - 1) (x := Y + s)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (ctr_x hY (by omega) hb1) (by omega)
    rwa [show Y + s - s = Y by omega, show Y + s - r - s = Y - r by omega] at h
  by_cases hqY : q ∣ Y
  · -- `q ∣ Y`
    have L1 := Lam_pq B.hp B.hq hlt.ne hY0 hpY hqY
    have L2 : Lam p q (Y + s) = -1 := Lam_unit (ndvd_add hpY hps) (ndvd_add hqY hqs)
    have L3 : Lam p q (Y + r) = -1 := Lam_unit (ndvd_add hpY hpr) (ndvd_add hqY hqr')
    have L4 := Lam_le B.hp B.hq hlt (Y + s + r)
    have h5 : (5 : ℤ) * q ≤ p * q := by exact_mod_cast Nat.mul_le_mul_right q hp5
    linarith
  · by_cases hqx : q ∣ Y + s
    · -- `q ∣ Y + s`
      have L1 : Lam p q Y = (p : ℤ) - 1 := Lam_p hY0 hpY hqY
      have L2 : Lam p q (Y + s) = (q : ℤ) - 1 := Lam_q (by omega) (ndvd_add hpY hps) hqx
      have hA' : A ≠ p - 1 := by
        intro hA'
        have hb1' : b = 1 := hb' (by omega)
        rw [hb1', one_mul] at ha hY
        rw [← hY, ha] at hqx
        rcases (Nat.Prime.dvd_mul B.hq).1 hqx with h | h
        · have := Nat.le_of_dvd (by omega) h
          omega
        · exact hqr' h
      have L3 : Lam p q (Y + s + r) = -1 := Lam_unit (f2 hA') (ndvd_add hqx hqr')
      have L4 : -1 ≤ Lam p q (Y + r) :=
        Lam_ge B.hp B.hq (Or.inr (Or.inl (ndvd_add hpY hpr)))
      linarith
    · -- the main case
      have L1 : Lam p q Y = (p : ℤ) - 1 := Lam_p hY0 hpY hqY
      have L2 : Lam p q (Y + s) = -1 := Lam_unit (ndvd_add hpY hps) hqx
      have L3 : -1 ≤ Lam p q (Y + s - r) := Lam_ge B.hp B.hq (Or.inr (Or.inl f1))
      have hLr : (p : ℤ) - 1 ≤ Lam p q (Y - r) := by linarith
      have hYr : r < Y := by
        by_contra hc
        rw [show Y - r = 0 by omega, Lam_zero] at hLr
        linarith
      have hpYr : ¬ p ∣ Y - r := ndvd_sub' hpY hpr hYr.le
      have hqYr : q ∣ Y - r := by
        by_contra hc
        rw [Lam_unit hpYr hc] at hLr
        linarith
      have L4 : Lam p q (Y - r) = (q : ℤ) - 1 := Lam_q (by omega) hpYr hqYr
      have L5 : Lam p q (Y + s - r) = -1 := by
        refine Lam_unit f1 ?_
        rw [show Y + s - r = Y - r + s by omega]
        exact ndvd_add hqYr hqs
      rcases Nat.lt_or_ge (E + 1) a with ha2 | ha2
      · -- `a ≥ p - ℓ + 2`: the inequality at `Y + s - r`
        have M := mono_at B hPF P7 (α0 := p - (a - 1)) (β0 := b - 1) (x := Y + s - r)
          (by omega) (by omega) (by omega) (Or.inl (by omega))
          (ctr_xmr hY (by omega) (by omega) hb1 hrs.le) (by omega)
        rw [show Y + s - r - s = Y - r by omega, show Y + s - r - r - s = Y - r - r by omega]
          at M
        have L6 : Lam p q (Y - r - r) ≤ 0 := by
          apply Lam_le_zero
          rcases Nat.eq_zero_or_pos (Y - r - r) with h | h
          · exact Or.inl h
          · refine Or.inr ⟨?_, ndvd_sub' hqYr hqr' (by omega)⟩
            rw [show Y - r - r = Y - 2 * r by omega]
            exact ndvd_sub' hpY hp2r (by omega)
        have hle : Lam p q (Y + s - r - r) ≤ - (q : ℤ) := by linarith
        have hz : p ∣ Y + s - r - r ∧ q ∣ Y + s - r - r := by
          by_contra hc
          have := Lam_ge B.hp B.hq (z := Y + s - r - r) (Or.inr (not_and_or.1 hc))
          linarith
        have hA2' : A = 2 := f4 hYr hz.1
        have e1 : (b - 1) * D = b * D - D := Nat.sub_one_mul b D
        rw [hA2'] at hDs
        have hzD : Y + s - r - r = (b - 1) * D := by omega
        have hb2 : 1 ≤ b - 1 := by
          rcases Nat.eq_zero_or_pos (b - 1) with h | h
          · rw [h, zero_mul] at hzD
            omega
          · exact h
        have hz2 := hz.2
        rw [hzD] at hz2
        rcases (Nat.Prime.dvd_mul B.hq).1 hz2 with h | h
        · have := Nat.le_of_dvd (by omega) h
          omega
        · exact hqY (by rw [hYdef]; exact Dvd.dvd.mul_left h b)
      · -- `a = p - ℓ + 1 ≤ ℓ`: the inequality at `Y`
        have hA' : A ≠ p - 1 := by omega
        have M := mono_at B hPF P7 (α0 := p - a) (β0 := b) (x := Y)
          (by omega) (by omega) (by omega) (Or.inr ⟨hbB, by omega⟩) (ctr_Y hY (by omega)) hYr
        have L6 : -1 ≤ Lam p q (Y - s) := by
          apply Lam_ge B.hp B.hq
          rcases Nat.eq_zero_or_pos (Y - s) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (ndvd_sub' hpY hps (by omega)))
        have L7 : Lam p q (Y - r - s) ≤ 0 := by
          apply Lam_le_zero
          rcases Nat.eq_zero_or_pos (Y - r - s) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨f3 hA' (by omega), ndvd_sub' hqYr hqs (by omega)⟩
        have hqp : (q : ℤ) ≤ p + 1 := by linarith
        have hqp' : q ≤ p + 1 := by exact_mod_cast hqp
        have h1 := B.hp.eq_two_or_odd
        have h2 := B.hq.eq_two_or_odd
        omega

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, `p ≥ 5`, `s < p r`.** For primes
`5 ≤ p < q < r < s < p r` and a prime `t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` has a
coefficient of absolute value at least `2`. -/
theorem exists_coeff_two_of_lt (B : Base p q r s) (hp5 : 5 ≤ p) (hsp : s < p * r) {t : ℕ}
    (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  by_contra hc
  push Not at hc
  have hPF := prefixFlat_of_flat B ht ht1 (fun N => by have := hc N; omega)
  obtain ⟨A, hA2, hAp, hAr, hAd⟩ := exists_A B hPF hsp
  obtain ⟨ℓ, B0, h1, h2, -, h4, P7⟩ := exists_pair_data B hPF hp5 (by omega) hAr
  exact final_contra B hPF hp5 h1 h2 h4 P7 hA2 hAp hAr hAd

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, `p ≥ 5`: what is proved.** The polynomial `Φ_pqrst`
has a coefficient of absolute value at least `2` whenever `s < p r`, and also whenever
`r ≢ ±1 (mod pq)`. The case left is `s > p r` together with `r ≡ ±1 (mod pq)`. -/
theorem exists_coeff_two_of_lt_or (B : Base p q r s) (hp5 : 5 ≤ p) {t : ℕ} (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (h : s < p * r ∨ (r % (p * q) ≠ 1 ∧ r % (p * q) ≠ p * q - 1)) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  rcases Nat.lt_or_ge s (p * r) with hs | hs
  · exact exists_coeff_two_of_lt B hp5 hs ht ht1
  · rcases h with h | ⟨h1, h2⟩
    · omega
    · have hne : s ≠ p * r := by
        intro he
        rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left p he.symm) with h3 | h3
        · have := B.hr.two_le
          omega
        · have := B.rs
          omega
      exact Transfer.exists_coeff_two_of_gt B ht ht1 (by omega) h1 h2

end Quinary.SmallFour
