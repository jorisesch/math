import Math.NumberTheory.Cyclotomic.Quinary.HeightTwo

/-!
# Height at least three off the height-two family (the "only if" half of A2′(a))

Notes: `notes/coordinated-proof/README.md`, §4A.5. Through `Base.exists_coeff_eq`, every value
`F_{J+1}(T) F_I(B) - χ(T-J) G_{J+1,L}(B)` of formula (1) is a coefficient of `Φ_pqrs`.

* `Base.three_le_r_neg_one_q_one`: for `5 ≤ p`, `q ≡ 1 (mod p)` and `r ≡ -1 (mod pq)`, the choice
  `J = p`, `L = q + 2`, `I = 2q + 2`, `B = 2q + p - 1`, `T = p + 1` gives the value `-3`:
  `F_{p+1}(p+1) = -1`, `F_{2q+2}(2q+p-1) = 1`, `χ(1) = -1` and `G = F_{q+2}(2q-1) - F_{q+2}(2q)
  + F_{q+2}(2q+p-1) = 0 - 1 - 1`, all from the closed form `prefix_T` of the prefix sums.
* `three_le_height_r_neg_one_q_one`: the same for `s w ≡ ±1 (mod pqr)` (Kaplan's reflection).
  With Theorems 4A.4h and 4A.4i, the case `r ≡ -1 (mod pq)` is open only when `q mod p` and its
  inverse both exceed `(p - 1)/2`, besides `q ≡ -1` where the height is two.
* `Base.three_le_r_neg_one_tau`: for `τ = q mod p` with `p < 2τ ≤ 2p - 4` and `r ≡ -1 (mod pq)`,
  the choice `J = q`, `L = q + p - τ + 1`, `I = 2q + 1`, `B = 2q + τ`, `T = q + 1` gives the
  value `3`: `F_{q+1}(q+1) = F_{2q+1}(2q+τ) = χ(1) = -1` and `G = Σ_{d ≤ q} b_d F_L(q+τ+d) = 2`,
  where only `d = 0, 1, q - τ, q` survive (`f_window`).
* `three_le_height_r_neg_one_all`: hence for `5 ≤ p` and `r ≡ -1 (mod pq)`, `Φ_pqrs` has a
  coefficient `±3` unless `q ≡ -1 (mod p)`, where the height is two (`height_eq_two`).
* `height_le_two_iff`: **A2′(a) for `r ≡ ±1 (mod pq)`**. For `5 ≤ p` in the family `±1/w` with
  `r ≡ ±1 (mod pq)`, `A(pqrs) ≤ 2` if and only if `q ≡ -1 (mod p)` (with 4A.4g and 4A.4j for
  `r ≡ 1`).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

lemma F_eq_Tz (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {L y : ℕ} (hL : L + p + q ≤ p * q)
    (hy : y < p * q) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) ((y : ℕ) : ZMod (p * q))
      = Tz p q L y := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h := prefix_T hp hq hpq hL ((y : ℕ) : ZMod (p * q))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy] at h
  exact h

/-- **4A.4h/i completed for `q ≡ 1`.** Setting `Base`, `5 ≤ p`, `q ≡ 1 (mod p)`,
`r ≡ -1 (mod pq)`: `Φ_pqrs` has a coefficient `-3`. -/
theorem Base.three_le_r_neg_one_q_one (H : Base p q r s w) (hp5 : 5 ≤ p) (hq1 : q % p = 1)
    (hr1 : r % (p * q) = p * q - 1) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = -3 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  -- `q = p c + 1` with `2 ≤ c`
  obtain ⟨c, hc⟩ : ∃ c, c = q / p := ⟨_, rfl⟩
  have hqc : q = p * c + 1 := by rw [hc]; have := Nat.div_add_mod q p; omega
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · exfalso
      interval_cases c
      · omega
      · rcases hp.eq_two_or_odd with h2 | h2
        · omega
        · rcases hq.eq_two_or_odd with h3 | h3 <;> omega
    · exact h
  have hpc : p * 2 ≤ p * c := Nat.mul_le_mul_left p hc2
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hg := H.totient_eq
  have hg2 : 2 * q + 2 ≤ (p * q).totient := by
    rw [hg]
    have : 4 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hρ : ((r : ℕ) : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  obtain ⟨N, hN⟩ := H.exists_coeff_eq (J := p) (Lc := q + 2) (I := 2 * q + 2) (by omega) (by omega)
    hg2 (by omega) (Or.inl (by omega)) (((2 * q + p - 1 : ℕ) : ZMod (p * q)))
    (((p + 1 : ℕ) : ZMod (p * q)))
  refine ⟨N, ?_⟩
  rw [hN, if_pos (by omega)]
  -- values of `B` on the semigroup `pℕ + qℕ`
  have hB1 : Bv p q 1 = 0 := by rw [B_lt_q hp (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega))]
  have hBp : Bv p q p = 1 := by rw [B_lt_q hp (by omega), if_pos dvd_rfl]
  have hBq1 : Bv p q (q - 1) = 1 := by rw [B_lt_q hp (by omega), if_pos ⟨c, by omega⟩]
  have hBqp : Bv p q (q + 1) = 0 := by
    rcases Bv_cases (p := p) (q := q) (q + 1) with h | h
    · exact h
    exfalso
    obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [zero_mul, Nat.sub_zero, show q + 1 = p * c + 2 by omega] at hd
        exact ndvd_mul_add (by omega) (by omega) hd
      · rw [one_mul, show q + 1 - q = 1 by omega] at hd
        exact absurd (Nat.le_of_dvd one_pos hd) (by omega)
    · have : 2 * q ≤ j * q := Nat.mul_le_mul_right q hj2
      omega
  have hB2q1 : Bv p q (2 * q - 1) = 1 :=
    Bv_eq_one_iff.2 ⟨1, by omega, by omega, ⟨c, by rw [one_mul]; omega⟩⟩
  have hB2qp : Bv p q (2 * q + 1) = 0 := by
    rcases Bv_cases (p := p) (q := q) (2 * q + 1) with h | h
    · exact h
    exfalso
    obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · rw [zero_mul, Nat.sub_zero, show 2 * q + 1 = p * (2 * c) + 3 by rw [hqc]; ring] at hd
        exact ndvd_mul_add (by omega) (by omega) hd
      · rw [one_mul, show 2 * q + 1 - q = p * c + 2 by omega] at hd
        exact ndvd_mul_add (by omega) (by omega) hd
      · rw [show 2 * q + 1 - 2 * q = 1 by omega] at hd
        exact absurd (Nat.le_of_dvd one_pos hd) (by omega)
    · have : 3 * q ≤ j * q := Nat.mul_le_mul_right q hj3
      omega
  -- the four prefix values
  have hF1 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (p + 1)
      (((p + 1 : ℕ) : ZMod (p * q))) = -1 := by
    rw [F_eq_Tz hp hq hpq (by nlinarith) (by nlinarith)]
    unfold Tz Ez
    rw [Nat.div_eq_of_lt hpq, if_neg (by push_cast; omega), if_neg (by push_cast; omega),
      if_neg (by push_cast; omega), if_pos (by push_cast; omega), hBp]
    have : Bz p q (((p + 1 : ℕ) : ℤ) - p) = 0 := by
      rw [Bz, if_neg (by push_cast; omega), show (((p + 1 : ℕ) : ℤ) - p).toNat = 1 by omega, hB1]
    rw [this]; ring
  have hF2 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (2 * q + 2)
      (((2 * q + p - 1 : ℕ) : ZMod (p * q))) = 1 := by
    rw [show 2 * q + 2 = (2 * q + 1) + 1 by ring, F_eq_Tz hp hq hpq (by omega) (by omega)]
    unfold Tz Ez
    rw [show (2 * q + 1) / q = 2 from Nat.div_eq_of_lt_le (by omega) (by omega),
      if_neg (by push_cast; omega), if_neg (by push_cast; omega),
      if_neg (by push_cast; omega), if_pos (by push_cast; omega), hB2qp]
    have : Bz p q (((2 * q + p - 1 : ℕ) : ℤ) - p) = 1 := by
      rw [Bz, if_neg (by push_cast; omega),
        show (((2 * q + p - 1 : ℕ) : ℤ) - p).toNat = 2 * q - 1 by omega, hB2q1]
    rw [this]; ring
  have hF3 : ∀ y, y < p * q → y = 2 * q - 1 ∨ y = 2 * q ∨ y = 2 * q + p - 1 →
      HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 2) ((y : ℕ) : ZMod (p * q))
        = if y = 2 * q then 1 else if y = 2 * q + p - 1 then -1 else 0 := by
    intro y hy hy3
    rw [show q + 2 = (q + 1) + 1 by ring, F_eq_Tz hp hq hpq (by omega) hy]
    unfold Tz Ez
    rw [show (q + 1) / q = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
    rcases hy3 with rfl | rfl | rfl
    · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega),
        if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_neg (by omega),
        if_neg (by omega)]; ring
    · rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega),
        if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos rfl]; ring
    · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega),
        if_pos (by push_cast; omega), if_neg (by push_cast; omega), if_neg (by omega),
        if_pos rfl, hBqp]
      have : Bz p q (((2 * q + p - 1 : ℕ) : ℤ) - q - p) = 1 := by
        rw [Bz, if_neg (by push_cast; omega),
          show (((2 * q + p - 1 : ℕ) : ℤ) - q - p).toNat = q - 1 by omega, hBq1]
      rw [this]; ring
  -- `G = F(2q - 1) - F(2q) + F(2q + p - 1)`
  have hb : ∀ d, d < p → (cyclotomic (p * q) ℤ).coeff d
      = (if d = 0 then 1 else 0) - (if d = 1 then 1 else 0) := by
    intro d hd
    rw [coeff_pq_B hp hq (by omega) (by nlinarith), B_lt_q hp (by omega)]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp
    · rw [if_pos (show 1 ≤ d by omega), B_lt_q hp (by omega), if_neg (Nat.not_dvd_of_pos_of_lt hd0 hd)]
      by_cases h1 : d = 1
      · subst h1
        simp
      · rw [if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), if_neg (by omega),
          if_neg h1]
  have hbp : (cyclotomic (p * q) ℤ).coeff p = 1 := by
    rw [coeff_pq_B hp hq (by omega) (by nlinarith), hBp, if_pos (by omega),
      B_lt_q hp (by omega), if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring
  have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (p + 1)
      (q + 2) (((2 * q + p - 1 : ℕ) : ZMod (p * q))) = -2 := by
    rw [HeightTwo.G, sum_range_succ]
    have hterm : ∀ d ∈ range p, (cyclotomic (p * q) ℤ).coeff d
        * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 2)
          (((2 * q + p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) * ((p + 1 - 1 - d : ℕ)))
        = (if d = 0 then 1 else 0) * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 2)
            (((2 * q - 1 : ℕ) : ZMod (p * q)))
          - (if d = 1 then 1 else 0) * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
            (q + 2) (((2 * q : ℕ) : ZMod (p * q))) := by
      intro d hd
      have hd' := mem_range.1 hd
      rw [hb d hd', sub_mul]
      congr 1
      · split_ifs with h
        · subst h; congr 2; rw [hρ, show p + 1 - 1 - 0 = p by omega]
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * q + p), Nat.cast_sub (by omega : 1 ≤ 2 * q)]
          ring
        · simp
      · split_ifs with h
        · subst h; congr 2; rw [hρ, show p + 1 - 1 - 1 = p - 1 by omega]
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * q + p), Nat.cast_sub (by omega : 1 ≤ p)]
          ring
        · simp
    rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_ite_eq' (range p) 0,
      sum_ite_eq' (range p) 1, if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)),
      hbp, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
      hF3 _ (by omega) (Or.inl rfl), hF3 _ (by omega) (Or.inr (Or.inl rfl)),
      hF3 _ (by omega) (Or.inr (Or.inr rfl)), if_neg (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_pos rfl]
    ring
  have hχ : Ψ (p * q) (((p + 1 : ℕ) : ZMod (p * q)) - ((p : ℕ) : ZMod (p * q))) = -1 := by
    rw [show ((p + 1 : ℕ) : ZMod (p * q)) - ((p : ℕ) : ZMod (p * q)) = ((1 : ℕ) : ZMod (p * q)) by
      push_cast; ring]
    unfold Ψ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), psi_pq_coeff hp hq (by omega),
      if_neg (by omega), if_pos (by omega)]
    norm_num
  rw [hF1, hF2, hχ, hG]
  norm_num

/-- **`r ≡ -1 (mod pq)`, `q ≡ 1 (mod p)`.** Let `5 ≤ p < q < r < s` be primes with
`q ≡ 1 (mod p)` and `r ≡ -1 (mod pq)`, `w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and
`pqr < s` with `s w ≡ ±1 (mod pqr)`. Then `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_r_neg_one_q_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hq1 : q % p = 1) (hr1 : r % (p * q) = p * q - 1) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · obtain ⟨N, hN⟩ := (Base.mk hp hq hr hs (by omega) hpq hqr hms hw hwn hgw h1).three_le_r_neg_one_q_one
      hp5 hq1 hr1
    exact ⟨N, by rw [hN]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs (by omega) hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.three_le_r_neg_one_q_one hp5 hq1 hr1
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', hN]; norm_num⟩

lemma f_window (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {c τ : ℕ} (hqc : q = p * c + τ)
    (hc1 : 1 ≤ c) (hτ1 : p < 2 * τ) (hτ2 : τ + 2 ≤ p) (hpq5 : 5 * q ≤ p * q)
    (hBΛ : Bv p q (q + p - τ) = 1)
    (hBu : ∀ d, d ≤ 2 * p - 2 * τ →
      Bv p q (q + τ + d - p) = if d = p - τ ∨ d = 2 * p - 2 * τ then 1 else 0)
    (hBv : ∀ d, q + p - 2 * τ + 1 ≤ d → d ≤ q → Bv p q (τ + d - p) = 0) (d : ℕ) (hd : d ≤ q) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + p - τ + 1)
      (((q + τ + d : ℕ) : ZMod (p * q)))
      = (if d = q - τ then 1 else 0) + (if q + p - 2 * τ + 1 ≤ d then 1 else 0)
        - (if d ≤ 2 * p - 2 * τ ∧ d ≠ p - τ ∧ d ≠ 2 * p - 2 * τ then 1 else 0) := by
  have hpc : p ≤ p * c := Nat.le_mul_of_pos_right p hc1
  rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
  unfold Tz Ez
  rw [show (q + p - τ) / q = 1 from Nat.div_eq_of_lt_le (by omega) (by omega), hBΛ]
  push_cast
  by_cases h1 : d ≤ 2 * p - 2 * τ
  · have : Bz p q ((q : ℤ) + τ + d - p) = Bv p q (q + τ + d - p) := by
      rw [Bz, if_neg (by omega), show ((q : ℤ) + τ + d - p).toNat = q + τ + d - p by omega]
    rw [this, hBu d h1]
    split_ifs <;> omega
  · by_cases h2 : q + p - 2 * τ + 1 ≤ d
    · have : Bz p q ((q : ℤ) + τ + d - q - p) = 0 := by
        rw [Bz, if_neg (by omega), show ((q : ℤ) + τ + d - q - p).toNat = τ + d - p by omega,
          hBv d h2 hd]
      rw [this]
      split_ifs <;> omega
    · split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem Base.three_le_r_neg_one_tau (H : Base p q r s w) (hτ1 : p < 2 * (q % p))
    (hτ2 : q % p + 2 ≤ p) (hr1 : r % (p * q) = p * q - 1) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = 3 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, c = q / p := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = q % p := ⟨_, rfl⟩
  rw [← hτ] at hτ1 hτ2
  have hqc : q = p * c + τ := by rw [hc, hτ]; exact (Nat.div_add_mod q p).symm
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hqc; omega
    · exact h
  have hpc : p ≤ p * c := Nat.le_mul_of_pos_right p hc1
  have hp5 : 5 ≤ p := by omega
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have h3 : 3 * τ ≠ 2 * p := by
    intro h
    have : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 this with h' | h' <;> omega
  have hg := H.totient_eq
  have hg2 : 2 * q + 1 ≤ (p * q).totient := by
    rw [hg]
    have : 4 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hρ : ((r : ℕ) : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  obtain ⟨N, hN⟩ := H.exists_coeff_eq (J := q) (Lc := q + p - τ + 1) (I := 2 * q + 1) (by omega)
    (by omega) hg2 (by omega) (Or.inl (by omega)) (((2 * q + τ : ℕ) : ZMod (p * q)))
    (((q + 1 : ℕ) : ZMod (p * q)))
  refine ⟨N, ?_⟩
  rw [hN, if_pos (by omega)]
  -- `B` values
  have hBq : Bv p q q = 1 := Bv_eq_one_iff.2 ⟨1, by omega, by omega, by simp⟩
  have hB2q : Bv p q (2 * q) = 1 := Bv_eq_one_iff.2 ⟨2, by omega, by omega, by simp⟩
  have hBΛ : Bv p q (q + p - τ) = 1 :=
    Bv_eq_one_iff.2 ⟨0, by omega, by omega, ⟨c + 1, by rw [hqc]; ring_nf; omega⟩⟩
  have hBq1p : Bv p q (q + 1 - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    rw [show q + 1 - p = p * (c - 1) + (τ + 1) by
      have : p * (c - 1) + p = p * c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc1]
      omega]
    exact ndvd_mul_add (by omega) (by omega)
  have hB2qp : Bv p q (2 * q + τ - p) = 0 := by
    rcases Bv_cases (p := p) (q := q) (2 * q + τ - p) with h | h
    · exact h
    exfalso
    obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [zero_mul, Nat.sub_zero] at hd
        rcases Nat.lt_or_ge (3 * τ) (2 * p) with h4 | h4
        · rw [show 2 * q + τ - p = p * (2 * c) + (3 * τ - p) by rw [hqc]; ring_nf; omega] at hd
          exact ndvd_mul_add (by omega) (by omega) hd
        · rw [show 2 * q + τ - p = p * (2 * c + 1) + (3 * τ - 2 * p) by
            rw [hqc]; ring_nf; omega] at hd
          exact ndvd_mul_add (by omega) (by omega) hd
      · rw [one_mul, show 2 * q + τ - p - q = p * c + (2 * τ - p) by omega] at hd
        exact ndvd_mul_add (by omega) (by omega) hd
    · have : 2 * q ≤ j * q := Nat.mul_le_mul_right q hj2
      omega
  -- `F_{q+1}(q+1) = -1` and `F_{2q+1}(2q+τ) = -1`
  have hF1 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 1)
      (((q + 1 : ℕ) : ZMod (p * q))) = -1 := by
    rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
    unfold Tz Ez
    rw [Nat.div_self hq.pos, if_neg (by push_cast; omega), if_neg (by push_cast; omega),
      if_neg (by push_cast; omega), if_pos (by push_cast; omega), hBq]
    have : Bz p q (((q + 1 : ℕ) : ℤ) - p) = 0 := by
      rw [Bz, if_neg (by push_cast; omega), show (((q + 1 : ℕ) : ℤ) - p).toNat = q + 1 - p by
        omega, hBq1p]
    rw [this]; ring
  have hF2 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (2 * q + 1)
      (((2 * q + τ : ℕ) : ZMod (p * q))) = -1 := by
    rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
    unfold Tz Ez
    rw [show 2 * q / q = 2 by rw [Nat.mul_div_cancel _ hq.pos], if_neg (by push_cast; omega),
      if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; omega),
      hB2q]
    have : Bz p q (((2 * q + τ : ℕ) : ℤ) - p) = 0 := by
      rw [Bz, if_neg (by push_cast; omega),
        show (((2 * q + τ : ℕ) : ℤ) - p).toNat = 2 * q + τ - p by omega, hB2qp]
    rw [this]; ring
  have hχ : Ψ (p * q) (((q + 1 : ℕ) : ZMod (p * q)) - ((q : ℕ) : ZMod (p * q))) = -1 := by
    rw [show ((q + 1 : ℕ) : ZMod (p * q)) - ((q : ℕ) : ZMod (p * q)) = ((1 : ℕ) : ZMod (p * q)) by
      push_cast; ring]
    unfold Ψ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), psi_pq_coeff hp hq (by omega),
      if_neg (by omega), if_pos (by omega)]
    norm_num
  -- the window values of `B` for `G`
  have hBu : ∀ d, d ≤ 2 * p - 2 * τ →
      Bv p q (q + τ + d - p) = if d = p - τ ∨ d = 2 * p - 2 * τ then 1 else 0 := by
    intro d hd
    have hu : q + τ + d - p = p * c + (2 * τ - p + d) := by omega
    by_cases hk : d = p - τ ∨ d = 2 * p - 2 * τ
    · rw [if_pos hk]
      rcases hk with hk | hk
      · have h0 : q + τ + d - p - 1 * q = 0 := by omega
        exact Bv_eq_one_iff.2 ⟨1, by omega, by omega, by rw [h0]; exact dvd_zero p⟩
      · have h0 : q + τ + d - p - 0 * q = p * (c + 1) := by rw [zero_mul, Nat.sub_zero, hu, mul_add]; omega
        exact Bv_eq_one_iff.2 ⟨0, by omega, by omega, ⟨c + 1, h0⟩⟩
    · rw [if_neg hk]
      rcases Bv_cases (p := p) (q := q) (q + τ + d - p) with h | h
      · exact h
      exfalso
      obtain ⟨j, hj, hjt, hdv⟩ := Bv_eq_one_iff.1 h
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · interval_cases j
        · rw [zero_mul, Nat.sub_zero, hu] at hdv
          exact ndvd_mul_add (by omega) (by omega) hdv
        · rw [one_mul, show q + τ + d - p - q = p * 0 + (2 * τ - p + d - τ) by omega] at hdv
          exact ndvd_mul_add (by omega) (by omega) hdv
      · have : 2 * q ≤ j * q := Nat.mul_le_mul_right q hj2
        omega
  have hBv : ∀ d, q + p - 2 * τ + 1 ≤ d → d ≤ q → Bv p q (τ + d - p) = 0 := by
    intro d hd1 hd2
    rw [B_lt_q hp (by omega), if_neg]
    rw [show τ + d - p = p * c + (2 * τ - p - (q - d)) by omega]
    exact ndvd_mul_add (by omega) (by omega)
  have hf := fun d hd => f_window hp hq hpq hqc hc1 hτ1 hτ2 (by nlinarith) hBΛ hBu hBv d hd
  -- `b_d` on the windows
  have hb : ∀ d, d < q → (cyclotomic (p * q) ℤ).coeff d
      = (if p ∣ d then 1 else 0) - (if 1 ≤ d then (if p ∣ d - 1 then 1 else 0) else 0) := by
    intro d hd
    rw [coeff_pq_B hp hq (by omega) (by nlinarith), B_lt_q hp hd]
    by_cases h1 : 1 ≤ d
    · rw [if_pos h1, if_pos h1, B_lt_q hp (by omega)]
    · rw [if_neg h1, if_neg h1]
  have hbq : (cyclotomic (p * q) ℤ).coeff q = 1 := by
    rw [coeff_pq_B hp hq (by omega) (by nlinarith), hBq, if_pos (by omega), B_lt_q hp (by omega),
      if_neg]
    · ring
    rw [show q - 1 = p * c + (τ - 1) by omega]
    exact ndvd_mul_add (by omega) (by omega)
  have hterm : ∀ d ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff d
      * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + p - τ + 1)
        (((2 * q + τ : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) * ((q + 1 - 1 - d : ℕ)))
      = -(if d = 0 then 1 else 0) + (if d = 1 then 1 else 0) + (if d = q - τ then 1 else 0)
        + (if d = q then 1 else 0) := by
    intro d hd
    have hd' : d ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hd)
    have hcast : ((2 * q + τ : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) * ((q + 1 - 1 - d : ℕ))
        = ((q + τ + d : ℕ) : ZMod (p * q)) := by
      rw [hρ, show q + 1 - 1 - d = q - d by omega, Nat.cast_sub hd']; push_cast; ring
    rw [hcast, hf d hd']
    by_cases hdq : d = q
    · rw [hdq, hbq]
      simp only [show q ≠ q - τ by omega, show q + p - 2 * τ + 1 ≤ q by omega,
        show ¬ q ≤ 2 * p - 2 * τ by omega, show q ≠ 0 by omega, show q ≠ 1 by omega,
        if_true, if_false, false_and]
      norm_num
    have hdq' : d < q := by omega
    rw [hb d hdq']
    by_cases h1 : d ≤ 2 * p - 2 * τ
    · have e1 : d ≠ q - τ := by omega
      have e2 : ¬ q + p - 2 * τ + 1 ≤ d := by omega
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · simp only [dvd_zero, e1, e2, show (0 : ℕ) ≤ 2 * p - 2 * τ by omega,
            show (0 : ℕ) ≠ p - τ by omega, show (0 : ℕ) ≠ 2 * p - 2 * τ by omega,
            show ¬ (1 : ℕ) ≤ 0 by omega, show (0 : ℕ) ≠ q by omega, if_true, if_false,
            true_and, ne_eq, not_false_eq_true]
          norm_num
        · simp only [show ¬ p ∣ 1 from Nat.not_dvd_of_pos_of_lt one_pos (by omega),
            Nat.sub_self, dvd_zero, le_refl, e1, e2, show (1 : ℕ) ≤ 2 * p - 2 * τ by omega,
            show (1 : ℕ) ≠ p - τ by omega, show (1 : ℕ) ≠ 2 * p - 2 * τ by omega,
            show (1 : ℕ) ≠ q by omega, show (1 : ℕ) ≠ 0 by omega, if_true, if_false,
            true_and, ne_eq, not_false_eq_true]
          norm_num
      · simp only [show ¬ p ∣ d from Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
          show ¬ p ∣ d - 1 from Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
          show 1 ≤ d by omega, e1, e2, hdq, show d ≠ 0 by omega, show d ≠ 1 by omega,
          if_true, if_false]
        norm_num
    · have e2 : ¬ (d ≤ 2 * p - 2 * τ ∧ d ≠ p - τ ∧ d ≠ 2 * p - 2 * τ) := by tauto
      by_cases h3 : d = q - τ
      · have hd1 : d - 1 = p * (c - 1) + (p - 1) := by
          have : p * (c - 1) + p = p * c := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc1]
          omega
        have hpd : p ∣ d := ⟨c, by omega⟩
        have hpd1 : ¬ p ∣ d - 1 := by rw [hd1]; exact ndvd_mul_add (by omega) (by omega)
        rw [h3] at hpd hpd1
        simp only [hpd, hpd1, h3, show ¬ q - τ ≤ 2 * p - 2 * τ by omega, false_and,
          show ¬ q + p - 2 * τ + 1 ≤ q - τ by omega,
          show 1 ≤ q - τ by omega, show q - τ ≠ 0 by omega, show q - τ ≠ 1 by omega,
          show q - τ ≠ q by omega, if_true, if_false]
        norm_num
      · by_cases h2 : q + p - 2 * τ + 1 ≤ d
        · have hk1 : d = p * c + (d - p * c) := by omega
          have hk2 : d - 1 = p * c + (d - 1 - p * c) := by omega
          have hpd : ¬ p ∣ d := by rw [hk1]; exact ndvd_mul_add (by omega) (by omega)
          have hpd1 : ¬ p ∣ d - 1 := by rw [hk2]; exact ndvd_mul_add (by omega) (by omega)
          simp only [hpd, hpd1, h3, h2, e2, hdq, show d ≠ 0 by omega, show d ≠ 1 by omega,
            show 1 ≤ d by omega, if_true, if_false]
          norm_num
        · simp only [h3, h2, e2, hdq, show d ≠ 0 by omega, show d ≠ 1 by omega, if_false]
          norm_num
  have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (q + 1)
      (q + p - τ + 1) (((2 * q + τ : ℕ) : ZMod (p * q))) = 2 := by
    rw [HeightTwo.G, sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_neg_distrib, sum_ite_eq' _ 0, sum_ite_eq' _ 1, sum_ite_eq' _ (q - τ), sum_ite_eq' _ q,
      if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
    ring
  rw [hF1, hF2, hχ, hG]
  norm_num


/-- **`r ≡ -1 (mod pq)`, `q mod p > p/2`.** The case `p < 2τ ≤ 2p - 4` with `s w ≡ ±1`. -/
theorem three_le_height_r_neg_one_tau (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hτ1 : p < 2 * (q % p)) (hτ2 : q % p + 2 ≤ p) (hr1 : r % (p * q) = p * q - 1) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · obtain ⟨N, hN⟩ := (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1).three_le_r_neg_one_tau
      hτ1 hτ2 hr1
    exact ⟨N, by rw [hN]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.three_le_r_neg_one_tau hτ1 hτ2 hr1
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', hN]; norm_num⟩

/-- **A2′(a) for `r ≡ -1 (mod pq)`.** Let `5 ≤ p < q < r < s` be primes with `r ≡ -1 (mod pq)`
and `q ≢ -1 (mod p)`, `w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s` with
`s w ≡ ±1 (mod pqr)`. Then `Φ_pqrs` has a coefficient `±3`. With `height_eq_two`: in the family
`±1/w` with `r ≡ -1 (mod pq)`, the height is two exactly when `q ≡ -1 (mod p)`. -/
theorem three_le_height_r_neg_one_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hq1 : q % p ≠ p - 1) (hr1 : r % (p * q) = p * q - 1) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hτp : q % p < p := Nat.mod_lt _ hp.pos
  have hτ0 : q % p ≠ 0 := by
    intro h
    have : p ∣ q := Nat.dvd_of_mod_eq_zero h
    rcases hq.eq_one_or_self_of_dvd p this with h' | h' <;> omega
  rcases Nat.lt_or_ge (q % p) 2 with h2 | h2
  · exact three_le_height_r_neg_one_q_one hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw (by omega) hr1
  rcases Nat.lt_or_ge (2 * (q % p)) p with h3 | h3
  · exact three_le_height_r_neg_one hp hq hr hs (by omega) hpq hqr hms hw hwn hgw hsw hr1 h2 h3
  · have h4 : 2 * (q % p) ≠ p := by
      intro h
      have : 2 ∣ p := ⟨q % p, h.symm⟩
      rcases hp.eq_one_or_self_of_dvd 2 this with h' | h' <;> omega
    exact three_le_height_r_neg_one_tau hp hq hr hs (by omega) hpq hqr hms hw hwn hgw hsw
      (by omega) (by omega) hr1

/-- **A2′(a) on `r ≡ ±1 (mod pq)`.** Let `5 ≤ p < q < r < s` be primes with `r ≡ ±1 (mod pq)`,
`w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. Then
every coefficient of `Φ_pqrs` is at most `2` in absolute value if and only if `q ≡ -1 (mod p)`. -/
theorem height_le_two_iff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) :
    (∀ N, |(cyclotomic (p * q * r * s) ℤ).coeff N| ≤ 2) ↔ q % p = p - 1 := by
  constructor
  · intro h
    by_contra hq1
    obtain ⟨N, hN⟩ : ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
      rcases hr1 with hr1 | hr1
      · by_cases h1 : q % p = 1
        · exact three_le_height_r_one_q_one hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hr1 h1
        · exact three_le_height_r_one hp hq hr hs (by omega) hpq hqr hms hw hwn hgw hsw hr1 h1 hq1
      · exact three_le_height_r_neg_one_all hp hq hr hs hp5 hpq hqr hms hw hwn hgw hsw hq1 hr1
    have := h N
    omega
  · intro hq1
    exact (height_eq_two hp hq hr hs (by omega) hpq hqr hms hw hwn hgw hsw hq1 hr1).1

end Quinary.Window
