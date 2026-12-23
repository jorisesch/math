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

end Quinary.Window
