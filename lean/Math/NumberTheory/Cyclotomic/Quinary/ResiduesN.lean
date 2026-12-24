import Math.NumberTheory.Cyclotomic.Quinary.SmallResidues

/-!
# Theorem 4A.4m, case (N)

Case (N) of Theorem 4A.4m (notes/coordinated-proof §4A.4): in the family `±1/w`, for
`r ≡ -ρ (mod pq)` with `ρ ≡ q (mod p)`, `p ≤ ρ`, `(p-1)ρ ≤ q`, `m` least with `q < (mp-1)ρ`
and the block condition `⌊a/p⌋ ≠ ⌊(p-1)ρ/p⌋`, `a = (mp-1)ρ - q`, the height of `Φ_pqrs` is at
least `3` (for `5 ≤ p`).

* `Tz_zero_of`: `T_L(y) = 0` away from its two windows.
* `Vm_n`: the witness `V_m = 3` at `J = mp + 1`, `T = (m+1)p`, `x = mpρ`; the middle terms of
  the sum vanish (the block condition handles `(p-1)ρ`, and `pρ - p` is a multiple of `p`).
* `Base.three_le_n`, `three_le_height_n`: Theorem 4A.4m (N) via `Base.exists_coeff_Vm` and
  Kaplan's reflection.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- `T_L(y) = 0` when `y ≤ L + q`, `q ∤ y`, and `y` is outside `(L, L + p]` or `B(L) = B(y - p)`. -/
lemma Tz_zero_of {L y : ℕ} (hy0 : 0 < y) (hqy : ¬ q ∣ y) (hyq : y ≤ L + q ∨ L + p + q < y)
    (hout : y ≤ L ∨ L + p < y ∨ (p ≤ y ∧ Bv p q L = Bv p q (y - p))) : Tz p q L (y : ℤ) = 0 := by
  unfold Tz Ez Bz
  have h1 : ¬ ((y : ℤ) = (((L / q + 1) * q : ℕ) : ℤ)) := by
    intro h
    apply hqy
    have : y = (L / q + 1) * q := by exact_mod_cast h
    exact ⟨L / q + 1, by rw [this, mul_comm]⟩
  rw [if_neg (by omega), if_neg h1, if_neg (by push_cast; omega)]
  rcases hout with h | h | ⟨hpy, hB⟩
  · rw [if_neg (by omega)]; ring
  · rw [if_neg (by push_cast; omega)]; ring
  · by_cases hw : (L : ℤ) < (y : ℤ) ∧ (y : ℤ) ≤ L + p
    · rw [if_pos hw, if_neg (by omega), show ((y : ℤ) - p).toNat = y - p by omega, hB]; ring
    · rw [if_neg hw]; ring

lemma not_q_dvd_mul' (hq : q.Prime) {j ρ : ℕ} (hj0 : 0 < j) (hjq : j < q) (hρ0 : 0 < ρ)
    (hρq : ρ < q) : ¬ q ∣ j * ρ := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact absurd (Nat.le_of_dvd hj0 h) (by omega)
  · exact absurd (Nat.le_of_dvd hρ0 h) (by omega)

/-- **Theorem 4A.4m (N): the pq-level witness** (`V = 3`). For `r ≡ -ρ`, `ρ ≡ q (mod p)`,
`p ≤ ρ`, `(p-1)ρ ≤ q`, `m` least with `q < (mp-1)ρ`, `a = (mp-1)ρ - q`, and the block
condition `⌊a/p⌋ ≠ ⌊(p-1)ρ/p⌋`: `J = mp + 1`, `B = mpρ`, `L` the multiple of `p` below `a`,
`I` the multiple of `p` below `mpρ - q`. -/
lemma Vm_n (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {ρ m : ℕ} (hρp : p ≤ ρ)
    (hρq : ρ < q) (hτ : ρ % p = q % p) (hA : (p - 1) * ρ ≤ q) (hm1 : q < (m * p - 1) * ρ)
    (hm0 : ((m - 1) * p - 1) * ρ ≤ q) (hblk : ((m * p - 1) * ρ - q) / p ≠ ((p - 1) * ρ) / p) :
    m * p + 1 < q ∧ ∃ L I x, I + 1 ≤ (p * q).totient ∧ L ≤ I
      ∧ Vm p q m L I (-(ρ : ZMod (p * q))) x = 3 := by
  classical
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have cρ : ((ρ : ℕ) : ZMod p) = q := (ZMod.natCast_eq_natCast_iff' ρ q p).2 hτ
  have hcq : ¬ ((q : ℕ) : ZMod p) = 0 := by
    intro h
    exact hpq' ((Nat.prime_dvd_prime_iff_eq hp hq).1 ((ZMod.natCast_eq_zero_iff q p).1 h))
  -- `m ≥ 2`
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · simp at hm1
      · rw [one_mul] at hm1; omega
    · exact h
  -- linear facts
  obtain ⟨C, hC⟩ : ∃ C, C = m * p * ρ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = p * ρ := ⟨_, rfl⟩
  have hAeq : (m * p - 1) * ρ = C - ρ := by rw [Nat.sub_mul, one_mul, hC]
  have hUeq : ((m - 1) * p - 1) * ρ = C - Y - ρ := by
    rw [Nat.sub_mul, one_mul, Nat.sub_mul, one_mul, Nat.sub_mul, hC, hY]
  have hWeq : (p - 1) * ρ = Y - ρ := by rw [Nat.sub_mul, one_mul, hY]
  rw [hAeq] at hm1 hblk; rw [hUeq] at hm0; rw [hWeq] at hA hblk
  have hYρ : p * ρ ≥ p * p := Nat.mul_le_mul_left p hρp
  have hYρ' : 5 * ρ ≤ Y := by rw [hY]; exact Nat.mul_le_mul_right ρ hp5
  have hmp2 : 2 * p ≤ m * p := Nat.mul_le_mul_right p hm2
  have hCY : C ≥ 2 * Y := by
    rw [hC, hY, show 2 * (p * ρ) = 2 * p * ρ by ring]; exact Nat.mul_le_mul_right ρ hmp2
  -- `mp + 1 < q`
  have hmq : m * p + 1 < q := by
    obtain ⟨U, hU⟩ : ∃ U, U = (m - 1) * p := ⟨_, rfl⟩
    have hU1 : m * p = U + p := by rw [hU, Nat.sub_mul, one_mul]; omega
    have hUp : p ≤ U := by rw [hU]; exact Nat.le_mul_of_pos_left p (by omega)
    have h1 : (U - 1) * p ≤ (U - 1) * ρ := Nat.mul_le_mul_left _ hρp
    have h2 : (U - 1) * 5 ≤ (U - 1) * p := Nat.mul_le_mul_left _ hp5
    have h3 : (U - 1) * ρ ≤ q := by rw [hU]; rw [← hUeq] at hm0; exact hm0
    omega
  refine ⟨hmq, ?_⟩
  -- `a = (mp - 1)ρ - q` and `c = mpρ`
  obtain ⟨a, ha⟩ : ∃ a, a = C - ρ - q := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have haY : a ≤ Y := by omega
  have hcpq : C < p * q := by omega
  -- classes mod `p`
  have cC : ((C : ℕ) : ZMod p) = 0 := by rw [hC]; push_cast; rw [ZMod.natCast_self]; ring
  have cY : ((Y : ℕ) : ZMod p) = 0 := by rw [hY]; push_cast; rw [ZMod.natCast_self]; ring
  have ca : ((a : ℕ) : ZMod p) = -2 * q := by
    rw [ha, Nat.cast_sub (by omega), Nat.cast_sub (by omega), cC, cρ]; ring
  have cW : ((Y - ρ : ℕ) : ZMod p) = -q := by rw [Nat.cast_sub (by omega), cY, cρ]; ring
  have hpa : ¬ p ∣ a := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff a p).2 h
    rw [ca] at h0
    have := Fact.mk hp
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2)
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    rcases mul_eq_zero.1 (show (2 : ZMod p) * q = 0 by linear_combination -h0) with h | h
    · exact h2 h
    · exact hcq h
  have hpW : ¬ p ∣ Y - ρ := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff _ p).2 h
    rw [cW] at h0
    exact hcq (by linear_combination -h0)
  have hpcq : ¬ p ∣ C - q := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff _ p).2 h
    rw [Nat.cast_sub (by omega), cC] at h0
    exact hcq (by linear_combination -h0)
  -- `L = p ⌊a/p⌋`, `I = p ⌊(c - q)/p⌋`
  have hdma := Nat.div_add_mod a p
  have hma := Nat.mod_lt a hp0
  have hma0 : 0 < a % p := Nat.pos_of_ne_zero (fun h => hpa (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨L, hL⟩ : ∃ L, L = p * (a / p) := ⟨_, rfl⟩
  have hdmc := Nat.div_add_mod (C - q) p
  have hmc := Nat.mod_lt (C - q) hp0
  have hmc0 : 0 < (C - q) % p := Nat.pos_of_ne_zero (fun h => hpcq (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨I, hI⟩ : ∃ I, I = p * ((C - q) / p) := ⟨_, rfl⟩
  have hBL : Bv p q L = 1 := hL ▸ Bv_mul_p _ hp0
  have hBI : Bv p q I = 1 := hI ▸ Bv_mul_p _ hp0
  have hLa : L < a := by omega
  have hLa' : a ≤ L + p := by omega
  have hIc : I < C - q := by omega
  have hIc' : C - q ≤ I + p := by omega
  -- the block condition: `(p-1)ρ ∉ (L, L + p]`
  have hblk' : Y - ρ ≤ L ∨ L + p < Y - ρ := by
    by_contra hc
    push_neg at hc
    apply hblk
    have hdW := Nat.div_add_mod (Y - ρ) p
    have hmW := Nat.mod_lt (Y - ρ) hp0
    have hmW0 : 0 < (Y - ρ) % p := Nat.pos_of_ne_zero (fun h => hpW (Nat.dvd_of_mod_eq_zero h))
    rw [← ha]
    have e1 : p * ((Y - ρ) / p) < p * (a / p + 1) := by rw [mul_add, mul_one]; omega
    have e2 : p * (a / p) < p * ((Y - ρ) / p + 1) := by rw [mul_add, mul_one]; omega
    have := Nat.lt_of_mul_lt_mul_left e1
    have := Nat.lt_of_mul_lt_mul_left e2
    omega
  -- membership
  obtain ⟨Q2, hQ2⟩ : ∃ Q, Q = (p - 2) * q := ⟨_, rfl⟩
  have hQ2' : 3 * q ≤ Q2 := by rw [hQ2]; exact Nat.mul_le_mul_right q (by omega)
  obtain ⟨Q1, hQ1⟩ : ∃ Q, Q = (p - 1) * q := ⟨_, rfl⟩
  have hQ1' : 4 * q ≤ Q1 := by rw [hQ1]; exact Nat.mul_le_mul_right q (by omega)
  have hBap : p ≤ a → Bv p q (a - p) = 0 := by
    intro hpa'
    refine Bv_zero_of_cls (k := p - 3) ?_ ?_
    · rw [show p - 3 + 1 = p - 2 by omega, ← hQ2]; omega
    · intro i hi h
      rw [Nat.cast_sub hpa', ca, ZMod.natCast_self] at h
      have : (i : ZMod p) * q = ((p - 2 : ℕ) : ZMod p) * q := by
        rw [← h]; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; rw [ZMod.natCast_self]; ring
      have := cls_inj hp hq hpq' (by omega) (by omega) this
      omega
  have hBcqp : Bv p q (C - q - p) = 0 := by
    refine Bv_zero_of_cls (k := p - 2) ?_ ?_
    · rw [show p - 2 + 1 = p - 1 by omega, ← hQ1]; omega
    · intro i hi h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), cC, ZMod.natCast_self] at h
      have : (i : ZMod p) * q = ((p - 1 : ℕ) : ZMod p) * q := by
        rw [← h]; push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; rw [ZMod.natCast_self]; ring
      have := cls_inj hp hq hpq' (by omega) (by omega) this
      omega
  have hqC : ¬ q ∣ C := by
    rw [hC]; exact not_q_dvd_mul' hq (Nat.mul_pos (by omega) hp0) (by omega) (by omega) hρq
  have hqA : ¬ q ∣ C - ρ := by
    rw [← hAeq]; exact not_q_dvd_mul' hq (by omega) (by omega) (by omega) hρq
  -- the values of `T`
  have hTI : Tz p q I (C : ℤ) = 1 := by
    rw [Tz_nat (by omega), if_neg (by omega),
      if_neg (by intro h; exact hqC ⟨I / q + 1, by rw [mul_comm]; exact_mod_cast h⟩),
      Ez_in hIc hIc' (by omega), hBI, show C - q - p = C - q - p from rfl, hBcqp,
      Ez_out (a := C) (Or.inr (by omega))]
    ring
  have hTA : Tz p q L ((C - ρ : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), if_neg (by omega),
      if_neg (by intro h; exact hqA ⟨L / q + 1, by rw [mul_comm]; exact_mod_cast h⟩),
      Ez_out (a := C - ρ) (Or.inr (by omega)), show C - ρ - q = a by omega]
    rcases Nat.lt_or_ge a p with h' | h'
    · rw [Ez_in_lt hLa hLa' h', hBL]; ring
    · rw [Ez_in hLa hLa' h', hBL, hBap h']; ring
  have hTC : Tz p q L (C : ℤ) = 0 :=
    Tz_zero_of (by omega) hqC (Or.inr (by omega)) (Or.inr (Or.inl (by omega)))
  have hLg : L + 1 ≤ (p * q).totient := by omega
  have hTρ : Tz p q ((p * q).totient - 1 - L) ((ρ : ℕ) : ℤ) = 0 := Tz_le hq.pos (by omega) (by omega)
  have hsym := F_symm hp hq hpq (K := (p * q).totient - 1 - L) (by omega) (-((ρ : ℕ) : ZMod (p * q)))
  rw [show (p * q).totient - 1 - ((p * q).totient - 1 - L) = L by omega, neg_neg] at hsym
  -- the terms of the sum
  have hterm : ∀ l ∈ range (m + 1),
      HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1)
          (((C : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) * ((m * p + 1 - l * p : ℕ) : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1)
          (((C : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) * ((m * p - l * p : ℕ) : ZMod (p * q)))
      = (if l = 0 then 1 else 0) + (if l = m then 1 else 0) := by
    intro l hl
    rw [mem_range] at hl
    rcases Nat.eq_zero_or_pos l with h0 | hl0
    · subst h0
      rw [if_pos rfl, if_neg (by omega), zero_mul, Nat.sub_zero, Nat.sub_zero]
      have e1 : ((C : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) * ((m * p + 1 : ℕ) : ZMod (p * q))
          = -((ρ : ℕ) : ZMod (p * q)) := by rw [hC]; push_cast; ring
      have e2 : ((C : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) * ((m * p : ℕ) : ZMod (p * q))
          = ((0 : ℕ) : ZMod (p * q)) := by rw [hC]; push_cast; ring
      rw [e1, e2, hsym, F_eq_Tz hp hq hpq (by omega) (by omega),
        F_eq_Tz hp hq hpq (by omega) (by omega), hTρ, Tz_zero hq.pos]
      norm_num
    · obtain ⟨J, hJ⟩ : ∃ J, J = l * p := ⟨_, rfl⟩
      have hJp : p ≤ J := by rw [hJ]; exact Nat.le_mul_of_pos_left p hl0
      have hJm : J ≤ m * p := by rw [hJ]; exact Nat.mul_le_mul_right p (by omega)
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = J * ρ := ⟨_, rfl⟩
      have hZY : Y ≤ Z := by rw [hZ, hY]; exact Nat.mul_le_mul_right ρ hJp
      have hZC : Z ≤ C := by rw [hZ, hC]; exact Nat.mul_le_mul_right ρ hJm
      have hZ1 : (J - 1) * ρ = Z - ρ := by rw [Nat.sub_mul, one_mul, hZ]
      have c1 : C = (J - 1) * ρ + (m * p + 1 - J) * ρ := by
        rw [← add_mul, show J - 1 + (m * p + 1 - J) = m * p by omega, hC]
      have c2 : C = J * ρ + (m * p - J) * ρ := by
        rw [← add_mul, show J + (m * p - J) = m * p by omega, hC]
      have e1 : ((C : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) * ((m * p + 1 - J : ℕ) : ZMod (p * q))
          = ((Z - ρ : ℕ) : ZMod (p * q)) := by
        rw [← hZ1]; conv_lhs => rw [c1]
        push_cast; ring
      have e2 : ((C : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) * ((m * p - J : ℕ) : ZMod (p * q))
          = ((Z : ℕ) : ZMod (p * q)) := by
        rw [hZ]; conv_lhs => rw [c2]
        push_cast; ring
      rw [← hJ, e1, e2, F_eq_Tz hp hq hpq (by omega) (by omega),
        F_eq_Tz hp hq hpq (by omega) (by omega), if_neg (by omega)]
      rcases Nat.eq_or_lt_of_le (show l ≤ m by omega) with hlm | hlm
      · -- the last term
        have hZC' : Z = C := by rw [hZ, hC, hJ, hlm]
        rw [if_pos hlm, hZC', hTA, hTC]; norm_num
      · rw [if_neg (by omega)]
        have hJm' : J ≤ m * p - p := by
          rw [hJ, show m * p - p = (m - 1) * p by rw [Nat.sub_mul, one_mul]]
          exact Nat.mul_le_mul_right p (by omega)
        have hZCY : Z ≤ C - Y := by
          have : J * ρ ≤ (m * p - p) * ρ := Nat.mul_le_mul_right ρ hJm'
          rw [Nat.sub_mul, ← hC, ← hY] at this; rw [hZ]; exact this
        have hqZ : ¬ q ∣ Z := by rw [hZ]; exact not_q_dvd_mul' hq (by omega) (by omega) (by omega) hρq
        have hqZ1 : ¬ q ∣ Z - ρ := by
          rw [← hZ1]; exact not_q_dvd_mul' hq (by omega) (by omega) (by omega) hρq
        have hBZ : Bv p q (Z - p) = 1 := by
          have : Z - p = p * (l * ρ - 1) := by
            rw [Nat.mul_sub, mul_one, hZ, hJ]; ring_nf
          rw [this]; exact Bv_mul_p _ hp0
        have hT2 : Tz p q L (Z : ℤ) = 0 :=
          Tz_zero_of (by omega) hqZ (Or.inl (by omega)) (Or.inr (Or.inr ⟨by omega, by rw [hBL, hBZ]⟩))
        have hT1 : Tz p q L ((Z - ρ : ℕ) : ℤ) = 0 := by
          refine Tz_zero_of (by omega) hqZ1 (Or.inl (by omega)) ?_
          rcases Nat.eq_or_lt_of_le (show 1 ≤ l by omega) with h1 | h1
          · have : Z = Y := by rw [hZ, hY, hJ, ← h1, one_mul]
            rw [this]
            rcases hblk' with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · have : 2 * Y ≤ Z := by
              rw [hZ, hY, hJ, show 2 * (p * ρ) = 2 * p * ρ by ring]
              exact Nat.mul_le_mul_right ρ (by rw [mul_comm l p, mul_comm 2 p]; exact Nat.mul_le_mul_left p h1)
            exact Or.inr (Or.inl (by omega))
        rw [hT1, hT2]; norm_num
  refine ⟨L, I, ((C : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  unfold Vm
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq' (range (m + 1)) 0, sum_ite_eq',
    if_pos (by simp), if_pos (by simp), F_eq_Tz hp hq hpq (by omega) (by omega), hTI]
  norm_num

/-- The hypotheses of case (N) of Theorem 4A.4m: `r ≡ -ρ (mod pq)` with `ρ ≡ q (mod p)`,
`p ≤ ρ`, `(p-1)ρ ≤ q`, `m` least with `q < (mp-1)ρ`, and the block condition
`⌊a/p⌋ ≠ ⌊(p-1)ρ/p⌋` for `a = (mp-1)ρ - q`. -/
def CaseN (p q r : ℕ) : Prop :=
  ∃ ρ m, r % (p * q) = p * q - ρ ∧ p ≤ ρ ∧ ρ < q ∧ ρ % p = q % p ∧ (p - 1) * ρ ≤ q
    ∧ q < (m * p - 1) * ρ ∧ ((m - 1) * p - 1) * ρ ≤ q
    ∧ ((m * p - 1) * ρ - q) / p ≠ ((p - 1) * ρ) / p

/-- **Theorem 4A.4m (N) in Lean.** Setting `Base` with `5 ≤ p`; in case (N), `Φ_pqrs` has a
coefficient `±3`. -/
theorem Base.three_le_n (H : Base p q r s w) (hp5 : 5 ≤ p) (hN : CaseN p q r) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq
  obtain ⟨ρ, m, hr, hρp, hρq, hτ, hA, hm1, hm0, hblk⟩ := hN
  have hρn : ρ ≤ p * q := le_trans hρq.le (Nat.le_mul_of_pos_left q hp.pos)
  have hc : (r : ZMod (p * q)) = -(ρ : ZMod (p * q)) := by
    rw [← ZMod.natCast_mod, hr, Nat.cast_sub hρn, ZMod.natCast_self, zero_sub]
  obtain ⟨hmq, L, I, x, hI, hLI, hV⟩ := Vm_n hp hq hpq hp5 hρp hρq hτ hA hm1 hm0 hblk
  obtain ⟨N, hN⟩ := H.exists_coeff_Vm hmq hI hLI x
  exact ⟨N, by rw [hN, hc, hV]; norm_num⟩

/-- **Theorem 4A.4m (N) in Lean, family `±1/w`.** Let `5 ≤ p < q < r < s` be primes, `w ≥ 2`
with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. In case (N),
`Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_n (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1) (hN : CaseN p q r) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · exact (Base.mk hp hq hr hs (by omega) hpq hqr hms hw hwn hgw h1).three_le_n hp5 hN
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs (by omega) hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.three_le_n hp5 hN
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', abs_neg]; exact hN⟩

end Quinary.Window
