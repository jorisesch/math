import Math.NumberTheory.Cyclotomic.Quinary.Multi

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the family `pq ∣ r - v` has `h = 0`

Let `s ≡ ±z (mod pqr)` with `z = h r + v`, `pq ∣ r - v` and `1 ≤ h ≤ p - 2`: family (A) of
`Quinary.Column.of_flat_five_last` with `h ≥ 1`. Put `N = r - v` and `k = ⌈p / (h + 1)⌉`, so
`2 ≤ k ≤ p - 1`. In a row `c = p r - k N + 1 - d(e)`, `1 ≤ e ≤ p`, the columns of `0` and of
`k z` have the entry `-1`, and each column `j z`, `0 < j < k`, has one nonzero entry in the
whole column (`col_small`). There are `p` rows and at most `k - 1` of them are met, so in some
row the `k + 1` entries add up to `-2`, against `multi_of_flat` (`no_tall`).
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

variable {p q r : ℕ}

/-- `W_p(e) = [e ≠ 1]` for `1 ≤ e ≤ p`. -/
lemma W_p_small (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {e : ℕ} (he1 : 1 ≤ e)
    (hep : e ≤ p) : W p q p e = if e = 1 then 0 else 1 := by
  rw [W_closed, show min (p + 1) e = e by omega, show min (p + 1 - p) e = 1 by omega,
    show p + 1 - q = 0 by omega, Nat.zero_sub, Nat.zero_min, V_zero, V_one hp hq]
  by_cases h1 : e = 1
  · subst h1
    rw [if_pos rfl, V_one hp hq]
    ring
  · have hV : V p q e = 0 := by
      have := V_non hp hq hlt.ne (N := e - 1) (by omega)
        (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
      rwa [show e - 1 + 1 = e by omega] at this
    rw [if_neg h1, hV]
    ring

/-- **A column with one nonzero entry.** Let `r ≡ ±1 (mod pq)`, `g < r`, and
`z = t₀ r - N = f r + u` with `t₀ < p`, `pq ∣ N`, `0 < u < r`. Then `R_z(c) = 1` in the row
`c = u + 1 - d(1)` and `R_z(c) = 0` in every other row `0 < c ≤ z`. -/
theorem col_small (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    {t0 N f u z c : ℕ} (ht0 : t0 < p) (hN : p * q ∣ N) (hz : z + N = t0 * r)
    (hzu : z = f * r + u) (hu0 : 0 < u) (hur : u < r) (hc0 : 0 < c) (hcz : c ≤ z) :
    ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)
      = if c + dR p q r 1 = u + 1 then 1 else 0 := by
  have hr0 := hr.pos
  have h2 := hp.two_le
  have hq2 := hq.two_le
  have hn := pq_eq hp.pos hq.pos
  have hg1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hpn : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
  have hd1 := dR_range (p := p) (q := q) (r := r) (e := 1) le_rfl hg1
  have hft : f < t0 := by
    by_contra hc
    have := Nat.mul_le_mul_right r (not_lt.1 hc)
    omega
  have hfr : f ≤ f * r := Nat.le_mul_of_pos_right f hr0
  have ht0r : t0 * r < p * r := Nat.mul_lt_mul_of_pos_right ht0 hr0
  have hzp : z < p * r := by omega
  -- the remaining degree at a center `α ≤ f`, written in both ways
  have hx : ∀ α, α ≤ f → α * r ≤ f * r ∧ (f - α) * r = f * r - α * r
      ∧ (t0 - α) * r = t0 * r - α * r := fun α hα =>
    ⟨Nat.mul_le_mul_right r hα, Nat.sub_mul _ _ _, Nat.sub_mul _ _ _⟩
  -- a tail at a remaining degree, read in the direction of `r`
  have hWt : ∀ α d, α ≤ f → α + 1 ≤ t0 → N < (t0 - α) * r → 1 ≤ d → d ≤ (p - 1) * (q - 1) →
      Wt p q ((t0 - α) * r - N) d = if dR p q r d = 1 then -1 else 0 := by
    intro α d hα hαt hNα hd1' hdg
    have hrange := dR_range (p := p) (q := q) (r := r) hd1' hdg
    have := Wt_dR hp hq hlt hR (t := t0 - α) (N := N) (e := dR p q r d) (by omega) (by omega)
      hN hNα hrange.1 hrange.2
    rw [dR_dR hd1' hdg] at this
    rw [this, W_lt_p hp hq hlt (by omega) (by omega) hrange.1]
  rw [R_centers_all hp hq hr hlt hqr hcz,
    sum_eq_single_of_mem f (mem_range.2 (by omega))]
  · -- the last center
    obtain ⟨h1, h2', h3⟩ := hx f le_rfl
    rw [if_pos (by omega), psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos (by omega),
      show z - f * r = u by omega]
    rcases Nat.lt_or_ge u (c + (p - 1) * (q - 1)) with hlow | hlow
    · rcases Nat.lt_or_ge u c with huc | huc
      · rw [K_over hp hq hr hlt hqr huc,
          if_neg (fun hd => by have := Nat.le_of_dvd hu0 hd; omega), if_neg (by omega)]
        ring
      · have hiff : dR p q r (u + 1 - c) = 1 ↔ c + dR p q r 1 = u + 1 := by
          unfold dR
          split_ifs <;> omega
        rw [K_tail' hp hq hr hlt hqr hc0 huc, Nat.div_eq_of_lt hur, zero_add, sum_range_one,
          b_zero hp hq, zero_mul, Nat.sub_zero, one_mul,
          show u = (t0 - f) * r - N by omega,
          hWt f _ le_rfl (by omega) (by omega) (by omega) (by omega),
          ← show u = (t0 - f) * r - N by omega]
        by_cases h1' : dR p q r (u + 1 - c) = 1
        · rw [if_pos h1', if_pos (hiff.1 h1')]
          ring
        · rw [if_neg h1', if_neg (fun h => h1' (hiff.2 h))]
          ring
    · rw [K_zero_of_le hp hq hlt.ne hlow, if_neg (by omega)]
      ring
  · -- the earlier centers
    intro α _ hne
    by_cases hαz : α * r ≤ z
    · rw [if_pos hαz]
      have hαf : α < f := by
        have : α * r < (f + 1) * r := by rw [add_one_mul]; omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      obtain ⟨h1, h2', h3⟩ := hx α hαf.le
      obtain ⟨h1', h2'', h3'⟩ := hx (α + 1) hαf
      rw [add_one_mul] at h1' h2'' h3'
      have hK : K p q r (z - α * r) c = 0 := by
        rcases Nat.lt_or_ge (z - α * r) (c + (p - 1) * (q - 1)) with hlow | hlow
        · rcases Nat.lt_or_ge (z - α * r) c with hxc | hxc
          · rw [K_over hp hq hr hlt hqr hxc, if_neg]
            intro hd
            rw [show z - α * r = u + (f - α) * r by omega] at hd
            have := Nat.le_of_dvd hu0 ((Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 hd)
            omega
          · rw [K_tail' hp hq hr hlt hqr hc0 hxc,
              block_two hp hq hlt hr0 (by omega) (by omega),
              show z - α * r = (t0 - α) * r - N by omega,
              show (t0 - α) * r - N - r = (t0 - (α + 1)) * r - N by omega,
              hWt α _ hαf.le (by omega) (by omega) (by omega) (by omega),
              hWt (α + 1) _ hαf (by omega) (by omega) (by omega) (by omega), sub_self]
        · exact K_zero_of_le hp hq hlt.ne hlow
      rw [hK, mul_zero]
    · rw [if_neg hαz]

/-- Among `p` rows that a map separates, some row is not met by `k - 1 < p` values. -/
lemma exists_unblocked {p k : ℕ} (F U : ℕ → ℕ) (hp1 : 1 ≤ p) (hk : k ≤ p)
    (hinj : ∀ e1 e2, 1 ≤ e1 → e1 ≤ p → 1 ≤ e2 → e2 ≤ p → F e1 = F e2 → e1 = e2) :
    ∃ e, 1 ≤ e ∧ e ≤ p ∧ ∀ j, 1 ≤ j → j < k → F e ≠ U j := by
  by_contra hc
  push Not at hc
  choose! J hJ using hc
  have hmaps : Set.MapsTo J (Icc 1 p : Finset ℕ) (Ioo 0 k : Finset ℕ) := fun e he => by
    rw [mem_coe, mem_Icc] at he
    obtain ⟨h1, h2, -⟩ := hJ e he.1 he.2
    rw [mem_coe, mem_Ioo]
    exact ⟨h1, h2⟩
  have hinjOn : Set.InjOn J (Icc 1 p : Finset ℕ) := fun e1 he1 e2 he2 h12 => by
    rw [mem_coe, mem_Icc] at he1 he2
    obtain ⟨-, -, h3⟩ := hJ e1 he1.1 he1.2
    obtain ⟨-, -, h3'⟩ := hJ e2 he2.1 he2.2
    exact hinj e1 e2 he1.1 he1.2 he2.1 he2.2 (by rw [h3, h3', h12])
  have := Finset.card_le_card_of_injOn J hmaps hinjOn
  rw [Nat.card_Icc, Nat.card_Ioo] at this
  omega

/-- The column of `y = c₀ r + (p r - M)`, `pq ∣ M`: the entry is `-1` in the rows
`p r - M + 1 - d(e)`, `1 ≤ e ≤ p`. -/
lemma col_top (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {M c0 x y e : ℕ} (hM : p * q ∣ M)
    (hM0 : 0 < M) (hx : x + M = p * r) (hxr : r < x) (hc0 : c0 < p) (hy : y = x + c0 * r)
    (hry : ¬ r ∣ y) (he1 : 1 ≤ e) (hep : e ≤ p) :
    ∑ n ∈ range (x + 1 - dR p q r e),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (y - n) = -1 := by
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hpn : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
  have heg : e ≤ (p - 1) * (q - 1) := by omega
  have hd := dR_range (p := p) (q := q) (r := r) he1 heg
  have hpr1 : (p - 1) * r = p * r - r := by rw [Nat.sub_mul, one_mul]
  rw [R_eq_all hp hq hr hlt hqr hrg hry (by omega : x + c0 * r = y) hd.1 hd.2 (by omega),
    psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos hc0,
    block_two hp hq hlt hr0 hxr.le (by omega), show x = p * r - M by omega,
    show p * r - M - r = (p - 1) * r - M by omega,
    Wt_dR hp hq hlt hR (by omega) (by omega) hM (by omega) he1 heg,
    Wt_dR hp hq hlt hR (by omega) (by omega) hM (by omega) he1 heg,
    W_p_small hp hq hlt he1 hep, W_lt_p hp hq hlt (by omega) (by omega) he1]
  split_ifs <;> ring

/-- A cyclic column with one nonzero entry: `y = t₀ r - N'`, `t₀ < p`, `pq ∣ N'`. -/
lemma col_mid (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {t0 N' y c : ℕ}
    (ht0 : t0 < p) (hN : p * q ∣ N') (hy : y + N' = t0 * r) (hry : ¬ r ∣ y) (hc0 : 0 < c)
    (hcD : c ≤ (p * q * r).totient) :
    Qc (p * q * r) c y = if c + dR p q r 1 = y % r + 1 then 1 else 0 := by
  have hr0 := hr.pos
  have h2 := hp.two_le
  have hq2 := hq.two_le
  have hg1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hd1 := dR_range (p := p) (q := q) (r := r) (e := 1) le_rfl hg1
  have ht0r : t0 * r < p * r := Nat.mul_lt_mul_of_pos_right ht0 hr0
  have hprm : p * r ≤ p * q * r := by
    rw [mul_assoc, mul_comm q r, ← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hq.pos
  have hy0 : 0 < y := Nat.pos_of_ne_zero fun h0 => hry (h0 ▸ dvd_zero r)
  have hu0 : 0 < y % r := Nat.pos_of_ne_zero fun h0 => hry (Nat.dvd_of_mod_eq_zero h0)
  have hmod := Nat.mod_le y r
  rcases Nat.lt_or_ge y c with hyc | hyc
  · rw [Qc_over (by omega) hy0 (by omega) hyc hcD, if_neg (by omega)]
  · rw [Qc_eq (by omega) (by omega)]
    exact col_small hp hq hr hlt hqr hR ht0 hN hy (Nat.div_add_mod' y r).symm hu0
      (Nat.mod_lt y hr0) hc0 hyc

lemma sum_ends {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (k + 1), (if j = 0 ∨ j = k then (-1 : ℤ) else 0) = -2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ', if_pos (Or.inl rfl), if_pos (Or.inr rfl),
    sum_eq_zero fun j hj => if_neg (by rw [mem_range] at hj; omega)]
  norm_num

/-- **The row.** For `z = H r - N`, `pq ∣ N`, `0 < N < r`, and `2 ≤ k < p` with
`(k - 1) H < p ≤ k H`, some row has `-1` in the columns of `0` and `k z` and `0` in the columns
of `j z`, `0 < j < k`. -/
theorem tall_row (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {H N z k c0 : ℕ} (hN : p * q ∣ N)
    (hN0 : 0 < N) (hNr : N < r) (hz : z + N = H * r) (hk2 : 2 ≤ k) (hkp : k < p)
    (hkH : (k - 1) * H < p) (hc0 : k * H = p + c0) (hc0p : c0 < p) :
    ∃ c, 0 < c ∧ c ≤ p * r ∧ ∀ i, i ≤ k →
      Qc (p * q * r) c (i * z) = if i = 0 ∨ i = k then -1 else 0 := by
  have hr0 := hr.pos
  have h2 := hp.two_le
  have hq2 := hq.two_le
  have hn := pq_eq hp.pos hq.pos
  have hg1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hpg : p ≤ (p - 1) * (q - 1) := by omega
  have hD := pr_le_totient hp hq hr hp3 hlt hqr
  have hpr1 : (p - 1) * r = p * r - r := by rw [Nat.sub_mul, one_mul]
  have hprm : 2 * (p * r) ≤ p * q * r := by
    calc 2 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ hq2
      _ = p * q * r := by ring
  have hkN : k * N < (p - 1) * r :=
    lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega : k ≤ p - 1))
      (Nat.mul_lt_mul_of_pos_left hNr (by omega))
  have hkN0 : 0 < k * N := Nat.mul_pos (by omega) hN0
  have hkz : k * z + k * N = p * r + c0 * r := by
    rw [← mul_add, hz, ← mul_assoc, hc0, add_mul]
  have hc0r : c0 * r < p * r := Nat.mul_lt_mul_of_pos_right hc0p hr0
  have hrz : ¬ r ∣ z := fun hd => by
    have h1 : r ∣ z + N := by rw [hz]; exact Dvd.intro_left _ rfl
    have := Nat.le_of_dvd hN0 ((Nat.dvd_add_right hd).1 h1)
    omega
  have hriz : ∀ i, 0 < i → i ≤ k → ¬ r ∣ i * z := fun i hi0 hik hd => by
    rcases (Nat.Prime.dvd_mul hr).1 hd with h1 | h1
    · have := Nat.le_of_dvd hi0 h1
      omega
    · exact hrz h1
  -- the rows `x + 1 - d(e)`, `1 ≤ e ≤ p`, and the rows that the columns `j z` meet
  obtain ⟨e, he1, hep, hfree⟩ := exists_unblocked (p := p) (k := k)
    (fun e => p * r - k * N + 1 - dR p q r e + dR p q r 1)
    (fun j => (j * z) % r + 1) (by omega) hkp.le (fun e1 e2 h1 h1' h2 h2' hF => by
      have d1 := dR_range (p := p) (q := q) (r := r) (e := e1) h1 (by omega)
      have d2 := dR_range (p := p) (q := q) (r := r) (e := e2) h2 (by omega)
      have hF' : dR p q r e1 = dR p q r e2 := by omega
      unfold dR at hF'
      split_ifs at hF' <;> omega)
  have hd := dR_range (p := p) (q := q) (r := r) (e := e) he1 (by omega)
  refine ⟨p * r - k * N + 1 - dR p q r e, by omega, by omega, fun i hik => ?_⟩
  have hcD : p * r - k * N + 1 - dR p q r e ≤ (p * q * r).totient := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [zero_mul, Qc_zero (by omega) (by omega) hcD, if_pos (Or.inl rfl)]
  rcases Nat.lt_or_ge i k with hlt' | hge
  · have hiH : i * H < p :=
      lt_of_le_of_lt (Nat.mul_le_mul_right H (by omega : i ≤ k - 1)) hkH
    rw [col_mid hp hq hr hp3 hlt hqr hR hiH (Dvd.dvd.mul_left hN i)
        (by rw [← mul_add, hz, mul_assoc]) (hriz i hi0 hik) (by omega) hcD,
      if_neg (hfree i hi0 hlt'), if_neg (by omega)]
  · obtain rfl : i = k := by omega
    rw [Qc_eq (by omega) (by omega),
      col_top hp hq hr hp3 hlt hqr hrg hR (Dvd.dvd.mul_left hN i) hkN0
        (by omega : p * r - i * N + i * N = p * r) (by omega) hc0p (by omega)
        (hriz i hi0 le_rfl) he1 hep,
      if_pos (Or.inr rfl)]

variable {s t : ℕ}

/-- The arithmetic of `k = ⌈p / H⌉` for `2 ≤ H < p`. -/
lemma ceil_arith (hp : p.Prime) (hp3 : 3 ≤ p) {H : ℕ} (hH2 : 2 ≤ H) (hHp : H < p) :
    ∃ k c0, 2 ≤ k ∧ k < p ∧ (k - 1) * H < p ∧ k * H = p + c0 ∧ c0 < H := by
  have hdm := Nat.div_add_mod p H
  have hb : p % H < H := Nat.mod_lt p (by omega)
  have hb0 : 0 < p % H := Nat.pos_of_ne_zero fun h0 => by
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
  have ha1 : 1 ≤ p / H := (Nat.one_le_div_iff (by omega)).2 hHp.le
  have h2a : 2 * (p / H) ≤ H * (p / H) := Nat.mul_le_mul_right _ hH2
  refine ⟨p / H + 1, H - p % H, by omega, by omega, ?_, ?_, by omega⟩
  · rw [Nat.add_sub_cancel, mul_comm]
    omega
  · rw [add_one_mul, mul_comm]
    omega

/-- **The family `pq ∣ r - v` has `h = 0`.** Let `Φ_pqrst` be flat with `t ≡ ±1 (mod pqrs)`,
`r ≡ ±1 (mod pq)` and `p r < s`. Then `s ≢ ±(h r + v) (mod pqr)` for `1 ≤ h ≤ p - 2`,
`0 < v < r` and `pq ∣ r - v`. -/
theorem no_tall (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (hps : p * r < s) {h v : ℕ}
    (hh1 : 1 ≤ h) (hh : h + 2 ≤ p) (hv0 : 0 < v) (hvr : v < r) (hN : p * q ∣ r - v)
    (hs : s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v)) :
    False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hp3 := B.p3
  have hlt := B.pq
  have hqr := B.qr
  have hr0 := hr.pos
  have hm := B.m'_ge
  have hn := pq_eq hp.pos hq.pos
  have hrH := r_gt_of_flat B ht ht1 hflat
  have hrg : (p - 1) * (q - 1) < r := by
    have := Nat.mul_le_mul_left (p - 1) (Nat.sub_le q 1)
    omega
  have hD := pr_le_totient hp hq hr hp3 hlt hqr
  have hDm : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  have h3prm : 3 * (p * r) ≤ p * q * r := by
    calc 3 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ (by omega)
      _ = p * q * r := by ring
  obtain ⟨k, c0, hk2, hkp, hkH, hc0, hc0H⟩ := ceil_arith hp hp3 (H := h + 1) (by omega) (by omega)
  have hz : h * r + v + (r - v) = (h + 1) * r := by rw [add_one_mul]; omega
  obtain ⟨c, hc0', hcpr, hQ⟩ := tall_row hp hq hr hp3 hlt hqr hrg hR hN (by omega) (by omega) hz
    hk2 hkp hkH hc0 (by omega)
  have hcm : c ≤ p * q * r := by omega
  -- `k z < 2 p r`
  have hkz : k * (h * r + v) + k * (r - v) = p * r + c0 * r := by
    rw [← mul_add, hz, ← mul_assoc, hc0, add_mul]
  have hc0r : c0 * r < p * r := Nat.mul_lt_mul_of_pos_right (by omega) hr0
  have hzr : h * r + v < p * r := by
    have := Nat.mul_le_mul_right r (by omega : h + 1 ≤ p)
    rw [add_one_mul] at this
    omega
  have hiz : ∀ i, i ≤ k → i * (h * r + v) < p * q * r := fun i hik => by
    have := Nat.mul_le_mul_right (h * r + v) hik
    omega
  have hmodz : ∀ Y i T, i ≤ k → Y = i * (h * r + v) + p * q * r * T →
      Qc (p * q * r) c Y = Qc (p * q * r) c (i * (h * r + v)) := fun Y i T hik hY => by
    rw [Qc_mod hcm Y, hY, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hiz i hik)]
  have hsum : ∀ y0 : ℕ, (∀ j, j ≤ k → ∃ i T, i ≤ k ∧ (i = 0 ∨ i = k ↔ j = 0 ∨ j = k)
      ∧ s * (k - j) + y0 = i * (h * r + v) + p * q * r * T) →
      ∑ j ∈ range (k + 1),
        (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (s * (k - j) + y0) = -2 := by
    intro y0 hy
    rw [← sum_ends (k := k) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    obtain ⟨i, T, hik, hiff, hY⟩ := hy j (by omega)
    rw [B.apqr_small (by omega), one_mul, hmodz _ i T hik hY, hQ i hik, if_congr hiff rfl rfl]
  rcases hs with hs | hs
  · -- `s ≡ z`
    have hsm := Nat.div_add_mod s (p * q * r)
    have key := multi_of_flat B ht ht1 hflat (k := k) (y0 := 0) (c := c) (by omega)
      (lt_of_lt_of_le hkp (Nat.le_mul_of_pos_right p hr0)) (by omega) hc0' (by omega) (by omega)
    rw [hsum 0 (fun j hj => ⟨k - j, s / (p * q * r) * (k - j), by omega, by omega, by
      rw [add_zero]
      conv_lhs => rw [← hsm, hs]
      ring⟩)] at key
    norm_num at key
  · -- `s ≡ -z`
    have hsm := Nat.div_add_mod s (p * q * r)
    have hsz : s + (h * r + v) = p * q * r * (s / (p * q * r) + 1) := by
      rw [mul_add, mul_one]
      omega
    have key := multi_of_flat B ht ht1 hflat (k := k) (y0 := k * (h * r + v)) (c := c)
      (by omega) (lt_of_lt_of_le hkp (Nat.le_mul_of_pos_right p hr0)) (by omega) hc0'
      (by omega) (by omega)
    rw [hsum _ (fun j hj => ⟨j, (s / (p * q * r) + 1) * (k - j), hj, Iff.rfl, by
      obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
      rw [Nat.add_sub_cancel_left]
      calc s * i + (j + i) * (h * r + v) = j * (h * r + v) + (s + (h * r + v)) * i := by ring
        _ = j * (h * r + v) + p * q * r * ((s / (p * q * r) + 1) * i) := by rw [hsz]; ring⟩)]
      at key
    norm_num at key

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then `r ≡ ±1 (mod pq)`,
`q ≡ -1 (mod p)`, and `s ≡ ±(h r + v) (mod pqr)` with `h ≤ p - 2`, `0 < v < r` in one of three
families: `h = 0` and `pq ∣ r - v`; or `r ≡ -1` and `v = r - 1`; or `r ≡ -1`, `h = 0`, `v < q`
and `v ≡ 1 (mod p)`. -/
theorem of_flat_five_tall (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1
      ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
        ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
        ∧ ((h = 0 ∧ p * q ∣ r - v) ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
          ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1)) := by
  obtain ⟨hs1, -, -, -⟩ := of_flat_five_near B ht ht1 hflat
  obtain ⟨hR, hqp, h, v, hh, hv0, hvr, hs, hfam⟩ := of_flat_five_last B ht ht1 hflat
  have hp3 := B.p3
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have h2p : p + (p - 1) ≤ p * q := by
    have := Nat.mul_le_mul_left p B.hq.two_le
    omega
  have hbig : (p + (p - 1)) * r ≤ p * q * r := Nat.mul_le_mul_right r h2p
  rw [add_mul] at hbig
  have hps : p * r < s := by omega
  refine ⟨hR, hqp, h, v, hh, hv0, hvr, hs, ?_⟩
  rcases hfam with hA | hB | hC
  · rcases Nat.eq_zero_or_pos h with h0 | h0
    · exact Or.inl ⟨h0, hA⟩
    · exact (no_tall B ht ht1 hflat hR hps h0 hh hv0 hvr hA hs).elim
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hC)

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `r ≡ ±1 (mod pq)`, `q ≡ -1 (mod p)` and `s` lies in one of the three families of
classes modulo `pqr` of `of_flat_five_tall`. There is no other case. -/
theorem covered_tall (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ ((r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1
        ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
          ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
          ∧ ((h = 0 ∧ p * q ∣ r - v) ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
            ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1))) := by
  by_cases hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1
  · exact Or.inr (of_flat_five_tall B ht ht1 hflat)
  · push Not at hflat
    obtain ⟨N, hN⟩ := hflat
    exact Or.inl ⟨N, by omega⟩

end Quinary.Column
