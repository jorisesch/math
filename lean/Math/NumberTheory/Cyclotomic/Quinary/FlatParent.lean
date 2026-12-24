import Math.NumberTheory.Cyclotomic.Quinary.FamilyPairs

/-!
# A flat parent next to a height-two parent (Theorem 4A.6d)

Setting of Theorem 4A.6c (`FamilyPairs.lean`): `3 ≤ p < q < r` primes, `q ≡ -1 (mod p)`,
`r ≡ ε = ±1 (mod pq)`, `m = pqr`, `w ≥ 2`, `w ≡ 1 (mod pq)`, `φ(pq) w < r`
(notes/coordinated-proof §4A.6).

* `Base.coeff_upper`: formula (1) at `J = 1` in a row `r + κ` just above `r`, column `t r + e`.
* `short_sum_F`: the short sum of the class `1` (`coeff_mod_one`) in row `r + κ` is
  `F_e(κ + e + ρ) - F_e(κ + e)`; `apqr_r_add`: `a_pqr(r + c) = χ(c) - χ(r + c)`.
* `Base.upper_one` (`ε = 1`, row `r + (p-1)w + q + p - 1`, columns `g - p` and
  `(p-1)r + g - p`) and `Base.upper_neg_one` (`ε = -1`, `q ≠ p + 2`, row `r + pw + 2`, columns
  `g - q - 2` and `(p-1)r + g - q - 2`): the class `1/w` has `β = 2`, the class `1` has
  `α = 1`, and `a_m(k) = 0`.
* `class_one_corner`, `class_corner'`: the signs `-1` and `-1/w` by reflection.
* `corner_test` (Lemma 4A.6a): flat with spacing gives `|α + β + a_m(k)| ≤ 2`.
* `not_flat_flat_parent` (Theorem 4A.6d): a pair `(±1, ±1/w)` with the spacing hypothesis
  gives a non-flat `Φ_mst`.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- **Formula (1) at `J = 1` above `r`.** In row `k = r + κ`, column `z = t r + e` with
`t + 1 ≤ p`, `w e + κ < r` and `e + ⌊κ/w⌋ ≤ g`:
`[X^{sk+z}] Φ_pqrs = F_2(t+1) F_{e+⌊κ/w⌋+1}(B) - χ(t) (F_e(B+ρ) - F_e(B))`, `B = w e + κ`. -/
theorem Base.coeff_upper (H : Base p q r s w) {t e κ : ℕ} (ht : t + 1 ≤ p)
    (hB : w * e + κ < r) (hI : e + κ / w ≤ (p * q).totient) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * (r + κ) + (t * r + e))
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) 2 ((t + 1 : ℕ) : ZMod (p * q))
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (e + κ / w + 1)
              ((w * e + κ : ℕ) : ZMod (p * q))
        - Ψ (p * q) ((t : ℕ) : ZMod (p * q))
          * (HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e
              (((w * e + κ : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
            - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e
              ((w * e + κ : ℕ) : ZMod (p * q))) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs; have hp3 := H.hp3
  have hpq := H.hpq; have hgw := H.hgw; have hw := H.hw; have hms := H.hms; have hqr := H.hqr
  have hnw := H.n_lt_w
  have hg := totient_pq hp hq (by omega)
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  have hpqr : (p + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by nlinarith)
  have hpr : t * r + r ≤ p * r := by
    have := Nat.mul_le_mul_right r ht; rw [add_mul, one_mul] at this; exact this
  have hpr' : p * r + r = (p + 1) * r := by ring
  have h4r : 4 * r ≤ p * q * r := le_trans (Nat.mul_le_mul_right r (by omega : 4 ≤ p + 1)) hpqr
  have ht1 : (t + 1) * r = t * r + r := by ring
  have he : e ≤ (p * q).totient := le_trans (Nat.le_add_right _ _) hI
  have hgr : (p * q).totient < r := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hgw
  have hgew : ((p * q).totient - e) * w + w * e = (p * q).totient * w := by
    rw [mul_comm w e, ← add_mul, Nat.sub_add_cancel he]
  obtain ⟨k, hk⟩ : ∃ k, k = r + κ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = t * r + e := ⟨_, rfl⟩
  rw [← hk, ← hz]
  have hκr : κ < r := by
    have : 0 ≤ w * e := Nat.zero_le _
    omega
  have hzs : z < s := by omega
  have hNs : (s * k + z) / s = k := by
    rw [Nat.mul_add_div hs.pos, Nat.div_eq_of_lt hzs, add_zero]
  have hws : (w : ZMod (p * q * r)) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    linear_combination h
  have hwr : ((w * r : ℕ) : ZMod (p * q * r)) = (r : ZMod (p * q * r)) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_right, H.hwn, one_mul, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨B, hBd⟩ : ∃ B, B = w * e + κ := ⟨_, rfl⟩
  have hwN : w * (s * k + z) % (p * q * r) = (t + 1) * r + B := by
    have : ((w * (s * k + z) : ℕ) : ZMod (p * q * r)) = (((t + 1) * r + B : ℕ) : ZMod (p * q * r)) := by
      push_cast at hwr ⊢
      rw [hk, hz, hBd]
      push_cast
      linear_combination ((r : ZMod (p * q * r)) + κ) * hws + (t : ZMod (p * q * r)) * hwr
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a := (t + 1) * r + B) (by rw [hBd]; omega)] at this
    exact this
  have hBmod : ((t + 1) * r + B) % r = B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTdiv : ((t + 1) * r + B) / r = t + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hJdiv : (k + (p * q).totient * w - B) / r = 1 := by
    rw [show k + (p * q).totient * w - B = ((p * q).totient - e) * w + 1 * r by omega,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by
        have : ((p * q).totient - e) * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
        omega), zero_add]
  have hBw : B / w = e + κ / w := by
    rw [hBd, mul_comm w e, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
  have hIc : min ((p * q).totient + 1) (B / w + 1) = e + κ / w + 1 := by rw [hBw]; omega
  have hLdiv : (1 * r + B - k + w - 1) / w = e := by
    rw [show 1 * r + B - k + w - 1 = (w - 1) + e * w by rw [mul_comm e w]; omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [H.coeff_eq_V (s * k + z) (by rw [hNs]; omega), hNs, hwN, hBmod, hTdiv,
    HeightTwo.V_formula _ _ _ _ (by omega : 1 ≤ w) hgw (lt_of_lt_of_le (by omega : k + (p * q).totient * w < 4 * r) h4r) (F_cyclic hp hq) (by omega : B ≤ k + (p * q).totient * w),
    hJdiv, hIc, hLdiv]
  have hle : e ≤ e + κ / w + 1 := Nat.le_add_right_of_le (Nat.le_add_right e _)
  rw [if_pos hle]
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn2
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [coeff_lt_q hp hq hpq le_rfl (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)),
      if_pos (by simp)]; ring
  simp only [HeightTwo.G, sum_range_succ, sum_range_zero, zero_add, hb0, hb1]
  simp only [show (1 + 1 - 1 - 0 : ℕ) = 1 from rfl, show (1 + 1 - 1 - 1 : ℕ) = 0 from rfl,
    Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero, one_mul]
  rw [hBd, show (1 + 1 : ℕ) = 2 from rfl]
  push_cast
  ring

/-- `a_pqr(r + c) = ψ_pq(c) - ψ_pq(r + c)` (indices mod `pq`) for `c < r`. -/
lemma apqr_r_add (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {c : ℕ} (hc : c < r) :
    (cyclotomic (p * q * r) ℤ).coeff (r + c)
      = Ψ (p * q) ((c : ℕ) : ZMod (p * q)) - Ψ (p * q) (((r + c : ℕ) : ZMod (p * q))) := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  have := hp.two_le
  have h := class_formula hn2 hr hdiv 1 c hc
  rw [show r * 1 + c = r + c by ring] at h
  rw [h]
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn2
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [coeff_lt_q hp hq hpq le_rfl (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)),
      if_pos (by simp)]; ring
  simp only [sum_range_succ, sum_range_zero, zero_add, hb0, hb1, Nat.sub_zero, Nat.sub_self,
    mul_one, mul_zero, Ψ, ZMod.val_natCast]
  ring

/-- **The short sum of the class `1`.** In row `r + κ`, for `1 ≤ e ≤ g` and `κ + e < r`:
`Σ_{n<e} ψ_m(n) a_m(r + κ + e - n) = F_e(κ + e + ρ) - F_e(κ + e)`. -/
lemma short_sum_F (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {κ e : ℕ} (heg : e ≤ (p * q).totient) (hκ : κ + e < r) :
    ∑ n ∈ range e, (psi (p * q * r)).coeff n * (cyclotomic (p * q * r) ℤ).coeff (r + κ + e - n)
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e
          (((κ + e : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e ((κ + e : ℕ) : ZMod (p * q)) := by
  simp only [HeightTwo.F, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), show r + κ + e - n = r + (κ + e - n) by omega,
    apqr_r_add hp hq hr hpq hqr (by omega)]
  have e1 : ((κ + e : ℕ) : ZMod (p * q)) - (n : ZMod (p * q)) = ((κ + e - n : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub (by omega)]
  have e2 : ((κ + e : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) - (n : ZMod (p * q))
      = ((r + (κ + e - n) : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_add (r) (κ + e - n), Nat.cast_sub (show n ≤ κ + e by omega)]; push_cast; ring
  rw [e1, e2]
  ring

/-- `[X^g] Φ_pq = 1`. -/
lemma coeff_top (hp : p.Prime) (hq : q.Prime) :
    (cyclotomic (p * q) ℤ).coeff (p * q).totient = 1 := by
  have h := (cyclotomic.monic (p * q) ℤ).coeff_natDegree
  rwa [natDegree_cyclotomic] at h

/-- `F_g(y) = -χ(y - g)`, from `F_{g+1} = 0`. -/
lemma F_top (hp : p.Prime) (hq : q.Prime) (y : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (p * q).totient y
      = - Ψ (p * q) (y - (((p * q).totient : ℕ) : ZMod (p * q))) := by
  have h := F_cyclic hp hq y
  simp only [HeightTwo.F, sum_range_succ] at h ⊢
  rw [coeff_top hp hq] at h
  linarith

/-- `F_2(p) = 1` and `χ(p - 1) = -1`. -/
lemma F_two_p (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) 2 ((p : ℕ) : ZMod (p * q)) = 1
    ∧ Ψ (p * q) (((p - 1 : ℕ) : ZMod (p * q))) = -1 := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have h2 := hp.two_le
  have hpq' : p < p * q := by nlinarith [hq.two_le]
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn2
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [coeff_lt_q hp hq hpq le_rfl (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)),
      if_pos (by simp)]; ring
  have hψ1 : Ψ (p * q) (((p - 1 : ℕ) : ZMod (p * q))) = -1 := by
    rw [Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]; ring
  refine ⟨?_, hψ1⟩
  simp only [HeightTwo.F, sum_range_succ, sum_range_zero, zero_add, hb0, hb1, Nat.cast_zero,
    sub_zero, Nat.cast_one]
  rw [show ((p : ℕ) : ZMod (p * q)) - 1 = ((p - 1 : ℕ) : ZMod (p * q)) by
    rw [Nat.cast_sub (by omega), Nat.cast_one], hψ1, Psi_nat hp hq hpq hpq', if_neg (by omega),
    if_neg (by omega)]
  ring

/-- **Theorem 4A.6d, `r ≡ 1 (mod pq)`: the values.** Row `k = r + κ`, `κ = (p-1)w + q + p - 1`,
column `e = g - p` for the class `1` and `z = (p-1)r + e` for the class `1/w`:
`ψ_m(z) [X^{sk+z}] Φ_ms = 2`, `ψ_m(e) Σ_{n<e} ψ_m(n) a_m(k+e-n) = 1`, `a_m(k) = 0`,
and `ψ_m(z) = ψ_m(e) = -1`. -/
theorem Base.upper_one (H : Base p q r s w) (hr1 : r % (p * q) = 1) :
    (psi (p * q * r)).coeff ((p - 1) * r + ((p * q).totient - p))
        * (cyclotomic (p * q * r * s) ℤ).coeff
            (s * (r + ((p - 1) * w + (q + p - 1))) + ((p - 1) * r + ((p * q).totient - p))) = 2
    ∧ (psi (p * q * r)).coeff ((p * q).totient - p)
        * ∑ n ∈ range ((p * q).totient - p), (psi (p * q * r)).coeff n
            * (cyclotomic (p * q * r) ℤ).coeff
                (r + ((p - 1) * w + (q + p - 1)) + ((p * q).totient - p) - n) = 1
    ∧ (cyclotomic (p * q * r) ℤ).coeff (r + ((p - 1) * w + (q + p - 1))) = 0
    ∧ (psi (p * q * r)).coeff ((p - 1) * r + ((p * q).totient - p)) = -1
    ∧ (psi (p * q * r)).coeff ((p * q).totient - p) = -1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = (p * q).totient := ⟨_, rfl⟩
  rw [← hgd] at hg hgw ⊢
  have hpg : p + 1 ≤ g := by omega
  have hgr : g < r := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hgw
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (p - 1) * w + (q + p - 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = g - p := ⟨_, rfl⟩
  rw [← hκ, ← he]
  have hκw : κ / w = p - 1 := by
    rw [hκ, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hwe : w * e + (p - 1) * w + w = g * w := by
    rw [mul_comm w e, ← add_mul, ← add_one_mul (e + (p - 1)), show e + (p - 1) + 1 = g by omega]
  have hB : w * e + κ < r := by omega
  have hκr : κ + e < r := by
    have : e ≤ w * e := Nat.le_mul_of_pos_left e (by omega)
    have : p - 1 ≤ (p - 1) * w := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hpq0 := @pq_zero_aux p q
  -- the residue `y = pq - 1`
  have hy1 : ((w * e + κ : ℕ) : ZMod (p * q)) = ((p * q - 1 : ℕ) : ZMod (p * q)) := by
    rw [hκ, he]; push_cast [Nat.cast_sub (show p ≤ g by omega), Nat.cast_sub (show 1 ≤ p by omega),
      Nat.cast_sub (show 1 ≤ p * q by omega), Nat.cast_sub (show 1 ≤ q + p by omega)]
    rw [hwn1]
    have : (g : ZMod (p * q)) = ((p * q : ℕ) : ZMod (p * q)) + 1 - p - q := by
      rw [show (p * q : ℕ) = g + p + q - 1 by omega]; push_cast [Nat.cast_sub (show 1 ≤ g + p + q by omega)]
      ring
    rw [this]; push_cast; ring
  have hy2 : ((κ + e : ℕ) : ZMod (p * q)) = ((p * q - 1 : ℕ) : ZMod (p * q)) := by
    rw [← hy1]; push_cast; rw [hwn1]; ring
  -- `F_g(y) = -1`
  have hFg : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) g ((p * q - 1 : ℕ) : ZMod (p * q))
      = -1 := by
    rw [hgd, F_top hp hq, ← hgd, ← Nat.cast_sub (by omega), Psi_nat hp hq hpq (by omega),
      if_pos (by omega), if_neg (by omega)]; ring
  -- `F_e(y + 1) - F_e(y) = F_{p+1}(0) - F_{p+1}(1) = -1`
  have hsym : ∀ v, HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e v
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (p + 1) (-v) := by
    intro v
    rw [← F_symm hp hq hpq (by omega) v, he, hgd, show (p * q).totient - 1 - p + 1 = (p * q).totient - p by
      rw [← hgd]; omega]
  have hD : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e
        (((p * q - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
      - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e ((p * q - 1 : ℕ) : ZMod (p * q)) = -1 := by
    rw [hsym, hsym, hr1']
    have c1 : -(((p * q - 1 : ℕ) : ZMod (p * q)) + 1) = ((0 : ℕ) : ZMod (p * q)) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * hpq0
    have c2 : -(((p * q - 1 : ℕ) : ZMod (p * q))) = ((1 : ℕ) : ZMod (p * q)) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * hpq0
    rw [c1, c2, F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega),
      Tz_zero hq.pos, Tz_lt_q (by omega) (by omega) (by omega), Ez_out (Or.inl (by omega))]
    ring
  -- `ψ_m(e) = -1`, `ψ_m(z) = -1`
  have hbe : (cyclotomic (p * q) ℤ).coeff e = 1 := by
    rw [he, hgd, Column.cyclotomic_coeff_symm hn2 (by omega), coeff_lt_q hp hq hpq (by omega) hpq,
      if_pos dvd_rfl, if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring
  have hψe : (psi (p * q * r)).coeff e = -1 := by
    rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), hbe]
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  have hψz : (psi (p * q * r)).coeff ((p - 1) * r + e) = -1 := by
    rw [psi_mul_prime_split (by omega) hr hdiv (by rw [← hgd]; exact hgr) (p - 1) (by omega), hbe,
      psi_pq_coeff hp hq (by omega), if_neg (by omega), if_pos (by omega)]; ring
  -- the row value `a_m(r + κ) = 0`
  have hc : (cyclotomic (p * q * r) ℤ).coeff (r + κ) = 0 := by
    rw [apqr_r_add hp hq hr hpq hqr (by omega)]
    have k1 : ((κ : ℕ) : ZMod (p * q)) = ((q + 2 * p - 2 : ℕ) : ZMod (p * q)) := by
      rw [hκ]; push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q + p by omega),
        Nat.cast_sub (show 2 ≤ q + 2 * p by omega)]; rw [hwn1]; ring
    have k2 : ((r + κ : ℕ) : ZMod (p * q)) = ((q + 2 * p - 1 : ℕ) : ZMod (p * q)) := by
      push_cast; rw [k1, hr1']; push_cast [Nat.cast_sub (show 2 ≤ q + 2 * p by omega),
        Nat.cast_sub (show 1 ≤ q + 2 * p by omega)]; ring
    have hlt : q + 2 * p - 1 < p * q := by
      have : 3 * q ≤ p * q := hpq5
      omega
    rw [k1, k2, Psi_nat hp hq hpq (by omega), Psi_nat hp hq hpq hlt, if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  obtain ⟨hF2, hψp⟩ := F_two_p hp hq hpq
  refine ⟨?_, ?_, hc, hψz, hψe⟩
  · rw [H.coeff_upper (t := p - 1) (by omega) hB (by rw [hκw, ← hgd]; omega), hψz,
      show p - 1 + 1 = p by omega, hF2, hψp, hκw, show e + (p - 1) + 1 = g by omega, hy1, hFg, hD]
    norm_num
  · rw [short_sum_F hp hq hr hpq hqr (by omega) hκr, hy2, hD, hψe]
    norm_num

lemma q_ge_aux (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    (hq2 : q ≠ p + 2) : p + 4 ≤ q := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  have h := Nat.div_add_mod q p
  rw [hq1] at h
  rcases Nat.lt_or_ge (q / p) 2 with h2 | h2
  · have : q / p = 1 := by
      rcases Nat.lt_or_ge (q / p) 1 with h1 | h1
      · rw [Nat.lt_one_iff.1 h1, mul_zero, zero_add] at h; omega
      · omega
    rw [this, mul_one] at h
    omega
  · have : p * 2 ≤ p * (q / p) := Nat.mul_le_mul_left p h2
    omega

/-- **Theorem 4A.6d, `r ≡ -1 (mod pq)`: the values.** For `q ≡ -1 (mod p)`, `q ≠ p + 2`:
row `k = r + κ`, `κ = pw + 2`, column `e = g - q - 2` for the class `1` and `z = (p-1)r + e`
for the class `1/w`: `ψ_m(z) [X^{sk+z}] Φ_ms = 2`, `ψ_m(e) Σ_{n<e} ψ_m(n) a_m(k+e-n) = 1`,
`a_m(k) = 0`, and `ψ_m(z) = ψ_m(e) = 1`. -/
theorem Base.upper_neg_one (H : Base p q r s w) (hq1 : q % p = p - 1) (hq2 : q ≠ p + 2)
    (hr1 : r % (p * q) = p * q - 1) :
    (psi (p * q * r)).coeff ((p - 1) * r + ((p * q).totient - q - 2))
        * (cyclotomic (p * q * r * s) ℤ).coeff
            (s * (r + (p * w + 2)) + ((p - 1) * r + ((p * q).totient - q - 2))) = 2
    ∧ (psi (p * q * r)).coeff ((p * q).totient - q - 2)
        * ∑ n ∈ range ((p * q).totient - q - 2), (psi (p * q * r)).coeff n
            * (cyclotomic (p * q * r) ℤ).coeff
                (r + (p * w + 2) + ((p * q).totient - q - 2) - n) = 1
    ∧ (cyclotomic (p * q * r) ℤ).coeff (r + (p * w + 2)) = 0
    ∧ (psi (p * q * r)).coeff ((p - 1) * r + ((p * q).totient - q - 2)) = 1
    ∧ (psi (p * q * r)).coeff ((p * q).totient - q - 2) = 1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hq4 := q_ge_aux hp hq hp3 hpq hq1 hq2
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = (p * q).totient := ⟨_, rfl⟩
  rw [← hgd] at hg hgw ⊢
  have hgr : g < r := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hgw
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = p * w + 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = g - q - 2 := ⟨_, rfl⟩
  rw [← hκ, ← he]
  have hκw : κ / w = p := by
    rw [hκ, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      zero_add]
  have hwe : w * e + p * w + (q - p + 2) * w = g * w := by
    rw [mul_comm w e, ← add_mul, ← add_mul, show e + p + (q - p + 2) = g by omega]
  have hqw : 2 < (q - p + 2) * w := by
    have : 1 * w ≤ (q - p + 2) * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hB : w * e + κ < r := by omega
  have hκr : κ + e < r := by
    have : e ≤ w * e := Nat.le_mul_of_pos_left e (by omega)
    have : p ≤ p * w := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hpq0 := @pq_zero_aux p q
  have hgZ : (g : ZMod (p * q)) = 1 - p - q := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hg
    push_cast at h
    linear_combination h + hpq0
  -- the residue `y = g - q + p`
  have hy1 : ((w * e + κ : ℕ) : ZMod (p * q)) = ((g - q + p : ℕ) : ZMod (p * q)) := by
    rw [hκ, he, show g - q - 2 = g - (q + 2) by omega]
    push_cast [Nat.cast_sub (show q + 2 ≤ g by omega), Nat.cast_sub (show q ≤ g by omega)]
    rw [hwn1]; ring
  have hy2 : ((κ + e : ℕ) : ZMod (p * q)) = ((g - q + p : ℕ) : ZMod (p * q)) := by
    rw [← hy1]; push_cast; rw [hwn1]; ring
  have hny : -((g - q + p : ℕ) : ZMod (p * q)) = ((2 * q - 1 : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show q ≤ g by omega), Nat.cast_sub (show 1 ≤ 2 * q by omega)]
    rw [hgZ]; ring
  have hny1 : -(((g - q + p : ℕ) : ZMod (p * q)) + -1) = ((2 * q : ℕ) : ZMod (p * q)) := by
    rw [neg_add, hny]; push_cast [Nat.cast_sub (show 1 ≤ 2 * q by omega)]; ring
  -- semigroup values
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; omega)
  have hBa : Bv p q (q - p + 1) = 1 := by
    rw [B_lt_q hp (by omega), if_pos]
    have := Nat.dvd_sub hq1p (dvd_refl p)
    rwa [show q + 1 - p = q - p + 1 by omega] at this
  have hnd2 : ∀ x, p ∣ x → ¬ p ∣ x + 2 := by
    intro x hx h
    have := (Nat.dvd_add_right hx).1 h
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hBb : Bv p q (q - 1 - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    apply hnd2 _ h
    have := Nat.dvd_sub hq1p (dvd_refl p)
    rwa [show q - 1 - p + 2 = q + 1 - p by omega]
  have hBq1 : Bv p q (q + 1) = 1 := Bv_eq_one_iff.2 ⟨0, by omega, by simp, by simpa using hq1p⟩
  have hBq2 : Bv p q (q + 2) = 0 := by
    unfold Bv
    rw [if_neg]
    rintro ⟨j, hj, hjq, hd⟩
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · interval_cases j
      · rw [zero_mul, Nat.sub_zero, show q + 2 = q + 1 + 1 by omega] at hd
        exact absurd (Nat.le_of_dvd one_pos ((Nat.dvd_add_right hq1p).1 hd)) (by omega)
      · rw [one_mul, show q + 2 - q = 2 by omega] at hd
        exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    · have : 2 * q ≤ j * q := Nat.mul_le_mul_right q h2
      omega
  have hdq2 : (q + 2) / q = 1 := by
    rw [show q + 2 = 2 + 1 * q by ring, Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega)]
  -- `F_I(y) = F_{q-p+2}(2q - 1) = 1`
  have hFI : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (e + p + 1)
      ((g - q + p : ℕ) : ZMod (p * q)) = 1 := by
    rw [show e + p + 1 = (p * q).totient - 1 - (q - p + 1) + 1 by rw [← hgd]; omega,
      F_symm hp hq hpq (by rw [← hgd]; omega), hny, F_eq_Tz hp hq hpq (by omega) (by omega),
      Tz_nat (by omega), Nat.div_eq_of_lt (show q - p + 1 < q by omega), if_neg (by omega),
      if_neg (by omega), show 2 * q - 1 - q = q - 1 by omega, Ez_in (by omega) (by omega) (by omega),
      Ez_out (a := 2 * q - 1) (Or.inr (by omega)), hBa, hBb]
    ring
  -- `F_e(y - 1) - F_e(y) = F_{q+3}(2q) - F_{q+3}(2q - 1) = 1`
  have hsym : ∀ v, HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e v
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 2 + 1) (-v) := by
    intro v
    rw [← F_symm hp hq hpq (by rw [← hgd]; omega) v, he, hgd,
      show (p * q).totient - 1 - (q + 2) + 1 = (p * q).totient - q - 2 by rw [← hgd]; omega]
  have hD : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e
        (((g - q + p : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
      - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) e ((g - q + p : ℕ) : ZMod (p * q)) = 1 := by
    rw [hsym, hsym, hr1', hny1, hny, F_eq_Tz hp hq hpq (by omega) (by omega),
      F_eq_Tz hp hq hpq (by omega) (by omega)]
    rw [Tz_nat (by omega), hdq2, if_neg (by omega), if_pos (by ring),
      show 2 * q - q = q by omega, Ez_out (a := q) (Or.inl (by omega)),
      Ez_out (a := 2 * q) (Or.inr (by omega))]
    rw [Tz_nat (by omega), hdq2, if_neg (by omega), if_neg (by omega),
      show 2 * q - 1 - q = q - 1 by omega, Ez_out (a := q - 1) (Or.inl (by omega)),
      Ez_out (a := 2 * q - 1) (Or.inr (by omega))]
    ring
  -- `ψ_m(e) = 1`, `ψ_m(z) = 1`
  have hbe : (cyclotomic (p * q) ℤ).coeff e = -1 := by
    rw [he, hgd, show (p * q).totient - q - 2 = (p * q).totient - (q + 2) by omega,
      Column.cyclotomic_coeff_symm hn2 (by omega), coeff_pq_B hp hq (by omega) (by omega),
      if_pos (by omega), show q + 2 - 1 = q + 1 by omega, hBq2, hBq1]; ring
  have hψe : (psi (p * q * r)).coeff e = 1 := by
    rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), hbe]; ring
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  have hψz : (psi (p * q * r)).coeff ((p - 1) * r + e) = 1 := by
    rw [psi_mul_prime_split (by omega) hr hdiv (by rw [← hgd]; exact hgr) (p - 1) (by omega), hbe,
      psi_pq_coeff hp hq (by omega), if_neg (by omega), if_pos (by omega)]; ring
  -- the row value `a_m(r + κ) = 0`
  have hc : (cyclotomic (p * q * r) ℤ).coeff (r + κ) = 0 := by
    rw [apqr_r_add hp hq hr hpq hqr (by omega)]
    have k1 : ((κ : ℕ) : ZMod (p * q)) = ((p + 2 : ℕ) : ZMod (p * q)) := by
      rw [hκ]; push_cast; rw [hwn1]; ring
    have k2 : ((r + κ : ℕ) : ZMod (p * q)) = ((p + 1 : ℕ) : ZMod (p * q)) := by
      push_cast; rw [k1, hr1']; push_cast; ring
    rw [k1, k2, Psi_nat hp hq hpq (by omega), Psi_nat hp hq hpq (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  obtain ⟨hF2, hψp⟩ := F_two_p hp hq hpq
  refine ⟨?_, ?_, hc, hψz, hψe⟩
  · rw [H.coeff_upper (t := p - 1) (by omega) hB (by rw [hκw, ← hgd]; omega), hψz,
      show p - 1 + 1 = p by omega, hF2, hψp, hκw, hy1, hFI, hD]
    norm_num
  · rw [short_sum_F hp hq hr hpq hqr (by omega) hκr, hy2, hD, hψe]
    norm_num

/-- `E = deg ψ_pqr = (p + q - 1) r + g`. -/
lemma psi_natDegree_pqr (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    (psi (p * q * r)).natDegree = (p + q - 1) * r + (p * q).totient := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hD := psi_natDegree hm0
  have hcop : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 (by omega))
      ((Nat.coprime_primes hq hr).2 (by omega))
  rw [Nat.totient_mul hcop, Nat.totient_prime hr] at hD
  have hg := totient_pq hp hq (by omega)
  obtain ⟨G, hG⟩ : ∃ G, G = (p * q).totient := ⟨_, rfl⟩
  rw [← hG] at hD hg ⊢
  have h1 : G * (r - 1) + G = G * r := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right G hr.pos)]
  have h2 : p * q * r = G * r + (p + q - 1) * r := by
    rw [← add_mul, show G + (p + q - 1) = p * q by omega]
  omega

/-- **The classes `±1`.** If `ψ_m(e) Σ_{n<e} ψ_m(n) a_m(k + e - n) = v`, then a prime
`s ≡ ±1 (mod m)` above `m` has `ψ_m(j) [X^{sk+j}] Φ_ms = v` at a column `j ≤ E` (`j = e` or
`E - e`), with `ψ_m(j)² = ψ_m(e)²`. -/
lemma class_one_corner (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hms : p * q * r < s) (hs1 : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    {k e : ℕ} {v : ℤ} (he1 : 1 ≤ e) (heE : e ≤ (psi (p * q * r)).natDegree)
    (hv : (psi (p * q * r)).coeff e * ∑ n ∈ range e, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + e - n) = v) :
    ∃ j, j + (p * q * r).totient ≤ p * q * r
      ∧ (psi (p * q * r)).coeff j * (psi (p * q * r)).coeff j
          = (psi (p * q * r)).coeff e * (psi (p * q * r)).coeff e
      ∧ (psi (p * q * r)).coeff j * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + j) = v := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hdiv : ¬ s ∣ p * q * r := fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  rcases hs1 with h | h
  · refine ⟨e, by omega, rfl, ?_⟩
    rw [coeff_mod_one hm2 hs hdiv h k e (by omega) (by omega) (by omega), hv]
  · refine ⟨(psi (p * q * r)).natDegree - e, by omega, ?_, ?_⟩
    · rw [psi_coeff_symm hm2 heE]; ring
    · rw [coeff_mod_neg_one hm2 hs hdiv h k e (by omega) heE, psi_coeff_symm hm2 heE, ← hv]; ring

/-- **The classes `±1/w`** for a fixed `w`: a value of the class `1/w` at a column `i ≤ E`
is also taken by the class `-1/w` at the column `E - i` (Kaplan's reflection). -/
lemma class_corner' (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    {k i : ℕ} {c : ℤ} (hiE : i ≤ (psi (p * q * r)).natDegree)
    (hrow : ∀ s', Base p q r s' w →
        (psi (p * q * r)).coeff i * (cyclotomic (p * q * r * s') ℤ).coeff (s' * k + i) = c) :
    ∃ j, j + (p * q * r).totient ≤ p * q * r
      ∧ (psi (p * q * r)).coeff j * (psi (p * q * r)).coeff j
          = (psi (p * q * r)).coeff i * (psi (p * q * r)).coeff i
      ∧ (psi (p * q * r)).coeff j * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + j) = c := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hφ := Nat.totient_pos.2 hm0
  rcases hsw with h | h
  · exact ⟨i, by omega, rfl, hrow s (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h)⟩
  · obtain ⟨s', B', hsum⟩ := exists_neg_prime hp hq hr hs hp3 hpq hqr hms hw hwn hgw h
    set E := (psi (p * q * r)).natDegree
    have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
      absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
    have hrefl := KaplanReflect.coeff_reflect hm2 B'.hs hs (hdiv B'.hms) (hdiv hms) hsum k
      (c := i) (c' := E - i) (by have := B'.hms; omega) (by omega)
      (by rw [show i + (E - i) = E by omega, Nat.mod_eq_of_lt (by omega)])
    have hsym := psi_coeff_symm hm2 hiE
    refine ⟨E - i, by omega, by rw [hsym]; ring, ?_⟩
    rw [hsym, hrefl, ← hrow s' B']
    ring

/-- **The corner test** (Lemma 4A.6a): in a flat `Φ_mst` with the spacing hypothesis, values
`α = ψ_m(i) [X^{sk+i}] Φ_ms` and `β = ψ_m(j) [X^{tk+j}] Φ_mt` with `ψ_m(i)², ψ_m(j)² = 1`
satisfy `|α + β + a_m(k)| ≤ 2`. -/
lemma corner_test {m t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime) (hms : m < s) (hst : s < t)
    (hsp : Corner.Spacing m.totient (m - m.totient) s t)
    (hflat : ∀ x, |(cyclotomic (m * s * t) ℤ).coeff x| ≤ 1) {k i j : ℕ} {α β : ℤ}
    (hi : i + m.totient ≤ m) (hj : j + m.totient ≤ m)
    (hii : (psi m).coeff i * (psi m).coeff i = 1) (hjj : (psi m).coeff j * (psi m).coeff j = 1)
    (hα : (psi m).coeff i * (cyclotomic (m * s) ℤ).coeff (s * k + i) = α)
    (hβ : (psi m).coeff j * (cyclotomic (m * t) ℤ).coeff (t * k + j) = β) :
    |α + β + (cyclotomic m ℤ).coeff k| ≤ 2 := by
  have hm0 : 0 < m := by omega
  have hdiv : ∀ {x : ℕ}, m < x → ¬ x ∣ m := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hDm : m.totient < s := lt_of_le_of_lt (Nat.totient_le _) hms
  have h2 := (Corner.four_corners_flat hm hs ht (hdiv hms) (hdiv (by omega)) hst hDm hsp hflat
    k i j hi hj).2
  set a := (psi m).coeff i
  set b := (psi m).coeff j
  set P := (cyclotomic (m * s) ℤ).coeff (s * k + i)
  set Q := (cyclotomic (m * t) ℤ).coeff (t * k + j)
  have hX : a * b * (b * P + a * Q + (cyclotomic m ℤ).coeff k * a * b)
      = α + β + (cyclotomic m ℤ).coeff k := by
    linear_combination (b * b) * hα + (a * a) * hβ + ((cyclotomic m ℤ).coeff k * b * b + β) * hii
      + (α + (cyclotomic m ℤ).coeff k) * hjj
  have hab : |a * b| = 1 := by
    have h : |a * b| * |a * b| = 1 := by
      rw [← abs_mul, show a * b * (a * b) = (a * a) * (b * b) by ring, hii, hjj]; norm_num
    exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) h
  rw [← hX, abs_mul, hab, one_mul]
  exact h2

/-- **The row of Theorem 4A.6d.** For `q ≡ -1 (mod p)`, `r ≡ ±1 (mod pq)` (and `q ≠ p + 2`
when `r ≡ -1`), and `w` in the family, there are a row `k`, a column `e` for the classes `±1`
with value `1` and a column `z` for the class `1/w` with value `2`, and `a_m(k) = 0`. -/
lemma upper_row {s₀ : ℕ} (H₀ : Base p q r s₀ w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hq2 : r % (p * q) = p * q - 1 → q ≠ p + 2) :
    ∃ k e z : ℕ, 1 ≤ e ∧ e ≤ (psi (p * q * r)).natDegree ∧ z ≤ (psi (p * q * r)).natDegree
      ∧ (cyclotomic (p * q * r) ℤ).coeff k = 0
      ∧ (psi (p * q * r)).coeff e * (psi (p * q * r)).coeff e = 1
      ∧ (psi (p * q * r)).coeff z * (psi (p * q * r)).coeff z = 1
      ∧ (psi (p * q * r)).coeff e * ∑ n ∈ range e, (psi (p * q * r)).coeff n
          * (cyclotomic (p * q * r) ℤ).coeff (k + e - n) = 1
      ∧ ∀ s', Base p q r s' w →
          (psi (p * q * r)).coeff z * (cyclotomic (p * q * r * s') ℤ).coeff (s' * k + z) = 2 := by
  have hp := H₀.hp; have hq := H₀.hq; have hr := H₀.hr; have hp3 := H₀.hp3; have hpq := H₀.hpq
  have hqr := H₀.hqr
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hE := psi_natDegree_pqr hp hq hr hpq hqr
  have hpr : (p - 1) * r ≤ (p + q - 1) * r := Nat.mul_le_mul_right r (by omega)
  rcases hr1 with h | h
  · obtain ⟨-, h2, h3, h4, h5⟩ := H₀.upper_one h
    refine ⟨_, _, _, by omega, by omega, by omega, h3, by rw [h5]; norm_num, by rw [h4]; norm_num,
      h2, fun s' H' => (H'.upper_one h).1⟩
  · have hq4 := q_ge_aux hp hq hp3 hpq hq1 (hq2 h)
    obtain ⟨-, h2, h3, h4, h5⟩ := H₀.upper_neg_one hq1 (hq2 h) h
    refine ⟨_, _, _, by omega, by omega, by omega, h3, by rw [h5]; norm_num, by rw [h4]; norm_num,
      h2, fun s' H' => (H'.upper_neg_one hq1 (hq2 h) h).1⟩

/-- **Theorem 4A.6d (a flat parent next to a height-two parent).** Let `3 ≤ p < q < r` be
primes with `q ≡ -1 (mod p)` and `r ≡ ±1 (mod pq)` (and `q ≠ p + 2` when `r ≡ -1`), `m = pqr`,
`w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `m < s < t` primes with the spacing
hypothesis of `four_corners`, one of them `≡ ±1 (mod m)` and the other in a class `±1/w`.
Then `Φ_mst` is not flat. -/
theorem not_flat_flat_parent {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hq2 : r % (p * q) = p * q - 1 → q ≠ p + 2)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hst : s < t)
    (hcls : ((s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
          ∧ ((t * w) % (p * q * r) = 1 ∨ (t * w) % (p * q * r) = p * q * r - 1))
        ∨ (((s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
          ∧ (t % (p * q * r) = 1 ∨ t % (p * q * r) = p * q * r - 1)))
    (hsp : Corner.Spacing (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  -- a prime of the class `1/w`, to read off the row
  have hbase : ∀ {u : ℕ}, u.Prime → p * q * r < u →
      ((u * w) % (p * q * r) = 1 ∨ (u * w) % (p * q * r) = p * q * r - 1) →
      ∃ s₀, Base p q r s₀ w := by
    intro u hu hmu huw
    rcases huw with h | h
    · exact ⟨u, Base.mk hp hq hr hu hp3 hpq hqr hmu hw hwn hgw h⟩
    · obtain ⟨s', B', -⟩ := exists_neg_prime hp hq hr hu hp3 hpq hqr hmu hw hwn hgw h
      exact ⟨s', B'⟩
  rcases hcls with ⟨hs1, htw⟩ | ⟨hsw, ht1⟩
  · obtain ⟨s₀, H₀⟩ := hbase ht (by omega) htw
    obtain ⟨k, e, z, he1, heE, hzE, hc, hee, hzz, hv1, hv2⟩ := upper_row H₀ hq1 hr1 hq2
    obtain ⟨j1, hj1, hjj1, hα⟩ := class_one_corner hp hq hr hs hms hs1 he1 heE hv1
    obtain ⟨j2, hj2, hjj2, hβ⟩ := class_corner' hp hq hr ht hp3 hpq hqr (by omega) hw hwn hgw htw
      hzE hv2
    have := corner_test hm2 hs ht hms hst hsp hflat hj1 hj2 (hjj1.trans hee) (hjj2.trans hzz) hα hβ
    rw [hc] at this; norm_num at this
  · obtain ⟨s₀, H₀⟩ := hbase hs hms hsw
    obtain ⟨k, e, z, he1, heE, hzE, hc, hee, hzz, hv1, hv2⟩ := upper_row H₀ hq1 hr1 hq2
    obtain ⟨j1, hj1, hjj1, hα⟩ := class_one_corner hp hq hr ht (by omega) ht1 he1 heE hv1
    obtain ⟨j2, hj2, hjj2, hβ⟩ := class_corner' hp hq hr hs hp3 hpq hqr hms hw hwn hgw hsw hzE hv2
    have := corner_test hm2 hs ht hms hst hsp hflat hj2 hj1 (hjj2.trans hzz) (hjj1.trans hee) hβ hα
    rw [hc] at this; norm_num at this

end Quinary.Window
