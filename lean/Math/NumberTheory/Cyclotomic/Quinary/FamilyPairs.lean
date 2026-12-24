import Math.NumberTheory.Cyclotomic.Quinary.SmallResidues
import Math.NumberTheory.Cyclotomic.Quinary.Corner

/-!
# Pairs inside the height-two family (Theorem 4A.6c)

Setting: `3 ≤ p < q < r` primes with `q ≡ -1 (mod p)` and `r ≡ ε = ±1 (mod pq)`, `m = pqr`;
the height-two family of classes `s ≡ ±1/w (mod m)`, `w ≡ 1 (mod pq)`, `φ(pq) w < r`
(notes/coordinated-proof §4A.6).

* `Base.coeff_corner`: formula (1) at `J = 1`. In row `k = r - d` (`1 ≤ d ≤ w`), column `i`,
  `[X^{sk+i}] Φ_pqrs = F_i(B + ρ) - F_i(B)` with `B = wi - d`.
* `Base.alpha_one`, `Base.alpha_neg_one`: the row `k = r - pq` (column `p`) for `ε = 1` and
  `k = r - (pq - q - 1)` (column `q`) for `ε = -1` has `ψ_m(i) [X^{sk+i}] Φ_ms = a_m(k) = ε`.
* `class_corner`: the class `-1/w` has the same value at column `E - i` (Kaplan's reflection,
  `KaplanReflect.coeff_reflect`, and `psi_coeff_mod_symm`).
* `not_flat_family_pair` (Theorem 4A.6c): two primes `m < s < t` in classes `±1/w`, `±1/w'` of
  the family, with the spacing hypothesis of `Corner.four_corners`, give a non-flat `Φ_mst`:
  the second corner inequality would read `|3c| ≤ 2`.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- **Formula (1) at `J = 1`.** For `1 ≤ i`, `i + 1 ≤ g`, `1 ≤ d ≤ w` and `k = r - d`:
`[X^{sk+i}] Φ_pqrs = F_i(B + ρ) - F_i(B)` with `B = wi - d`. -/
theorem Base.coeff_corner (H : Base p q r s w) {i d : ℕ} (hi1 : 1 ≤ i)
    (hig : i + 1 ≤ (p * q).totient) (hd1 : 1 ≤ d) (hdw : d ≤ w) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * (r - d) + i)
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) i
          (((w * i - d : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) i (((w * i - d : ℕ) : ZMod (p * q))) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs; have hp3 := H.hp3
  have hpq := H.hpq; have hgw := H.hgw; have hw := H.hw; have hms := H.hms; have hqr := H.hqr
  have hnw := H.n_lt_w
  have hg := totient_pq hp hq (by omega)
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  have hiw : w * i ≤ (p * q).totient * w := by rw [mul_comm]; exact Nat.mul_le_mul_right w (by omega)
  have hiw1 : w * 1 ≤ w * i := Nat.mul_le_mul_left w hi1
  have hiw2 : w * (i + 1) ≤ (p * q).totient * w := by rw [mul_comm]; exact Nat.mul_le_mul_right w hig
  rw [mul_add, mul_one] at hiw2
  have h2r : 2 * r ≤ p * q * r := Nat.mul_le_mul_right r hn2
  have hdr : d < r := by omega
  set k := r - d with hk
  have hNs : (s * k + i) / s = k := by
    rw [Nat.mul_add_div hs.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hws : (w : ZMod (p * q * r)) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    linear_combination h
  obtain ⟨B, hB⟩ : ∃ B, B = w * i - d := ⟨_, rfl⟩
  have hBr : B < r := by omega
  have hwN : w * (s * k + i) % (p * q * r) = 1 * r + B := by
    have : ((w * (s * k + i) : ℕ) : ZMod (p * q * r)) = ((1 * r + B : ℕ) : ZMod (p * q * r)) := by
      rw [show 1 * r + B = k + w * i by omega]
      push_cast
      linear_combination (k : ZMod (p * q * r)) * hws
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 * r + B < p * q * r)] at this
    exact this
  have hBmod : (1 * r + B) % r = B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hBr]
  have hTdiv : (1 * r + B) / r = 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt hBr, zero_add]
  have hJdiv : (k + (p * q).totient * w - B) / r = 1 := by
    rw [show k + (p * q).totient * w - B = ((p * q).totient * w - w * i) + 1 * r by omega, Nat.add_mul_div_right _ _ hr.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have hIw' : (i - 1) * w + w = w * i := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1, mul_comm]
  have hBw : B / w = i - 1 := by
    rw [show B = (w - d) + (i - 1) * w by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hIc : min ((p * q).totient + 1) (B / w + 1) = i := by rw [hBw]; omega
  have hLdiv : (1 * r + B - k + w - 1) / w = i := by
    rw [show 1 * r + B - k + w - 1 = (w - 1) + i * w by rw [mul_comm i w]; omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [H.coeff_eq_V (s * k + i) (by rw [hNs]; omega), hNs, hwN, hBmod, hTdiv,
    HeightTwo.V_formula _ _ _ _ (by omega) hgw (by omega) (F_cyclic hp hq) (by omega),
    hJdiv, hIc, hLdiv, if_pos le_rfl]
  -- `F_2(1) = 0`, `χ(0) = -1`, `G_{2,i}(B) = F_i(B + ρ) - F_i(B)`
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn2
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [coeff_lt_q hp hq hpq le_rfl (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)),
      if_pos (by simp)]; ring
  have hF2 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (1 + 1) ((1 : ℕ) : ZMod (p * q)) = 0 := by
    simp only [HeightTwo.F, sum_range_succ, sum_range_zero, zero_add, hb0, hb1, Nat.cast_zero, sub_zero]
    rw [sub_self, ← Nat.cast_zero (R := ZMod (p * q)), Psi_nat hp hq hpq (by omega),
      Psi_nat hp hq hpq (by omega)]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  have hχ : Ψ (p * q) (((1 : ℕ) : ZMod (p * q)) - ((1 : ℕ) : ZMod (p * q))) = -1 := by
    rw [sub_self, ← Nat.cast_zero (R := ZMod (p * q)), Psi_nat hp hq hpq (by omega), if_neg (by omega),
      if_pos (by omega)]; ring
  rw [hF2, hχ]
  simp only [HeightTwo.G, sum_range_succ, sum_range_zero, zero_add, hb0, hb1]
  simp only [show (1 + 1 - 1 - 0 : ℕ) = 1 from rfl, show (1 + 1 - 1 - 1 : ℕ) = 0 from rfl,
    Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
  rw [hB]
  ring

lemma odd_lt_aux (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) : p + 1 < q := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  omega

lemma F_eq_Tz' (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {i y : ℕ} (hi : 1 ≤ i)
    (hL : i + p + q ≤ p * q + 1) (hy : y < p * q) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) i ((y : ℕ) : ZMod (p * q))
      = Tz p q (i - 1) y := by
  have h := F_eq_Tz hp hq hpq (L := i - 1) (y := y) (by omega) hy
  rwa [Nat.sub_add_cancel hi] at h

lemma pq_zero_aux : ((p : ZMod (p * q)) * (q : ZMod (p * q))) = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_self]

/-- **Theorem 4A.6c, `r ≡ 1 (mod pq)`: the row value.** In row `k = r - pq`, column `p`:
`ψ_m(p) [X^{sk+p}] Φ_{ms} = a_m(k) = 1`. -/
theorem Base.alpha_one (H : Base p q r s w) (hr1 : r % (p * q) = 1) :
    (psi (p * q * r)).coeff p * (cyclotomic (p * q * r * s) ℤ).coeff (s * (r - p * q) + p)
      = (cyclotomic (p * q * r) ℤ).coeff (r - p * q)
    ∧ (cyclotomic (p * q * r) ℤ).coeff (r - p * q) = 1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have : NeZero (p * q) := ⟨by omega⟩
  have hpg : p + 1 ≤ (p * q).totient := by omega
  have hnr : p * q < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hB0 : Bv p q 0 = 1 := by rw [B_lt_q hp (by omega), if_pos (dvd_zero p)]
  have hB1 : Bv p q 1 = 0 := by
    rw [B_lt_q hp (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega))]
  have hBp1 : Bv p q (p - 1) = 0 := by
    rw [B_lt_q hp (by omega), if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  have hBp : Bv p q p = 1 := by rw [B_lt_q hp (by omega), if_pos dvd_rfl]
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hc := H.coeff_corner (i := p) (d := p * q) (by omega) hpg (by omega) (by omega)
  have e1 : ((w * p - p * q : ℕ) : ZMod (p * q)) = ((p : ℕ) : ZMod (p * q)) := by
    have : p * q ≤ w * p := by rw [mul_comm w p]; exact Nat.mul_le_mul_left p (by omega)
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_mul, hwn1]
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have e2 : ((p : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) = ((p + 1 : ℕ) : ZMod (p * q)) := by
    rw [hr1']; push_cast; ring
  rw [e1, e2, F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega),
    F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega),
    Tz_lt_q (by omega) (by omega) (by omega), Tz_lt_q (by omega) (by omega) (by omega),
    Ez_in (by omega) (by omega) (by omega), Ez_in (by omega) (by omega) (by omega),
    show p + 1 - p = 1 by omega, Nat.sub_self, hB0, hB1, hBp1] at hc
  have hψ : (psi (p * q * r)).coeff p = -1 := by
    rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), coeff_pq_B hp hq (by omega) (by omega),
      if_pos (by omega), hBp, hBp1]; ring
  have hk : (r - p * q) % (p * q) = 1 := by
    rw [← hr1]; conv_rhs => rw [show r = (r - p * q) + p * q by omega]
    rw [Nat.add_mod_right]
  have ha : (cyclotomic (p * q * r) ℤ).coeff (r - p * q) = 1 := by
    rw [apqr_lt_r hp hq hr hpq hqr (by omega), hk, psi_pq_coeff hp hq (by omega), if_neg (by omega),
      if_pos (by omega)]; ring
  refine ⟨?_, ha⟩
  rw [hψ, ha, hc]
  ring

/-- **Theorem 4A.6c, `r ≡ -1 (mod pq)`: the row value.** For `q ≡ -1 (mod p)`, in row
`k = r - (pq - q - 1)`, column `q`: `ψ_m(q) [X^{sk+q}] Φ_{ms} = a_m(k) = -1`. -/
theorem Base.alpha_neg_one (H : Base p q r s w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) :
    (psi (p * q * r)).coeff q
        * (cyclotomic (p * q * r * s) ℤ).coeff (s * (r - (p * q - q - 1)) + q)
      = (cyclotomic (p * q * r) ℤ).coeff (r - (p * q - q - 1))
    ∧ (cyclotomic (p * q * r) ℤ).coeff (r - (p * q - q - 1)) = -1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have : NeZero (p * q) := ⟨by omega⟩
  have hqg : q + 1 ≤ (p * q).totient := by omega
  have hnr : p * q < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hc := H.coeff_corner (i := q) (d := p * q - q - 1) (by omega) hqg (by omega) (by omega)
  have e1 : ((w * q - (p * q - q - 1) : ℕ) : ZMod (p * q)) = ((2 * q + 1 : ℕ) : ZMod (p * q)) := by
    have : p * q - q - 1 ≤ w * q := by
      have : 1 * w ≤ q * w := Nat.mul_le_mul_right w (by omega)
      rw [mul_comm w q]; omega
    rw [Nat.cast_sub this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; rw [hwn1]
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have e2 : ((2 * q + 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) = ((2 * q : ℕ) : ZMod (p * q)) := by
    rw [hr1']; push_cast; ring
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; omega)
  have hBq1 : Bv p q (q - 1) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ 2 := by
      have := Nat.dvd_sub hq1p h; rwa [show q + 1 - (q - 1) = 2 by omega] at this
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  have hBq : Bv p q q = 1 := Bv_eq_one_iff.2 ⟨1, by omega, by omega, by simp⟩
  have hBqp1 : Bv p q (q + 1 - p) = 1 := by
    rw [B_lt_q hp (by omega), if_pos (Nat.dvd_sub hq1p (dvd_refl p))]
  have hBqp : Bv p q (q - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ q := by
      have := dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpq.le] at this
    exact (by omega : p ≠ q) ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)
  rw [e1, e2, F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega),
    F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega)] at hc
  have hT1 : Tz p q (q - 1) ((2 * q : ℕ) : ℤ) = Bv p q (q - 1) - Bv p q (q - p) := by
    rw [Tz_nat (by omega), Nat.div_eq_of_lt (show q - 1 < q by omega), if_neg (by omega),
      if_neg (by omega), show 2 * q - q = q by omega, Ez_in (by omega) (by omega) (by omega),
      Ez_out (a := 2 * q) (Or.inr (by omega))]; ring
  have hT2 : Tz p q (q - 1) ((2 * q + 1 : ℕ) : ℤ) = Bv p q (q - 1) - Bv p q (q + 1 - p) := by
    rw [Tz_nat (by omega), Nat.div_eq_of_lt (show q - 1 < q by omega), if_neg (by omega),
      if_neg (by omega), show 2 * q + 1 - q = q + 1 by omega, Ez_in (by omega) (by omega) (by omega),
      Ez_out (a := 2 * q + 1) (Or.inr (by omega))]; ring
  rw [hT1, hT2, hBq1, hBqp, hBqp1] at hc
  have hψ : (psi (p * q * r)).coeff q = -1 := by
    rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), coeff_pq_B hp hq (by omega) (by omega),
      if_pos (by omega), hBq, hBq1]; ring
  have hk : (r - (p * q - q - 1)) % (p * q) = q := by
    have := Nat.div_add_mod r (p * q)
    rw [hr1] at this
    obtain ⟨P, hP⟩ : ∃ P, P = p * q * (r / (p * q)) := ⟨_, rfl⟩
    rw [show r - (p * q - q - 1) = q + p * q * (r / (p * q)) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have ha : (cyclotomic (p * q * r) ℤ).coeff (r - (p * q - q - 1)) = -1 := by
    rw [apqr_lt_r hp hq hr hpq hqr (by omega), hk, psi_pq_coeff hp hq (by omega), if_pos (by omega),
      if_neg (by omega)]; ring
  refine ⟨?_, ha⟩
  rw [hψ, ha, hc]
  ring

/-- `q + pq - 1 ≤ E = m - φ(m)`, the degree of `ψ_pqr`. -/
lemma le_psi_natDegree (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) : r + p * q - 1 ≤ (psi (p * q * r)).natDegree := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hD := psi_natDegree hm0
  have hcop : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 (by omega))
      ((Nat.coprime_primes hq hr).2 (by omega))
  rw [Nat.totient_mul hcop, Nat.totient_prime hr] at hD
  have hg := totient_pq hp hq (by omega)
  obtain ⟨G, hG⟩ : ∃ G, G = (p * q).totient := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = p * q := ⟨_, rfl⟩
  rw [← hG] at hD hg; rw [← hn] at hD hg ⊢
  have h1 : G + 1 ≤ n := by omega
  have h2 : (G + 1) * (r - 1) ≤ n * (r - 1) := Nat.mul_le_mul_right _ h1
  have h3 : n * r = n * (r - 1) + n := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right n hr.pos)]
  rw [add_mul, one_mul] at h2
  omega

/-- A prime `s' ≡ -s (mod pqr)` in the setting `Base`, for `s w ≡ -1`. -/
lemma exists_neg_prime (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (h1 : (s * w) % (p * q * r) = p * q * r - 1) :
    ∃ s', Base p q r s' w ∧ (s' + s) % (p * q * r) = 0 := by
  set m := p * q * r with hm
  have hm2 : 2 ≤ m := two_le_mul3 hp hq hr
  have hcop : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2
    (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have hcopZ : IsCoprime (-(s : ℤ)) (m : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).neg_left
  obtain ⟨s', hs'm, hs', hmodZ⟩ := Nat.forall_exists_prime_gt_and_zmodEq m
    (by omega : m ≠ 0) hcopZ
  have hmod : (s' : ZMod m) = -(s : ZMod m) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ m).2 hmodZ
    push_cast at this
    exact this
  have hsw1 : (s * w : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) h1
    simp only [ZMod.natCast_mod] at h
    push_cast at h
    rw [h, Nat.cast_sub (by omega), ZMod.natCast_self]
    simp
  have h1' : (s' * w) % m = 1 := by
    have : ((s' * w : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      push_cast
      rw [hmod]
      linear_combination (-1 : ZMod m) * hsw1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < m)] at this
    exact this
  refine ⟨s', Base.mk hp hq hr hs' hp3 hpq hqr hs'm hw hwn hgw h1', ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  have h := Int.ModEq.dvd hmodZ.symm
  rw [sub_neg_eq_add] at h
  exact_mod_cast h

/-- **The row of Theorem 4A.6c.** For `q ≡ -1 (mod p)` and `r ≡ ±1 (mod pq)` there are a row
`k`, a column `i ≤ q` and `c = a_pqr(k) = ±1` with `ψ_m(i) [X^{sk+i}] Φ_{ms} = c` in every class
`1/w` of the family. -/
lemma corner_row (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) :
    ∃ k i : ℕ, ∃ c : ℤ, i ≤ q ∧ (c = 1 ∨ c = -1) ∧ (cyclotomic (p * q * r) ℤ).coeff k = c ∧
      ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff i * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i) = c := by
  rcases hr1 with h | h
  · refine ⟨r - p * q, p, 1, hpq.le, Or.inl rfl, ?_, fun s w H => ?_⟩
    · have hg := totient_pq hp hq (by omega)
      have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
      have hn : p * q ≤ r := by
        have := Nat.mod_lt r (show 0 < p * q from Nat.pos_of_ne_zero (NeZero.ne _))
        by_contra hc
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      have hk : (r - p * q) % (p * q) = 1 := by
        rw [← h]; conv_rhs => rw [show r = (r - p * q) + p * q by omega]
        rw [Nat.add_mod_right]
      rw [apqr_lt_r hp hq hr hpq hqr (by have := Nat.mul_pos hp.pos hq.pos; omega), hk,
        psi_pq_coeff hp hq (by omega), if_neg (by omega), if_pos (by omega)]; ring
    · obtain ⟨h1, h2⟩ := H.alpha_one h
      rw [h1, h2]
  · refine ⟨r - (p * q - q - 1), q, -1, le_rfl, Or.inr rfl, ?_, fun s w H => ?_⟩
    · have hn0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
      have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
      have hn : p * q - 1 ≤ r := h ▸ Nat.mod_le r _
      have hk : (r - (p * q - q - 1)) % (p * q) = q := by
        have := Nat.div_add_mod r (p * q)
        rw [h] at this
        obtain ⟨P, hP⟩ : ∃ P, P = p * q * (r / (p * q)) := ⟨_, rfl⟩
        rw [show r - (p * q - q - 1) = q + p * q * (r / (p * q)) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [apqr_lt_r hp hq hr hpq hqr (by omega), hk, psi_pq_coeff hp hq (by omega),
        if_pos (by omega), if_neg (by omega)]; ring
    · obtain ⟨h1, h2⟩ := H.alpha_neg_one hq1 h
      rw [h1, h2]

/-- **Both classes `±1/w`.** In the class `s w ≡ ±1`, row `k` has `α = c` at a column `j ≤ E`
(`j = i` for `+1`, `j = E - i` for `-1`, by Kaplan's reflection). -/
lemma class_corner (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    {k i : ℕ} {c : ℤ} (hiq : i ≤ q)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff i * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i) = c) :
    ∃ j, j + (p * q * r).totient ≤ p * q * r ∧
      (psi (p * q * r)).coeff j * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + j) = c := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hφ := Nat.totient_pos.2 hm0
  rcases hsw with h | h
  · exact ⟨i, by omega, hrow s w (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h)⟩
  · obtain ⟨s', B', hsum⟩ := exists_neg_prime hp hq hr hs hp3 hpq hqr hms hw hwn hgw h
    set E := (psi (p * q * r)).natDegree
    refine ⟨E - i, by omega, ?_⟩
    have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
      absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
    have hrefl := KaplanReflect.coeff_reflect hm2 B'.hs hs (hdiv B'.hms) (hdiv hms) hsum k
      (c := i) (c' := E - i) (by have := B'.hms; omega) (by omega)
      (by rw [show i + (E - i) = E by omega, Nat.mod_eq_of_lt (by omega)])
    have hsym := psi_coeff_mod_symm hm2 (x := E - i) (y := i)
      (by rw [show E - i + i = E by omega, Nat.mod_eq_of_lt (by omega)])
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsym
    rw [hsym, hrefl, ← hrow s' w B']
    ring

/-- **Theorem 4A.6c (pairs inside the height-two family).** Let `3 ≤ p < q < r` be primes with
`q ≡ -1 (mod p)` and `r ≡ ±1 (mod pq)`, `m = pqr`; `w, w' ≥ 2` with `w ≡ w' ≡ 1 (mod pq)` and
`φ(pq) w < r`, `φ(pq) w' < r`; and `m < s < t` primes with `s w ≡ ±1`, `t w' ≡ ±1 (mod m)` and
the spacing hypothesis of `four_corners`. Then `Φ_{mst}` is not flat. -/
theorem not_flat_family_pair {t w' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (htw : (t * w') % (p * q * r) = 1 ∨ (t * w') % (p * q * r) = p * q * r - 1)
    (hsp : Corner.Spacing (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  obtain ⟨k, i, c, hiq, hc, hck, hrow⟩ := corner_row hp hq hr hp3 hpq hqr hq1 hr1
  obtain ⟨j1, hj1, hα⟩ := class_corner hp hq hr hs hp3 hpq hqr hms hw hwn hgw hsw hiq hrow
  obtain ⟨j2, hj2, hβ⟩ := class_corner hp hq hr ht hp3 hpq hqr (by omega) hw' hwn' hgw' htw hiq
    hrow
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hDm : (p * q * r).totient < s := lt_of_le_of_lt (Nat.totient_le _) hms
  have h2 := (Corner.four_corners_flat hm2 hs ht (hdiv hms) (hdiv (by omega)) hst hDm hsp hflat
    k j1 j2 hj1 hj2).2
  set a := (psi (p * q * r)).coeff j1
  set b := (psi (p * q * r)).coeff j2
  set P := (cyclotomic (p * q * r * s) ℤ).coeff (s * k + j1)
  set Q := (cyclotomic (p * q * r * t) ℤ).coeff (t * k + j2)
  have hc2 : c * c = 1 := by rcases hc with h | h <;> subst h <;> norm_num
  have hca : |c| = 1 := by rcases hc with h | h <;> subst h <;> norm_num
  have haa : |a| = 1 := by
    have := congrArg abs hα
    rw [abs_mul, hca] at this
    exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) this
  have hbb : |b| = 1 := by
    have := congrArg abs hβ
    rw [abs_mul, hca] at this
    exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) this
  have ha : a * a = 1 := by
    rcases abs_eq zero_le_one |>.1 haa with h | h <;> rw [h] <;> norm_num
  have hb : b * b = 1 := by
    rcases abs_eq zero_le_one |>.1 hbb with h | h <;> rw [h] <;> norm_num
  have hX : a * b * (b * P + a * Q + (cyclotomic (p * q * r) ℤ).coeff k * a * b) = 3 * c := by
    rw [hck]
    linear_combination (b * b) * hα + (a * a) * hβ + (c * b * b + c) * ha + (2 * c) * hb
  have hab : |a * b| = 1 := by rw [abs_mul, haa, hbb, one_mul]
  have h3 := congrArg abs hX
  rw [abs_mul, hab, one_mul, abs_mul, hca] at h3
  norm_num at h3
  linarith

end Quinary.Window
