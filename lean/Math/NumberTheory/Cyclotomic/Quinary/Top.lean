import Math.NumberTheory.Cyclotomic.Quinary.Mirror
import Math.NumberTheory.Cyclotomic.Quinary.Main

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the family `pq ∣ r - v` is impossible

Let `s ≡ ±v (mod pqr)` with `0 < v < r`, `N = r - v` a multiple of `pq` and `2 N ≤ r + 1`:
this contains all that `Quinary.Column.of_flat_five_cross` leaves of the family `pq ∣ r - v`.
Take `q` shifts. The weights `a_pqr(j)`, `j ≤ q`, are `1` for `j < p`, `0` for `p ≤ j < q` and
`-1` for `j = q`. In the row `c = x + 1 - d(q - p + 2)`, `x = (q - p + 2) r - q N`, the column
of `q v` has the entry `1` (`col_q`), the column of `0` has `-1`, and the columns `j v`,
`0 < j < p`, have `0`, because their one nonzero entry lies below `r` (`col_mid`). The sum is
`-2`, against `row_of_flat` (`no_top`).

So a flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` has `r ≡ -1 (mod pq)`, `q ≡ -1 (mod p)` and `s`
in one of two families of classes modulo `pqr` (`of_flat_five_top`).
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

variable {p q r s t : ℕ}

/-- `W_u(e) = 0` for `0 < u < e`, `u < q`. -/
lemma W_below (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {u e : ℕ} (hu0 : 0 < u)
    (hue : u < e) (huq : u < q) : W p q u e = 0 := by
  have h2 := hp.two_le
  rw [W_closed, show min (u + 1) e = u + 1 by omega, show u + 1 - q = 0 by omega,
    Nat.zero_sub, Nat.zero_min, V_zero]
  by_cases hpu : p ∣ u
  · obtain ⟨a, rfl⟩ := hpu
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu0; omega
    have haq : a < q := lt_of_le_of_lt (Nat.le_mul_of_pos_left a hp.pos) huq
    have e1 : p * a = p * (a - 1) + p := by
      rw [← Nat.mul_succ, show (a - 1).succ = a by omega]
    rw [show min (p * a + 1 - p) e = 1 + p * (a - 1) by omega,
      show p * a + 1 = 1 + p * a by omega, V_mul hp hq hlt.ne haq,
      V_mul hp hq hlt.ne (by omega)]
    ring
  · rw [V_non hp hq hlt.ne huq hpu]
    rcases Nat.lt_or_ge u p with h | h
    · rw [show u + 1 - p = 0 by omega, Nat.zero_min, V_zero]
      ring
    · rw [show min (u + 1 - p) e = u - p + 1 by omega,
        V_non hp hq hlt.ne (by omega) (fun hd => hpu ((Nat.dvd_sub_iff_left h dvd_rfl).1 hd))]
      ring

/-- `W_θ(θ) = -1` for `θ = q - p + 2`, when `q ≡ -1 (mod p)`. -/
lemma W_theta (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hlt : p < q) (hqp : q % p = p - 1) :
    W p q (q - p + 2) (q - p + 2) = -1 := by
  have hdm := Nat.div_add_mod q p
  rw [hqp] at hdm
  have ha1 : 1 ≤ q / p := (Nat.one_le_div_iff hp.pos).2 hlt.le
  have haq : q / p < q := Nat.div_lt_self hq.pos hp.one_lt
  have e1 : p * (q / p) = p * (q / p - 1) + p := by
    rw [← Nat.mul_succ, show (q / p - 1).succ = q / p by omega]
  rw [W_closed, show min (q - p + 2 + 1) (q - p + 2) = 1 + p * (q / p) by omega,
    show min (q - p + 2 + 1 - p) (q - p + 2) = (p * (q / p - 1) + 1) + 1 by omega,
    show q - p + 2 + 1 - q = 0 by omega, Nat.zero_sub, Nat.zero_min, V_zero,
    V_mul hp hq hlt.ne haq,
    V_non hp hq hlt.ne (by omega) (fun hd => by
      have := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 hd
      have := Nat.le_of_dvd Nat.one_pos this
      omega)]
  ring

/-- **The column of `q v`.** For `x = (q - p + 2) r - M` with `pq ∣ M` and `y = x + (p - 2) r`,
the entry in the row `x + 1 - d(q - p + 2)` is `1`. -/
lemma col_q (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (hqp : q % p = p - 1) {M x y : ℕ}
    (hM : p * q ∣ M) (hx : x + M = (q - p + 2) * r) (hy : y = x + (p - 2) * r)
    (hry : ¬ r ∣ y) (hdx : dR p q r (q - p + 2) ≤ x) :
    ∑ n ∈ range (x + 1 - dR p q r (q - p + 2)),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (y - n) = 1 := by
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hθg : q - p + 2 ≤ (p - 1) * (q - 1) := by omega
  have hd := dR_range (p := p) (q := q) (r := r) (e := q - p + 2) (by omega) hθg
  have hrx : ¬ r ∣ x := fun hd' => hry (by rw [hy]; exact Dvd.dvd.add hd' (Dvd.intro_left _ rfl))
  have hx0 : 0 < x := by omega
  rw [R_eq_all hp hq hr hlt hqr hrg hry hy.symm hd.1 hd.2 hdx, psi_pq_coeff hp hq hlt.ne,
    if_neg (by omega), if_pos (by omega),
    sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
  · rw [b_zero hp hq, zero_mul, Nat.sub_zero, show x = (q - p + 2) * r - M by omega,
      Wt_dR hp hq hlt hR (by omega) (by omega) hM (by omega) (by omega) hθg,
      W_theta hp hq hp3 hlt hqp]
    norm_num
  · intro l hl hl0
    rw [mem_range] at hl
    have hlx : l * r ≤ x := (Nat.le_div_iff_mul_le hr0).1 (by omega)
    have hlx' : l * r ≠ x := fun h => hrx (Dvd.intro_left _ h)
    have hlθ : l < q - p + 2 := by
      by_contra hc
      have := Nat.mul_le_mul_right r (not_lt.1 hc)
      omega
    have e1 : (q - p + 2 - l) * r = (q - p + 2) * r - l * r := Nat.sub_mul _ _ _
    rw [show x - l * r = (q - p + 2 - l) * r - M by omega,
      Wt_dR hp hq hlt hR (by omega) (by omega) hM (by omega) (by omega) hθg,
      W_below hp hq hlt (by omega) (by omega) (by omega), mul_zero]

/-- `q r ≤ φ(pqr)`. -/
lemma qr_le_totient (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) : q * r ≤ (p * q * r).totient := by
  rw [totient_pqr hp hq hr hlt hqr]
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h1 : 2 * q' * r' ≤ (p - 1) * q' * r' :=
    Nat.mul_le_mul_right r' (Nat.mul_le_mul_right q' (by omega))
  have h2 : 3 * r' ≤ q' * r' := Nat.mul_le_mul_right r' (by omega)
  have h3 : (q' + 1) * (r' + 1) = q' * r' + q' + r' + 1 := by ring
  have h4 : 2 * q' * r' = 2 * (q' * r') := by ring
  omega

/-- **The family `pq ∣ r - v` is impossible.** Let `Φ_pqrst` be flat with
`t ≡ ±1 (mod pqrs)`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. Then `s ≢ ±v (mod pqr)` for
`0 < v < r` with `pq ∣ r - v` and `2 (r - v) ≤ r + 1`. -/
theorem no_top (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (hqp : q % p = p - 1) {v : ℕ}
    (hv0 : 0 < v) (hvr : v < r) (hN : p * q ∣ r - v) (h2N : 2 * (r - v) ≤ r + 1)
    (hs : s % (p * q * r) = v ∨ s % (p * q * r) = p * q * r - v) : False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hp3 := B.p3
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hr0 := hr.pos
  have hm := B.m'_ge
  have hn := pq_eq hp.pos hq.pos
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hrH := r_gt_of_flat B ht ht1 hflat
  have h2q : 2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
  have hrg : (p - 1) * (q - 1) < r := by
    have := Nat.mul_le_mul_left (p - 1) (Nat.sub_le q 1)
    omega
  have hD := qr_le_totient hp hq hr hp3 hlt hqr
  have hDm : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  have hdm := Nat.div_add_mod q p
  rw [hqp] at hdm
  have ha1 : 1 ≤ q / p := (Nat.one_le_div_iff hp.pos).2 hlt.le
  have hpa : p ≤ p * (q / p) := Nat.le_mul_of_pos_right p ha1
  obtain ⟨N, hNz⟩ : ∃ N, v + N = r := ⟨r - v, by omega⟩
  rw [show r - v = N by omega] at hN h2N
  -- sizes
  have hqN : 2 * (q * N) ≤ q * r + q := by
    have := Nat.mul_le_mul_left q h2N
    rw [mul_add, mul_one, ← mul_assoc, mul_comm q 2, mul_assoc] at this
    exact this
  have hθr : (q - p + 2) * r + (p - 2) * r = q * r := by
    rw [← add_mul, show q - p + 2 + (p - 2) = q by omega]
  have e2 : (2 * p - 2) * r = 2 * ((p - 2) * r) + 2 * r := by
    rw [show 2 * p - 2 = 2 * (p - 2) + 2 by omega]; ring
  have hH : (2 * p - 2) * r + 3 * q + 2 ≤ q * r + 2 * p := by
    rcases Nat.lt_or_ge q (2 * p) with h | h
    · have h1 : (2 * p - 2 + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
      rw [add_one_mul] at h1
      omega
    · have h1 : (2 * p - 2 + 2) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at h1
      omega
  have hqv : q * v + q * N = q * r := by rw [← mul_add, hNz]
  obtain ⟨x, hx⟩ : ∃ x, x + q * N = (q - p + 2) * r := ⟨(q - p + 2) * r - q * N, by omega⟩
  have hxr : r + (q - p + 1) ≤ x := by omega
  have hθg : q - p + 2 ≤ (p - 1) * (q - 1) := by omega
  have hd := dR_range (p := p) (q := q) (r := r) (e := q - p + 2) (by omega) hθg
  have hd1 := dR_range (p := p) (q := q) (r := r) (e := 1) le_rfl (by omega)
  have hdd : dR p q r (q - p + 2) ≤ dR p q r 1 + (q - p + 1) := by
    unfold dR
    split_ifs <;> omega
  have hry : ¬ r ∣ q * v := fun hdvd => by
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
    · have := Nat.le_of_dvd hq.pos h
      omega
    · have := Nat.le_of_dvd hv0 h
      omega
  have hqvr : q * v < q * r := Nat.mul_lt_mul_of_pos_left hvr hq.pos
  have hqm : q * r ≤ p * q * r := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ hp.pos
  set c := x + 1 - dR p q r (q - p + 2) with hc
  have hc0 : 0 < c := by omega
  have hcD : c ≤ (p * q * r).totient := by omega
  -- the columns
  have hQ0 : Qc (p * q * r) c (0 * v) = -1 := by
    rw [zero_mul]
    exact Qc_zero hm hc0 hcD
  have hQq : Qc (p * q * r) c (q * v) = 1 := by
    rw [Qc_eq (by omega) (by omega)]
    exact col_q hp hq hr hp3 hlt hqr hrg hR hqp (Dvd.dvd.mul_left hN q) hx (by omega) hry
      (by omega)
  have hQj : ∀ j, 0 < j → j < p → Qc (p * q * r) c (j * v) = 0 := fun j hj0 hjp => by
    have hmod : j * v % r < r := Nat.mod_lt _ hr0
    rw [col_mid hp hq hr hp3 hlt hqr hR hjp (Dvd.dvd.mul_left hN j)
        (by rw [← mul_add, hNz]) (fun hdvd => by
          rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
          · have := Nat.le_of_dvd hj0 h
            omega
          · have := Nat.le_of_dvd hv0 h
            omega) hc0 hcD,
      if_neg (by omega)]
  -- the weights
  have hpn : p + q ≤ p * q := by omega
  have ha : ∀ j, j ≤ q → (cyclotomic (p * q * r) ℤ).coeff j
      = (if j < p then 1 else 0) - (if j = q then 1 else 0) := fun j hj => by
    rw [apqr_lt_r hp hq hr hlt hqr (by omega), Nat.mod_eq_of_lt (by omega),
      psi_pq_coeff hp hq hlt.ne]
    by_cases h1 : j < p
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
      ring
    · by_cases h2 : j = q
      · rw [if_neg h1, if_pos (by omega), if_pos h2]
        ring
      · rw [if_neg h1, if_neg (by omega), if_neg h2]
        ring
  have hsum : ∑ j ∈ range (q + 1),
      (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (j * v) = -2 := by
    rw [sum_range_succ, ha q le_rfl, if_neg (by omega), if_pos rfl, hQq,
      sum_eq_single_of_mem 0 (mem_range.2 hq.pos)]
    · rw [ha 0 (Nat.zero_le _), if_pos hp.pos, if_neg (by omega), hQ0]
      norm_num
    · intro j hj hj0
      rw [mem_range] at hj
      by_cases h1 : j < p
      · rw [hQj j (by omega) h1, mul_zero]
      · rw [ha j hj.le, if_neg h1, if_neg (by omega), sub_zero, zero_mul]
  have hsm := Nat.div_add_mod s (p * q * r)
  have hq1v : (q + 1) * v < p * q * r := by
    have h1 : (q + 1) * v < (q + 1) * r := Nat.mul_lt_mul_of_pos_left hvr (by omega)
    have h2 : (q + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hrm : r ≤ p * q * r := Nat.le_mul_of_pos_left r (by omega)
  have hqrm : q * r + r ≤ p * q * r := by
    have := Nat.mul_le_mul_right r (by omega : q + 1 ≤ p * q)
    rw [add_one_mul] at this
    exact this
  have hφ : (p * q * r).totient + r ≤ p * q * r := by
    rw [totient_pqr hp hq hr hlt hqr]
    have h1 := Nat.mul_le_mul_left ((p - 1) * (q - 1)) (Nat.sub_le r 1)
    have h2 := Nat.mul_le_mul_right r (by omega : (p - 1) * (q - 1) + 1 ≤ p * q)
    rw [add_one_mul] at h2
    omega
  have hsge : p * q * r - v ≤ s := by
    rcases hs with h | h
    · have h1 : 1 ≤ s / (p * q * r) := by
        rcases Nat.eq_zero_or_pos (s / (p * q * r)) with h0 | h0
        · rw [h0, mul_zero, zero_add] at hsm; omega
        · exact h0
      have := Nat.le_mul_of_pos_right (p * q * r) h1
      omega
    · omega
  have key := row_of_flat B ht ht1 hflat (z := v) (k := q) (c := c) hv0 (by omega) hs
    hq.pos (lt_of_lt_of_le hqr (Nat.le_mul_of_pos_left r hp.pos)) hq1v hc0 hcD
    (by omega) (by omega)
  rw [hsum] at key
  norm_num at key

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then
`r ≡ -1 (mod pq)`, `q ≡ -1 (mod p)`, and `s ≡ ±(h r + v) (mod pqr)` with `h ≤ p - 2`,
`0 < v < r` in one of two families: `v = r - 1`; or `h = 0`, `1 < v < q` and
`v ≡ 1 (mod p)`. -/
theorem of_flat_five_top (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    r % (p * q) = p * q - 1 ∧ q % p = p - 1
      ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
        ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
        ∧ (v = r - 1 ∨ (h = 0 ∧ 1 < v ∧ v < q ∧ v % p = 1)) := by
  obtain ⟨hR, hqp, h, v, hh, hv0, hvr, hs, hfam⟩ := of_flat_five_cross B ht ht1 hflat
  have hp3 := B.p3
  -- the class `s ≡ ±1 (mod pqr)` is not flat
  have hone : ¬ (s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1) := fun h1 => by
    obtain ⟨N, hN⟩ := Quinary.exists_coeff_two B.hp B.hq B.hr B.hs ht B.p3 B.pq B.qr B.rs h1 ht1
    have := hflat N
    omega
  rcases hfam with ⟨h0, hA, hA'⟩ | hB | ⟨hr1, h0, hvq, hvp⟩
  · exfalso
    subst h0
    rw [zero_mul, zero_add] at hs
    have h2N : 2 * (r - v) ≤ r + 1 ∨ v = 1 := by
      rcases hA' with h1 | ⟨j, hj1, hjp, hj⟩
      · have := Nat.mul_le_mul_right (r - v) (by omega : 2 ≤ p - 1)
        exact Or.inl (by omega)
      · rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · obtain rfl : j = 1 := by omega
          rw [one_mul] at hj
          exact Or.inr (by omega)
        · have := Nat.mul_le_mul_right (r - v) hj2
          exact Or.inl (by omega)
    rcases h2N with h2N | rfl
    · exact no_top B ht ht1 hflat hR hqp hv0 hvr hA h2N hs
    · exact hone hs
  · exact ⟨hB.1, hqp, h, v, hh, hv0, hvr, hs, Or.inl hB.2⟩
  · refine ⟨hr1, hqp, h, v, hh, hv0, hvr, hs, Or.inr ⟨h0, ?_, hvq, hvp⟩⟩
    by_contra hc
    obtain rfl : v = 1 := by omega
    subst h0
    rw [zero_mul, zero_add] at hs
    exact hone hs

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `r ≡ -1 (mod pq)`, `q ≡ -1 (mod p)` and `s` lies in one of the two families of
classes modulo `pqr` of `of_flat_five_top`. There is no other case. -/
theorem covered_top (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ (r % (p * q) = p * q - 1 ∧ q % p = p - 1
        ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
          ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
          ∧ (v = r - 1 ∨ (h = 0 ∧ 1 < v ∧ v < q ∧ v % p = 1))) := by
  by_cases hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1
  · exact Or.inr (of_flat_five_top B ht ht1 hflat)
  · push Not at hflat
    obtain ⟨N, hN⟩ := hflat
    exact Or.inl ⟨N, by omega⟩

end Quinary.Column
