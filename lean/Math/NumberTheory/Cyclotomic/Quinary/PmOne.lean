import Math.NumberTheory.Cyclotomic.Quinary.Top

/-!
# Five primes: `Φ_pqrst` is not flat when `t ≡ ±1 (mod pqrs)`

`Quinary.Column.of_flat_five_top` leaves two families of classes of `s` modulo `pqr`, both with
`r ≡ -1 (mod pq)` and `q ≡ -1 (mod p)`:

* (B) `s ≡ ±(j r - 1)`, `1 ≤ j ≤ p - 1`;
* (C) `s ≡ ±v`, `1 < v < q`, `v ≡ 1 (mod p)`.

Each has one explicit row in which two or three shifted entries sum to `±2`.

* `p ≥ 5`, row `2`. The entry of the column `x + α r` (`α < p`, `2 ≤ x < r`) is
  `-W_x(x - 1)` (`col_two`), and `W_q(q - 1) = W_{q+1}(q) = W_{q+v}(q + v - 1) = 1`. So the
  columns `q + 1` and `j r + q` (family B), and `q` and `q + v` (family C), both hold `-1`.
* `p = 3`, family C: in the row `2 r + 2` the columns `p r` and `p r + v` both hold `1`.
* `p = 3`, family B: `j = 2` gives a multiple of `3`; for `j = 1` the columns `0`, `r - 1`,
  `2 r - 2` hold `-1`, `0`, `-1` in the row `r + 1 - g`, `g = (p - 1)(q - 1)`.

So for all primes `3 ≤ p < q < r < s` and every prime `t ≡ ±1 (mod pqrs)`, `Φ_pqrst` has a
coefficient of absolute value at least `2` (`Quinary.exists_coeff_two_of_pm_one`).
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

variable {p q r s t : ℕ}

/-! ### Pairs at any offset -/

/-- **Two entries of a row.** Let `Φ_pqrst` be flat with `t ≡ ±1 (mod pqrs)` and
`s ≡ ±z (mod pqr)`. Then in every row `0 < c ≤ φ(pqr)`, `c ≤ s`, two entries at distance `z`
sum to at most `1` in absolute value. -/
theorem pair_row (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) {z y c : ℕ}
    (hs : s % (p * q * r) = z ∨ s % (p * q * r) = p * q * r - z)
    (hyz : y + z < p * q * r) (hyzs : y + z < s) (hc0 : 0 < c) (hcs : c ≤ s)
    (hcD : c ≤ (p * q * r).totient) :
    |Qc (p * q * r) c y + Qc (p * q * r) c (y + z)| ≤ 1 := by
  have hm := B.m'_ge
  have hD : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  have hsm := Nat.div_add_mod s (p * q * r)
  have hp3 := B.p3
  have ha0 : (cyclotomic (p * q * r) ℤ).coeff 0 = 1 := B.apqr_small (by omega)
  have ha1 : (cyclotomic (p * q * r) ℤ).coeff 1 = 1 := B.apqr_small (by omega)
  have hpr : 1 < p * r := by
    have := Nat.mul_le_mul hp3 B.hr.two_le
    omega
  rcases hs with hs | hs
  · have key := multi_of_flat B ht ht1 hflat (k := 1) (y0 := y) (c := c) le_rfl hpr (by omega)
      hc0 hcs hcD
    rw [sum_range_succ, sum_range_one, ha0, ha1, one_mul, one_mul, Nat.sub_zero, Nat.sub_self,
      mul_one, mul_zero, zero_add, Qc_mod (by omega) (s + y),
      show s + y = y + z + p * q * r * (s / (p * q * r)) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyz, add_comm] at key
    exact key
  · have key := multi_of_flat B ht ht1 hflat (k := 1) (y0 := y + z) (c := c) le_rfl hpr hyzs
      hc0 hcs hcD
    rw [sum_range_succ, sum_range_one, ha0, ha1, one_mul, one_mul, Nat.sub_zero, Nat.sub_self,
      mul_one, mul_zero, zero_add, Qc_mod (by omega) (s + (y + z)),
      show s + (y + z) = y + p * q * r + p * q * r * (s / (p * q * r)) by omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at key
    exact key

/-! ### Row `2` -/

/-- A number with a nonzero residue is not a multiple. -/
lemma ndvd_of_add {N ρ a b : ℕ} (h : N + p * b = ρ + p * a) (h0 : 0 < ρ) (hρ : ρ < p) :
    ¬ p ∣ N := by
  intro hd
  have h1 : p ∣ ρ + p * a := h ▸ Dvd.dvd.add hd (Dvd.intro _ rfl)
  have h2 : p ∣ ρ := (Nat.dvd_add_left (Dvd.intro _ rfl)).1 h1
  have := Nat.le_of_dvd h0 h2
  omega

/-- `W_q(q - 1) = 1` for `p ≥ 5`, `q ≡ -1 (mod p)`. -/
lemma W_q_pred (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hlt : p < q)
    (hqp : q % p = p - 1) : W p q q (q - 1) = 1 := by
  have hdm := Nat.div_add_mod q p
  rw [hqp] at hdm
  rw [W_closed, show min (q + 1) (q - 1) = (q - 2) + 1 by omega,
    show min (q + 1 - p) (q - 1) = (q - p) + 1 by omega,
    show min (q + 1 - q) (q - 1) = 1 by omega, show q + 1 - q - p = 0 by omega, Nat.zero_min,
    V_zero, V_one hp hq,
    V_non hp hq hlt.ne (N := q - 2) (by omega)
      (ndvd_of_add (ρ := p - 3) (a := q / p) (b := 0) (by omega) (by omega) (by omega)),
    V_non hp hq hlt.ne (N := q - p) (by omega)
      (ndvd_of_add (ρ := p - 1) (a := q / p) (b := 1) (by omega) (by omega) (by omega))]
  norm_num

/-- `W_{q+1}(q) = 1` for `q ≡ -1 (mod p)`. -/
lemma W_q_succ (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqp : q % p = p - 1) : W p q (q + 1) q = 1 := by
  have hdm := Nat.div_add_mod q p
  rw [hqp] at hdm
  have haq : q / p < q := Nat.div_lt_self hq.pos hp.one_lt
  rw [W_closed, show min (q + 1 + 1) q = (q - 1) + 1 by omega,
    show min (q + 1 + 1 - p) q = 1 + p * (q / p) by omega,
    show min (q + 1 + 1 - q) q = 1 + 1 by omega, show q + 1 + 1 - q - p = 0 by omega,
    Nat.zero_min, V_zero, V_mul hp hq hlt.ne haq,
    V_non hp hq hlt.ne (N := q - 1) (by omega)
      (ndvd_of_add (ρ := p - 2) (a := q / p) (b := 0) (by omega) (by omega) (by omega)),
    V_non hp hq hlt.ne (N := 1) (by omega)
      (ndvd_of_add (ρ := 1) (a := 0) (b := 0) (by omega) (by omega) (by omega))]
  norm_num

/-- `W_{q+v}(q + v - 1) = 1` for `q ≡ -1`, `v ≡ 1 (mod p)`, `1 < v < q`. -/
lemma W_q_add (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqp : q % p = p - 1) {v : ℕ} (hv1 : 1 < v) (hvq : v < q) (hvp : v % p = 1) :
    W p q (q + v) (q + v - 1) = 1 := by
  have hdm := Nat.div_add_mod q p
  rw [hqp] at hdm
  have hdv := Nat.div_add_mod v p
  rw [hvp] at hdv
  have hB1 : 1 ≤ v / p := by
    rcases Nat.eq_zero_or_pos (v / p) with h | h
    · rw [h, mul_zero] at hdv; omega
    · exact h
  have hBA : v / p ≤ q / p := Nat.div_le_div_right hvq.le
  have e1 : p * (q / p + 1 - v / p) + p * (v / p) = p * (q / p) + p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_succ]
  have e2 : p * (q / p + v / p) = p * (q / p) + p * (v / p) := Nat.mul_add _ _ _
  have e3 : p * (v / p - 1) + p = p * (v / p) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hB1]
  have h3A : 3 * (q / p) ≤ p * (q / p) := Nat.mul_le_mul_right _ hp3
  have h3B : 3 * (v / p) ≤ p * (v / p) := Nat.mul_le_mul_right _ hp3
  rw [W_closed, show min (q + v + 1) (q + v - 1) = (q + v - 2) + 1 by omega,
    show min (q + v + 1 - p) (q + v - 1) = 1 + p * (q / p + v / p) by omega,
    show min (q + v + 1 - q) (q + v - 1) = v + 1 by omega,
    show min (q + v + 1 - q - p) (q + v - 1) = (v - p) + 1 by omega,
    V_mul hp hq hlt.ne (by omega : q / p + v / p < q),
    V_gap hp hq hlt.ne 2 (by omega) (q + v - 2) (q / p + 1 - v / p) (by omega) (by omega),
    V_non hp hq hlt.ne hvq
      (ndvd_of_add (ρ := 1) (a := v / p) (b := 0) (by omega) (by omega) (by omega)),
    V_non hp hq hlt.ne (N := v - p) (by omega)
      (ndvd_of_add (ρ := 1) (a := v / p) (b := 1) (by omega) (by omega) (by omega))]
  norm_num

/-- **Row `2`.** For `y = x + α r` with `α < p` and `2 ≤ x < r`, `x < pq`, `x ≤ g + 1`, the
entry of the column `y` in the row `2` is `-W_x(x - 1)`. -/
lemma col_two (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {α x y : ℕ} (hα : α < p) (hy : x + α * r = y) (hx2 : 2 ≤ x)
    (hxr : x < r) (hxn : x < p * q) (hxg : x ≤ (p - 1) * (q - 1) + 1) :
    ∑ n ∈ range 2, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (y - n)
      = - W p q x (x - 1) := by
  have hrz : ¬ r ∣ y := fun hd => by
    rw [← hy] at hd
    have h1 : r ∣ x := (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 hd
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h := R_eq_all hp hq hr hlt hqr hrg (d := x - 1) hrz hy (by omega) (by omega) (by omega)
  rw [show x + 1 - (x - 1) = 2 by omega] at h
  rw [h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos hα, Nat.div_eq_of_lt hxr,
    zero_add, sum_range_one, b_zero hp hq, zero_mul, Nat.sub_zero,
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega) (by omega), Nat.mod_eq_of_lt hxn]
  ring

/-! ### The three rows for `p = 3` -/

/-- Residues when `r ≡ -1 (mod n)`: `(j r + w) mod n = w - j`. -/
lemma mod_neg {n j w : ℕ} (hn : 0 < n) (hr1 : r % n = n - 1) (hjw : j ≤ w) (hw : w - j < n) :
    (j * r + w) % n = w - j := by
  have hrm := Nat.div_add_mod r n
  have e1 : n * (r / n + 1) = n * (r / n) + n := Nat.mul_succ _ _
  have e2 : j * (n * (r / n + 1)) = n * (j * (r / n + 1)) := by ring
  have e3 : j * (r + 1) = j * r + j := by ring
  have e4 : r + 1 = n * (r / n + 1) := by omega
  rw [e4, e2] at e3
  rw [show j * r + w = w - j + n * (j * (r / n + 1)) by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hw]

/-- **Family C, `p = 3`.** In the row `2 r + 2` the column `p r + v` holds `1`. -/
lemma col_spike_v (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : p = 3) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) (hR : r % (p * q) = p * q - 1) {v : ℕ}
    (hv1 : 1 < v) (hvq : v < q) (hvp : v % p = 1) :
    ∑ n ∈ range (2 * r + 2),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (p * r + v - n) = 1 := by
  have hg : (p - 1) * (q - 1) = 2 * (q - 1) := by rw [hp3]
  have hpr : p * r = 3 * r := by rw [hp3]
  have hpq : p * q = 3 * q := by rw [hp3]
  have hv3 : v % 3 = 1 := by rw [← hp3]; exact hvp
  have hpv : p ∣ v - 1 := by
    have := Nat.dvd_sub_mod (n := p) v
    rwa [hvp] at this
  have hrz : ¬ r ∣ p * r + v := fun hd => by
    have h1 : r ∣ v := (Nat.dvd_add_right (Dvd.intro_left _ rfl)).1 hd
    have := Nat.le_of_dvd (by omega) h1
    omega
  have hb1 : b p q 1 = -1 := by rw [b_small hp hq hlt (by omega)]; simp
  have hb2 : b p q 2 = 0 := by rw [b_small hp hq hlt (by omega)]; simp
  have m2 : (2 * r + v) % (p * q) = v - 2 :=
    mod_neg (by omega) hR (by omega) (by omega)
  have m1 : (1 * r + v) % (p * q) = v - 1 :=
    mod_neg (by omega) hR (by omega) (by omega)
  have h := R_eq_all hp hq hr hlt hqr hrg (z := p * r + v) (α0 := 1) (x := 2 * r + v)
    (d := v - 1) hrz (by omega) (by omega) (by omega) (by omega)
  rw [show 2 * r + v + 1 - (v - 1) = 2 * r + 2 by omega] at h
  rw [h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos (by omega),
    Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega), sum_range_succ, sum_range_succ,
    sum_range_one, b_zero hp hq, hb1, hb2, zero_mul, Nat.sub_zero,
    show 2 * r + v - 1 * r = 1 * r + v by omega,
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      omega) (by omega), m2,
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      omega) (by omega), m1,
    W_below hp hq hlt (by omega) (by omega) (by omega),
    W_mul_self hp hq hlt (by omega) hpv (by omega)]
  norm_num

/-- **Family B, `p = 3`.** In the row `r + 1 - g` the column `r - 1` holds `0`. -/
lemma col_B3_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : p = 3) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) (hR : r % (p * q) = p * q - 1) :
    ∑ n ∈ range (r + 1 - (p - 1) * (q - 1)),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (r - 1 - n) = 0 := by
  have hg : (p - 1) * (q - 1) = 2 * (q - 1) := by rw [hp3]
  have hpq : p * q = 3 * q := by rw [hp3]
  have hr2 := hr.two_le
  have hrm := Nat.div_add_mod r (p * q)
  have hrz : ¬ r ∣ r - 1 := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h := R_eq_all hp hq hr hlt hqr hrg (z := r - 1) (α0 := 0) (x := r - 1)
    (d := (p - 1) * (q - 1) - 1) hrz (by omega) (by omega) (by omega) (by omega)
  rw [show r - 1 + 1 - ((p - 1) * (q - 1) - 1) = r + 1 - (p - 1) * (q - 1) by omega] at h
  have hW := W_reflect hp hq hlt.ne (z := 2) (d := 2) (by omega) (by omega) (by omega)
  have hW2 : W p q 2 2 = 0 := by
    rw [W_lt_p hp hq hlt (z := 2) (d := 2) (by omega) (by omega) (by omega), if_neg (by omega)]
  rw [hW2] at hW
  have m0 : (r - 1) % (p * q) = p * q - 2 := by
    rw [show r - 1 = p * q - 2 + p * q * (r / (p * q)) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos (by omega),
    Nat.div_eq_of_lt (by omega), zero_add, sum_range_one, b_zero hp hq, zero_mul, Nat.sub_zero,
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      omega) (by omega), m0,
    show (p - 1) * (q - 1) - 1 = (p - 1) * (q - 1) + 1 - 2 by omega, hW]
  norm_num

/-- **Family B, `p = 3`.** In the row `r + 1 - g` the column `2 r - 2` holds `-1`. -/
lemma col_B3_two (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : p = 3) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) (hR : r % (p * q) = p * q - 1) :
    ∑ n ∈ range (r + 1 - (p - 1) * (q - 1)),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (2 * r - 2 - n) = -1 := by
  have hg : (p - 1) * (q - 1) = 2 * (q - 1) := by rw [hp3]
  have hpq : p * q = 3 * q := by rw [hp3]
  have hr2 := hr.two_le
  have hrm := Nat.div_add_mod r (p * q)
  have hrz : ¬ r ∣ 2 * r - 2 := fun hd => by
    have := Nat.mod_eq_zero_of_dvd hd
    rw [show 2 * r - 2 = r - 2 + r * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have h := R_eq_all hp hq hr hlt hqr hrg (z := 2 * r - 2) (α0 := 1) (x := r - 2)
    (d := (p - 1) * (q - 1) - 2) hrz (by omega) (by omega) (by omega) (by omega)
  rw [show r - 2 + 1 - ((p - 1) * (q - 1) - 2) = r + 1 - (p - 1) * (q - 1) by omega] at h
  have hW := W_reflect hp hq hlt.ne (z := p) (d := p) (by omega) (by omega) (by omega)
  have hWp : W p q p p = 1 := by
    rw [W_p_small hp hq hlt (e := p) (by omega) le_rfl, if_neg (by omega)]
  rw [hWp] at hW
  have m0 : (r - 2) % (p * q) = p * q - p := by
    rw [show r - 2 = p * q - p + p * q * (r / (p * q)) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos (by omega),
    Nat.div_eq_of_lt (by omega), zero_add, sum_range_one, b_zero hp hq, zero_mul, Nat.sub_zero,
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      omega) (by omega), m0,
    show (p - 1) * (q - 1) - 2 = (p - 1) * (q - 1) + 1 - p by omega, hW]
  norm_num

/-! ### The two families -/

/-- **Family B, `p ≥ 5`.** `s ≢ ±(j r - 1) (mod pqr)` for `1 ≤ j < p`. -/
theorem no_B5 (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) (hp5 : 5 ≤ p)
    (hR : r % (p * q) = p * q - 1) (hqp : q % p = p - 1) (hps : p * r < s) {j : ℕ}
    (hj1 : 1 ≤ j) (hjp : j < p)
    (hs : s % (p * q * r) = j * r - 1 ∨ s % (p * q * r) = p * q * r - (j * r - 1)) : False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hlt := B.pq
  have hqr := B.qr
  have hr2 := hr.two_le
  have h5q : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hrle := Nat.mod_le r (p * q)
  have h4 : 4 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
  have hrg : (p - 1) * (q - 1) < r := by
    have := Nat.mul_le_mul_left (p - 1) (Nat.sub_le q 1)
    have e : (p - 1) * q + q = p * q := by
      rw [← add_one_mul, show p - 1 + 1 = p by omega]
    omega
  have hD := pr_le_totient hp hq hr B.p3 hlt hqr
  have h5r : 5 * r ≤ p * r := Nat.mul_le_mul_right r hp5
  have hm5 : p * r * 5 ≤ p * q * r := by
    rw [show p * q * r = p * r * q by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hjr : j * r + r ≤ p * r := by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right r (by omega)
  have hjr1 : r ≤ j * r := Nat.le_mul_of_pos_left r (by omega)
  have key := pair_row B ht ht1 hflat (y := q + 1) (c := 2) hs (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [show q + 1 + (j * r - 1) = q + j * r by omega,
    Qc_eq (by omega) (by omega), Qc_eq (by omega) (by omega),
    col_two hp hq hr hlt hqr hrg (α := 0) (x := q + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    col_two hp hq hr hlt hqr hrg (α := j) (x := q) hjp rfl (by omega) (by omega)
      (by omega) (by omega),
    show q + 1 - 1 = q by omega, W_q_succ hp hq B.p3 hlt hqp, W_q_pred hp hq hp5 hlt hqp] at key
  norm_num at key

/-- **Family C, `p ≥ 5`.** `s ≢ ±v (mod pqr)` for `1 < v < q`, `v ≡ 1 (mod p)`. -/
theorem no_C5 (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) (hp5 : 5 ≤ p)
    (hR : r % (p * q) = p * q - 1) (hqp : q % p = p - 1) {v : ℕ}
    (hv1 : 1 < v) (hvq : v < q) (hvp : v % p = 1)
    (hs : s % (p * q * r) = v ∨ s % (p * q * r) = p * q * r - v) : False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have h5q : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hrle := Nat.mod_le r (p * q)
  have h4 : 4 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
  have hrg : (p - 1) * (q - 1) < r := by
    have := Nat.mul_le_mul_left (p - 1) (Nat.sub_le q 1)
    have e : (p - 1) * q + q = p * q := by
      rw [← add_one_mul, show p - 1 + 1 = p by omega]
    omega
  have hD := pr_le_totient hp hq hr B.p3 hlt hqr
  have h5r : 5 * r ≤ p * r := Nat.mul_le_mul_right r hp5
  have hm5 : p * r * 5 ≤ p * q * r := by
    rw [show p * q * r = p * r * q by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have key := pair_row B ht ht1 hflat (y := q) (c := 2) hs (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [Qc_eq (by omega) (by omega), Qc_eq (by omega) (by omega),
    col_two hp hq hr hlt hqr hrg (α := 0) (x := q) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    col_two hp hq hr hlt hqr hrg (α := 0) (x := q + v) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    W_q_pred hp hq hp5 hlt hqp, W_q_add hp hq B.p3 hlt hqp hv1 hvq hvp] at key
  norm_num at key

/-- **Family C, `p = 3`.** `s ≢ ±v (mod pqr)` for `1 < v < q`, `v ≡ 1 (mod p)`. -/
theorem no_C3 (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) (hp3 : p = 3)
    (hR : r % (p * q) = p * q - 1) (hps : p * r < s) {v : ℕ}
    (hv1 : 1 < v) (hvq : v < q) (hvp : v % p = 1)
    (hs : s % (p * q * r) = v ∨ s % (p * q * r) = p * q * r - v) : False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hlt := B.pq
  have hqr := B.qr
  have hg : (p - 1) * (q - 1) = 2 * (q - 1) := by rw [hp3]
  have hpr : p * r = 3 * r := by rw [hp3]
  have hpq : p * q = 3 * q := by rw [hp3]
  have hrle := Nat.mod_le r (p * q)
  have hrg : (p - 1) * (q - 1) < r := by omega
  have hD := pr_le_totient hp hq hr B.p3 hlt hqr
  have hm4 : p * r * 4 ≤ p * q * r := by
    rw [show p * q * r = p * r * q by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsm := Nat.div_add_mod s (p * q * r)
  have hsge : p * q * r - v ≤ s := by
    rcases Nat.lt_or_ge s (p * q * r) with h | h
    · rw [Nat.mod_eq_of_lt h] at hs
      omega
    · omega
  have key := pair_row B ht ht1 hflat (y := p * r) (c := 2 * r + 2) hs (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hsp := spike_pr hp hq hr hlt hqr hrg (k := p) (c := 2 * r + 2) (by omega) le_rfl
    (by rw [hp3]; omega) (by omega)
  rw [K_zero_of_le hp hq hlt.ne (by omega), sub_zero] at hsp
  rw [Qc_eq (by omega) (by omega), Qc_eq (by omega) (by omega), hsp,
    col_spike_v hp hq hr hp3 hlt hqr hrg hR hv1 hvq hvp] at key
  norm_num at key

/-- **Family B, `p = 3`.** `s ≢ ±(r - 1) (mod pqr)`. -/
theorem no_B3 (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) (hp3 : p = 3)
    (hR : r % (p * q) = p * q - 1)
    (hs : s % (p * q * r) = r - 1 ∨ s % (p * q * r) = p * q * r - (r - 1)) : False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hm := B.m'_ge
  have hr2 := hr.two_le
  have hg : (p - 1) * (q - 1) = 2 * (q - 1) := by rw [hp3]
  have hpr : p * r = 3 * r := by rw [hp3]
  have hpq : p * q = 3 * q := by rw [hp3]
  have hrle := Nat.mod_le r (p * q)
  have hrg : (p - 1) * (q - 1) < r := by omega
  have hD := pr_le_totient hp hq hr B.p3 hlt hqr
  have hm4 : p * r * 4 ≤ p * q * r := by
    rw [show p * q * r = p * r * q by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hφ : (p * q * r).totient + r ≤ p * q * r := by
    rw [totient_pqr hp hq hr hlt hqr]
    have h1 : (p - 1) * (q - 1) * (r - 1) ≤ p * q * (r - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1))
    have h2 : p * q * (r - 1) + p * q = p * q * r := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.pos]
    have h3 : (p - 1) * (q - 1) * (r - 1) + (r - 1) ≤ p * q * (r - 1) := by
      have h4 : ((p - 1) * (q - 1) + 1) * (r - 1) ≤ p * q * (r - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rwa [add_one_mul] at h4
    omega
  have hsm := Nat.div_add_mod s (p * q * r)
  have hsge : p * q * r - (r - 1) ≤ s := by
    rcases Nat.lt_or_ge s (p * q * r) with h | h
    · rw [Nat.mod_eq_of_lt h] at hs
      omega
    · omega
  have ha : ∀ j, j < p → (cyclotomic (p * q * r) ℤ).coeff j = 1 := fun j hj => B.apqr_small hj
  have key := row_of_flat B ht ht1 hflat (z := r - 1) (k := 2)
    (c := r + 1 - (p - 1) * (q - 1)) (by omega) (by omega) hs (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [sum_range_succ, sum_range_succ, sum_range_one, ha 0 (by omega), ha 1 (by omega),
    ha 2 (by omega), zero_mul, one_mul, one_mul, one_mul, one_mul,
    Qc_zero hm (by omega) (by omega), show 2 * (r - 1) = 2 * r - 2 by omega,
    Qc_eq (by omega) (by omega), Qc_eq (by omega) (by omega),
    col_B3_one hp hq hr hp3 hlt hqr hrg hR, col_B3_two hp hq hr hp3 hlt hqr hrg hR] at key
  norm_num at key

/-- **The family `t ≡ ±1 (mod pqrs)` has no flat member.** -/
theorem not_flat_five (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1 := fun hflat => by
  obtain ⟨hs1, -, -, -⟩ := of_flat_five_near B ht ht1 hflat
  obtain ⟨hR, hqp, h, v, hh, hv0, hvr, hs, hfam⟩ := of_flat_five_top B ht ht1 hflat
  have hp3 := B.p3
  have hp := B.hp
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have h2p : p + (p - 1) ≤ p * q := by
    have := Nat.mul_le_mul_left p B.hq.two_le
    omega
  have hbig : (p + (p - 1)) * r ≤ p * q * r := Nat.mul_le_mul_right r h2p
  rw [add_mul] at hbig
  have hps : p * r < s := by omega
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · have hp3' : p = 3 := by
      rcases Nat.lt_or_ge p 4 with h4 | h4
      · omega
      · have h4' : p = 4 := by omega
        rw [h4'] at hp
        exact absurd hp (by norm_num)
    rcases hfam with hB | ⟨h0, hv1, hvq, hvp⟩
    · rcases Nat.eq_zero_or_pos h with h0 | h0
      · subst h0
        rw [zero_mul, zero_add, hB] at hs
        exact no_B3 B ht ht1 hflat hp3' hR hs
      · -- `h = 1`: the class is a multiple of `3`
        have h1 : h = 1 := by omega
        subst h1
        have hrm := Nat.div_add_mod r (p * q)
        have hn1 : p * q ∣ r + 1 := ⟨r / (p * q) + 1, by rw [Nat.mul_succ]; omega⟩
        have hd1 : p ∣ 2 * (r + 1) :=
          Dvd.dvd.mul_left (dvd_trans (Dvd.intro q rfl) hn1) 2
        have hd3 : p ∣ 3 := hp3' ▸ dvd_rfl
        have hz : p ∣ 1 * r + v := by
          rw [show 1 * r + v = 2 * (r + 1) - 3 by omega]
          exact Nat.dvd_sub hd1 hd3
        have hpm : p ∣ p * q * r := Dvd.intro (q * r) (by ring)
        have hsd : p ∣ s % (p * q * r) := by
          rcases hs with hs | hs
          · rw [hs]; exact hz
          · rw [hs]; exact Nat.dvd_sub hpm hz
        have := (Nat.prime_dvd_prime_iff_eq hp B.hs).1 ((Nat.dvd_mod_iff hpm).1 hsd)
        have := B.pq; have := B.qr; have := B.rs
        omega
    · subst h0
      rw [zero_mul, zero_add] at hs
      exact no_C3 B ht ht1 hflat hp3' hR hps hv1 hvq hvp hs
  · rcases hfam with hB | ⟨h0, hv1, hvq, hvp⟩
    · have e : h * r + v = (h + 1) * r - 1 := by rw [add_one_mul]; omega
      rw [e] at hs
      exact no_B5 B ht ht1 hflat h5 hR hqp hps (j := h + 1) (by omega) (by omega) hs
    · subst h0
      rw [zero_mul, zero_add] at hs
      exact no_C5 B ht ht1 hflat h5 hR hqp hv1 hvq hvp hs

end Quinary.Column

namespace Quinary

open Column

/-- **Five primes, `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and every prime
`t ≡ ±1 (mod pqrs)`, the cyclotomic polynomial `Φ_pqrst` has a coefficient of absolute value
at least `2`. No condition on `q`, `r` or `s`. -/
theorem exists_coeff_two_of_pm_one {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hrs : r < s)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  have B : Base p q r s := ⟨hp, hq, hr, hs, hp3, hpq, hqr, hrs,
    not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs⟩
  have h := not_flat_five B ht ht1
  push Not at h
  obtain ⟨N, hN⟩ := h
  exact ⟨N, by omega⟩

end Quinary
