import Math.NumberTheory.Cyclotomic.Quinary.FlatParent
import Math.NumberTheory.Cyclotomic.Quinary.PairsShift

/-!
# A flat parent next to a height-two parent, without spacing (Theorem 4A.6h)

Setting of Theorems 4A.6c and 4A.6d: `3 ≤ p < q < r` primes, `q ≡ -1 (mod p)`,
`r ≡ ε = ±1 (mod pq)`, `m = pqr`, `D = φ(m)`, `E = m - D`, `w ≥ 2`, `w ≡ 1 (mod pq)`,
`φ(pq) w < r`, and primes `2DE < s < t`, one `≡ ±1` and the other `≡ ±1/w (mod m)`. The spacing
hypothesis of Theorem 4A.6d is dropped: the witness sits at the columns `p` and `E - p`, so the
corner inequality with all relation terms (`CornerShift.corner_flat_shift`) applies.

* `row_shift_pos` (`ε = 1`, row `k = pr - pw + 1`) and `row_shift_neg` (`ε = -1`, row
  `k = qr - pw + p - 1`): `a_m(k) = 0`, and the class `1` has `α = 1` at column `p` (the short sum
  `a_m(k+p) - a_m(k+p-1) = 0 - (-1)`, `short_sum_p`).
* `Base.beta_shift_pos`, `Base.beta_shift_neg`: the class `1/w` has `β = 2` at column `p`
  (formula (1) with `J = T` (`= p` resp. `q`), `I = 0`, `L = p`, `Base.coeff_col_p`).
* `not_flat_of_flat_row`: such a row excludes the pairs `(±1, ∓1/w)` with `Spacing D p s t`
  (the class of sign `+` at the low column `p`, the other at `E - p`; `|α + β| = 3`);
  `not_flat_of_flat_row_same`: equal signs when `t > ms` (reflection over the base `ms`).
* `not_flat_flat_shift` (**Theorem 4A.6h**), `not_flat_flat_primitive` (primitive relation
  with `d > p`).

Notes: notes/coordinated-proof/README.md, §4A.6.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-! ## Helpers -/

/-- Below `p` only `b_0 = 1` and `b_1 = -1` are nonzero: `Σ_{d<p} b_d f(d) = f(0) - f(1)`. -/
lemma sum_below_p (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (f : ℕ → ℤ) :
    ∑ d ∈ range p, (cyclotomic (p * q) ℤ).coeff d * f d = f 0 - f 1 := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  rw [← sum_range_add_sum_Ico _ (show 2 ≤ p by omega)]
  have hz : ∑ d ∈ Ico 2 p, (cyclotomic (p * q) ℤ).coeff d * f d = 0 := by
    refine sum_eq_zero fun d hd => ?_
    have hd' := mem_Ico.1 hd
    rw [coeff_lt_q hp hq hpq (by omega) (by omega),
      if_neg (Nat.not_dvd_of_pos_of_lt (by omega) hd'.2),
      if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
    ring
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [coeff_lt_q hp hq hpq le_rfl (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)),
      if_pos (by simp)]; ring
  rw [hz, add_zero, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ hn2, hb1]
  ring

/-- `F_p(x) = Ψ(x) - Ψ(x - 1)`. -/
lemma F_p_eq (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) p x = Ψ (p * q) x - Ψ (p * q) (x - 1) := by
  unfold HeightTwo.F
  rw [sum_below_p hp hq hp3 hpq (fun e => Ψ (p * q) (x - e))]
  simp

/-- `a_pqr(r(p-1) + c) = -(Ψ(r(p-1) + c) - Ψ(r(p-2) + c))` for `c < r` (class formula of
`Φ_{pq·r}`, only `b_0`, `b_1` below `p`). -/
lemma apqr_row_p (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) {c : ℕ} (hc : c < r) :
    (cyclotomic (p * q * r) ℤ).coeff (r * (p - 1) + c)
      = -(Ψ (p * q) (((r * (p - 1) + c : ℕ) : ZMod (p * q)))
          - Ψ (p * q) (((r * (p - 2) + c : ℕ) : ZMod (p * q)))) := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  rw [class_formula hn2 hr hdiv (p - 1) c hc, show p - 1 + 1 = p by omega]
  have hterm : ∀ j, (psi (p * q)).coeff ((r * (p - 1 - j) + c) % (p * q))
      = Ψ (p * q) (((r * (p - 1 - j) + c : ℕ) : ZMod (p * q))) := by
    intro j; unfold Ψ; rw [ZMod.val_natCast]
  simp only [hterm]
  rw [sum_below_p hp hq hp3 hpq (fun j => Ψ (p * q) (((r * (p - 1 - j) + c : ℕ) : ZMod (p * q)))),
    Nat.sub_zero, show p - 1 - 1 = p - 2 by omega]

/-- `a_pqr(r(q-1) + c) = -Σ_{j<q} b_j Ψ(r(q-1-j) + c)` for `c < r`. -/
lemma apqr_row_q (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) {c : ℕ} (hc : c < r) :
    (cyclotomic (p * q * r) ℤ).coeff (r * (q - 1) + c)
      = -∑ j ∈ range q, (cyclotomic (p * q) ℤ).coeff j
          * Ψ (p * q) (((r * (q - 1 - j) + c : ℕ) : ZMod (p * q))) := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  rw [class_formula hn2 hr hdiv (q - 1) c hc, Nat.sub_add_cancel hq.one_lt.le]
  have hterm : ∀ j, (psi (p * q)).coeff ((r * (q - 1 - j) + c) % (p * q))
      = Ψ (p * q) (((r * (q - 1 - j) + c : ℕ) : ZMod (p * q))) := by
    intro j; unfold Ψ; rw [ZMod.val_natCast]
  simp only [hterm]

/-- The short sum of the class `1` at column `p`:
`ψ_m(p) Σ_{n<p} ψ_m(n) a_m(k+p-n) = a_m(k+p) - a_m(k+p-1)` (as `ψ_m(n) = -b_n` below `r`). -/
lemma short_sum_p (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (k : ℕ) :
    (psi (p * q * r)).coeff p * ∑ n ∈ range p, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + p - n)
      = (cyclotomic (p * q * r) ℤ).coeff (k + p) - (cyclotomic (p * q * r) ℤ).coeff (k + p - 1) := by
  have hpsi : ∀ n ∈ range p, (psi (p * q * r)).coeff n * (cyclotomic (p * q * r) ℤ).coeff (k + p - n)
      = (cyclotomic (p * q) ℤ).coeff n * (-(cyclotomic (p * q * r) ℤ).coeff (k + p - n)) := by
    intro n hn
    rw [psi_pqr_lt_r hp hq hr hpq hqr (by have := mem_range.1 hn; omega)]; ring
  have hbp : (cyclotomic (p * q) ℤ).coeff p = 1 := by
    rw [coeff_lt_q hp hq hpq (by omega) hpq, if_pos (dvd_refl p),
      if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring
  rw [sum_congr rfl hpsi, sum_below_p hp hq hp3 hpq (fun n => -(cyclotomic (p * q * r) ℤ).coeff (k + p - n)),
    psi_pqr_lt_r hp hq hr hpq hqr (by omega), hbp, Nat.sub_zero]
  ring

/-! ## The rows -/

/-- **The row for `r ≡ 1`.** In row `k = pr - pw + 1`: `a_m(k) = 0`, and the class `1` has
`α = ψ_m(p) [X^{sk+p}] Φ_{ms} = 1` (short sum `a_m(k+p) - a_m(k+p-1) = 0 - (-1)`). -/
lemma row_shift_pos (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (hr1 : r % (p * q) = 1) (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hpw : p * w ≤ r)
    {k : ℕ} (hk : k + p * w = p * r + 1) :
    (cyclotomic (p * q * r) ℤ).coeff k = 0
    ∧ (psi (p * q * r)).coeff p * ∑ n ∈ range p, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + p - n) = 1 := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have h2p : 2 * p ≤ p * w := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hw
  obtain ⟨c, hc⟩ : ∃ c, c + p * w = r + 1 := ⟨r + 1 - p * w, by omega⟩
  have hrp : r * (p - 1) + r = p * r := by
    rw [mul_comm p r, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]
  have hkc : k = r * (p - 1) + c := by omega
  have hcZ : (c : ZMod (p * q)) = 2 - p := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hc
    push_cast at h; rw [hwn1, hr1'] at h; linear_combination h
  have cast1 : ∀ x y : ℕ, (x : ZMod (p * q)) = ((y : ℕ) : ZMod (p * q)) → y < p * q →
      Ψ (p * q) (x : ZMod (p * q)) = (if q ≤ y ∧ y < q + p then 1 else 0) - (if y < p then 1 else 0) := by
    intro x y hxy hy; rw [hxy, Psi_nat hp hq hpq hy]
  -- the three rows `k`, `k + p`, `k + p - 1`
  have ha0 : (cyclotomic (p * q * r) ℤ).coeff k = 0 := by
    rw [hkc, apqr_row_p hp hq hr hp3 hpq hqr (by omega),
      cast1 _ 1 (by push_cast [Nat.cast_sub hp.one_lt.le]; rw [hr1', hcZ]; ring) (by omega),
      cast1 _ 0 (by push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; rw [hr1', hcZ]; ring) (by omega)]
    simp only [if_neg (show ¬ (q ≤ 1 ∧ 1 < q + p) by omega), if_neg (show ¬ (q ≤ 0 ∧ 0 < q + p) by omega),
      if_pos (show 1 < p by omega), if_pos (show 0 < p by omega)]
    ring
  have ha1 : (cyclotomic (p * q * r) ℤ).coeff (k + p) = 0 := by
    rw [show k + p = r * (p - 1) + (c + p) by omega, apqr_row_p hp hq hr hp3 hpq hqr (by omega),
      cast1 _ (p + 1) (by push_cast [Nat.cast_sub hp.one_lt.le]; rw [hr1', hcZ]; ring) (by omega),
      cast1 _ p (by push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; rw [hr1', hcZ]; ring) (by omega)]
    simp only [if_neg (show ¬ (q ≤ p + 1 ∧ p + 1 < q + p) by omega),
      if_neg (show ¬ (q ≤ p ∧ p < q + p) by omega), if_neg (show ¬ (p + 1 < p) by omega),
      if_neg (show ¬ (p < p) by omega)]
    ring
  have ha2 : (cyclotomic (p * q * r) ℤ).coeff (k + p - 1) = -1 := by
    have e1 : ((r * (p - 1) + (c + p - 1) : ℕ) : ZMod (p * q)) = ((p : ℕ) : ZMod (p * q)) := by
      push_cast [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (show 1 ≤ c + p by omega)]
      rw [hr1', hcZ]; ring
    have e2 : ((r * (p - 2) + (c + p - 1) : ℕ) : ZMod (p * q)) = ((p - 1 : ℕ) : ZMod (p * q)) := by
      push_cast [Nat.cast_sub (show 2 ≤ p by omega), Nat.cast_sub (show 1 ≤ c + p by omega),
        Nat.cast_sub hp.one_lt.le]
      rw [hr1', hcZ]; ring
    rw [show k + p - 1 = r * (p - 1) + (c + p - 1) by omega, apqr_row_p hp hq hr hp3 hpq hqr (by omega),
      cast1 _ p e1 (by omega), cast1 _ (p - 1) e2 (by omega)]
    simp only [if_neg (show ¬ (q ≤ p ∧ p < q + p) by omega),
      if_neg (show ¬ (q ≤ p - 1 ∧ p - 1 < q + p) by omega), if_neg (show ¬ (p < p) by omega),
      if_pos (show p - 1 < p by omega)]
    ring
  refine ⟨ha0, ?_⟩
  rw [short_sum_p hp hq hr hp3 hpq hqr, ha1, ha2]
  ring

/-- **The row for `r ≡ -1`.** For `q ≡ -1 (mod p)`, in row `k = qr - pw + p - 1`: `a_m(k) = 0`,
and the class `1` has `α = 1` at column `p` (`a_m(k+p) = B(q-p) - B(q-1) = 0`,
`a_m(k+p-1) = -(B(q+1-p) - B(q-1)) = -1`). -/
lemma row_shift_neg (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (hq1 : q % p = p - 1) (hr1 : r % (p * q) = p * q - 1) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hpw : p * w ≤ r) {k : ℕ} (hk : k + p * w + 1 = q * r + p) :
    (cyclotomic (p * q * r) ℤ).coeff k = 0
    ∧ (psi (p * q * r)).coeff p * ∑ n ∈ range p, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + p - n) = 1 := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have : NeZero (p * q) := ⟨by omega⟩
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; omega)
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have h2p : 2 * p ≤ p * w := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hw
  obtain ⟨c, hc⟩ : ∃ c, c + p * w + 1 = r + p := ⟨r + p - 1 - p * w, by omega⟩
  have hrq : r * (q - 1) + r = q * r := by
    rw [mul_comm q r, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.one_lt.le]
  have hkc : k = r * (q - 1) + c := by omega
  have hcZ : (c : ZMod (p * q)) = -2 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hc
    push_cast at h; rw [hwn1, hr1'] at h; linear_combination h
  have hBq1 : Bv p q (q - 1) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ 2 := by
      have := Nat.dvd_sub hq1p h; rwa [show q + 1 - (q - 1) = 2 by omega] at this
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  have hBqp : Bv p q (q - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ q := by
      have := dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpq.le] at this
    exact (by omega : p ≠ q) ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)
  have hBqp1 : Bv p q (q + 1 - p) = 1 := by
    rw [B_lt_q hp (by omega), if_pos (Nat.dvd_sub hq1p (dvd_refl p))]
  -- row `k`
  have ha0 : (cyclotomic (p * q * r) ℤ).coeff k = 0 := by
    rw [hkc, apqr_row_q hp hq hr hpq hqr (by omega), neg_eq_zero]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.1 hj
    have e : ((r * (q - 1 - j) + c : ℕ) : ZMod (p * q)) = ((p * q + j - (q + 1) : ℕ) : ZMod (p * q)) := by
      push_cast [Nat.cast_sub (show j ≤ q - 1 by omega), Nat.cast_sub hq.one_lt.le,
        Nat.cast_sub (show q + 1 ≤ p * q + j by omega)]
      rw [hr1', hcZ]
      linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    rw [e, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
  -- row `k + p`
  have ha1 : (cyclotomic (p * q * r) ℤ).coeff (k + p) = 0 := by
    rw [show k + p = r * (q - 1) + (c + p) by omega, apqr_row_q hp hq hr hpq hqr (by omega),
      sum_step hp hq hpq (N0 := q - p + 1) (N := q) (by omega) (by omega) (by omega)]
    · rw [show q - p + 1 - 1 = q - p by omega, hBqp, hBq1]; ring
    · intro j hj
      have e : ((r * (q - 1 - j) + (c + p) : ℕ) : ZMod (p * q))
          = ((p * q + j + p - (q + 1) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub (show j ≤ q - 1 by omega), Nat.cast_sub hq.one_lt.le,
          Nat.cast_sub (show q + 1 ≤ p * q + j + p by omega)]
        rw [hr1', hcZ]
        linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
      rw [e, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · intro j hj1 hj2
      have e : ((r * (q - 1 - j) + (c + p) : ℕ) : ZMod (p * q))
          = ((j - (q - p + 1) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub (show j ≤ q - 1 by omega), Nat.cast_sub hq.one_lt.le,
          Nat.cast_sub hj1, Nat.cast_sub hpq.le]
        rw [hr1', hcZ]; ring
      rw [e, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]; ring
  -- row `k + p - 1`
  have ha2 : (cyclotomic (p * q * r) ℤ).coeff (k + p - 1) = -1 := by
    rw [show k + p - 1 = r * (q - 1) + (c + p - 1) by omega, apqr_row_q hp hq hr hpq hqr (by omega),
      sum_step hp hq hpq (N0 := q - p + 2) (N := q) (by omega) (by omega) (by omega)]
    · rw [show q - p + 2 - 1 = q + 1 - p by omega, hBqp1, hBq1]; ring
    · intro j hj
      have e : ((r * (q - 1 - j) + (c + p - 1) : ℕ) : ZMod (p * q))
          = ((p * q + j + p - (q + 2) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub (show j ≤ q - 1 by omega), Nat.cast_sub hq.one_lt.le,
          Nat.cast_sub (show 1 ≤ c + p by omega), Nat.cast_sub (show q + 2 ≤ p * q + j + p by omega)]
        rw [hr1', hcZ]
        linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
      rw [e, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · intro j hj1 hj2
      have e : ((r * (q - 1 - j) + (c + p - 1) : ℕ) : ZMod (p * q))
          = ((j - (q - p + 2) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub (show j ≤ q - 1 by omega), Nat.cast_sub hq.one_lt.le,
          Nat.cast_sub (show 1 ≤ c + p by omega), Nat.cast_sub hj1, Nat.cast_sub hpq.le]
        rw [hr1', hcZ]; ring
      rw [e, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]; ring
  refine ⟨ha0, ?_⟩
  rw [short_sum_p hp hq hr hp3 hpq hqr, ha1, ha2]
  ring

/-! ## The class `1/w` at column `p`: `β = 2` -/

/-- Formula (1) in row `k` with `k + w p = T r + B`, `B < w`, at column `p`: `J = T`, `I = 0`,
`L = p`, so `[X^{sk+p}] Φ_ms = F_T(T) F_1(B) - Ψ(0) G_{T,p}(B + ρ)`. -/
lemma Base.coeff_col_p (H : Base p q r s w) {k T B : ℕ} (hT : T + 1 ≤ p * q) (hBw : B < w)
    (hkT : k + w * p = T * r + B) (hpT : p * w ≤ T * r) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * k + p)
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) T ((T : ℕ) : ZMod (p * q))
          * Ψ (p * q) ((B : ℕ) : ZMod (p * q))
        - Ψ (p * q) 0 * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) T p
            (((B : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs; have hp3 := H.hp3
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw
  have hw := H.hw; have hms := H.hms
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hgp : p * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by
    have := odd_lt_aux hp hq hp3 hpq; omega)
  have hTm : T * r + r ≤ p * q * r := by
    have := Nat.mul_le_mul_right r hT; rw [add_mul, one_mul] at this; exact this
  have hkT' : k + p * w = T * r + B := by rw [mul_comm p w]; exact hkT
  have hYw : w ≤ p * w := Nat.le_mul_of_pos_left w hp.pos
  have hNs : (s * k + p) / s = k := by
    rw [Nat.mul_add_div hs.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hcV := H.coeff_eq_V (s * k + p) (by rw [hNs]; omega)
  have hws : (w : ZMod (p * q * r)) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    linear_combination h
  have hwN : w * (s * k + p) % (p * q * r) = T * r + B := by
    have : ((w * (s * k + p) : ℕ) : ZMod (p * q * r)) = ((T * r + B : ℕ) : ZMod (p * q * r)) := by
      rw [← hkT', mul_comm p w]
      push_cast
      linear_combination (k : ZMod (p * q * r)) * hws
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : T * r + B < p * q * r)] at this
    exact this
  have hBmod : (T * r + B) % r = B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTdiv : (T * r + B) / r = T := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hNs, hwN, hBmod, hTdiv] at hcV
  have hBk : B ≤ k + (p * q).totient * w := by omega
  rw [HeightTwo.V_formula _ _ _ _ (by omega) hgw (by
      have : (T + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r hT
      rw [add_mul, one_mul] at this; omega) (F_cyclic hp hq) hBk] at hcV
  have hJ : (k + (p * q).totient * w - B) / r = T := by
    rw [show k + (p * q).totient * w - B = ((p * q).totient * w - p * w) + T * r by
        rw [mul_comm w p] at hkT; omega,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hIc : min ((p * q).totient + 1) (B / w + 1) = 1 := by
    rw [Nat.div_eq_of_lt hBw]; omega
  have hLc : (T * r + B - k + w - 1) / w = p := by
    rw [show T * r + B - k + w - 1 = (w - 1) + p * w by rw [mul_comm w p] at hkT; omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hJ, hIc, hLc, if_neg (by omega), sub_self, F_one hp hq] at hcV
  exact hcV

/-- `ψ_m(p) = -1`. -/
lemma psi_pqr_p (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) : (psi (p * q * r)).coeff p = -1 := by
  rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), coeff_lt_q hp hq hpq (by omega) hpq,
    if_pos (dvd_refl p), if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring

/-- **`β = 2` for `r ≡ 1`**, row `k = pr - pw + 1`, column `p`: formula (1) with `J = T = p`,
`B = 1`: `V = F_p(p) Ψ(1) - Ψ(0) G_{p,p}(2) = 1·(-1) - (-1)(-1) = -2`. -/
theorem Base.beta_shift_pos (H : Base p q r s w) (hr1 : r % (p * q) = 1) {k : ℕ}
    (hk : k + p * w = p * r + 1) :
    (psi (p * q * r)).coeff p * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + p) = 2 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hwr : w < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  rw [H.coeff_col_p (T := p) (B := 1) (by nlinarith) (by omega) (by rw [mul_comm w p]; omega)
    (Nat.mul_le_mul_left p hwr.le), psi_pqr_p hp hq hr hp3 hpq hqr]
  have hPsi : ∀ y : ℕ, y < p * q → Ψ (p * q) ((y : ℕ) : ZMod (p * q))
      = (if q ≤ y ∧ y < q + p then 1 else 0) - (if y < p then 1 else 0) :=
    fun y hy => Psi_nat hp hq hpq hy
  have hpm1 : ((p : ℕ) : ZMod (p * q)) - 1 = ((p - 1 : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hFp : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) p ((p : ℕ) : ZMod (p * q)) = 1 := by
    rw [F_p_eq hp hq hp3 hpq, hpm1, hPsi p (by omega), hPsi (p - 1) (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
  have hFp1 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) p ((p + 1 : ℕ) : ZMod (p * q)) = 0 := by
    rw [F_p_eq hp hq hp3 hpq, show ((p + 1 : ℕ) : ZMod (p * q)) - 1 = ((p : ℕ) : ZMod (p * q)) by
      push_cast; ring, hPsi (p + 1) (by omega), hPsi p (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) p p
      (((1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))) = -1 := by
    unfold HeightTwo.G
    rw [sum_below_p hp hq hp3 hpq (fun d => HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) p
      (((1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) + (r : ZMod (p * q)) * ((p - 1 - d : ℕ) : ZMod (p * q))))]
    rw [hr1', show (((1 : ℕ) : ZMod (p * q)) + 1 + 1 * ((p - 1 - 0 : ℕ) : ZMod (p * q)))
        = ((p + 1 : ℕ) : ZMod (p * q)) by
          rw [Nat.sub_zero]; push_cast [Nat.cast_sub hp.one_lt.le]; ring,
      show (((1 : ℕ) : ZMod (p * q)) + 1 + 1 * ((p - 1 - 1 : ℕ) : ZMod (p * q)))
        = ((p : ℕ) : ZMod (p * q)) by
          rw [show p - 1 - 1 = p - 2 by omega]; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; ring,
      hFp1, hFp]; ring
  have h1 : Ψ (p * q) ((1 : ℕ) : ZMod (p * q)) = -1 := by
    rw [hPsi 1 (by omega), if_neg (by omega), if_pos (by omega)]; ring
  have h0 : Ψ (p * q) 0 = -1 := by
    rw [← Nat.cast_zero (R := ZMod (p * q)), hPsi 0 (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  rw [hFp, h1, h0, hG]; ring

/-- **`β = 2` for `r ≡ -1`**, row `k = qr - pw + p - 1`, column `p`: formula (1) with
`J = T = q`, `B = p - 1`: `V = F_q(q) Ψ(p-1) - Ψ(0) G_{q,p}(p-2) = 1·(-1) - (-1)(-1) = -2`. -/
theorem Base.beta_shift_neg (H : Base p q r s w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) {k : ℕ} (hk : k + p * w + 1 = q * r + p) :
    (psi (p * q * r)).coeff p * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + p) = 2 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; omega)
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hwr : w < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hpw : p * w ≤ q * r := le_trans (Nat.mul_le_mul_right w hpq.le) (Nat.mul_le_mul_left q hwr.le)
  rw [H.coeff_col_p (T := q) (B := p - 1) (by nlinarith) (by omega) (by rw [mul_comm w p]; omega)
    hpw,
    psi_pqr_p hp hq hr hp3 hpq hqr]
  have hPsi : ∀ y : ℕ, y < p * q → Ψ (p * q) ((y : ℕ) : ZMod (p * q))
      = (if q ≤ y ∧ y < q + p then 1 else 0) - (if y < p then 1 else 0) :=
    fun y hy => Psi_nat hp hq hpq hy
  have hBq1 : Bv p q (q - 1) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ 2 := by
      have := Nat.dvd_sub hq1p h; rwa [show q + 1 - (q - 1) = 2 by omega] at this
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  have hBqp : Bv p q (q - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ q := by
      have := dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpq.le] at this
    exact (by omega : p ≠ q) ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)
  have hBqp1 : Bv p q (q + 1 - p) = 1 := by
    rw [B_lt_q hp (by omega), if_pos (Nat.dvd_sub hq1p (dvd_refl p))]
  have hBq : Bv p q q = 1 := Bv_eq_one_iff.2 ⟨1, by omega, by omega, by simp⟩
  -- `F_q(q) = 1`
  have hFq1 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 1) ((q : ℕ) : ZMod (p * q))
      = 0 := by
    rw [F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega), Nat.add_sub_cancel,
      Tz_nat le_rfl, Nat.div_self hq.pos, if_neg (by omega), if_neg (by omega), Nat.sub_self,
      Ez_out (Or.inl (Nat.zero_le _)), Ez_out (Or.inl le_rfl)]
    ring
  have hbq : (cyclotomic (p * q) ℤ).coeff q = 1 := by
    rw [coeff_pq_B hp hq (by omega) (by omega), if_pos (by omega), hBq, hBq1]; ring
  have h0 : Ψ (p * q) 0 = -1 := by
    rw [← Nat.cast_zero (R := ZMod (p * q)), hPsi 0 (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  have hFq : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) q ((q : ℕ) : ZMod (p * q)) = 1 := by
    have h := hFq1
    unfold HeightTwo.F at h ⊢
    rw [sum_range_succ, hbq, sub_self, h0] at h
    linarith
  have hB : Ψ (p * q) ((p - 1 : ℕ) : ZMod (p * q)) = -1 := by
    rw [hPsi (p - 1) (by omega), if_neg (by omega), if_pos (by omega)]; ring
  -- `G_{q,p}(p - 2) = -1`
  have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) q p
      (((p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))) = -1 := by
    unfold HeightTwo.G
    simp only [F_p_eq hp hq hp3 hpq, mul_sub, sum_sub_distrib]
    rw [sum_step hp hq hpq (N0 := q - p + 1) (N := q) (by omega) (by omega) (by omega),
      sum_step hp hq hpq (N0 := q - p + 2) (N := q) (by omega) (by omega) (by omega)]
    · rw [show q - p + 1 - 1 = q - p by omega, show q - p + 2 - 1 = q + 1 - p by omega, hBqp, hBq1,
        hBqp1]; ring
    · intro d hd
      have e : ((p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) + (r : ZMod (p * q))
          * ((q - 1 - d : ℕ) : ZMod (p * q)) - 1 = ((p * q + d + p - (q + 2) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (show d ≤ q - 1 by omega),
          Nat.cast_sub hq.one_lt.le, Nat.cast_sub (show q + 2 ≤ p * q + d + p by omega)]
        rw [hr1']
        linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
      rw [e, hPsi _ (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · intro d hd1 hd2
      have e : ((p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) + (r : ZMod (p * q))
          * ((q - 1 - d : ℕ) : ZMod (p * q)) - 1 = ((d - (q - p + 2) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (show d ≤ q - 1 by omega),
          Nat.cast_sub hq.one_lt.le, Nat.cast_sub hd1, Nat.cast_sub hpq.le]
        rw [hr1']; ring
      rw [e, hPsi _ (by omega), if_neg (by omega), if_pos (by omega)]; ring
    · intro d hd
      have e : ((p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) + (r : ZMod (p * q))
          * ((q - 1 - d : ℕ) : ZMod (p * q)) = ((p * q + d + p - (q + 1) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (show d ≤ q - 1 by omega),
          Nat.cast_sub hq.one_lt.le, Nat.cast_sub (show q + 1 ≤ p * q + d + p by omega)]
        rw [hr1']
        linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
      rw [e, hPsi _ (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · intro d hd1 hd2
      have e : ((p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) + (r : ZMod (p * q))
          * ((q - 1 - d : ℕ) : ZMod (p * q)) = ((d - (q - p + 1) : ℕ) : ZMod (p * q)) := by
        push_cast [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (show d ≤ q - 1 by omega),
          Nat.cast_sub hq.one_lt.le, Nat.cast_sub hd1, Nat.cast_sub hpq.le]
        rw [hr1']; ring
      rw [e, hPsi _ (by omega), if_neg (by omega), if_pos (by omega)]; ring
  rw [hFq, hB, h0, hG]; ring

/-! ## The corner without spacing -/

/-- `α = 1`, `β = 2`, `a(k) = 0` contradict the corner inequality: `|α + β| = 3`. -/
lemma not_corner_flat {a b P Q K : ℤ} (ha : a * a = 1) (hb : b * b = 1) (hα : a * P = 1)
    (hβ : b * Q = 2) (hK : K = 0) : ¬ |b * P + a * Q + K * a * b| ≤ 2 := by
  intro h2
  have hX : a * b * (b * P + a * Q + K * a * b) = 3 := by
    rw [hK]; linear_combination (b * b) * hα + (a * a) * hβ + hb + 2 * ha
  have hab : |a * b| = 1 := by
    have : (a * b) * (a * b) = 1 := by linear_combination (b * b) * ha + hb
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> rw [h] <;> norm_num
  have h3 := congrArg abs hX
  rw [abs_mul, hab, one_mul] at h3
  norm_num at h3
  linarith

section values

variable {k i0 u : ℕ}

/-- The class `1` at column `i₀` takes the short-sum value. -/
lemma val_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime) (hmu : p * q * r < u)
    (h1 : u % (p * q * r) = 1) (hi1 : 1 ≤ i0) (him : i0 ≤ p * q * r) {v : ℤ}
    (hone : (psi (p * q * r)).coeff i0 * ∑ n ∈ range i0, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + i0 - n) = v) :
    (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * u) ℤ).coeff (u * k + i0) = v := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hdiv : ¬ u ∣ p * q * r := fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  rw [coeff_mod_one hm2 hu hdiv h1 k i0 (by omega) (by omega) him, hone]

/-- The class `-1` at column `E - i₀` takes the same value (Kaplan's reflection). -/
lemma val_neg_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime)
    (hmu : p * q * r < u) (h1 : u % (p * q * r) = p * q * r - 1) (hi1 : 1 ≤ i0)
    (hiE : i0 ≤ (psi (p * q * r)).natDegree) {v : ℤ}
    (hone : (psi (p * q * r)).coeff i0 * ∑ n ∈ range i0, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + i0 - n) = v) :
    (psi (p * q * r)).coeff ((psi (p * q * r)).natDegree - i0)
      * (cyclotomic (p * q * r * u) ℤ).coeff (u * k + ((psi (p * q * r)).natDegree - i0)) = v := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hdiv : ¬ u ∣ p * q * r := fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  rw [coeff_mod_neg_one hm2 hu hdiv h1 k i0 (by omega) hiE, psi_coeff_symm hm2 hiE, ← hone]
  ring

/-- The class `-1/w` at column `E - i₀` takes the value of the class `1/w` at `i₀`. -/
lemma val_w_neg (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hmu : p * q * r < u) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (h : (u * w) % (p * q * r) = p * q * r - 1) (hiE : i0 ≤ (psi (p * q * r)).natDegree) {v : ℤ}
    (hrow : ∀ s, Base p q r s w →
        (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i0) = v) :
    (psi (p * q * r)).coeff ((psi (p * q * r)).natDegree - i0)
      * (cyclotomic (p * q * r * u) ℤ).coeff (u * k + ((psi (p * q * r)).natDegree - i0)) = v := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hφ := Nat.totient_pos.2 hm0
  obtain ⟨s', B', hsum⟩ := exists_neg_prime hp hq hr hu hp3 hpq hqr hmu hw hwn hgw h
  set E := (psi (p * q * r)).natDegree
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hrefl := KaplanReflect.coeff_reflect hm2 B'.hs hu (hdiv B'.hms) (hdiv hmu) hsum k
    (c := i0) (c' := E - i0) (by have := B'.hms; omega) (by omega)
    (by rw [show i0 + (E - i0) = E by omega, Nat.mod_eq_of_lt (by omega)])
  rw [psi_coeff_symm hm2 hiE, hrefl, ← hrow s' B']
  ring

end values

/-- **A flat parent next to a height-two parent, opposite signs, without spacing.** Let a row
`k` have `a_m(k) = 0`, `α = 1` in the class `1` at a column `1 ≤ i₀ ≤ q` (the short sum), and
`β = 2` in every class `1/w` at the same column. If `2DE < s < t`, one of `s, t` is `≡ ±1` and
the other in a class `∓1/w`, and there is no relation `|d t - c s| ≤ D` with `1 ≤ d ≤ i₀`, then
`Φ_{pqrst}` is not flat. -/
theorem not_flat_of_flat_row {t k i0 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hi1 : 1 ≤ i0) (hiq : i0 ≤ q)
    (ha : (cyclotomic (p * q * r) ℤ).coeff k = 0)
    (hone : (psi (p * q * r)).coeff i0 * ∑ n ∈ range i0, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + i0 - n) = 1)
    (hrow : ∀ s, Base p q r s w →
        (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i0) = 2)
    (hsign : (s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
      ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = 1))
    (hsp : Corner.Spacing (p * q * r).totient i0 s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hDE : (psi (p * q * r)).natDegree = p * q * r - (p * q * r).totient := by omega
  set E := p * q * r - (p * q * r).totient with hEdef
  have hiE : i0 ≤ E := by omega
  have hiE' : i0 ≤ (psi (p * q * r)).natDegree := by omega
  have hmt : p * q * r < t := by omega
  -- `ψ(i₀)² = ψ(E - i₀)² = 1`
  have hψ : (psi (p * q * r)).coeff i0 * (psi (p * q * r)).coeff i0 = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, (psi (p * q * r)).coeff i0 * x = 1 := ⟨_, hone⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hx with h | h <;> rw [h] <;> norm_num
  have hψ' : (psi (p * q * r)).coeff (E - i0) * (psi (p * q * r)).coeff (E - i0) = 1 := by
    rw [← hDE, psi_coeff_symm hm2 hiE']; linear_combination hψ
  have corner := fun i j hi hj hcol =>
    (CornerShift.corner_flat_shift hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hsp hflat k i j hi hj
      hcol).2
  rcases hsign with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · have hα := val_one hp hq hr hs hms h1 hi1 (by omega) hone
    have hβ := val_w_neg hp hq hr ht hp3 hpq hqr hmt hw hwn hgw h1' hiE' hrow
    rw [hDE] at hβ
    exact not_corner_flat hψ hψ' hα hβ ha (corner i0 (E - i0) hiE (by omega)
      (Or.inl ⟨le_rfl, by omega⟩))
  · have hα := val_neg_one hp hq hr hs hms h1 hi1 hiE' hone
    rw [hDE] at hα
    have hβ := hrow t (Base.mk hp hq hr ht hp3 hpq hqr hmt hw hwn hgw h1')
    exact not_corner_flat hψ' hψ hα hβ ha (corner (E - i0) i0 (by omega) hiE
      (Or.inr ⟨le_rfl, by omega⟩))
  · have hβ := hrow s (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1)
    have hα := val_neg_one hp hq hr ht hmt h1' hi1 hiE' hone
    rw [hDE] at hα
    have h := corner i0 (E - i0) hiE (by omega) (Or.inl ⟨le_rfl, by omega⟩)
    refine not_corner_flat hψ' hψ hα hβ ha ?_
    rw [show (cyclotomic (p * q * r) ℤ).coeff k * (psi (p * q * r)).coeff (E - i0)
        * (psi (p * q * r)).coeff i0 = (cyclotomic (p * q * r) ℤ).coeff k
        * (psi (p * q * r)).coeff i0 * (psi (p * q * r)).coeff (E - i0) by ring]
    rwa [add_comm ((psi (p * q * r)).coeff i0 * _)]
  · have hβ := val_w_neg hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1 hiE' hrow
    rw [hDE] at hβ
    have hα := val_one hp hq hr ht hmt h1' hi1 (by omega) hone
    have h := corner (E - i0) i0 (by omega) hiE (Or.inr ⟨le_rfl, by omega⟩)
    refine not_corner_flat hψ hψ' hα hβ ha ?_
    rw [show (cyclotomic (p * q * r) ℤ).coeff k * (psi (p * q * r)).coeff i0
        * (psi (p * q * r)).coeff (E - i0) = (cyclotomic (p * q * r) ℤ).coeff k
        * (psi (p * q * r)).coeff (E - i0) * (psi (p * q * r)).coeff i0 by ring]
    rwa [add_comm ((psi (p * q * r)).coeff (E - i0) * _)]

/-- **Equal signs, `t > ms`.** Kaplan's reflection over the base `ms` turns `t` into a prime
`t' ≡ -t (mod ms)` of the opposite sign with the same relations. -/
theorem not_flat_of_flat_row_same {t k i0 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hmst : p * q * r * s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hi1 : 1 ≤ i0) (hiq : i0 ≤ q)
    (ha : (cyclotomic (p * q * r) ℤ).coeff k = 0)
    (hone : (psi (p * q * r)).coeff i0 * ∑ n ∈ range i0, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + i0 - n) = 1)
    (hrow : ∀ s, Base p q r s w →
        (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i0) = 2)
    (hsign : (s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = 1)
      ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = p * q * r - 1))
    (hsp : Corner.Spacing (p * q * r).totient i0 s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  set m := p * q * r with hm
  have hm0 : 0 < m := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ m := two_le_mul3 hp hq hr
  have hms0 : 0 < m * s := Nat.mul_pos hm0 hs.pos
  have hms2 : 2 ≤ m * s := by nlinarith [hs.two_le]
  have hcop : Nat.Coprime t (m * s) := (Nat.Prime.coprime_iff_not_dvd ht).2
    (fun h => absurd (Nat.le_of_dvd hms0 h) (by omega))
  have hcopZ : IsCoprime (-(t : ℤ)) ((m * s : ℕ) : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).neg_left
  obtain ⟨t', ht'm, ht', hmodZ⟩ := Nat.forall_exists_prime_gt_and_zmodEq (m * s)
    (by omega : m * s ≠ 0) hcopZ
  have hdvd : ((m * s : ℕ) : ℤ) ∣ (t : ℤ) + t' := by
    have h := Int.ModEq.dvd hmodZ.symm
    rw [sub_neg_eq_add, add_comm] at h
    exact h
  have hsum : (t' + t) % (m * s) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have : ((m * s : ℕ) : ℤ) ∣ ((t' + t : ℕ) : ℤ) := by push_cast; rwa [add_comm]
    exact_mod_cast this
  have hxy : (t' : ZMod m) = -(t : ZMod m) := by
    have hm' : (m : ℤ) ∣ (t : ℤ) + t' := dvd_trans ⟨s, by push_cast; ring⟩ hdvd
    have : ((t + t' : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 hm'
    push_cast at this
    linear_combination this
  have hsp' : Corner.Spacing m.totient i0 s t' :=
    CornerShift.spacing_neg hsp (dvd_trans ⟨m, by push_cast; ring⟩ hdvd)
  have hflip := class_flip (w := w) hm2 hxy
  have hflip1 := class_flip (w := 1) hm2 hxy
  simp only [mul_one] at hflip1
  have hsign' : (s % m = 1 ∧ (t' * w) % m = m - 1) ∨ (s % m = m - 1 ∧ (t' * w) % m = 1)
      ∨ ((s * w) % m = 1 ∧ t' % m = m - 1) ∨ ((s * w) % m = m - 1 ∧ t' % m = 1) := by
    rcases hsign with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · exact Or.inl ⟨h1, hflip.1 h1'⟩
    · exact Or.inr (Or.inl ⟨h1, hflip.2 h1'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hflip1.1 h1'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hflip1.2 h1'⟩))
  have hnot := not_flat_of_flat_row hp hq hr hs ht' hp3 hpq hqr hw hwn hgw hms (by nlinarith) h2
    hi1 hiq ha hone hrow hsign' hsp'
  push_neg at hnot
  obtain ⟨N, hN⟩ := hnot
  have hdiv : ∀ {x : ℕ}, m * s < x → ¬ x ∣ m * s := fun hxm h =>
    absurd (Nat.le_of_dvd hms0 h) (Nat.not_le.2 hxm)
  obtain ⟨N', hN'⟩ := KaplanReflect.not_flat_reflect hms2 ht' ht (hdiv ht'm) (hdiv hmst) hsum
    ht'm hmst ⟨N, by
      have : (1 : ℤ) < |(cyclotomic (m * s * t') ℤ).coeff N| := hN
      omega⟩
  have := hflat N'
  omega

/-! ## Theorem 4A.6h -/

/-- The witness row: `k = pr - pw + 1` (`ε = 1`) or `k = qr - pw + p - 1` (`ε = -1`), column `p`. -/
lemma row_flat_shift (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r) :
    ∃ k, (cyclotomic (p * q * r) ℤ).coeff k = 0
      ∧ (psi (p * q * r)).coeff p * ∑ n ∈ range p, (psi (p * q * r)).coeff n
          * (cyclotomic (p * q * r) ℤ).coeff (k + p - n) = 1
      ∧ ∀ s, Base p q r s w →
          (psi (p * q * r)).coeff p * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + p) = 2 := by
  have hg := totient_pq hp hq (by omega)
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have hpw : p * w ≤ r := by
    have : p * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by
      have : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
      omega)
    omega
  rcases hr1 with h | h
  · obtain ⟨k, hk⟩ : ∃ k, k + p * w = p * r + 1 :=
      ⟨p * r + 1 - p * w, by have : p * w ≤ p * r := le_trans hpw (Nat.le_mul_of_pos_left r hp.pos); omega⟩
    obtain ⟨h0, h1⟩ := row_shift_pos hp hq hr hp3 hpq hqr h hw hwn hpw hk
    exact ⟨k, h0, h1, fun s H => H.beta_shift_pos h hk⟩
  · obtain ⟨k, hk⟩ : ∃ k, k + p * w + 1 = q * r + p :=
      ⟨q * r + p - 1 - p * w, by
        have : p * w ≤ q * r := le_trans hpw (Nat.le_mul_of_pos_left r hq.pos); omega⟩
    obtain ⟨h0, h1⟩ := row_shift_neg hp hq hr hp3 hpq hqr hq1 h hw hwn hpw hk
    exact ⟨k, h0, h1, fun s H => H.beta_shift_neg hq1 h hk⟩

/-- **Theorem 4A.6h (a flat parent next to a height-two parent, without spacing).** Let
`3 ≤ p < q < r` be primes with `q ≡ -1 (mod p)` and `r ≡ ±1 (mod pq)`; `w ≥ 2`,
`w ≡ 1 (mod pq)`, `φ(pq) w < r`; and primes `2DE < s < t` (`m = pqr`, `D = φ(m)`,
`E = m - D`), one `≡ ±1 (mod m)` and the other in a class `∓1/w` (opposite signs), or the same
with equal signs and `t > ms`. If there is no relation `|d t - c s| ≤ D` with `1 ≤ d ≤ p`, then
`Φ_mst` is not flat. -/
theorem not_flat_flat_shift {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
      ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = 1)
      ∨ (p * q * r * s < t ∧ ((s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = 1)
        ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
        ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = 1)
        ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = p * q * r - 1))))
    (hsp : Corner.Spacing (p * q * r).totient p s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, ha, hone, hrow⟩ := row_flat_shift hp hq hr hp3 hpq hqr hq1 hr1 hw hwn hgw
  rcases hsign with h | h | h | h | ⟨hmst, h⟩
  · exact not_flat_of_flat_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hms hst h2 (by omega)
      hpq.le ha hone hrow (Or.inl h) hsp
  · exact not_flat_of_flat_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hms hst h2 (by omega)
      hpq.le ha hone hrow (Or.inr (Or.inl h)) hsp
  · exact not_flat_of_flat_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hms hst h2 (by omega)
      hpq.le ha hone hrow (Or.inr (Or.inr (Or.inl h))) hsp
  · exact not_flat_of_flat_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hms hst h2 (by omega)
      hpq.le ha hone hrow (Or.inr (Or.inr (Or.inr h))) hsp
  · exact not_flat_of_flat_row_same hp hq hr hs ht hp3 hpq hqr hw hwn hgw hms hmst h2 (by omega)
      hpq.le ha hone hrow h hsp

/-- **Theorem 4A.6h, primitive form.** The same when the primitive relation `l s - d t = δ`
(`gcd(l, d) = 1`, `d ≤ E`, `|δ| ≤ D`) has `d > p`. -/
theorem not_flat_flat_primitive {t : ℕ} {l d δ : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
      ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = 1)
      ∨ (p * q * r * s < t ∧ ((s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = 1)
        ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
        ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = 1)
        ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = p * q * r - 1))))
    (hrel : l * s - d * t = δ) (hcop : IsCoprime l d) (hd : (p : ℤ) < d)
    (hdE : d ≤ (p * q * r - (p * q * r).totient : ℕ)) (hδ : |δ| ≤ (p * q * r).totient) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hD := psi_natDegree (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  exact not_flat_flat_shift hp hq hr hs ht hp3 hpq hqr hq1 hr1 hw hwn hgw hms hst h2 hsign
    (CornerShift.spacing_of_primitive h2 (by omega) hrel hcop (by push_cast; omega) hdE hδ)

end Quinary.Window
