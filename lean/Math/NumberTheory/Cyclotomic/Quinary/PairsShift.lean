import Math.NumberTheory.Cyclotomic.Quinary.FamilyPairs
import Math.NumberTheory.Cyclotomic.Quinary.CornerShift

/-!
# Pairs inside the height-two family without the spacing hypothesis (Theorems 4A.6e, 4A.6f)

Setting of `FamilyPairs.lean` (Theorem 4A.6c): `3 ≤ p < q < r` primes, `q ≡ -1 (mod p)`,
`r ≡ ε = ±1 (mod pq)`, `m = pqr`, `D = φ(m)`, `E = m - D`, and classes `s ≡ ±1/w`,
`t ≡ ±1/w'` of the family. Here `2DE < s < t` and the spacing hypothesis is dropped: the corner
inequality is used at the offset `b = 0` or `b = D` with all relation terms
(`CornerShift.corner_flat_shift`).

* `not_flat_of_row`: a row `k` with `α = a_m(k) = c = ±1` at a column `i₀` in every class
  `1/w` excludes every pair of **opposite** signs (`s ≡ ±1/w`, `t ≡ ∓1/w'`) with
  `Spacing D i₀ s t`, i.e. no relation `|d t - c s| ≤ D` with `1 ≤ d ≤ i₀`. The class `1/w`
  sits at the low column `i₀`, the class `-1/w` at `E - i₀` (Kaplan's reflection).
* `not_flat_of_row_same`: the same for two classes of the **same** sign when `t > ms`: Kaplan's
  reflection over the base `ms` and a prime `t' ≡ -t (mod ms)` (Dirichlet).
* `not_flat_family_shift` (**Theorem 4A.6e**): rows of Theorem 4A.6c, `i₀ = p` (`ε = 1`) or
  `i₀ = q` (`ε = -1`).
* `Base.col_one_pos`, `Base.col_one_neg`: Ada's row `k = K r - v`, `v = pq - p + 2`
  (`K = 1` for `ε = 1`, `K = q` for `ε = -1`), has `α = a_m(k) = ε` at column `1`. For `ε = -1`
  this is formula (1) at `J = q`, `I = L = 0`.
* `not_flat_family_col_one` (**Theorem 4A.6f**): opposite signs are not flat unless there is a
  relation `|t - c s| ≤ D` (step `d = 1`); same signs too for `t > ms`.
  `not_flat_family_primitive`: the same with the hypothesis "the primitive relation has
  `d ≥ 2`" (`CornerShift.spacing_of_primitive`).

Notes: notes/coordinated-proof/README.md, §4A.6. Offsets `0`, `φ(pqr)` by Joris, the column-1
witness by Ada (Café Galois, line 613).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-! ## Helpers -/

/-- `F_1(x) = ψ_pq(x)`. -/
lemma F_one (hp : p.Prime) (hq : q.Prime) (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) 1 x = Ψ (p * q) x := by
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  simp [HeightTwo.F, cyclotomic_coeff_zero ℤ hn2]

/-- A step sum: if `f = 0` below `N₀` and `f = -1` on `[N₀, N)`, then
`Σ_{d<N} b_d f(d) = B(N₀ - 1) - B(N - 1)`. -/
lemma sum_step (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {N0 N : ℕ} (h0 : 1 ≤ N0)
    (h1 : N0 ≤ N) (h2 : N ≤ p * q) (f : ℕ → ℤ) (hf0 : ∀ d, d < N0 → f d = 0)
    (hf1 : ∀ d, N0 ≤ d → d < N → f d = -1) :
    ∑ d ∈ range N, (cyclotomic (p * q) ℤ).coeff d * f d = Bv p q (N0 - 1) - Bv p q (N - 1) := by
  have e1 := prefix_B hp hq (by omega) (N - 1) (by omega)
  have e0 := prefix_B hp hq (by omega) (N0 - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e1 e0
  rw [← e1, ← e0, ← sum_range_add_sum_Ico _ h1, ← sum_range_add_sum_Ico _ h1,
    sum_congr rfl (fun d hd => by rw [hf0 d (mem_range.1 hd), mul_zero]), sum_const_zero,
    zero_add, sum_congr rfl (fun d hd => by rw [hf1 d (mem_Ico.1 hd).1 (mem_Ico.1 hd).2])]
  simp only [mul_neg, mul_one, sum_neg_distrib]
  ring

lemma cast_pq_aux (hp : p.Prime) (hq : q.Prime) {x y : ℕ} (hy : y < p * q)
    (h : (x : ZMod (p * q)) = (y : ZMod (p * q))) : x % (p * q) = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hy] at h
  exact h

/-- `ψ_pqr(1) = 1`. -/
lemma psi_pqr_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) : (psi (p * q * r)).coeff 1 = 1 := by
  rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), coeff_lt_q hp hq hpq le_rfl (by omega),
    if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)), if_pos (by simp)]
  ring

/-! ## Ada's row: `α = c` at column `1` -/

/-- **Column `1`, `r ≡ 1 (mod pq)`.** In row `k = r - v`, `v = pq - p + 2`:
`ψ_m(1) [X^{sk+1}] Φ_{ms} = a_m(k) = 1`. -/
theorem Base.col_one_pos (H : Base p q r s w) (hr1 : r % (p * q) = 1) :
    (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * (r - (p * q - p + 2)) + 1)
      = (cyclotomic (p * q * r) ℤ).coeff (r - (p * q - p + 2))
    ∧ (cyclotomic (p * q * r) ℤ).coeff (r - (p * q - p + 2)) = 1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3; have hpq := H.hpq
  have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw; have hw := H.hw
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hnr : p * q < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hc := H.coeff_corner (i := 1) (d := p * q - p + 2) le_rfl (by omega) (by omega) (by omega)
  have e1 : ((w * 1 - (p * q - p + 2) : ℕ) : ZMod (p * q)) = ((p - 1 : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast; rw [hwn1]
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have e2 : ((p - 1 : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) = ((p : ℕ) : ZMod (p * q)) := by
    rw [hr1', Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2, F_one hp hq, F_one hp hq, Psi_nat hp hq hpq (by omega),
    Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)] at hc
  have hk : (r - (p * q - p + 2)) % (p * q) = p - 1 := by
    refine cast_pq_aux hp hq (by omega) ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      hr1']
    push_cast
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have ha : (cyclotomic (p * q * r) ℤ).coeff (r - (p * q - p + 2)) = 1 := by
    rw [apqr_lt_r hp hq hr hpq hqr (by omega), hk, psi_pq_coeff hp hq (by omega), if_neg (by omega),
      if_pos (by omega)]; ring
  refine ⟨?_, ha⟩
  rw [psi_pqr_one hp hq hr hp3 hpq hqr, ha, hc]
  ring

/-- The `G` term of Ada's witness for `r ≡ -1`: `G_{q+1,1}(p - 1) = -1`, i.e.
`Σ_{d ≤ q} b_d ψ_pq(p - 1 - (q - d)) = -(B(q) - B(q - p)) = -1`. -/
lemma G_col_one (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) {r B : ℕ}
    (hr1' : (r : ZMod (p * q)) = -1)
    (hBcast : ((B : ℕ) : ZMod (p * q)) = ((p - 1 : ℕ) : ZMod (p * q))) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (q + 1) 1
      ((B : ℕ) : ZMod (p * q)) = -1 := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hp1q := odd_lt_aux hp hq hp3 hpq
  unfold HeightTwo.G
  simp only [F_one hp hq]
  rw [sum_step hp hq hpq (N0 := q - p + 1) (N := q + 1) (by omega) (by omega) (by omega)]
  · rw [show q - p + 1 - 1 = q - p by omega, Nat.add_sub_cancel]
    have hBq : Bv p q q = 1 := Bv_eq_one_iff.2 ⟨1, by omega, by omega, by simp⟩
    have hBqp : Bv p q (q - p) = 0 := by
      rw [B_lt_q hp (by omega), if_neg]
      intro h
      have h2 : p ∣ q := by
        have := dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpq.le] at this
      exact (by omega : p ≠ q) ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)
    rw [hBq, hBqp]; ring
  · intro d hd
    have : ((B : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) * ((q + 1 - 1 - d : ℕ) : ZMod (p * q))
        = ((p * q + p + d - (q + 1) : ℕ) : ZMod (p * q)) := by
      have h1 : 1 ≤ p := by omega
      have h2 : d ≤ q := by omega
      have h3 : 1 ≤ q + 1 := by omega
      have h4 : q + 1 ≤ p * q + p + d := by omega
      rw [hBcast, hr1']
      rw [show q + 1 - 1 - d = q - d by omega]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4]
      linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    rw [this, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · intro d hd1 hd2
    have : ((B : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)) * ((q + 1 - 1 - d : ℕ) : ZMod (p * q))
        = ((d - (q - p + 1) : ℕ) : ZMod (p * q)) := by
      have h1 : 1 ≤ p := by omega
      have h2 : d ≤ q := by omega
      have h3 : 1 ≤ q + 1 := by omega
      have h4 : q - p + 1 ≤ d := by omega
      have h5 : p ≤ q := hpq.le
      rw [hBcast, hr1']
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
        Nat.cast_sub h5]
      ring
    rw [this, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]; ring

/-- The row value of Ada's witness for `r ≡ -1`: `a_pqr(q r - (pq - p + 2)) = -1`
(class formula of `Φ_{pq·r}`: `B(q + 1 - p) - B(q - 1) = 1`). -/
lemma row_col_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (hq1 : q % p = p - 1) (hr1 : r % (p * q) = p * q - 1) (hnr : p * q < r) :
    (cyclotomic (p * q * r) ℤ).coeff (q * r - (p * q - p + 2)) = -1 := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have : NeZero (p * q) := ⟨by omega⟩
  have hn2 : 2 ≤ p * q := by omega
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; omega)
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  obtain ⟨v, hv⟩ : ∃ v, v = p * q - p + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = q * r := ⟨_, rfl⟩
  rw [← hv, ← hR]
  have hRr : q * r ≥ r * 5 := by nlinarith
  have hvR : v + r ≤ R := by rw [hR]; omega
  set k := R - v with hk
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  have hcf := class_formula hn2 hr hdiv (q - 1) (r - v) (by omega)
  rw [show r * (q - 1) + (r - v) = k by
    rw [hk, hR, mul_comm q r]
    have : r * (q - 1) + r = r * q := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.one_lt.le]
    omega] at hcf
  rw [hcf, Nat.sub_add_cancel hq.one_lt.le]
  have hterm : ∀ j, (psi (p * q)).coeff ((r * (q - 1 - j) + (r - v)) % (p * q))
      = Ψ (p * q) (((r * (q - 1 - j) + (r - v) : ℕ) : ZMod (p * q))) := by
    intro j; unfold Ψ; rw [ZMod.val_natCast]
  simp only [hterm]
  rw [sum_step hp hq hpq (N0 := q - p + 2) (N := q) (by omega) (by omega) (by omega)]
  · rw [show q - p + 2 - 1 = q + 1 - p by omega]
    have hBq1 : Bv p q (q - 1) = 0 := by
      rw [B_lt_q hp (by omega), if_neg]
      intro h
      have h2 : p ∣ 2 := by
        have := Nat.dvd_sub hq1p h; rwa [show q + 1 - (q - 1) = 2 by omega] at this
      exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    have hBqp1 : Bv p q (q + 1 - p) = 1 := by
      rw [B_lt_q hp (by omega), if_pos (Nat.dvd_sub hq1p (dvd_refl p))]
    rw [hBq1, hBqp1]; ring
  · intro j hj
    have : ((r * (q - 1 - j) + (r - v) : ℕ) : ZMod (p * q))
        = ((p * q + j + p - (q + 2) : ℕ) : ZMod (p * q)) := by
      have h1 : 1 ≤ q := by omega
      have h2 : j ≤ q - 1 := by omega
      have h3 : v ≤ r := by omega
      have h4 : q + 2 ≤ p * q + j + p := by omega
      have h5 : p ≤ p * q := by nlinarith
      rw [hv] at h3 ⊢
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
        Nat.cast_sub h5]
      rw [hr1']
      linear_combination (-2 : ZMod (p * q)) * pq_zero_aux
    rw [this, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · intro j hj1 hj2
    have : ((r * (q - 1 - j) + (r - v) : ℕ) : ZMod (p * q))
        = ((j - (q - p + 2) : ℕ) : ZMod (p * q)) := by
      have h1 : 1 ≤ q := by omega
      have h2 : j ≤ q - 1 := by omega
      have h3 : v ≤ r := by omega
      have h4 : q - p + 2 ≤ j := by omega
      have h5 : p ≤ p * q := by nlinarith
      have h6 : p ≤ q := hpq.le
      rw [hv] at h3 ⊢
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4,
        Nat.cast_sub h5, Nat.cast_sub h6]
      rw [hr1']
      linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    rw [this, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]; ring

/-- **Column `1`, `r ≡ -1 (mod pq)`** (Ada's computation: formula (1) at `J = q`,
`I = L = 0`). For `q ≡ -1 (mod p)`, in row `k = q r - v`, `v = pq - p + 2`:
`ψ_m(1) [X^{sk+1}] Φ_{ms} = a_m(k) = -1`. -/
theorem Base.col_one_neg (H : Base p q r s w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) :
    (psi (p * q * r)).coeff 1
        * (cyclotomic (p * q * r * s) ℤ).coeff (s * (q * r - (p * q - p + 2)) + 1)
      = (cyclotomic (p * q * r) ℤ).coeff (q * r - (p * q - p + 2))
    ∧ (cyclotomic (p * q * r) ℤ).coeff (q * r - (p * q - p + 2)) = -1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs; have hp3 := H.hp3
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw
  have hw := H.hw; have hms := H.hms
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hp1q := odd_lt_aux hp hq hp3 hpq
  have : NeZero (p * q) := ⟨by omega⟩
  have hn2 : 2 ≤ p * q := by omega
  have hnr : p * q < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hwr : w < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; omega)
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  -- sizes
  obtain ⟨v, hv⟩ : ∃ v, v = p * q - p + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = q * r := ⟨_, rfl⟩
  rw [← hv, ← hR]
  have hRM : R + r ≤ p * q * r := by
    have : (q + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by nlinarith)
    rw [hR]; rw [add_mul, one_mul] at this; omega
  have hRr : q * r ≥ r * 5 := by nlinarith
  have hvR : v + r ≤ R := by rw [hR]; omega
  have hGw' : ((p * q).totient - 1) * w + w = (p * q).totient * w := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  set k := R - v with hk
  -- formula (1)
  have hNs : (s * k + 1) / s = k := by
    rw [Nat.mul_add_div hs.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hcV := H.coeff_eq_V (s * k + 1) (by rw [hNs]; omega)
  have hws : (w : ZMod (p * q * r)) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    linear_combination h
  obtain ⟨B, hB⟩ : ∃ B, B = w - v := ⟨_, rfl⟩
  have hwN : w * (s * k + 1) % (p * q * r) = q * r + B := by
    have : ((w * (s * k + 1) : ℕ) : ZMod (p * q * r)) = ((q * r + B : ℕ) : ZMod (p * q * r)) := by
      rw [show q * r + B = k + w * 1 by omega]
      push_cast
      linear_combination (k : ZMod (p * q * r)) * hws
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : q * r + B < p * q * r)] at this
    exact this
  have hBmod : (q * r + B) % r = B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTdiv : (q * r + B) / r = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hNs, hwN, hBmod, hTdiv] at hcV
  have hBk : B ≤ k + (p * q).totient * w := by omega
  rw [HeightTwo.V_formula _ _ _ _ (by omega) hgw (by
      have : (q + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by nlinarith)
      rw [add_mul, one_mul] at this; omega) (F_cyclic hp hq) hBk] at hcV
  have hJ : (k + (p * q).totient * w - B) / r = q := by
    rw [show k + (p * q).totient * w - B = ((p * q).totient - 1) * w + q * r by omega, mul_comm q r,
      Nat.add_mul_div_left _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hIc : min ((p * q).totient + 1) (B / w + 1) = 1 := by
    rw [Nat.div_eq_of_lt (by omega)]; omega
  have hLc : (q * r + B - k + w - 1) / w = 1 := by
    rw [show q * r + B - k + w - 1 = (w - 1) + 1 * w by omega, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  rw [hJ, hIc, hLc, if_pos le_rfl] at hcV
  -- the three pieces
  have hF : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q + 1) ((q : ℕ) : ZMod (p * q))
      = 0 := by
    rw [F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega), Nat.add_sub_cancel,
      Tz_nat le_rfl, Nat.div_self hq.pos, if_neg (by omega), if_neg (by omega), Nat.sub_self,
      Ez_out (Or.inl (Nat.zero_le _)), Ez_out (Or.inl le_rfl)]
    ring
  have hΨ0 : Ψ (p * q) (((q : ℕ) : ZMod (p * q)) - ((q : ℕ) : ZMod (p * q))) = -1 := by
    rw [sub_self, ← Nat.cast_zero (R := ZMod (p * q)), Psi_nat hp hq hpq (by omega),
      if_neg (by omega), if_pos (by omega)]; ring
  have hBcast : ((B : ℕ) : ZMod (p * q)) = ((p - 1 : ℕ) : ZMod (p * q)) := by
    rw [hB, Nat.cast_sub (by omega), hv, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; rw [hwn1]
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have hGsum := G_col_one hp hq hp3 hpq hr1' hBcast
  rw [hF, hΨ0, hGsum] at hcV
  -- the row value
  have ha : (cyclotomic (p * q * r) ℤ).coeff k = -1 := by
    rw [hk, hv, hR]; exact row_col_one hp hq hr hp3 hpq hqr hq1 hr1 hnr
  refine ⟨?_, ha⟩
  rw [psi_pqr_one hp hq hr hp3 hpq hqr, ha, hcV]
  ring

/-! ## Opposite and equal signs -/

/-- The contradiction of the corner inequality: `α = β = a(k) = c = ±1` gives
`|α + β + c| = 3`. -/
lemma not_corner {a b P Q K c : ℤ} (hc : c = 1 ∨ c = -1) (hα : a * P = c) (hβ : b * Q = c)
    (hK : K = c) : ¬ |b * P + a * Q + K * a * b| ≤ 2 := by
  intro h2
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
  have hX : a * b * (b * P + a * Q + K * a * b) = 3 * c := by
    rw [hK]
    linear_combination (b * b) * hα + (a * a) * hβ + (c * b * b + c) * ha + (2 * c) * hb
  have hab : |a * b| = 1 := by rw [abs_mul, haa, hbb, one_mul]
  have h3 := congrArg abs hX
  rw [abs_mul, hab, one_mul, abs_mul, hca] at h3
  norm_num at h3
  linarith

/-- **The class `-1/w`.** A row with `α = a_m(k) = c` at column `i` in every class `1/w` has
`α = c` at column `E - i` in the class `-1/w` (Kaplan's reflection). -/
lemma class_value_neg (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (h : (s * w) % (p * q * r) = p * q * r - 1) {k i : ℕ} {c : ℤ} (hiq : i ≤ q)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff i * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c) :
    (psi (p * q * r)).coeff ((psi (p * q * r)).natDegree - i)
        * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + ((psi (p * q * r)).natDegree - i)) = c
      ∧ (cyclotomic (p * q * r) ℤ).coeff k = c := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hφ := Nat.totient_pos.2 hm0
  obtain ⟨s', B', hsum⟩ := exists_neg_prime hp hq hr hs hp3 hpq hqr hms hw hwn hgw h
  set E := (psi (p * q * r)).natDegree
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hrefl := KaplanReflect.coeff_reflect hm2 B'.hs hs (hdiv B'.hms) (hdiv hms) hsum k
    (c := i) (c' := E - i) (by have := B'.hms; omega) (by omega)
    (by rw [show i + (E - i) = E by omega, Nat.mod_eq_of_lt (by omega)])
  have hsym := psi_coeff_mod_symm hm2 (x := E - i) (y := i)
    (by rw [show E - i + i = E by omega, Nat.mod_eq_of_lt (by omega)])
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsym
  obtain ⟨h1, h2⟩ := hrow s' w B'
  refine ⟨?_, h2⟩
  rw [hsym, hrefl, ← h2, ← h1]
  ring

/-- **Opposite signs without spacing.** Let a row `k` have `α = a_m(k) = c = ±1` at a column
`i₀ ≤ q` in every class `1/w` of the family. If `2DE < s < t`, one of `s, t` is in a class
`1/w` and the other in a class `-1/w'`, and there is no relation `|d t - c s| ≤ D` with
`1 ≤ d ≤ i₀`, then `Φ_{pqrst}` is not flat. -/
theorem not_flat_of_row {t w' k i0 : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hc : c = 1 ∨ c = -1) (hiq : i0 ≤ q)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i0)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1))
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
  rcases hsign with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · obtain ⟨hα, hK⟩ := hrow s w (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1)
    rw [hK] at hα
    obtain ⟨hβ, -⟩ := class_value_neg hp hq hr ht hp3 hpq hqr (by omega) hw' hwn' hgw' h1' hiq hrow
    rw [hDE] at hβ
    have h := (CornerShift.corner_flat_shift hm2 hs ht (hdiv hms) (hdiv (by omega)) hst h2 hsp
      hflat k i0 (E - i0) hiE (by omega) (Or.inl ⟨le_rfl, by omega⟩)).2
    exact not_corner hc hα hβ hK h
  · obtain ⟨hβ, hK⟩ := hrow t w' (Base.mk hp hq hr ht hp3 hpq hqr (by omega) hw' hwn' hgw' h1')
    rw [hK] at hβ
    obtain ⟨hα, -⟩ := class_value_neg hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1 hiq hrow
    rw [hDE] at hα
    have h := (CornerShift.corner_flat_shift hm2 hs ht (hdiv hms) (hdiv (by omega)) hst h2 hsp
      hflat k (E - i0) i0 (by omega) hiE (Or.inr ⟨le_rfl, by omega⟩)).2
    exact not_corner hc hα hβ hK h

/-- Classes flip under `x ≡ -y (mod m)`. -/
lemma class_flip {m x y w : ℕ} (hm : 2 ≤ m) (hxy : (x : ZMod m) = -(y : ZMod m)) :
    ((y * w) % m = 1 → (x * w) % m = m - 1) ∧ ((y * w) % m = m - 1 → (x * w) % m = 1) := by
  have key : ((x * w : ℕ) : ZMod m) = -((y * w : ℕ) : ZMod m) := by push_cast; rw [hxy]; ring
  constructor
  · intro h
    have hc : ((y * w : ℕ) : ZMod m) = 1 := by
      rw [← ZMod.natCast_mod, h, Nat.cast_one]
    have : ((x * w : ℕ) : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
      rw [key, hc, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show m - 1 < m by omega)] at this
    exact this
  · intro h
    have hc : ((y * w : ℕ) : ZMod m) = -1 := by
      rw [← ZMod.natCast_mod, h, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    have : ((x * w : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      rw [key, hc]; simp
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < m by omega)] at this
    exact this

/-- **Equal signs, `t > ms`.** Same setting as `not_flat_of_row`, with `s, t` in classes of
the same sign and `t > pqrs`: Kaplan's reflection over the base `ms` turns `t` into a prime
`t' ≡ -t (mod ms)` of the opposite sign with the same relations. -/
theorem not_flat_of_row_same {t w' k i0 : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hmst : p * q * r * s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hc : c = 1 ∨ c = -1) (hiq : i0 ≤ q)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i0)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))
    (hsp : Corner.Spacing (p * q * r).totient i0 s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  set m := p * q * r with hm
  have hm0 : 0 < m := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ m := two_le_mul3 hp hq hr
  have hms0 : 0 < m * s := Nat.mul_pos hm0 hs.pos
  have hms2 : 2 ≤ m * s := by nlinarith [hs.two_le]
  have hst : s < t := by nlinarith
  -- a prime `t' ≡ -t (mod ms)`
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
  have hflip := class_flip (w := w') hm2 hxy
  have hsign' : ((s * w) % m = 1 ∧ (t' * w') % m = m - 1)
      ∨ ((s * w) % m = m - 1 ∧ (t' * w') % m = 1) := by
    rcases hsign with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · exact Or.inl ⟨h1, hflip.1 h1'⟩
    · exact Or.inr ⟨h1, hflip.2 h1'⟩
  have hnot := not_flat_of_row hp hq hr hs ht' hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms
    (by nlinarith) h2 hc hiq hrow hsign' hsp'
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

/-! ## Theorems 4A.6e and 4A.6f -/

/-- The row of Theorem 4A.6c in the form used here. -/
lemma row_family (hq1 : q % p = p - 1) {i0 : ℕ}
    (hri : (r % (p * q) = 1 ∧ i0 = p) ∨ (r % (p * q) = p * q - 1 ∧ i0 = q)) :
    ∃ k : ℕ, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ s w, Base p q r s w →
      (psi (p * q * r)).coeff i0 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + i0)
        = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c := by
  rcases hri with ⟨h, hi⟩ | ⟨h, hi⟩
  · rw [hi]
    exact ⟨r - p * q, 1, Or.inl rfl, fun s w H => H.alpha_one h⟩
  · rw [hi]
    exact ⟨r - (p * q - q - 1), -1, Or.inr rfl, fun s w H => H.alpha_neg_one hq1 h⟩

/-- **Theorem 4A.6e (opposite signs without spacing).** Let `3 ≤ p < q < r` be primes with
`q ≡ -1 (mod p)` and `r ≡ ε (mod pq)`, `ε = ±1`; `i₀ = p` for `ε = 1`, `i₀ = q` for `ε = -1`;
`w, w' ≥ 2`, `w ≡ w' ≡ 1 (mod pq)`, `φ(pq) w, φ(pq) w' < r`; and primes `2DE < s < t`
(`m = pqr`, `D = φ(m)`, `E = m - D`) with `s w ≡ ±1`, `t w' ≡ ∓1 (mod m)`, or with equal signs
and `t > ms`. If there is no relation `|d t - c s| ≤ D` with `1 ≤ d ≤ i₀` (for instance the
spacing hypothesis, or a primitive relation with `d > i₀`), then `Φ_mst` is not flat. -/
theorem not_flat_family_shift {t w' i0 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1)
    (hri : (r % (p * q) = 1 ∧ i0 = p) ∨ (r % (p * q) = p * q - 1 ∧ i0 = q))
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ (p * q * r * s < t ∧ (((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
        ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))))
    (hsp : Corner.Spacing (p * q * r).totient i0 s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, c, hc, hrow⟩ := row_family hq1 hri
  have hiq : i0 ≤ q := by rcases hri with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
  rcases hsign with h | h | ⟨hmst, h⟩
  · exact not_flat_of_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2 hc hiq
      hrow (Or.inl h) hsp
  · exact not_flat_of_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2 hc hiq
      hrow (Or.inr h) hsp
  · exact not_flat_of_row_same hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hmst h2 hc
      hiq hrow h hsp

/-- Ada's row in the form used here. -/
lemma row_col_one_family (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) :
    ∃ k : ℕ, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ s w, Base p q r s w →
      (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
        = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c := by
  rcases hr1 with h | h
  · exact ⟨r - (p * q - p + 2), 1, Or.inl rfl, fun s w H => H.col_one_pos h⟩
  · exact ⟨q * r - (p * q - p + 2), -1, Or.inr rfl, fun s w H => H.col_one_neg hq1 h⟩

/-- **Theorem 4A.6f (opposite signs without spacing, every step `d ≥ 2`).** Setting of
Theorem 4A.6e. If there is no relation `|t - c s| ≤ D` (step `d = 1`), then `Φ_mst` is not
flat: for opposite signs, and for equal signs when `t > ms`. -/
theorem not_flat_family_col_one {t w' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ (p * q * r * s < t ∧ (((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
        ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))))
    (hsp : Corner.Spacing (p * q * r).totient 1 s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, c, hc, hrow⟩ := row_col_one_family hq1 hr1
  have hiq : 1 ≤ q := by omega
  rcases hsign with h | h | ⟨hmst, h⟩
  · exact not_flat_of_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2 hc hiq
      hrow (Or.inl h) hsp
  · exact not_flat_of_row hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2 hc hiq
      hrow (Or.inr h) hsp
  · exact not_flat_of_row_same hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hmst h2 hc
      hiq hrow h hsp

/-- **Theorem 4A.6f, primitive form.** The same when the primitive relation
`l s - d t = δ` (`gcd(l, d) = 1`, `d ≤ E`, `|δ| ≤ D`) has `d ≥ 2`. -/
theorem not_flat_family_primitive {t w' : ℕ} {l d δ : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ (p * q * r * s < t ∧ (((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
        ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))))
    (hrel : l * s - d * t = δ) (hcop : IsCoprime l d) (hd : 2 ≤ d)
    (hdE : d ≤ (p * q * r - (p * q * r).totient : ℕ)) (hδ : |δ| ≤ (p * q * r).totient) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hE1 : 1 ≤ p * q * r - (p * q * r).totient := by
    have := Nat.totient_lt (p * q * r) (by have := two_le_mul3 hp hq hr; omega); omega
  exact not_flat_family_col_one hp hq hr hs ht hp3 hpq hqr hq1 hr1 hw hwn hgw hw' hwn' hgw' hms
    hst h2 hsign (CornerShift.spacing_of_primitive h2 hE1 hrel hcop (by push_cast; omega) hdE hδ)

end Quinary.Window
