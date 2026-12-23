import Math.NumberTheory.Cyclotomic.Quinary.FlatShift
import Math.NumberTheory.Cyclotomic.Quinary.CornerRel

/-!
# A flat parent next to a height-two parent, relations of small step (Theorem 4A.6i)

Theorem 4A.6h needs no relation `|d t - c s| ≤ D` with `d ≤ p`. Its witness sits at the
columns `p` and `E - p`, and `ψ_m` vanishes at `2, …, p - 1` (as `ψ_m(n) = -b_n` and
`b_n = 0` there) and so at `E - p + 1, …, E - 2` (symmetry). A relation `x s - y t = e` that
survives the offset shifts the columns to `p - |y|` and `E - p + |x|` (or the mirror image), so
its terms vanish unless `|x|` or `|y|` is `p - 1` or `p`.

* `psi_zero_low`, `psi_zero_high`: the zeros of `ψ_m`.
* `good_low`, `good_high`: an offset `b ∈ {0, D}` with `CornerShift.GoodZ` at the columns
  `(p, E - p)` resp. `(E - p, p)`, when no relation has `|x|` or `|y|` in `{p - 1, p}`.
* `not_flat_flat_rel` (**Theorem 4A.6i**): Theorem 4A.6h with that hypothesis in place of
  "no relation with `d ≤ p`".

Notes: notes/coordinated-proof/README.md, Theorem 4A.6i.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- No relation `x s - y t = e` (`1 ≤ y ≤ E`, `|e| ≤ D`) has `x` or `y` in `{p - 1, p}`. -/
def NoBad (p D E s t : ℕ) : Prop :=
  ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ E → |e| ≤ D →
    x ≠ p - 1 ∧ x ≠ p ∧ y ≠ p - 1 ∧ y ≠ p

/-- `ψ_pqr(n) = 0` for `2 ≤ n ≤ p - 1`. -/
lemma psi_zero_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {n : ℕ} (h2 : 2 ≤ n) (hn : n + 1 ≤ p) : (psi (p * q * r)).coeff n = 0 := by
  rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), coeff_lt_q hp hq hpq (by omega) (by omega),
    if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
    if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring

/-- `ψ_pqr(n) = 0` when `2 ≤ E - n ≤ p - 1` (symmetry). -/
lemma psi_zero_high (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) {n : ℕ} (h2 : n + 2 ≤ (psi (p * q * r)).natDegree)
    (hn : (psi (p * q * r)).natDegree + 1 ≤ n + p) : (psi (p * q * r)).coeff n = 0 := by
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  set E := (psi (p * q * r)).natDegree with hEdef
  have hsym := psi_coeff_symm hm2 (i := E - n) (by omega)
  rw [show E - (E - n) = n by omega] at hsym
  rw [hsym, psi_zero_low hp hq hr hpq hqr (n := E - n) (by omega) (by omega), neg_zero]

/-- `Spacing D 0 s t` holds trivially. -/
lemma spacing_zero (D s t : ℕ) : Corner.Spacing D 0 s t := by
  intro d c h1 h2; omega

section good

variable {t : ℕ}

/-- **The offset for the low columns** `(p, E - p)`: the relations that survive have `y < 0`, and
their shifted columns `p + y`, `E - p - x` are zeros of `ψ_m`. -/
lemma good_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hnb : NoBad p (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ∃ b, (b = 0 ∨ b = (p * q * r).totient) ∧ CornerShift.GoodZ (p * q * r) (p * q * r).totient
      (p * q * r - (p * q * r).totient) s t p (p * q * r - (p * q * r).totient - p) b := by
  classical
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  set D := (p * q * r).totient with hDdef
  set E := p * q * r - D with hEdef
  have hDE : (psi (p * q * r)).natDegree = E := by omega
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by omega
  have hEs : E < s := by
    have : E ≤ 2 * D * E := Nat.le_mul_of_pos_left E (by omega)
    omega
  have hDs : D < s := by
    have : D * 1 ≤ D * (2 * E) := Nat.mul_le_mul_left D (by omega)
    have : D * (2 * E) = 2 * D * E := by ring
    omega
  have hcop := CornerShift.coprime_of_lt hs ht hst
  set P := ∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e' with hP
  refine ⟨if P then D else 0, by split_ifs <;> simp, fun x y e hrel hy he hb0 hbD => ?_⟩
  rcases CornerShift.rel_cases hDs hst h2 (spacing_zero D s t) hcop hEs hrel hy he with h | h | h
  · exact Or.inl h
  · exfalso
    by_cases hp' : P
    · have := h.2.2.1 hp'; rw [if_pos hp'] at hbD; omega
    · have := h.2.2.2 hp'; rw [if_neg hp'] at hb0; push_cast at hb0; omega
  · obtain ⟨hy0, hxy, -, -⟩ := h
    have hrel' : (-x) * s - (-y) * t = -e := by rw [← hrel]; ring
    obtain ⟨n1, n2, n3, n4⟩ := hnb (-x) (-y) (-e) hrel' (by omega) (by have := abs_le.1 hy; omega)
      (by rw [abs_neg]; exact he)
    refine Or.inr ⟨fun n hn => ?_, fun n hn => ?_⟩
    · push_cast [Nat.cast_sub (show p ≤ E by omega)] at hn
      by_cases hX : -x ≤ p - 2
      · exact psi_zero_high hp hq hr hp3 hpq hqr (by rw [hDE]; omega) (by rw [hDE]; omega)
      · exact coeff_eq_zero_of_natDegree_lt (by rw [hDE]; omega)
    · have hY : -y ≤ p - 2 := by omega
      exact psi_zero_low hp hq hr hpq hqr (by omega) (by omega)

/-- **The offset for the high columns** `(E - p, p)`: the surviving relations have `y > 0`. -/
lemma good_high (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hnb : NoBad p (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ∃ b, (b = 0 ∨ b = (p * q * r).totient) ∧ CornerShift.GoodZ (p * q * r) (p * q * r).totient
      (p * q * r - (p * q * r).totient) s t (p * q * r - (p * q * r).totient - p) p b := by
  classical
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  set D := (p * q * r).totient with hDdef
  set E := p * q * r - D with hEdef
  have hDE : (psi (p * q * r)).natDegree = E := by omega
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by omega
  have hEs : E < s := by
    have : E ≤ 2 * D * E := Nat.le_mul_of_pos_left E (by omega)
    omega
  have hDs : D < s := by
    have : D * 1 ≤ D * (2 * E) := Nat.mul_le_mul_left D (by omega)
    have : D * (2 * E) = 2 * D * E := by ring
    omega
  have hcop := CornerShift.coprime_of_lt hs ht hst
  set P := ∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e' with hP
  refine ⟨if P then 0 else D, by split_ifs <;> simp, fun x y e hrel hy he hb0 hbD => ?_⟩
  rcases CornerShift.rel_cases hDs hst h2 (spacing_zero D s t) hcop hEs hrel hy he with h | h | h
  · exact Or.inl h
  · obtain ⟨hy0, hxy, -, -⟩ := h
    obtain ⟨n1, n2, n3, n4⟩ := hnb x y e hrel (by omega) (by have := abs_le.1 hy; omega) he
    refine Or.inr ⟨fun n hn => ?_, fun n hn => ?_⟩
    · have hX : x ≤ p - 2 := by omega
      exact psi_zero_low hp hq hr hpq hqr (by omega) (by omega)
    · push_cast [Nat.cast_sub (show p ≤ E by omega)] at hn
      by_cases hY : y ≤ p - 2
      · exact psi_zero_high hp hq hr hp3 hpq hqr (by rw [hDE]; omega) (by rw [hDE]; omega)
      · exact coeff_eq_zero_of_natDegree_lt (by rw [hDE]; omega)
  · exfalso
    by_cases hp' : P
    · have := h.2.2.1 hp'; rw [if_pos hp'] at hb0; push_cast at hb0; omega
    · have := h.2.2.2 hp'; rw [if_neg hp'] at hbD; omega

end good

/-- **Theorem 4A.6i, from a row.** As `not_flat_of_flat_row` at the column `p`, with the
hypothesis "no relation has `|x|` or `|y|` in `{p - 1, p}`" in place of the spacing hypothesis:
the other relation terms meet zeros of `ψ_m` (`good_low`, `good_high`). -/
theorem not_flat_of_flat_row_rel {t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (ha : (cyclotomic (p * q * r) ℤ).coeff k = 0)
    (hone : (psi (p * q * r)).coeff p * ∑ n ∈ range p, (psi (p * q * r)).coeff n
        * (cyclotomic (p * q * r) ℤ).coeff (k + p - n) = 1)
    (hrow : ∀ s, Base p q r s w →
        (psi (p * q * r)).coeff p * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + p) = 2)
    (hsign : (s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
      ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = 1))
    (hnb : NoBad p (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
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
  have hiE : p ≤ E := by omega
  have hiE' : p ≤ (psi (p * q * r)).natDegree := by omega
  have hmt : p * q * r < t := by omega
  -- `ψ(i₀)² = ψ(E - i₀)² = 1`
  have hψ : (psi (p * q * r)).coeff p * (psi (p * q * r)).coeff p = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, (psi (p * q * r)).coeff p * x = 1 := ⟨_, hone⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hx with h | h <;> rw [h] <;> norm_num
  have hψ' : (psi (p * q * r)).coeff (E - p) * (psi (p * q * r)).coeff (E - p) = 1 := by
    rw [← hDE, psi_coeff_symm hm2 hiE']; linear_combination hψ
  have hi1 : 1 ≤ p := by omega
  obtain ⟨bL, hbL, hGL⟩ := good_low hp hq hr hs ht hp3 hpq hqr hst h2 hnb
  obtain ⟨bH, hbH, hGH⟩ := good_high hp hq hr hs ht hp3 hpq hqr hst h2 hnb
  have cornerL := (CornerShift.corner_flat_good hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k p
    (E - p) hiE (by omega) hbL hGL).2
  have cornerH := (CornerShift.corner_flat_good hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k
    (E - p) p (by omega) hiE hbH hGH).2
  rcases hsign with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · have hα := val_one hp hq hr hs hms h1 hi1 (by omega) hone
    have hβ := val_w_neg hp hq hr ht hp3 hpq hqr hmt hw hwn hgw h1' hiE' hrow
    rw [hDE] at hβ
    exact not_corner_flat hψ hψ' hα hβ ha cornerL
  · have hα := val_neg_one hp hq hr hs hms h1 hi1 hiE' hone
    rw [hDE] at hα
    have hβ := hrow t (Base.mk hp hq hr ht hp3 hpq hqr hmt hw hwn hgw h1')
    exact not_corner_flat hψ' hψ hα hβ ha cornerH
  · have hβ := hrow s (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1)
    have hα := val_neg_one hp hq hr ht hmt h1' hi1 hiE' hone
    rw [hDE] at hα
    have h := cornerL
    refine not_corner_flat hψ' hψ hα hβ ha ?_
    rw [show (cyclotomic (p * q * r) ℤ).coeff k * (psi (p * q * r)).coeff (E - p)
        * (psi (p * q * r)).coeff p = (cyclotomic (p * q * r) ℤ).coeff k
        * (psi (p * q * r)).coeff p * (psi (p * q * r)).coeff (E - p) by ring]
    rwa [add_comm ((psi (p * q * r)).coeff p * _)]
  · have hβ := val_w_neg hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1 hiE' hrow
    rw [hDE] at hβ
    have hα := val_one hp hq hr ht hmt h1' hi1 (by omega) hone
    have h := cornerH
    refine not_corner_flat hψ hψ' hα hβ ha ?_
    rw [show (cyclotomic (p * q * r) ℤ).coeff k * (psi (p * q * r)).coeff p
        * (psi (p * q * r)).coeff (E - p) = (cyclotomic (p * q * r) ℤ).coeff k
        * (psi (p * q * r)).coeff (E - p) * (psi (p * q * r)).coeff p by ring]
    rwa [add_comm ((psi (p * q * r)).coeff (E - p) * _)]

/-- **Theorem 4A.6i (a flat parent next to a height-two parent, relations of small step).**
Setting of Theorem 4A.6h, opposite signs. If no relation `x s - y t = e` with `1 ≤ y ≤ E`,
`|e| ≤ D` has `x` or `y` equal to `p - 1` or `p`, then `Φ_mst` is not flat. -/
theorem not_flat_flat_rel {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s % (p * q * r) = 1 ∧ (t * w) % (p * q * r) = p * q * r - 1)
      ∨ (s % (p * q * r) = p * q * r - 1 ∧ (t * w) % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = 1 ∧ t % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ t % (p * q * r) = 1))
    (hnb : NoBad p (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, ha, hone, hrow⟩ := row_flat_shift hp hq hr hp3 hpq hqr hq1 hr1 hw hwn hgw
  exact not_flat_of_flat_row_rel hp hq hr hs ht hp3 hpq hqr hw hwn hgw hms hst h2 ha hone hrow
    hsign hnb

end Quinary.Window
