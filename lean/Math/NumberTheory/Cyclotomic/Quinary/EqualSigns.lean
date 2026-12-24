import Math.NumberTheory.Cyclotomic.Quinary.FlatRel

/-!
# Equal signs below `ms`: long relations (Proposition 4A.6j)

Setting of Theorem 4A.6f: `2DE < s < t`, both classes `w⁻¹, w'⁻¹` or both `-w⁻¹, -w'⁻¹`
modulo `m = pqr`, and no relation of step `d = 1` (`Corner.Spacing D 1 s t`). Ada's row `k`
has `α = β = c = a_m(k) = ±1` at column `1` in every class `w⁻¹`, and at column `E - 1` in
every class `-w⁻¹` (Kaplan's reflection). Use the corner at the columns `(1, 1)`, or
`(E - 1, E - 1)` for two negative classes.

The offset `b ∈ {0, D}` removes one side of the relation terms (`rel_cases` with `i₀ = 1`).
On the other side a term `(x, y)` meets `ψ_m` at `1 + y < 0` and at `1 - x = 1 + |x|`
(columns `(1, 1)`), or at `E - 1 + y > E` and `E - 1 - x`, where
`ψ_m(E - 1 - x) = -ψ_m(1 + x)` (columns `(E - 1, E - 1)`). So the hypothesis
`PsiFreeOne`: `ψ_m(1 + x) = 0` for every relation `x s - y t = e` with `1 ≤ y ≤ E`,
`|e| ≤ D`, makes every relation term vanish (`CornerShift.GoodZ`), and the corner gives
`|α + β + c| = 3`.

* `not_flat_of_row_equal`: from any such row;
* `not_flat_family_equal` (Proposition 4A.6j): for the family, under `PsiFreeOne`;
* `not_flat_family_equal_long`: `PsiFreeOne` holds when `(E + 1) s + D < t`.

Notes: notes/coordinated-proof/README.md, Proposition 4A.6j (paper by the four-prime thread).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- Every relation `x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D` has `ψ_m(1 + x) = 0`. -/
def PsiFreeOne (m D E s t : ℕ) : Prop :=
  ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ E → |e| ≤ D →
    ∀ n : ℕ, (n : ℤ) = 1 + x → (psi m).coeff n = 0

section good

variable {t : ℕ}

/-- **The offset for the columns `(1, 1)`.** -/
lemma good_one_low {m : ℕ} (hm : 2 ≤ m) (hst : s < t)
    (h2 : 2 * m.totient * (m - m.totient) < s) (hcop : Nat.Coprime s t)
    (hsp : Corner.Spacing m.totient 1 s t)
    (hfree : PsiFreeOne m m.totient (m - m.totient) s t) :
    ∃ b, (b = 0 ∨ b = m.totient) ∧ CornerShift.GoodZ m m.totient (m - m.totient) s t 1 1 b := by
  classical
  have hm0 : 0 < m := by omega
  set D := m.totient with hDdef
  set E := m - D with hEdef
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by have := Nat.totient_lt m (by omega); omega
  have hEs : E < s := by
    have : E ≤ 2 * D * E := by nlinarith
    omega
  have hDs : D < s := by
    have : D ≤ 2 * D * E := by nlinarith
    omega
  set P := ∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e' with hP
  refine ⟨if P then D else 0, by split_ifs <;> simp, fun x y e hrel hy he hb0 hbD => ?_⟩
  rcases CornerShift.rel_cases hDs hst h2 hsp hcop hEs hrel hy he with h | h | h
  · exact Or.inl h
  · exfalso
    by_cases hp' : P
    · have := h.2.2.1 hp'; rw [if_pos hp'] at hbD; omega
    · have := h.2.2.2 hp'; rw [if_neg hp'] at hb0; push_cast at hb0; omega
  · obtain ⟨hy0, hxy, -, -⟩ := h
    have hrel' : (-x) * s - (-y) * t = -e := by rw [← hrel]; ring
    have hz := hfree (-x) (-y) (-e) hrel' (by omega) (by have := abs_le.1 hy; omega)
      (by rw [abs_neg]; exact he)
    refine Or.inr ⟨fun n hn => hz n (by push_cast at hn ⊢; omega), fun n hn => ?_⟩
    exfalso
    push_cast at hn
    omega

/-- **The offset for the columns `(E - 1, E - 1)`.** -/
lemma good_one_high {m : ℕ} (hm : 2 ≤ m) (hst : s < t)
    (h2 : 2 * m.totient * (m - m.totient) < s) (hcop : Nat.Coprime s t)
    (hsp : Corner.Spacing m.totient 1 s t)
    (hfree : PsiFreeOne m m.totient (m - m.totient) s t) :
    ∃ b, (b = 0 ∨ b = m.totient) ∧ CornerShift.GoodZ m m.totient (m - m.totient) s t
      (m - m.totient - 1) (m - m.totient - 1) b := by
  classical
  have hm0 : 0 < m := by omega
  have hdeg : (psi m).natDegree = m - m.totient := by have := psi_natDegree hm0; omega
  set D := m.totient with hDdef
  set E := m - D with hEdef
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by have := Nat.totient_lt m (by omega); omega
  have hEs : E < s := by
    have : E ≤ 2 * D * E := by nlinarith
    omega
  have hDs : D < s := by
    have : D ≤ 2 * D * E := by nlinarith
    omega
  set P := ∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e' with hP
  refine ⟨if P then 0 else D, by split_ifs <;> simp, fun x y e hrel hy he hb0 hbD => ?_⟩
  rcases CornerShift.rel_cases hDs hst h2 hsp hcop hEs hrel hy he with h | h | h
  · exact Or.inl h
  · obtain ⟨hy0, hxy, -, -⟩ := h
    have hz := hfree x y e hrel (by omega) (by have := abs_le.1 hy; omega) he
    refine Or.inr ⟨fun n hn => ?_, fun n hn => ?_⟩
    · -- `n = E - 1 - x`, and `ψ_m(E - (1 + x)) = -ψ_m(1 + x) = 0`
      push_cast [Nat.cast_sub (show 1 ≤ E by omega)] at hn
      obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = 1 + x := ⟨(1 + x).toNat, by omega⟩
      have huE : u ≤ (psi m).natDegree := by rw [hdeg]; omega
      have hsym := psi_coeff_symm hm huE
      rw [show (psi m).natDegree - u = n by rw [hdeg]; omega, hz u hu, neg_zero] at hsym
      exact hsym
    · push_cast [Nat.cast_sub (show 1 ≤ E by omega)] at hn
      exact coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
  · exfalso
    by_cases hp' : P
    · have := h.2.2.1 hp'; rw [if_pos hp'] at hb0; push_cast at hb0; omega
    · have := h.2.2.2 hp'; rw [if_neg hp'] at hbD; omega

end good

/-- Three equal unit values break the corner inequality at equal columns. -/
lemma not_corner_equal {a P Q K c : ℤ} (hc : c = 1 ∨ c = -1) (hα : a * P = c)
    (hβ : a * Q = c) (hK : K = c) (ha : a * a = 1) : ¬ |a * P + a * Q + K * a * a| ≤ 2 := by
  intro h
  rw [hα, hβ, hK, mul_assoc, ha] at h
  rcases hc with rfl | rfl <;> norm_num at h

/-- **Equal signs from a row.** Let a row `k` have `α = a_m(k) = c = ±1` at column `1` in every
class `1/w`. If `2DE < s < t`, both `s, t` are in classes `1/w, 1/w'` or both in classes
`-1/w, -1/w'`, there is no relation of step `1`, and `PsiFreeOne` holds, then `Φ_{pqrst}` is
not flat. -/
theorem not_flat_of_row_equal {t w' k : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hc : c = 1 ∨ c = -1)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hfree : PsiFreeOne (p * q * r) (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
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
  have hmt : p * q * r < t := by omega
  have hcop := CornerShift.coprime_of_lt hs ht hst
  have hunit : ∀ {a P : ℤ}, a * P = c → a * a = 1 := by
    intro a P h
    have hca : |c| = 1 := by rcases hc with h | h <;> subst h <;> norm_num
    have := congrArg abs h
    rw [abs_mul, hca] at this
    have haa : |a| = 1 := Int.eq_one_of_mul_eq_one_right (abs_nonneg _) this
    rcases abs_eq zero_le_one |>.1 haa with h | h <;> rw [h] <;> norm_num
  rcases hsign with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · obtain ⟨hα, hK⟩ := hrow s w (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1)
    obtain ⟨hβ, -⟩ := hrow t w' (Base.mk hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1')
    rw [hK] at hα hβ
    obtain ⟨b, hb, hG⟩ := good_one_low hm2 hst h2 hcop hsp hfree
    have h := (CornerShift.corner_flat_good hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k 1 1
      (by omega) (by omega) hb hG).2
    exact not_corner_equal hc hα hβ hK (hunit hα) h
  · obtain ⟨hα, hK⟩ := class_value_neg hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1 (by omega) hrow
    obtain ⟨hβ, -⟩ := class_value_neg hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1' (by omega)
      hrow
    rw [hDE] at hα hβ
    obtain ⟨b, hb, hG⟩ := good_one_high hm2 hst h2 hcop hsp hfree
    have h := (CornerShift.corner_flat_good hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k
      (E - 1) (E - 1) (by omega) (by omega) hb hG).2
    exact not_corner_equal hc hα hβ hK (hunit hα) h

/-- **Proposition 4A.6j (equal signs below `ms`).** Setting of Theorem 4A.6f with both classes
of the same sign, no relation of step `1`, and `ψ_m(1 + x) = 0` for every relation
`x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D`: `Φ_mst` is not flat. -/
theorem not_flat_family_equal {t w' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hfree : PsiFreeOne (p * q * r) (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, c, hc, hrow⟩ := row_col_one_family hq1 hr1
  exact not_flat_of_row_equal hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2 hc
    hrow hsign hsp hfree

/-- `PsiFreeOne` holds for long relations: `(E + 1) s + D < t`. -/
lemma psiFreeOne_long {m s t : ℕ} (hm : 2 ≤ m)
    (hlong : (m - m.totient + 1) * s + m.totient < t) :
    PsiFreeOne m m.totient (m - m.totient) s t := by
  intro x y e hrel hy1 hyE he n hn
  have hm0 : 0 < m := by omega
  have hdeg : (psi m).natDegree = m - m.totient := by have := psi_natDegree hm0; omega
  apply coeff_eq_zero_of_natDegree_lt
  rw [hdeg]
  have he' := abs_le.1 he
  -- `x s = y t + e ≥ t - D > (E + 1) s`, so `x > E + 1`
  have hlong' : (((m - m.totient + 1 : ℕ) : ℤ)) * s + m.totient < t := by exact_mod_cast hlong
  have hxs : ((m - m.totient + 1 : ℕ) : ℤ) * s < x * s := by nlinarith
  have hs0 : (0 : ℤ) < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hxs
    · exact_mod_cast h
  have hx : ((m - m.totient + 1 : ℕ) : ℤ) < x := lt_of_mul_lt_mul_right hxs hs0.le
  push_cast [Nat.cast_sub (Nat.totient_le m)] at hx
  have : ((m - m.totient : ℕ) : ℤ) < n := by
    push_cast [Nat.cast_sub (Nat.totient_le m)]; omega
  exact_mod_cast this

/-- **Proposition 4A.6j, long relations.** Equal signs are not flat once `(E + 1) s + D < t`
(instead of `ms < t`), with no relation of step `1`. -/
theorem not_flat_family_equal_long {t w' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = p * q * r - 1))
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hlong : (p * q * r - (p * q * r).totient + 1) * s + (p * q * r).totient < t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 :=
  not_flat_family_equal hp hq hr hs ht hp3 hpq hqr hq1 hr1 hw hwn hgw hw' hwn' hgw' hms hst h2
    hsign hsp (psiFreeOne_long (two_le_mul3 hp hq hr) hlong)

end Quinary.Window
