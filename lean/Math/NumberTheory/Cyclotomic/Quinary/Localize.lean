import Math.NumberTheory.Cyclotomic.Quinary.StepRows
import Math.NumberTheory.Cyclotomic.Quinary.CornerTwo

/-!
# Step one: the common localization

Setting of `not_flat_short_offset` (notes/coordinated-proof/step-one.md, "Common localization
for the unit and multiple cases"). A relation `ℓ s - t = δ` with `|δ| = e` and `a_m(e) = 1`
(the unit case `e = 1` and the multiples `pq ∣ e < r`). At the corner `(k, 1, E - 1)` with
offset `b = 0` (`δ < 0`) or `b = D` (`δ > 0`) every relation term dies except `z = -1`, which
sits at the column `E - 1 + ℓ` of `Φ_{mt}`. In a row with `α = β = a_m(k) = ±1` the corner
needs it: `[X^{t k + E - 1 + ℓ}]Φ_{mt} ≠ 0`. This is (5).
-/

open Polynomial Finset

namespace Quinary.Window

section negmod

variable {n r s w : ℕ}

/-- **The coefficient at a negative column, through `S`, modulo `m`.** As `coeff_neg_col_S` with `wc`
replaced by any `N ≡ wc (mod nr)`. For `1 ≤ c ≤ s`, `1 ≤ k < nr` and
`wc + r(n - g) + wg < nr`: `[X^{sk - c}] Φ_{nrs} = -[X^{k - wc}] (Φ_{nr} S)` if `wc ≤ k`, else `0`. -/
lemma coeff_neg_mod_S (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hs : s.Prime)
    (hsm : ¬ s ∣ n * r) (hgr : n.totient * w < r) (hw : 1 ≤ w) (hwn : w % n = 1)
    (hsw : (s * w) % (n * r) = 1) {k c N : ℕ} (hc1 : 1 ≤ c) (hcs : c ≤ s) (hN : (N : ZMod (n * r)) = w * c) (hN1 : 1 ≤ N) (hk1 : 1 ≤ k)
    (hkm : k < n * r) (hwrap : N + r * (n - n.totient) + w * n.totient < n * r) :
    (cyclotomic (n * r * s) ℤ).coeff (s * k - c)
      = -(if N ≤ k then (cyclotomic (n * r) ℤ * (expand ℤ r (psi n)
          * expand ℤ w (cyclotomic n ℤ))).coeff (k - N) else 0) := by
  have hn0 : 0 < n := by omega
  have hm2 : 2 ≤ n * r := by nlinarith [hr.two_le]
  set m := n * r with hm
  have : NeZero m := ⟨by omega⟩
  set S := expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ) with hS
  have hidx : s * k - c = s * (k - 1) + (s - c) := by
    have : s * k = s * (k - 1) + s := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      ring
    omega
  rw [hidx, class_formula hm2 hs hsm (k - 1) (s - c) (by omega), show k - 1 + 1 = k by omega]
  congr 1
  -- each term: `ψ_m((s(k-1-j) + s - c) mod m) = [X^{y_j}] S`
  have hws : (w : ZMod m) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    rw [mul_comm]; exact h
  have hinner : ∀ j ∈ range k, (psi m).coeff ((s * (k - 1 - j) + (s - c)) % m)
      = (if N + j ≤ k then S.coeff (k - N - j) else 0) := by
    intro j hj
    have hjk := mem_range.1 hj
    set y := (k - j + (m - N)) % m with hy
    have hym : y < m := Nat.mod_lt _ (by omega)
    have hcong : (s * (k - 1 - j) + (s - c)) % m = (s * y) % m := by
      rw [← ZMod.natCast_eq_natCast_iff']
      have e1 : (((k - 1 - j : ℕ) : ZMod m)) + 1 + j - k = 0 := by
        have : (k - 1 - j) + 1 + j = k := by omega
        have h := congrArg (fun x : ℕ => (x : ZMod m)) this
        push_cast at h
        rw [h]; ring
      have e2 : (((s - c : ℕ) : ZMod m)) + c - s = 0 := by
        have : (s - c) + c = s := by omega
        have h := congrArg (fun x : ℕ => (x : ZMod m)) this
        push_cast at h
        rw [h]; ring
      have e3 : (y : ZMod m) + N - k + j = 0 := by
        obtain ⟨T, hT⟩ : ∃ T, T = k - j + (m - N) := ⟨_, rfl⟩
        have h1 : ((y : ℕ) : ZMod m) = (T : ZMod m) := by
          rw [hy, ← hT, ZMod.natCast_mod]
        have h2 : T + N + j = k + m := by omega
        have h3 := congrArg (fun x : ℕ => (x : ZMod m)) h2
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero] at h3
        rw [h1]
        linear_combination h3
      push_cast
      linear_combination (s : ZMod m) * e1 + e2 - (s : ZMod m) * e3 + (c : ZMod m) * hws
        + (s : ZMod m) * hN
    rw [hcong, psi_mod_eq_S hn hr hrn hgr hw hwn hsw hym]
    split_ifs with hle
    · congr 1
      rw [hy, show k - j + (m - N) = (k - N - j) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · apply S_coeff_eq_zero hn hr hw
      rw [hy, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [sum_congr rfl fun j hj => by rw [hinner j hj]]
  have hwc1 : 1 ≤ N := hN1
  split_ifs with hwc
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    calc ∑ j ∈ range (k - N).succ,
          (cyclotomic m ℤ).coeff (j, k - N - j).1 * S.coeff (j, k - N - j).2
        = ∑ j ∈ range (k - N).succ, (cyclotomic m ℤ).coeff j
            * (if N + j ≤ k then S.coeff (k - N - j) else 0) :=
          sum_congr rfl fun j hj => by
            have := Nat.lt_succ_iff.1 (mem_range.1 hj)
            rw [if_pos (by omega)]
      _ = _ := sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => by
            rw [mem_range, Nat.lt_succ_iff, not_le] at hj'
            rw [if_neg (by omega), mul_zero]
  · exact sum_eq_zero fun j hj => by
      have := mem_range.1 hj
      rw [if_neg (by omega), mul_zero]

/-- **(6) modulo `m`.** As `coeff_neg_col`, with `N ≡ wc (mod nr)` in place of `wc`. In a class `1/w` (`s w ≡ 1 mod nr`,
`w ≡ 1 mod n`, `g w < r`), for `1 ≤ c ≤ s`, `1 ≤ k < nr` and `wc + r(n - g) + wg < nr`:
`[X^{sk - c}] Φ_{nrs} = [X^{k - wc}] Φ_n(X^w)/Φ_n(X)` if `wc ≤ k`, else `0`. -/
theorem coeff_neg_mod (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hs : s.Prime)
    (hsm : ¬ s ∣ n * r) (hgr : n.totient * w < r) (hw : 1 ≤ w) (hwn : w % n = 1)
    (hsw : (s * w) % (n * r) = 1) {k c N : ℕ} (hc1 : 1 ≤ c) (hcs : c ≤ s) (hN : (N : ZMod (n * r)) = w * c) (hN1 : 1 ≤ N) (hk1 : 1 ≤ k)
    (hkm : k < n * r) (hwrap : N + r * (n - n.totient) + w * n.totient < n * r) :
    ∃ Q : ℤ[X], cyclotomic n ℤ * Q = expand ℤ w (cyclotomic n ℤ) ∧
      (cyclotomic (n * r * s) ℤ).coeff (s * k - c) = if N ≤ k then Q.coeff (k - N) else 0 := by
  obtain ⟨Q, hQ, hprod⟩ := cyclotomic_mul_S (w := w) hn hr hrn hwn
  refine ⟨Q, hQ, ?_⟩
  rw [coeff_neg_mod_S hn hr hrn hs hsm hgr hw hwn hsw hc1 hcs hN hN1 hk1 hkm hwrap, hprod]
  split_ifs with hwc
  · rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega)]
    ring
  · rfl

/-- **(6) modulo `m`, vanishing form.** The coefficient at the negative column vanishes unless
`w c ≤ k ≤ w c + g (w - 1)`. -/
theorem coeff_neg_mod_eq_zero (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hs : s.Prime)
    (hsm : ¬ s ∣ n * r) (hgr : n.totient * w < r) (hw : 1 ≤ w) (hwn : w % n = 1)
    (hsw : (s * w) % (n * r) = 1) {k c N : ℕ} (hc1 : 1 ≤ c) (hcs : c ≤ s) (hN : (N : ZMod (n * r)) = w * c) (hN1 : 1 ≤ N) (hk1 : 1 ≤ k)
    (hkm : k < n * r) (hwrap : N + r * (n - n.totient) + w * n.totient < n * r)
    (hout : k < N ∨ N + n.totient * (w - 1) < k) :
    (cyclotomic (n * r * s) ℤ).coeff (s * k - c) = 0 := by
  obtain ⟨Q, hQ, h⟩ := coeff_neg_mod hn hr hrn hs hsm hgr hw hwn hsw hc1 hcs hN hN1 hk1 hkm hwrap
  rw [h]
  split_ifs with hwc
  · have hn0 : 0 < n := by omega
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact (expand_ne_zero (by omega)).2 (cyclotomic_ne_zero n ℤ) hQ.symm
    have hdeg : Q.natDegree = n.totient * (w - 1) := by
      have := congrArg natDegree hQ
      rw [natDegree_mul (cyclotomic_ne_zero n ℤ) hQ0, natDegree_expand, natDegree_cyclotomic] at this
      have h1 : w * n.totient = n.totient + n.totient * (w - 1) := by
        obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      have h2 : n.totient * w = w * n.totient := mul_comm _ _
      omega
    apply coeff_eq_zero_of_natDegree_lt
    rw [hdeg]; omega
  · rfl

end negmod

variable {p q r s w : ℕ}

/-- The three corner terms are `3 a b c`; a fourth term `X` must repair them. -/
lemma corner_extra {a b P Q K c X : ℤ} (hc : c = 1 ∨ c = -1) (hα : a * P = c) (hβ : b * Q = c)
    (hK : K = c) (h : |b * P + a * Q + X + K * a * b| ≤ 2) : X ≠ 0 := by
  intro hX
  rw [hX, add_zero] at h
  exact not_corner hc hα hβ hK h

/-- **`GoodZA1` at the localization corner.** Every relation is a multiple `z (ℓ, 1, δ)`; the
offset kills `z ≥ 1`, the columns kill `z ≤ -2`, and `z = -1` is the exception
(`ψ_m(E - 1 + ℓ) = 0` as `ℓ ≥ 2`). -/
lemma good_loc (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp3 : 3 ≤ p)
    (hpq : p < q) (hqr : q < r) {t b e ℓ k : ℕ} {δ : ℤ} (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hrel : (ℓ : ℤ) * s - t = δ) (hδe : |δ| = e) (he1 : 1 ≤ e) (heD : e ≤ (p * q * r).totient) (hℓ : 2 ≤ ℓ)
    (hb : (δ < 0 ∧ b = 0) ∨ (0 ≤ δ ∧ b = (p * q * r).totient)) :
    CornerShift.GoodZA1 (p * q * r) (p * q * r).totient (p * q * r - (p * q * r).totient) s t
      k 1 (p * q * r - (p * q * r).totient - 1) b ℓ δ := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  set D := (p * q * r).totient with hD
  set E := p * q * r - D with hE
  have hDE : (psi (p * q * r)).natDegree = E := by have := psi_natDegree hm0; omega
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by
    have := Nat.totient_lt (p * q * r) (by have := two_le_mul3 hp hq hr; omega); omega
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
  intro x y e' hrel' hy he' hb0 hbD
  have hmul : x = y * ℓ ∧ e' = y * δ := by
    have hk : (x - y * ℓ) * s = e' - y * δ := by linear_combination hrel' - y * hrel
    have hyδ : |y * δ| ≤ E * e := by
      rw [abs_mul, hδe]; exact mul_le_mul_of_nonneg_right hy (by positivity)
    have hEe : (E : ℤ) * e ≤ E * D := mul_le_mul_of_nonneg_left (by exact_mod_cast heD) (by positivity)
    have hlt : |e' - y * δ| < s := by
      have := abs_sub e' (y * δ)
      nlinarith
    have hk0 : x - y * ℓ = 0 := by
      by_contra hk0
      have h1 : (s : ℤ) ≤ |(x - y * ℓ) * s| := by
        rw [abs_mul, abs_of_pos hs0]
        exact le_mul_of_one_le_left hs0.le (Int.one_le_abs hk0)
      rw [hk] at h1; omega
    refine ⟨by omega, ?_⟩
    rw [hk0, zero_mul] at hk; omega
  obtain ⟨rfl, rfl⟩ := hmul
  have hδabs : δ = e ∨ δ = -e := by
    rcases le_or_gt 0 δ with h | h
    · left; rw [← hδe, abs_of_nonneg h]
    · right; rw [← hδe, abs_of_neg h]; ring
  rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
  · rcases eq_or_lt_of_le (show y ≤ -1 by omega) with hy1 | hy1
    · -- `z = -1`: the exception
      subst hy1
      refine Or.inr (Or.inr (Or.inr ⟨by ring, rfl, by ring, fun n hn => ?_⟩))
      exact coeff_eq_zero_of_natDegree_lt (by rw [hDE]; omega)
    · -- `z ≤ -2`
      refine Or.inr (Or.inr (Or.inl ⟨fun n hn => by omega, fun n hn => Or.inl ?_⟩))
      have hyl : y * (ℓ : ℤ) ≤ -2 := by nlinarith
      exact coeff_eq_zero_of_natDegree_lt (by rw [hDE]; omega)
  · subst hy0; left; simp
  · -- `z ≥ 1` leaves `[0, D]`
    exfalso
    have hye : (e : ℤ) ≤ y * e := le_mul_of_one_le_left (by positivity) (by omega)
    have he1' : (1 : ℤ) ≤ e := by exact_mod_cast he1
    rcases hb with ⟨hδ, rfl⟩ | ⟨hδ, rfl⟩
    · have h : δ = -e := by rcases hδabs with h | h <;> omega
      have : y * δ = -(y * e) := by rw [h]; ring
      push_cast at hb0; omega
    · have h : δ = e := by rcases hδabs with h | h <;> omega
      have : y * δ = y * e := by rw [h]
      omega

/-- **(5), class of `s` positive.** Let `s ≡ 1/w`, `t ≡ -1/w'` (opposite classes), `ℓ s - t = δ`
with `|δ| = e ≥ 1`, `a_m(e) = 1`, `ℓ ≥ 2`, and let the row `k` have `α = a_m(k) = c = ±1` at
column `1` in every class `1/w`. If `Φ_mst` is flat then `[X^{t k + E - 1 + ℓ}]Φ_{mt} ≠ 0`. -/
theorem loc_extra {t w' e ℓ k : ℕ} {δ c : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
    (hrel : (ℓ : ℤ) * s - t = δ) (hδe : |δ| = e) (he1 : 1 ≤ e) (heD : e ≤ (p * q * r).totient)
    (hae : (cyclotomic (p * q * r) ℤ).coeff e = 1) (hℓ : 2 ≤ ℓ) (hc : c = 1 ∨ c = -1)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c)
    (hflat : ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1) :
    (cyclotomic (p * q * r * t) ℤ).coeff
      (t * k + (p * q * r - (p * q * r).totient - 1) + ℓ) ≠ 0 := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hmt : p * q * r < t := by omega
  obtain ⟨h1, h1'⟩ := hsign
  have Hs := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
  set D := (p * q * r).totient with hDdef
  set E := p * q * r - D with hEdef
  have hDE : (psi (p * q * r)).natDegree = E := by omega
  obtain ⟨hα, hK⟩ := hrow s w Hs
  rw [hK] at hα
  obtain ⟨hβ, -⟩ := class_value_neg hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1'
    (k := k) (i := 1) (c := c) (by omega) hrow
  rw [hDE] at hβ
  have hsym : ∀ n, n ≤ D → (cyclotomic (p * q * r) ℤ).coeff (D - n)
      = (cyclotomic (p * q * r) ℤ).coeff n := fun n hn => Column.cyclotomic_coeff_symm hm2 hn
  obtain ⟨b, b1, hbD, hb, hb1, hab, hab1⟩ : ∃ b b1 : ℕ, b ≤ D
      ∧ ((δ < 0 ∧ b = 0) ∨ (0 ≤ δ ∧ b = D)) ∧ (b1 : ℤ) = b - δ
      ∧ (cyclotomic (p * q * r) ℤ).coeff b = 1 ∧ (cyclotomic (p * q * r) ℤ).coeff b1 = 1 := by
    rcases lt_or_ge δ 0 with hδ | hδ
    · have : δ = -e := by rw [← hδe, abs_of_neg hδ]; ring
      exact ⟨0, e, by omega, Or.inl ⟨hδ, rfl⟩, by rw [this]; push_cast; ring,
        cyclotomic_coeff_zero ℤ hm2, hae⟩
    · have : δ = e := by rw [← hδe, abs_of_nonneg hδ]
      refine ⟨D, D - e, le_rfl, Or.inr ⟨hδ, rfl⟩, by rw [this]; push_cast [Nat.cast_sub heD]; ring,
        ?_, by rw [hsym e heD, hae]⟩
      rw [hDdef, ← natDegree_cyclotomic (p * q * r) ℤ]
      exact (cyclotomic.monic (p * q * r) ℤ).coeff_natDegree
  have hG := good_loc (k := k) hp hq hr hs hp3 hpq hqr hst h2 hrel hδe he1 heD hℓ hb
  have h := (CornerShift.corner_flat_goodA1 hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k 1
    (E - 1) (by omega) (by omega) hbD le_rfl (by omega) hrel hb1 hG).2
  rw [hab, hab1, Nat.sub_self] at h
  simp only [one_mul] at h
  have hX := corner_extra hc hα hβ hK h
  exact right_ne_zero_of_mul hX

/-- **(6) at the column `E - 1 + ℓ` of a class `-1/w'`.** Let `t' ≡ -t` be in the class `1/w'`
(`Base t' w'`), `ℓ ≥ 1`, `E - 1 + ℓ < t`, and `N ≥ 1` with `N ≡ 1 + w'(ℓ - 1) (mod m)` and
`N + r(n - g) + w' g < m`. Then `[X^{t k + E - 1 + ℓ}]Φ_{mt} = 0` unless
`N ≤ k + 1 ≤ N + g(w' - 1)`. -/
lemma coeff_col_reflect_zero {t t' w' ℓ k N : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hmt : p * q * r < t)
    (B : Base p q r t' w') (hsum : (t' + t) % (p * q * r) = 0) (hℓ : 1 ≤ ℓ)
    (hct : p * q * r - (p * q * r).totient - 1 + ℓ < t) (hk : k + 1 < p * q * r)
    (hN1 : 1 ≤ N) (hN : (N : ZMod (p * q * r)) = 1 + w' * ((ℓ - 1 : ℕ) : ZMod (p * q * r)))
    (hwrap : N + r * (p * q - (p * q).totient) + w' * (p * q).totient < p * q * r)
    (hout : k + 1 < N ∨ N + (p * q).totient * (w' - 1) < k + 1) :
    (cyclotomic (p * q * r * t) ℤ).coeff (t * k + (p * q * r - (p * q * r).totient - 1 + ℓ))
      = 0 := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have : NeZero (p * q * r) := ⟨by omega⟩
  have hD := psi_natDegree hm0
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have hrn : ¬ r ∣ p * q := r_ndvd hp hq hpq hqr hr
  set m := p * q * r with hm
  set E := m - m.totient with hE
  have hEm : E < m := by have := Nat.totient_pos.2 hm0; omega
  -- the reflected column `c' ≡ 1 - ℓ`
  obtain ⟨A, ρ, hρ, hAρ⟩ : ∃ A ρ, ρ < m ∧ ℓ - 1 = m * A + ρ :=
    ⟨(ℓ - 1) / m, (ℓ - 1) % m, Nat.mod_lt _ hm0, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨c', hc'm, hcc'⟩ : ∃ c', c' < m ∧ ∃ A', ρ + c' = m * A' := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · exact ⟨0, hm0, 0, by omega⟩
    · exact ⟨m - ρ, by omega, 1, by omega⟩
  obtain ⟨A', hA'⟩ := hcc'
  have hcc : (m - m.totient - 1 + ℓ + c') % m = (psi m).natDegree := by
    have hDE' : (psi m).natDegree = E := by omega
    have hE1 : 1 ≤ E := by have := Nat.totient_lt m (by omega); omega
    rw [hDE', show m - m.totient - 1 + ℓ + c' = E + m * (A + A') by
      rw [← hE]; have := Nat.mul_add m A A'; omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hEm]
  have hmt' : m < t' := B.hms
  have hrefl := KaplanReflect.coeff_reflect hm2 ht B.hs (hdiv hmt) (hdiv hmt')
    (by rw [add_comm]; exact hsum) k hct (by omega) hcc
  -- `t' k + c' = t'(k + 1) - (t' - c')`
  have hidx : t' * k + c' = t' * (k + 1) - (t' - c') := by
    rw [Nat.mul_add, mul_one]; omega
  have hNc : (N : ZMod (p * q * r)) = w' * ((t' - c' : ℕ) : ZMod (p * q * r)) := by
    have hsw : (t' : ZMod m) * w' = 1 := by
      have h := congrArg (fun x : ℕ => (x : ZMod m)) B.hsw
      simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using h
    have h0 : ((ℓ - 1 : ℕ) : ZMod m) + c' = 0 := by
      have h := congrArg (fun x : ℕ => (x : ZMod m)) (show (ℓ - 1) + c' = m * (A + A') by
        have := Nat.mul_add m A A'; omega)
      push_cast at h; rw [h, ZMod.natCast_self, zero_mul]
    rw [hN, Nat.cast_sub (show c' ≤ t' by omega)]
    linear_combination (w' : ZMod m) * h0 - hsw
  have hz := coeff_neg_mod_eq_zero hn2 hr hrn B.hs (hdiv hmt') B.hgw (by have := B.hw; omega)
    B.hwn B.hsw (k := k + 1) (c := t' - c') (by omega) (by omega) hNc hN1 (by omega) hk hwrap hout
  rw [← hidx, hrefl] at hz
  exact neg_eq_zero.1 hz

/-- **Localization, first part.** Opposite classes `s ≡ 1/w`, `t ≡ -1/w'`, a relation
`ℓ s - t = δ` with `|δ| = e ≥ 1`, `a_m(e) = 1`, `ℓ ≥ 2`. If `Φ_mst` is flat then every
`N ≥ 1` with `N ≡ 1 + w'(ℓ - 1) (mod m)` has `N + r(n - g) + w' g ≥ m`: in the paper's terms
`X = W(1 - ℓ) mod m` is at most `(q + p - 1) r + g W`. -/
theorem loc_wrap {t w' e ℓ N : ℕ} {δ : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
    (hrel : (ℓ : ℤ) * s - t = δ) (hδe : |δ| = e) (he1 : 1 ≤ e) (heD : e ≤ (p * q * r).totient)
    (hae : (cyclotomic (p * q * r) ℤ).coeff e = 1) (hℓ : 2 ≤ ℓ)
    (hflat : ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1)
    (hN1 : 1 ≤ N) (hN : (N : ZMod (p * q * r)) = 1 + w' * ((ℓ - 1 : ℕ) : ZMod (p * q * r))) :
    p * q * r ≤ N + r * (p * q - (p * q).totient) + w' * (p * q).totient := by
  by_contra hwrap
  push_neg at hwrap
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hmt : p * q * r < t := by omega
  obtain ⟨h1, h1'⟩ := hsign
  obtain ⟨t', B', hsum⟩ := exists_neg_prime hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1'
  set D := (p * q * r).totient with hDdef
  set E := p * q * r - D with hEdef
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hEm : E < p * q * r := by omega
  -- `E - 1 + ℓ < t`
  have hct : E - 1 + ℓ < t := by
    have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
    have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
    have hδD : δ ≤ D := by have := le_abs_self δ; omega
    have hst' : (s : ℤ) + 1 ≤ t := by exact_mod_cast hst
    have hE1 : 1 ≤ E := by
      have := Nat.totient_lt (p * q * r) (by have := two_le_mul3 hp hq hr; omega); omega
    have hD1' : (1 : ℤ) ≤ D := by exact_mod_cast hD1
    have hE1' : (1 : ℤ) ≤ E := by exact_mod_cast hE1
    have hEs : (E : ℤ) + 1 ≤ s := by nlinarith
    have hDs : (D : ℤ) + 1 ≤ s := by nlinarith
    have hts : ((s : ℤ) + 1) * (s - 1) ≤ t * (s - 1) := mul_le_mul_of_nonneg_right hst' (by omega)
    have hEs2 : (E : ℤ) * s ≤ (s - 1) * s := mul_le_mul_of_nonneg_right (by omega) hs0.le
    have key : ((E : ℤ) + ℓ) * s < (t + 1) * s := by nlinarith
    have : (E : ℤ) + ℓ < t + 1 := lt_of_mul_lt_mul_right key hs0.le
    omega
  -- the two rows
  have hg := totient_pq hp hq (by omega)
  obtain ⟨-, hgq⟩ := k0_le_totient hp hq hp3 hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hgw1 : (p * q).totient * (w' - 1) + (p * q).totient = (p * q).totient * w' := by
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w' = w₁ + 1 := ⟨w' - 1, by omega⟩
    rw [hw₁, Nat.add_sub_cancel]; ring
  have hqrm : q * r + r ≤ p * q * r := by
    have : (q + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul, one_mul] at this; exact this
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hK0m : (q - p + 1) * r + r ≤ p * q * r := by
    have : (q - p + 1 + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r
      (by have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega)
    rw [add_mul, one_mul] at this; exact this
  have hrow : ∀ (k : ℕ) (c : ℤ), (c = 1 ∨ c = -1) → (∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c) →
      (cyclotomic (p * q * r * t) ℤ).coeff (t * k + (E - 1) + ℓ) ≠ 0 := fun k c hc hrw =>
    loc_extra (k := k) (c := c) hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2
      ⟨h1, h1'⟩ hrel hδe he1 heD hae hℓ hc hrw hflat
  have hz : ∀ k : ℕ, k + 1 < p * q * r →
      (k + 1 < N ∨ N + (p * q).totient * (w' - 1) < k + 1) →
      (cyclotomic (p * q * r * t) ℤ).coeff (t * k + (E - 1 + ℓ)) = 0 := fun k hk hout =>
    coeff_col_reflect_zero (k := k) hp hq hr ht hp3 hpq hqr hmt B' hsum (by omega) hct hk hN1 hN
      hwrap hout
  have h0 := hrow _ 1 (Or.inl rfl) fun s w H => H.col_one_k0 hq1 hr1
  rcases hr1 with hr1 | hr1
  · have h1r := hrow _ 1 (Or.inl rfl) fun s w H => H.col_one_pos hr1
    by_cases hA : (q - p + 1) * r - (p * q - q) + 1 < N
        ∨ N + (p * q).totient * (w' - 1) < (q - p + 1) * r - (p * q - q) + 1
    · exact h0 (by rw [add_assoc]; exact hz _ (by omega) hA)
    · exact h1r (by rw [add_assoc]; exact hz _ (by omega) (by omega))
  · have h1r := hrow _ (-1) (Or.inr rfl) fun s w H => H.col_one_neg hq1 hr1
    have hqK : (q - p + 1) * r + 2 * r ≤ q * r := by
      have : (q - p + 1 + 2) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; exact this
    by_cases hA : (q - p + 1) * r - (p * q - q) + 1 < N
        ∨ N + (p * q).totient * (w' - 1) < (q - p + 1) * r - (p * q - q) + 1
    · exact h0 (by rw [add_assoc]; exact hz _ (by omega) hA)
    · exact h1r (by rw [add_assoc]; exact hz _ (by omega) (by omega))

/-! ## The mirror arrangement `s ≡ -1/w`, `t ≡ 1/w'`

Corner `(k, E - 1, 1)`. The surviving relation term is `z = 1`, at the column `1 - ℓ` of
`Φ_{mt}`, i.e. `[X^{t k - (ℓ - 1)}]Φ_{mt}`, with `ψ_m(E) = 1`; it is a negative column of the
class `1/w'` itself, with `N ≡ w'(ℓ - 1)`. -/

lemma psi_coeff_top {m : ℕ} : (psi m).coeff (psi m).natDegree = 1 :=
  (monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ).coeff_natDegree

/-- **`GoodZA2` at the mirror corner.** -/
lemma good_loc_neg (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp3 : 3 ≤ p)
    (hpq : p < q) (hqr : q < r) {t b e ℓ k : ℕ} {δ : ℤ} (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hrel : (ℓ : ℤ) * s - t = δ) (hδe : |δ| = e) (he1 : 1 ≤ e) (heD : e ≤ (p * q * r).totient)
    (hℓ : 2 ≤ ℓ) (hb : (0 < δ ∧ b = 0) ∨ (δ ≤ 0 ∧ b = (p * q * r).totient)) :
    CornerShift.GoodZA2 (p * q * r) (p * q * r).totient (p * q * r - (p * q * r).totient) s t
      k (p * q * r - (p * q * r).totient - 1) 1 b ℓ δ := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  set D := (p * q * r).totient with hD
  set E := p * q * r - D with hE
  have hDE : (psi (p * q * r)).natDegree = E := by have := psi_natDegree hm0; omega
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by
    have := Nat.totient_lt (p * q * r) (by have := two_le_mul3 hp hq hr; omega); omega
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
  intro x y e' hrel' hy he' hb0 hbD
  have hmul : x = y * ℓ ∧ e' = y * δ := by
    have hk : (x - y * ℓ) * s = e' - y * δ := by linear_combination hrel' - y * hrel
    have hyδ : |y * δ| ≤ E * e := by
      rw [abs_mul, hδe]; exact mul_le_mul_of_nonneg_right hy (by positivity)
    have hEe : (E : ℤ) * e ≤ E * D := mul_le_mul_of_nonneg_left (by exact_mod_cast heD) (by positivity)
    have hlt : |e' - y * δ| < s := by
      have := abs_sub e' (y * δ)
      nlinarith
    have hk0 : x - y * ℓ = 0 := by
      by_contra hk0
      have h1 : (s : ℤ) ≤ |(x - y * ℓ) * s| := by
        rw [abs_mul, abs_of_pos hs0]
        exact le_mul_of_one_le_left hs0.le (Int.one_le_abs hk0)
      rw [hk] at h1; omega
    refine ⟨by omega, ?_⟩
    rw [hk0, zero_mul] at hk; omega
  obtain ⟨rfl, rfl⟩ := hmul
  have hδabs : δ = e ∨ δ = -e := by
    rcases le_or_gt 0 δ with h | h
    · left; rw [← hδe, abs_of_nonneg h]
    · right; rw [← hδe, abs_of_neg h]; ring
  have he1' : (1 : ℤ) ≤ e := by exact_mod_cast he1
  rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
  · -- `z ≤ -1` leaves `[0, D]`
    exfalso
    have hye : (e : ℤ) ≤ -y * e := le_mul_of_one_le_left (by positivity) (by omega)
    rcases hb with ⟨hδ, rfl⟩ | ⟨hδ, rfl⟩
    · have h : δ = e := by rcases hδabs with h | h <;> omega
      have : y * δ = -(-y * e) := by rw [h]; ring
      push_cast at hb0; omega
    · have h : δ = -e := by rcases hδabs with h | h <;> omega
      have : y * δ = -y * e := by rw [h]; ring
      omega
  · subst hy0; left; simp
  · rcases eq_or_lt_of_le (show 1 ≤ y by omega) with hy1 | hy1
    · -- `z = 1`: the exception
      subst hy1
      exact Or.inr (Or.inr (Or.inr ⟨by ring, rfl, by ring, fun n hn => by push_cast at hn; omega⟩))
    · -- `z ≥ 2`
      refine Or.inr (Or.inr (Or.inl ⟨fun n hn => ?_, fun n hn => by
        have hyl : (2 : ℤ) ≤ y * ℓ := by nlinarith
        push_cast at hn; omega⟩))
      exact coeff_eq_zero_of_natDegree_lt (by rw [hDE]; push_cast at hn; omega)

/-- **(5), mirror.** `s ≡ -1/w`, `t ≡ 1/w'`: `[X^{t k + 1 - ℓ}]Φ_{mt} ≠ 0`. -/
theorem loc_extra_neg {t w' e ℓ k : ℕ} {δ c : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1)
    (hrel : (ℓ : ℤ) * s - t = δ) (hδe : |δ| = e) (he1 : 1 ≤ e) (heD : e ≤ (p * q * r).totient)
    (hae : (cyclotomic (p * q * r) ℤ).coeff e = 1) (hℓ : 2 ≤ ℓ) (hk1 : 1 ≤ k)
    (hc : c = 1 ∨ c = -1)
    (hrow : ∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c)
    (hflat : ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1) :
    (cyclotomic (p * q * r * t) ℤ).coeff (t * k + 1 - ℓ) ≠ 0 := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hmt : p * q * r < t := by omega
  obtain ⟨h1, h1'⟩ := hsign
  have Ht := Base.mk hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1'
  set D := (p * q * r).totient with hDdef
  set E := p * q * r - D with hEdef
  have hDE : (psi (p * q * r)).natDegree = E := by omega
  obtain ⟨hβ, hK⟩ := hrow t w' Ht
  rw [hK] at hβ
  obtain ⟨hα, -⟩ := class_value_neg hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    (k := k) (i := 1) (c := c) (by omega) hrow
  rw [hDE] at hα
  have hsym : ∀ n, n ≤ D → (cyclotomic (p * q * r) ℤ).coeff (D - n)
      = (cyclotomic (p * q * r) ℤ).coeff n := fun n hn => Column.cyclotomic_coeff_symm hm2 hn
  obtain ⟨b, b1, hbD, hb, hb1, hab, hab1⟩ : ∃ b b1 : ℕ, b ≤ D
      ∧ ((0 < δ ∧ b = 0) ∨ (δ ≤ 0 ∧ b = D)) ∧ (b1 : ℤ) = b + δ
      ∧ (cyclotomic (p * q * r) ℤ).coeff b = 1 ∧ (cyclotomic (p * q * r) ℤ).coeff b1 = 1 := by
    rcases lt_or_ge 0 δ with hδ | hδ
    · have : δ = e := by rw [← hδe, abs_of_pos hδ]
      exact ⟨0, e, by omega, Or.inl ⟨hδ, rfl⟩, by rw [this]; push_cast; ring,
        cyclotomic_coeff_zero ℤ hm2, hae⟩
    · have : δ = -e := by rw [← hδe, abs_of_nonpos hδ]; ring
      refine ⟨D, D - e, le_rfl, Or.inr ⟨hδ, rfl⟩, by rw [this]; push_cast [Nat.cast_sub heD]; ring,
        ?_, by rw [hsym e heD, hae]⟩
      rw [hDdef, ← natDegree_cyclotomic (p * q * r) ℤ]
      exact (cyclotomic.monic (p * q * r) ℤ).coeff_natDegree
  have hG := good_loc_neg (k := k) hp hq hr hs hp3 hpq hqr hst h2 hrel hδe he1 heD hℓ hb
  have hℓt : ℓ ≤ t * k + 1 := by
    have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
    have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
    have hδD : δ ≤ D := by have := le_abs_self δ; omega
    have : (ℓ : ℤ) ≤ t := by nlinarith
    have : t ≤ t * k := Nat.le_mul_of_pos_right t hk1
    omega
  have h := (CornerShift.corner_flat_goodA2 hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k (E - 1)
    1 (by omega) (by omega) hbD hℓt (by omega) hrel hb1 hG).2
  have hψE : (psi (p * q * r)).coeff (E - 1 + 1) = 1 := by
    rw [show E - 1 + 1 = E by omega, ← hDE]; exact psi_coeff_top
  rw [hab, hab1, hψE] at h
  simp only [one_mul] at h
  exact corner_extra hc hα hβ hK h

/-- **Localization, first part, mirror.** `s ≡ -1/w`, `t ≡ 1/w'`: if `Φ_mst` is flat then every
`N ≥ 1` with `N ≡ w'(ℓ - 1) (mod m)` has `N + r(n - g) + w' g ≥ m`. -/
theorem loc_wrap_neg {t w' e ℓ N : ℕ} {δ : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1)
    (hrel : (ℓ : ℤ) * s - t = δ) (hδe : |δ| = e) (he1 : 1 ≤ e) (heD : e ≤ (p * q * r).totient)
    (hae : (cyclotomic (p * q * r) ℤ).coeff e = 1) (hℓ : 2 ≤ ℓ)
    (hflat : ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1)
    (hN1 : 1 ≤ N) (hN : (N : ZMod (p * q * r)) = w' * ((ℓ - 1 : ℕ) : ZMod (p * q * r))) :
    p * q * r ≤ N + r * (p * q - (p * q).totient) + w' * (p * q).totient := by
  by_contra hwrap
  push_neg at hwrap
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hmt : p * q * r < t := by omega
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have hrn : ¬ r ∣ p * q := r_ndvd hp hq hpq hqr hr
  obtain ⟨h1, h1'⟩ := hsign
  set D := (p * q * r).totient with hDdef
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hℓt : ℓ - 1 ≤ t := by
    have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
    have hδD : δ ≤ D := by have := le_abs_self δ; omega
    have hDs : (D : ℤ) < s := by
      have h2' : 2 * (D : ℤ) * (p * q * r - D : ℕ) < s := by exact_mod_cast h2
      have : (1 : ℤ) ≤ (p * q * r - D : ℕ) := by
        have := Nat.totient_lt (p * q * r) (by have := two_le_mul3 hp hq hr; omega)
        exact_mod_cast (show 1 ≤ p * q * r - D by omega)
      nlinarith
    have : (ℓ : ℤ) ≤ t := by nlinarith
    omega
  have hg := totient_pq hp hq (by omega)
  obtain ⟨-, hgq⟩ := k0_le_totient hp hq hp3 hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hgw1 : (p * q).totient * (w' - 1) + (p * q).totient = (p * q).totient * w' := by
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w' = w₁ + 1 := ⟨w' - 1, by omega⟩
    rw [hw₁, Nat.add_sub_cancel]; ring
  have hqrm : q * r + r ≤ p * q * r := by
    have : (q + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul, one_mul] at this; exact this
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hK0m : (q - p + 1) * r + r ≤ p * q * r := by
    have : (q - p + 1 + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r
      (by have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega)
    rw [add_mul, one_mul] at this; exact this
  have hrow : ∀ (k : ℕ) (c : ℤ), 1 ≤ k → (c = 1 ∨ c = -1) → (∀ s w, Base p q r s w →
        (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
          = (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k = c) →
      (cyclotomic (p * q * r * t) ℤ).coeff (t * k + 1 - ℓ) ≠ 0 := fun k c hk hc hrw =>
    loc_extra_neg (k := k) (c := c) hp hq hr hs ht hp3 hpq hqr hw hwn hgw hw' hwn' hgw' hms hst h2
      ⟨h1, h1'⟩ hrel hδe he1 heD hae hℓ hk hc hrw hflat
  have hz : ∀ k : ℕ, 1 ≤ k → k < p * q * r →
      (k < N ∨ N + (p * q).totient * (w' - 1) < k) →
      (cyclotomic (p * q * r * t) ℤ).coeff (t * k + 1 - ℓ) = 0 := fun k hk hkm hout => by
    have hidx : t * k + 1 - ℓ = t * k - (ℓ - 1) := by omega
    rw [hidx]
    exact coeff_neg_mod_eq_zero hn2 hr hrn ht (hdiv hmt) hgw' (by omega) hwn' h1' (k := k)
      (c := ℓ - 1) (by omega) hℓt hN hN1 hk hkm hwrap hout
  have hnw : p * q < w' := by
    by_contra hc
    rcases Nat.lt_or_ge w' (p * q) with h | h
    · rw [Nat.mod_eq_of_lt h] at hwn'; omega
    · rw [show w' = p * q by omega, Nat.mod_self] at hwn'; omega
  have hwg : w' ≤ (p * q).totient * w' := Nat.le_mul_of_pos_left w' (Nat.totient_pos.2 (by omega))
  have h0 := hrow _ 1 (by omega) (Or.inl rfl) fun s w H => H.col_one_k0 hq1 hr1
  rcases hr1 with hr1 | hr1
  · have h1r := hrow _ 1 (by omega) (Or.inl rfl) fun s w H => H.col_one_pos hr1
    by_cases hA : (q - p + 1) * r - (p * q - q) < N
        ∨ N + (p * q).totient * (w' - 1) < (q - p + 1) * r - (p * q - q)
    · exact h0 (hz _ (by omega) (by omega) hA)
    · exact h1r (hz _ (by omega) (by omega) (by omega))
  · have hrq : r ≤ q * r := Nat.le_mul_of_pos_left r hq.pos
    have h1r := hrow _ (-1) (by omega) (Or.inr rfl) fun s w H => H.col_one_neg hq1 hr1
    have hqK : (q - p + 1) * r + 2 * r ≤ q * r := by
      have : (q - p + 1 + 2) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; exact this
    by_cases hA : (q - p + 1) * r - (p * q - q) < N
        ∨ N + (p * q).totient * (w' - 1) < (q - p + 1) * r - (p * q - q)
    · exact h0 (hz _ (by omega) (by omega) hA)
    · exact h1r (hz _ (by omega) (by omega) (by omega))

end Quinary.Window
