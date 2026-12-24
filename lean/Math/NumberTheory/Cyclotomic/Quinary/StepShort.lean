import Math.NumberTheory.Cyclotomic.Quinary.RowZero
import Math.NumberTheory.Cyclotomic.Quinary.CornerAny

/-!
# Step one, short offsets (step-one proof, "The short offsets")

Setting of the step-one proof: `5 ≤ p < q < r < s < t` primes, `q ≡ -1 (mod p)`,
`r ≡ ±1 (mod pq)`, `s ≡ 1/w`, `t ≡ -1/w' (mod m)` (opposite signs), `2DE < s < t`, and a
relation of step one, `ℓ s - t = δ`. If `2 ≤ |δ| < p` or `|δ| = q`, then `Φ_mst` is not flat
(`not_flat_short_offset`).

The corner is `(1, E - 1)` in row `k₀` at the offset `u = p - |δ|` (`a_u = 1`, `a_{u+|δ|} = a_p = 0`)
or `u = q` (`a_q = -1`, `a_{2q} = 0`), taken as `b = u` or `b = D - u` by the sign of `δ`
(`CornerShift.corner_flat_goodA`). The relation terms are the multiples `z (ℓ, 1, δ)`. The term
`z = -1` meets `a_{u+|δ|} = 0`; the terms `z ≤ -2` meet zeros of `ψ_m` at both columns; the terms
`z ≥ 1` have `z |δ| ≤ u`, so `2 ≤ 1 + z ≤ p - 2`, where `ψ_m(1 + z) = 0` and the parent
coefficient `[X^{s k₀ + 1 + z}] Φ_ms` is `0` (`Base.coeff_k0_zero`). The surviving term is
`a_u (P_1 ψ_m(E - 1) + ψ_m(1) Q_{E-1} + a_m(k₀) ψ_m(1) ψ_m(E - 1))`, of absolute value `3`.

Notes: notes/coordinated-proof/step-one.md.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- `ψ_pqr(n) = 0` for `2 ≤ n < p`. -/
lemma psi_pqr_small (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {n : ℕ} (hn2 : 2 ≤ n) (hnp : n < p) : (psi (p * q * r)).coeff n = 0 := by
  rw [psi_pqr_lt_r hp hq hr hpq hqr (by omega), coeff_lt_q hp hq hpq (by omega) (by omega),
    if_neg (Nat.not_dvd_of_pos_of_lt (by omega) hnp),
    if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  ring

/-- **The relation terms of the short-offset corner.** With `ℓ s - t = δ`, `|δ| = e`, and an
offset `b` such that `b + z δ ∈ [0, D]` forces `z e ≤ u`, where `u` keeps `1 + z ≤ p - 2`, and
`a_m(b - δ) = 0`, the corner `(1, E - 1)` of row `k₀` is good. -/
lemma good_short (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp3 : 3 ≤ p)
    (hpq : p < q) (hqr : q < r) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {t b u e : ℕ} {ℓ δ : ℤ}
    (H : Base p q r s w) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hrel : ℓ * s - t = δ) (hδe : |δ| = e) (heD : e ≤ (p * q * r).totient)
    (hbz : ∀ z : ℤ, 0 ≤ (b : ℤ) + z * δ → (b : ℤ) + z * δ ≤ (p * q * r).totient → z * e ≤ u)
    (hu : ∀ z : ℕ, 1 ≤ z → z * e ≤ u → z + 1 ≤ p - 2)
    (hb1 : ∀ n : ℕ, (n : ℤ) = b - δ → (cyclotomic (p * q * r) ℤ).coeff n = 0) :
    CornerShift.GoodZA (p * q * r) (p * q * r).totient (p * q * r - (p * q * r).totient) s t
      ((q - p + 1) * r - (p * q - q)) 1 (p * q * r - (p * q * r).totient - 1) b := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  set D := (p * q * r).totient with hD
  set E := p * q * r - D with hE
  have hDE : (psi (p * q * r)).natDegree = E := by have := psi_natDegree hm0; omega
  have hD1 : 1 ≤ D := Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by
    have := Nat.totient_lt (p * q * r) (by have := two_le_mul3 hp hq hr; omega); omega
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have hst' : (s : ℤ) < t := by exact_mod_cast hst
  have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
  have hDs : (D : ℤ) < s := by nlinarith
  -- `ℓ ≥ 1`
  have hℓ : 1 ≤ ℓ := by
    by_contra hc
    have : ℓ * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hs0.le
    have hδ' : -(e : ℤ) ≤ δ := by have := neg_abs_le δ; omega
    have heD' : (e : ℤ) ≤ D := by exact_mod_cast heD
    omega
  intro x y e' hrel' hy he' hb0 hbD
  -- every relation is a multiple of `(ℓ, 1, δ)`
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
  rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
  · rcases eq_or_lt_of_le (show y ≤ -1 by omega) with hy1 | hy1
    · -- `z = -1`: `a_m(b - δ) = 0`
      subst hy1
      exact Or.inr (Or.inl fun n hn => hb1 n (by rw [hn]; ring))
    · -- `z ≤ -2`: both columns outside the support of `ψ_m`
      refine Or.inr (Or.inr ⟨fun n hn => by omega, fun n hn => Or.inl ?_⟩)
      have hyl : y * ℓ ≤ -2 := by nlinarith
      exact coeff_eq_zero_of_natDegree_lt (by rw [hDE]; omega)
  · subst hy0; left; simp
  · -- `z ≥ 1`: `2 ≤ 1 + z ≤ p - 2`
    have hze := hbz y hb0 hbD
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, y = z := ⟨y.toNat, by omega⟩
    have hz := hu z (by omega) (by exact_mod_cast hze)
    refine Or.inr (Or.inr ⟨fun n hn => ?_, fun n hn => Or.inr fun N hN => ?_⟩)
    · have : n = 1 + z := by omega
      subst this
      exact psi_pqr_small hp hq hr hpq hqr (by omega) (by omega)
    · have : N = s * ((q - p + 1) * r - (p * q - q)) + (1 + z) := by
        have : (N : ℤ) = ((s * ((q - p + 1) * r - (p * q - q)) + (1 + z) : ℕ) : ℤ) := by
          rw [hN]; push_cast; ring
        exact_mod_cast this
      rw [this]
      exact H.coeff_k0_zero hq1 hr1 (by omega) (by omega)

/-- **The short-offset corner.** Given an offset `u` with `a_m(u) = ±1`, `a_m(u + e) = 0`,
`u + e ≤ D` and `z e ≤ u ⇒ 1 + z ≤ p - 2` for `z ≥ 1`, a relation `ℓ s - t = δ`, `|δ| = e ≥ 1`,
between opposite classes `s ≡ 1/w`, `t ≡ -1/w'` makes `Φ_mst` not flat. -/
theorem not_flat_short_core {t w' u e : ℕ} {ℓ δ : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
    (hrel : ℓ * s - t = δ) (hδe : |δ| = e) (hue : u + e ≤ (p * q * r).totient)
    (hau : (cyclotomic (p * q * r) ℤ).coeff u = 1 ∨ (cyclotomic (p * q * r) ℤ).coeff u = -1)
    (hau0 : (cyclotomic (p * q * r) ℤ).coeff (u + e) = 0)
    (hu : ∀ z : ℕ, 1 ≤ z → z * e ≤ u → z + 1 ≤ p - 2) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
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
  set k := (q - p + 1) * r - (p * q - q) with hk
  -- the two parent values and the row value
  obtain ⟨hα, hK⟩ := Hs.col_one_k0 hq1 hr1
  rw [hK] at hα
  obtain ⟨hβ, -⟩ := class_value_neg hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1'
    (k := k) (i := 1) (c := 1) (by omega) (fun s w H => H.col_one_k0 hq1 hr1)
  rw [hDE] at hβ
  -- the offset
  have hsym : ∀ n, n ≤ D → (cyclotomic (p * q * r) ℤ).coeff (D - n)
      = (cyclotomic (p * q * r) ℤ).coeff n := fun n hn => Column.cyclotomic_coeff_symm hm2 hn
  obtain ⟨b, hbD, hab, hbz, hb1⟩ : ∃ b : ℕ, b ≤ D ∧ (cyclotomic (p * q * r) ℤ).coeff b
      = (cyclotomic (p * q * r) ℤ).coeff u
      ∧ (∀ z : ℤ, 0 ≤ (b : ℤ) + z * δ → (b : ℤ) + z * δ ≤ D → z * e ≤ u)
      ∧ (∀ n : ℕ, (n : ℤ) = b - δ → (cyclotomic (p * q * r) ℤ).coeff n = 0) := by
    rcases le_or_gt 0 δ with hδ | hδ
    · refine ⟨D - u, by omega, hsym u (by omega), fun z h0 hD' => ?_, fun n hn => ?_⟩
      · have : δ = e := by rw [← hδe, abs_of_nonneg hδ]
        rw [this] at hD'; push_cast [Nat.cast_sub (show u ≤ D by omega)] at hD'; linarith
      · have : δ = e := by rw [← hδe, abs_of_nonneg hδ]
        have hn' : n = D - (u + e) := by
          push_cast [Nat.cast_sub (show u ≤ D by omega)] at hn; omega
        rw [hn', hsym _ hue, hau0]
    · refine ⟨u, by omega, rfl, fun z h0 hD' => ?_, fun n hn => ?_⟩
      · have : δ = -e := by rw [← hδe, abs_of_neg hδ]; ring
        rw [this] at h0; linarith
      · have : δ = -e := by rw [← hδe, abs_of_neg hδ]; ring
        have hn' : n = u + e := by omega
        rw [hn', hau0]
  have hG := good_short hp hq hr hs hp3 hpq hqr hq1 hr1 Hs hst h2 hrel hδe (by omega) hbz hu hb1
  have h := (CornerShift.corner_flat_goodA hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k 1
    (E - 1) (by omega) (by omega) hbD hG).2
  rw [← mul_add, ← mul_add, abs_mul, hab] at h
  have hu1 : |(cyclotomic (p * q * r) ℤ).coeff u| = 1 := by rcases hau with h | h <;> rw [h] <;> rfl
  rw [hu1, one_mul] at h
  exact not_corner (Or.inl rfl) hα hβ hK h

/-- **Step one, short offsets** (step-one proof). For `5 ≤ p`, opposite classes `s ≡ 1/w`,
`t ≡ -1/w'` of the family, `2DE < s < t`, and a relation `ℓ s - t = δ` with `2 ≤ |δ| < p` or
`|δ| = q`, `Φ_mst` is not flat. -/
theorem not_flat_short_offset {t w' : ℕ} {ℓ δ : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
    (hrel : ℓ * s - t = δ) (hδ : (2 ≤ |δ| ∧ |δ| < p) ∨ |δ| = q) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hqr2 : 2 * q < r := by
    have := Base.n_lt_w (Base.mk hp hq hr hs (by omega) hpq hqr hms hw hwn hgw hsign.1)
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w
      (Nat.totient_pos.2 (by omega))
    omega
  have hrD : r ≤ (p * q * r).totient := by
    rw [Nat.totient_mul ((Nat.coprime_mul_iff_left).2 ⟨(Nat.coprime_primes hp hr).2 (by omega),
      (Nat.coprime_primes hq hr).2 (by omega)⟩), Nat.totient_prime hr]
    have : 2 ≤ (p * q).totient := by
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
        Nat.totient_prime hq]
      have : 1 * 2 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have : 2 * (r - 1) ≤ (p * q).totient * (r - 1) := Nat.mul_le_mul_right _ this
    omega
  have hapqr : ∀ J, J < r → (cyclotomic (p * q * r) ℤ).coeff J
      = -((if q ≤ J % (p * q) ∧ J % (p * q) < q + p then 1 else 0)
          - (if J % (p * q) < p then 1 else 0)) := fun J hJ => by
    rw [apqr_lt_r hp hq hr hpq hqr hJ, psi_pq_coeff hp hq (by omega)]
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = |δ| := ⟨|δ|.toNat, by have := abs_nonneg δ; omega⟩
  rcases hδ with ⟨h2e, hep⟩ | hδq
  · -- `u = p - e`: `a_u = 1`, `a_p = 0`
    have he2 : 2 ≤ e := by omega
    have hep' : e < p := by omega
    refine not_flat_short_core (u := p - e) (e := e) hp hq hr hs ht (by omega) hpq hqr hq1 hr1
      hw hwn hgw hw' hwn' hgw' hms hst h2 hsign hrel he.symm (by omega) (Or.inl ?_) ?_ ?_
    · rw [hapqr _ (by omega), Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_pos (by omega)]
      ring
    · rw [Nat.sub_add_cancel hep'.le, hapqr _ (by omega), Nat.mod_eq_of_lt (by omega),
        if_neg (by omega), if_neg (by omega)]
      ring
    · intro z hz hze
      have : z * 2 ≤ z * e := Nat.mul_le_mul_left z he2
      omega
  · -- `u = q`: `a_q = -1`, `a_{2q} = 0`
    have heq : e = q := by omega
    subst heq
    refine not_flat_short_core (u := e) (e := e) hp hq hr hs ht (by omega) hpq hqr hq1 hr1
      hw hwn hgw hw' hwn' hgw' hms hst h2 hsign hrel he.symm (by omega) (Or.inr ?_) ?_ ?_
    · rw [hapqr _ (by omega), Nat.mod_eq_of_lt (by omega), if_pos (by omega), if_neg (by omega)]
      ring
    · rw [hapqr _ (by omega), Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · intro z hz hze
      have : z ≤ 1 := by
        by_contra hz2
        have := Nat.mul_le_mul_right e (show 2 ≤ z by omega)
        omega
      omega

end Quinary.Window
