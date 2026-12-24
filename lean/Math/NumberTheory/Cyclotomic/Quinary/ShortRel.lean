import Math.NumberTheory.Cyclotomic.Quinary.EqualSigns
import Math.NumberTheory.Cyclotomic.Quinary.NegColumn
import Math.NumberTheory.Cyclotomic.Quinary.CornerProd

/-!
# Equal signs, short relations (Proposition 4A.6k (b), `r ≡ 1 (mod pq)`)

Setting of Proposition 4A.6j: two positive classes `w⁻¹, w'⁻¹`, `2DE < s < t`, no relation of
step `1`. Take Ada's row `k = r - (pq - p + 2)` (here `k_min`, since `r ≡ 1`), the corner `(1, 1)`
and the offset that keeps the relations with `y ≤ -2`. Their `V` and `W` parts meet
`ψ_m(1 + y) = 0` (negative index). Their `U` part carries the parent coefficient
`[X^{sk + 1 + y}] Φ_ms` at the negative column `-c`, `c = |y| - 1`, which is `0` by the support
bound (6) (`Window.coeff_neg_col_eq_zero`) as soon as `w c + g (w - 1) < k`. So if every relation
`x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D` has `w (y - 1) + g (w - 1) < k`, the corner gives
`|α + β + c| = 3` (`not_flat_family_short_pos`). This is case (b) of Proposition 4A.6k for
`r ≡ 1`, with `z* d` replaced by the largest step `y` of a relation.

Notes: notes/coordinated-proof/README.md, Proposition 4A.6k.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- **The offset for the columns `(1, 1)`, relations outside the row.** If every relation
`x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D` has `w (y - 1) + w g < g r` (no wrap) and
`w (y - 1)` outside `[k - g (w - 1), k]`, the corner `(1, 1)` of row `k` has a good offset. -/
lemma good_one_out {t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hst : s < t)
    (hw : 1 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1) (hk1 : 1 ≤ k) (hkm : k < p * q * r)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hout : ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ (p * q * r - (p * q * r).totient : ℕ) →
      |e| ≤ (p * q * r).totient →
        w * (y - 1) + w * (p * q).totient < (p * q).totient * r
        ∧ (k < w * (y - 1) ∨ w * (y - 1) + (p * q).totient * (w - 1) < k)) :
    ∃ b, (b = 0 ∨ b = (p * q * r).totient) ∧ CornerShift.GoodZP (p * q * r) (p * q * r).totient
      (p * q * r - (p * q * r).totient) s t k 1 1 b := by
  classical
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  set n := p * q with hn
  set g := n.totient with hg
  have hgn : g < n := Nat.totient_lt n (by omega)
  have hg2 : 2 ≤ g := by
    rw [hg, hn, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
      Nat.totient_prime hq]
    have h1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have h2 : 2 ≤ q - 1 := by have := hp.two_le; omega
    calc 2 = 1 * 2 := by norm_num
      _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul h1 h2
  set m := n * r with hm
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
  have hcop := CornerShift.coprime_of_lt hs ht hst
  have hsm : ¬ s ∣ n * r := fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  have hrn : ¬ r ∣ n := r_ndvd hp hq hpq hqr hr
  have hrg : r * (n - g) + r * g = n * r := by
    rw [← mul_add, Nat.sub_add_cancel hgn.le, mul_comm]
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
    obtain ⟨hz1, hz2⟩ := hout (-x) (-y) (-e) hrel' (by omega) (by have := abs_le.1 hy; omega)
      (by rw [abs_neg]; exact he)
    refine Or.inr ⟨fun n' hn' => ?_, fun n' _ => Or.inr fun N hN => ?_⟩
    · exfalso; push_cast at hn'; omega
    · -- `N = s k - c` with `c = -y - 1`
      obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = -y - 1 := ⟨(-y - 1).toNat, by omega⟩
      have hc1 : 1 ≤ c := by omega
      have hcE : c ≤ E := by have := abs_le.1 hy; omega
      have hcy : (w : ℤ) * (-y - 1) = ((w * c : ℕ) : ℤ) := by push_cast; rw [hc]
      have hwcg : w * c + w * g < g * r := by
        have : ((w * c + w * g : ℕ) : ℤ) < ((g * r : ℕ) : ℤ) := by
          push_cast at hcy ⊢; linarith
        exact_mod_cast this
      have hwc : k < w * c ∨ w * c + g * (w - 1) < k := by
        rcases hz2 with h | h
        · left; have : (k : ℤ) < ((w * c : ℕ) : ℤ) := by rw [← hcy]; exact h
          exact_mod_cast this
        · right
          have : ((w * c + g * (w - 1) : ℕ) : ℤ) < k := by
            push_cast [Nat.cast_sub hw]
            push_cast at hcy
            linarith
          exact_mod_cast this
      have hNeq : N = s * k - c := by
        have h1 : (N : ℤ) = s * k - c := by rw [hN, hc]; ring
        have h2' : c ≤ s * k := le_trans (by omega : c ≤ s) (Nat.le_mul_of_pos_right s hk1)
        omega
      have hwrap : w * c + r * (n - g) + w * g < n * r := by
        have h3 : g * r = r * g := mul_comm g r
        omega
      rw [hNeq]
      exact coeff_neg_col_eq_zero hn2 hr hrn hs hsm hgw hw hwn hsw hc1 (by omega) hk1
        hkm hwrap hwc

/-- **The offset for the columns `(1, 1)` with short relations**: `good_one_out` when every
relation has `w (y - 1) + g (w - 1) < k`, for a row with `k + g < g r`. -/
lemma good_one_short {t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hst : s < t)
    (hw : 1 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1) (hk1 : 1 ≤ k)
    (hkr : k + (p * q).totient < (p * q).totient * r)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hshort : ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ (p * q * r - (p * q * r).totient : ℕ) →
      |e| ≤ (p * q * r).totient → w * (y - 1) + (p * q).totient * (w - 1) < k) :
    ∃ b, (b = 0 ∨ b = (p * q * r).totient) ∧ CornerShift.GoodZP (p * q * r) (p * q * r).totient
      (p * q * r - (p * q * r).totient) s t k 1 1 b := by
  have hgn : (p * q).totient < p * q := Nat.totient_lt _ (by nlinarith [hp.two_le, hq.two_le])
  have hkm : k < p * q * r := by
    have : (p * q).totient * r ≤ p * q * r := Nat.mul_le_mul_right r hgn.le
    omega
  refine good_one_out hp hq hr hs ht hpq hqr hms hst hw hwn hgw hsw hk1 hkm h2 hsp
    (fun x y e hrel hy1 hyE he => ?_)
  have h := hshort x y e hrel hy1 hyE he
  have hwg : ((w * (p * q).totient : ℕ) : ℤ) = (p * q).totient * (w - 1) + (p * q).totient := by
    push_cast; ring
  refine ⟨?_, Or.inr h⟩
  have : (((p * q).totient * r : ℕ) : ℤ) > k + (p * q).totient := by exact_mod_cast hkr
  push_cast at hwg this
  linarith

/-- **Proposition 4A.6k (b), `r ≡ 1 (mod pq)`, two positive classes.** Let `2DE < s < t` be
primes in classes `w⁻¹, w'⁻¹` of the family, with no relation of step `1`. If every relation
`x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D` has `w (y - 1) + g (w - 1) < r - (pq - p + 2)`, then
`Φ_mst` is not flat. -/
theorem not_flat_family_short_pos {t w' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hr1 : r % (p * q) = 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hshort : ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ (p * q * r - (p * q * r).totient : ℕ) →
      |e| ≤ (p * q * r).totient →
        w * (y - 1) + (p * q).totient * (w - 1) < (r - (p * q - p + 2) : ℕ)) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hD := psi_natDegree hm0
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hmt : p * q * r < t := by omega
  obtain ⟨h1, h1'⟩ := hsign
  set k := r - (p * q - p + 2) with hk
  have Hs := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
  have Ht := Base.mk hp hq hr ht hp3 hpq hqr hmt hw' hwn' hgw' h1'
  obtain ⟨hα, hK⟩ := Hs.col_one_pos hr1
  obtain ⟨hβ, -⟩ := Ht.col_one_pos hr1
  rw [hK] at hα hβ
  -- `1 ≤ k < r`
  have hg2 : 2 * (p * q).totient ≤ (p * q).totient * w := by nlinarith
  have hgq : p * q - p + 2 < 2 * (p * q).totient := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
      Nat.totient_prime hq]
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, q = a + 4 + c := ⟨q - (a + 4), by omega⟩
    have e1 : (a + 3) * (a + 4 + c) - (a + 3) + 2 = (a + 3) * (a + 3 + c) + 2 := by
      have : (a + 3) * (a + 4 + c) = (a + 3) * (a + 3 + c) + (a + 3) := by ring
      omega
    rw [e1, show a + 3 - 1 = a + 2 by omega, show a + 4 + c - 1 = a + 3 + c by omega]
    nlinarith
  have hk1 : 1 ≤ k := by omega
  have hkr : k < r := by omega
  obtain ⟨b, hb, hG⟩ := good_one_short hp hq hr hs ht hpq hqr hms hst (by omega) hwn hgw h1
    hk1 (by have : 2 * r ≤ (p * q).totient * r := Nat.mul_le_mul_right r (by omega); omega)
    h2 hsp
    (fun x y e hr hy1 hyE he => by have := hshort x y e hr hy1 hyE he; omega)
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have h := (CornerShift.corner_flat_goodP hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k 1 1
    (by omega) (by omega) hb hG).2
  exact not_corner_equal (Or.inl rfl) hα hβ hK
    (by obtain ⟨x, hx⟩ : ∃ x, (psi (p * q * r)).coeff 1 * x = 1 := ⟨_, hα⟩
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hx with h | h <;> rw [h] <;> norm_num) h

end Quinary.Window
