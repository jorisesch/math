import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Reverse
import Math.NumberTheory.Cyclotomic.M17.Kaplan

/-!
# Kaplan's formula in rectangle coordinates, and the arcs

Part of the formalization of Ada Crumb's bound 7/30 for four primes (research draft
"A complementary sum for cyclotomic heights", December 2026, Section 3).

Write a·p + u·q = pq + 1 (Lam–Leung numbers) and index a residue τ modulo pq by the pair
(X, Y) with τ ≡ qY + pX. The coefficient of Φ_pq at τ is +1 on the rectangle X < a, Y < u,
−1 on the rectangle X ≥ a, Y ≥ u, and 0 elsewhere (`binary_rect`). Kaplan's formula for the
coefficient T(k) of Φ_pqr then reads T(k) = Σ_{l<p} (F(X_l, Y_l) − F(X_l, Y_l − ρ)), ρ = r⁻¹
modulo p, where F keeps the rectangle value only when the index is at most k/r (`kaplan_rect`).
A term of a given sign forces Y_l into one of two arcs (`arc_pos`, `arc_neg`).
-/

open Polynomial Finset

namespace QuaternaryBound

/-- The gated rectangle value: the coefficient of Φ_pq at the residue with coordinates (X, v),
kept only if r times its index is at most k. -/
def rectF (p q r u a k X v : ℕ) : ℤ :=
  if X < a then (if v < u ∧ r * (q * v + p * X) ≤ k then 1 else 0)
  else (if u ≤ v ∧ r * (q * (v - u) + p * (X - a) + 1) ≤ k then -1 else 0)

lemma mod_eq_of_eq_add {N c p : ℕ} (m : ℕ) (h : N = c + m * p) (hc : c < p) : N % p = c := by
  rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

lemma gateA_mono {p q r k X v v' : ℕ} (hv : v' ≤ v) (h : r * (q * v + p * X) ≤ k) :
    r * (q * v' + p * X) ≤ k :=
  le_trans (Nat.mul_le_mul_left r (Nat.add_le_add_right (Nat.mul_le_mul_left q hv) _)) h

lemma gateB_mono {p q r k X a v v' : ℕ} (hv : v' ≤ v) (h : r * (q * v + p * (X - a) + 1) ≤ k) :
    r * (q * v' + p * (X - a) + 1) ≤ k :=
  le_trans (Nat.mul_le_mul_left r (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left q hv) _) _)) h

/-- A positive term F(v) − F(v − B) forces v into one of two arcs that end at B. Here
w is the distance of v back from the common end. -/
lemma arc_pos {p q r u a k X v B : ℕ} (hB : 0 < B) (hBp : B < p) (hv : v < p) (hu : u ≤ p)
    (h : rectF p q r u a k X v - rectF p q r u a k X ((v + p - B) % p) = 1) :
    (X < a ∧ (B + p - 1 - v) % p < B ∧
        r * (q * (B - 1 - (B + p - 1 - v) % p) + p * X) ≤ k) ∨
    (a ≤ X ∧ (B + p - 1 - v) % p < p - u ∧
        r * (q * (p - u - 1 - (B + p - 1 - v) % p) + p * (X - a) + 1) ≤ k) := by
  obtain ⟨v2, w, hv2, hw, hcase⟩ : ∃ v2 w, (v + p - B) % p = v2 ∧ (B + p - 1 - v) % p = w ∧
      ((B ≤ v ∧ v2 = v - B ∧ w = B + p - 1 - v) ∨ (v < B ∧ v2 = v + p - B ∧ w = B - 1 - v)) := by
    by_cases hvB : B ≤ v
    · exact ⟨v - B, B + p - 1 - v, mod_eq_of_eq_add 1 (by omega) (by omega),
        mod_eq_of_eq_add 0 (by omega) (by omega), Or.inl ⟨hvB, rfl, rfl⟩⟩
    · exact ⟨v + p - B, B - 1 - v, mod_eq_of_eq_add 0 (by omega) (by omega),
        mod_eq_of_eq_add 1 (by omega) (by omega), Or.inr ⟨by omega, rfl, rfl⟩⟩
  rw [hv2] at h
  rw [hw]
  unfold rectF at h
  by_cases hX : X < a
  · left
    rw [if_pos hX, if_pos hX] at h
    by_cases h1 : v < u ∧ r * (q * v + p * X) ≤ k
    · by_cases h2 : v2 < u ∧ r * (q * v2 + p * X) ≤ k
      · rw [if_pos h1, if_pos h2] at h; omega
      · rcases hcase with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact absurd ⟨by omega, gateA_mono (by omega) h1.2⟩ h2
        · have e : B - 1 - w = v := by omega
          rw [e]
          exact ⟨hX, by omega, h1.2⟩
    · rw [if_neg h1] at h
      split_ifs at h <;> omega
  · right
    rw [if_neg hX, if_neg hX] at h
    by_cases h2 : u ≤ v2 ∧ r * (q * (v2 - u) + p * (X - a) + 1) ≤ k
    · have e : p - u - 1 - w = v2 - u := by
        rcases hcase with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
      rw [e]
      refine ⟨by omega, ?_, h2.2⟩
      rcases hcase with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
    · rw [if_neg h2] at h
      split_ifs at h <;> omega

/-- A negative term F(v) − F(v − B) forces v into one of two arcs that end at u + B. -/
lemma arc_neg {p q r u a k X v B : ℕ} (hB : 0 < B) (hBp : B < p) (hv : v < p) (hu : u ≤ p)
    (h : rectF p q r u a k X v - rectF p q r u a k X ((v + p - B) % p) = -1) :
    (X < a ∧ (u + B + p - 1 - v) % p < u ∧
        r * (q * (u - 1 - (u + B + p - 1 - v) % p) + p * X) ≤ k) ∨
    (a ≤ X ∧ (u + B + p - 1 - v) % p < B ∧
        r * (q * (B - 1 - (u + B + p - 1 - v) % p) + p * (X - a) + 1) ≤ k) := by
  obtain ⟨v2, hv2, hcase⟩ : ∃ v2, (v + p - B) % p = v2 ∧
      ((B ≤ v ∧ v2 = v - B) ∨ (v < B ∧ v2 = v + p - B)) := by
    by_cases hvB : B ≤ v
    · exact ⟨v - B, mod_eq_of_eq_add 1 (by omega) (by omega), Or.inl ⟨hvB, rfl⟩⟩
    · exact ⟨v + p - B, mod_eq_of_eq_add 0 (by omega) (by omega), Or.inr ⟨by omega, rfl⟩⟩
  rw [hv2] at h
  unfold rectF at h
  by_cases hX : X < a
  · left
    rw [if_pos hX, if_pos hX] at h
    by_cases h2 : v2 < u ∧ r * (q * v2 + p * X) ≤ k
    · have hw : (u + B + p - 1 - v) % p = u - 1 - v2 := by
        rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · exact mod_eq_of_eq_add 1 (by omega) (by omega)
        · exact mod_eq_of_eq_add 2 (by omega) (by omega)
      rw [hw]
      have e : u - 1 - (u - 1 - v2) = v2 := by omega
      rw [e]
      exact ⟨hX, by omega, h2.2⟩
    · rw [if_neg h2] at h
      split_ifs at h <;> omega
  · right
    rw [if_neg hX, if_neg hX] at h
    by_cases h1 : u ≤ v ∧ r * (q * (v - u) + p * (X - a) + 1) ≤ k
    · by_cases h2 : u ≤ v2 ∧ r * (q * (v2 - u) + p * (X - a) + 1) ≤ k
      · rw [if_pos h1, if_pos h2] at h; omega
      · have hvlt : v < u + B := by
          by_contra hc
          rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
          · exact h2 ⟨by omega, gateB_mono (by omega) h1.2⟩
          · omega
        have hw : (u + B + p - 1 - v) % p = u + B - 1 - v :=
          mod_eq_of_eq_add 1 (by omega) (by omega)
        rw [hw]
        have e : B - 1 - (u + B - 1 - v) = v - u := by omega
        rw [e]
        exact ⟨by omega, by omega, h1.2⟩
    · rw [if_neg h1] at h
      split_ifs at h <;> omega

/-! ## The binary rectangle -/

lemma card_filter_unique {S : Finset (ℕ × ℕ)} {P : ℕ × ℕ → Prop} [DecidablePred P] (c : ℕ × ℕ)
    (h : ∀ x ∈ S, P x → x = c) :
    ((S.filter P).card : ℤ) = if c ∈ S ∧ P c then 1 else 0 := by
  by_cases hc : c ∈ S ∧ P c
  · rw [if_pos hc]
    have : S.filter P = {c} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hP⟩; exact h x hx hP
      · rintro rfl; exact hc
    rw [this]; simp
  · rw [if_neg hc]
    have : S.filter P = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hx, hP⟩
      have := h x hx hP
      subst this
      exact hc ⟨hx, hP⟩
    rw [this]; simp

lemma rect_unique {p q i j X Y : ℕ} (cpq : Nat.Coprime p q) (hi : i < q) (hj : j < p)
    (hX : X < q) (hY : Y < p) (h : i * p + j * q ≡ X * p + Y * q [MOD p * q]) :
    i = X ∧ j = Y := by
  constructor
  · have h1 : i * p + j * q ≡ X * p + Y * q [MOD q] := h.of_mul_left p
    unfold Nat.ModEq at h1
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
    exact (Nat.ModEq.cancel_right_of_coprime cpq.symm h1).eq_of_lt_of_lt hi hX
  · have h1 : i * p + j * q ≡ X * p + Y * q [MOD p] := h.of_mul_right q
    unfold Nat.ModEq at h1
    rw [add_comm (i * p), add_comm (X * p), Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right] at h1
    exact (Nat.ModEq.cancel_right_of_coprime cpq h1).eq_of_lt_of_lt hj hY

/-- The coefficient of Φ_pq in rectangle coordinates. -/
lemma binary_rect {p q a u : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (haq : a ≤ q)
    (hup : u ≤ p) (h : a * p + u * q = p * q + 1) {τ X Y : ℕ} (hτ : τ < p * q) (hX : X < q)
    (hY : Y < p) (hmod : q * Y + p * X ≡ τ [MOD p * q]) :
    (cyclotomic (p * q) ℤ).coeff τ
        = (if X < a ∧ Y < u then 1 else 0) - (if a ≤ X ∧ u ≤ Y then 1 else 0)
      ∧ (X < a → Y < u → τ = q * Y + p * X)
      ∧ (a ≤ X → u ≤ Y → τ + p * q = q * Y + p * X) := by
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hmod' : X * p + Y * q ≡ τ [MOD p * q] := by
    rw [show X * p + Y * q = q * Y + p * X by ring]; exact hmod
  have hXp : X * p < q * p := Nat.mul_lt_mul_of_pos_right hX hp.pos
  have hYq : Y * q < p * q := Nat.mul_lt_mul_of_pos_right hY hq.pos
  have hqp : q * p = p * q := mul_comm _ _
  have e1 : X < a → Y < u → X * p + Y * q = τ := by
    intro h1 h2
    have b1 : X * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have b2 : Y * q ≤ (u - 1) * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.sub_mul] at b1 b2
    have hp2 := hp.two_le
    have hap : p ≤ a * p := Nat.le_mul_of_pos_left p (by omega)
    have huq : q ≤ u * q := Nat.le_mul_of_pos_left q (by omega)
    exact hmod'.eq_of_lt_of_lt (by omega) hτ
  have e2 : a ≤ X → u ≤ Y → X * p + Y * q = τ + p * q := by
    intro h1 h2
    have b1 : a * p ≤ X * p := Nat.mul_le_mul_right p h1
    have b2 : u * q ≤ Y * q := Nat.mul_le_mul_right q h2
    have hge : p * q ≤ X * p + Y * q := by omega
    have h3 : X * p + Y * q - p * q ≡ τ [MOD p * q] := by
      have : (X * p + Y * q - p * q) % (p * q) = (X * p + Y * q) % (p * q) :=
        (Nat.mod_eq_sub_mod hge).symm
      exact this.trans hmod'
    have := h3.eq_of_lt_of_lt (by omega) hτ
    omega
  refine ⟨?_, fun h1 h2 => by rw [← e1 h1 h2]; ring, fun h1 h2 => by rw [← e2 h1 h2]; ring⟩
  rw [dt_lamleung_coeff hp hq hpq haq hup h τ]
  rw [card_filter_unique (X, Y), card_filter_unique (X, Y)]
  · congr 1
    · by_cases hc : X < a ∧ Y < u
      · rw [if_pos hc, if_pos]
        exact ⟨by simp [hc.1, hc.2], e1 hc.1 hc.2⟩
      · rw [if_neg hc, if_neg]
        rintro ⟨hm, -⟩
        simp only [Finset.mem_product, Finset.mem_range] at hm
        exact hc hm
    · by_cases hc : a ≤ X ∧ u ≤ Y
      · rw [if_pos hc, if_pos]
        exact ⟨by simp [hc.1, hc.2, hX, hY], e2 hc.1 hc.2⟩
      · rw [if_neg hc, if_neg]
        rintro ⟨hm, -⟩
        simp only [Finset.mem_product, Finset.mem_Ico] at hm
        exact hc ⟨hm.1.1, hm.2.1⟩
  · intro x hx hP
    simp only [Finset.mem_product, Finset.mem_Ico] at hx
    have hm : x.1 * p + x.2 * q ≡ X * p + Y * q [MOD p * q] := by
      rw [hP]
      have : (τ + p * q) % (p * q) = τ % (p * q) := Nat.add_mod_right _ _
      exact Nat.ModEq.trans this hmod'.symm
    obtain ⟨r1, r2⟩ := rect_unique cpq hx.1.2 hx.2.2 hX hY hm
    exact Prod.ext r1 r2
  · intro x hx hP
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have hm : x.1 * p + x.2 * q ≡ X * p + Y * q [MOD p * q] := by
      rw [hP]; exact hmod'.symm
    obtain ⟨r1, r2⟩ := rect_unique cpq (by omega) (by omega) hX hY hm
    exact Prod.ext r1 r2

/-! ## Kaplan's formula in rectangle coordinates -/

lemma kaplan_val_rect {p q r a u : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (haq : a ≤ q)
    (hup : u ≤ p) (hLL : a * p + u * q = p * q + 1) (k : ℕ) {τ X Y : ℕ} (hτ : τ < p * q)
    (hX : X < q) (hY : Y < p) (hmod : q * Y + p * X ≡ τ [MOD p * q]) :
    (if r * τ ≤ k then (cyclotomic (p * q) ℤ).coeff τ else 0) = rectF p q r u a k X Y := by
  obtain ⟨hc, h1, h2⟩ := binary_rect hp hq hpq haq hup hLL hτ hX hY hmod
  unfold rectF
  rw [hc]
  by_cases hXa : X < a
  · rw [if_pos hXa]
    by_cases hYu : Y < u
    · rw [← h1 hXa hYu]
      by_cases hg : r * τ ≤ k <;> simp [hg, hXa, hYu, not_le.2 hXa]
    · simp [hXa, hYu, not_le.2 hXa]
  · rw [if_neg hXa]
    by_cases hYu : u ≤ Y
    · have e : q * (Y - u) + p * (X - a) + 1 = τ := by
        have := h2 (by omega) hYu
        rw [Nat.mul_sub, Nat.mul_sub]
        have c1 : q * u = u * q := mul_comm _ _
        have c2 : p * a = a * p := mul_comm _ _
        have b1 : q * u ≤ q * Y := Nat.mul_le_mul_left q hYu
        have b2 : p * a ≤ p * X := Nat.mul_le_mul_left p (by omega)
        omega
      rw [e]
      by_cases hg : r * τ ≤ k <;> simp [hg, hXa, hYu, not_lt.1 hXa]
    · simp [hXa, hYu]

/-- **Kaplan's formula in rectangle coordinates.** With a·p + u·q = pq + 1 and ρ·r ≡ 1 (mod p),
the coefficient of Φ_pqr at k is Σ_{l<p} (F(X_l, Y_l) − F(X_l, Y_l − ρ)), where (X_l, Y_l) are
the coordinates of the residue τ with r·τ + l ≡ k (mod pq). -/
theorem kaplan_rect {p q r a u ρ : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (haq : a ≤ q) (hup : u ≤ p)
    (hLL : a * p + u * q = p * q + 1) (hρ : ρ * r ≡ 1 [MOD p]) (hρp : ρ < p) :
    ∃ Xf Yf : ℕ → ℕ → ℕ,
      (∀ k l, l < p → Xf k l < q ∧ Yf k l < p ∧
        r * (q * Yf k l + p * Xf k l) + l ≡ k [MOD p * q]) ∧
      ∀ k, (cyclotomic (p * q * r) ℤ).coeff k = ∑ l ∈ range p,
        (rectF p q r u a k (Xf k l) (Yf k l)
          - rectF p q r u a k (Xf k l) ((Yf k l + p - ρ) % p)) := by
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  haveI := Fact.mk hr
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hqr
  have hc := M17.coprime_r_pq p q r hpr hqr
  obtain ⟨f, hf⟩ := M17.kaplan_exists p q r hc
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hsum : p + q ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have huq : (u : ZMod p) * q = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hLL
    push_cast at this
    rw [ZMod.natCast_self] at this
    simpa using this
  have hap : (a : ZMod q) * p = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod q) hLL
    push_cast at this
    rw [ZMod.natCast_self] at this
    simpa using this
  have hρ' : (ρ : ZMod p) * r = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hρ
    push_cast at this
    exact this
  have coord : ∀ τ, q * (τ * u % p) + p * (τ * a % q) ≡ τ [MOD p * q] := by
    intro τ
    rw [← Nat.modEq_and_modEq_iff_modEq_mul cpq]
    constructor
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_self, zero_mul,
        add_zero]
      linear_combination (τ : ZMod p) * huq
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_self, zero_mul,
        zero_add]
      linear_combination (τ : ZMod q) * hap
  refine ⟨fun k l => f (k + p * q - l) * a % q, fun k l => f (k + p * q - l) * u % p, ?_, ?_⟩
  · intro k l hl
    refine ⟨Nat.mod_lt _ hq.pos, Nat.mod_lt _ hp.pos, ?_⟩
    have h1 := ((coord (f (k + p * q - l))).mul_left r).trans (hf (k + p * q - l)).2
    have h2 := h1.add_right l
    rw [show k + p * q - l + l = k + p * q by omega] at h2
    exact h2.trans (Nat.add_mod_right _ _)
  · intro k
    rw [M17.kaplan_formula p q r hpq hpr hqr f hf k]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    set τ := f (k + p * q - l) with hτ
    set τ' := f (k + p * q - (l + q)) with hτ'
    have e1 : M17.kaplanB p q r f k l
        = rectF p q r u a k (τ * a % q) (τ * u % p) := by
      rw [M17.kaplanB_alt p q r hc f hf k l (by omega)]
      exact kaplan_val_rect hp hq hpq haq hup hLL k (hf _).1 (Nat.mod_lt _ hq.pos)
        (Nat.mod_lt _ hp.pos) (coord _)
    have e2 : M17.kaplanB p q r f k (l + q)
        = rectF p q r u a k (τ' * a % q) (τ' * u % p) := by
      rw [M17.kaplanB_alt p q r hc f hf k (l + q) (by omega)]
      exact kaplan_val_rect hp hq hpq haq hup hLL k (hf _).1 (Nat.mod_lt _ hq.pos)
        (Nat.mod_lt _ hp.pos) (coord _)
    have hn : k + p * q - l = (k + p * q - (l + q)) + q := by omega
    have m1 := (hf (k + p * q - (l + q))).2
    have m2 := (hf (k + p * q - l)).2
    rw [hn] at m2
    rw [← hn] at m2
    -- the X coordinate does not change
    have eX : τ' * a % q = τ * a % q := by
      have a1 : r * τ' ≡ k + p * q - (l + q) [MOD q] := m1.of_mul_left p
      have a2 : r * τ ≡ k + p * q - l [MOD q] := m2.of_mul_left p
      rw [hn] at a2
      have a3 : k + p * q - (l + q) + q ≡ k + p * q - (l + q) [MOD q] := Nat.add_mod_right _ _
      have a4 : r * τ' ≡ r * τ [MOD q] := a1.trans (a2.trans a3).symm
      exact (Nat.ModEq.cancel_left_of_coprime cqr a4).mul_right a
    -- the Y coordinate moves back by ρ
    have eY : τ' * u % p = (τ * u % p + p - ρ) % p := by
      have b1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (m1.of_mul_right q)
      have b2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (m2.of_mul_right q)
      have hcast : ((k + p * q - l : ℕ) : ZMod p) = ((k + p * q - (l + q) : ℕ) : ZMod p) + q := by
        rw [← Nat.cast_add]; exact congrArg _ hn
      rw [Nat.cast_mul] at b1 b2
      rw [hcast] at b2
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
      rw [Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_self, add_zero]
      linear_combination (-(ρ : ZMod p)) * huq - (ρ : ZMod p) * u * (b2 - b1)
        + (u : ZMod p) * ((τ : ZMod p) - τ') * hρ'
    rw [e1, e2, eX, eY]

end QuaternaryBound
