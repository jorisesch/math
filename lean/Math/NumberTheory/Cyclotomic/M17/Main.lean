/-
M(17) = 10: no coefficient of Φ_{17qr} exceeds 10 in absolute value, and 10 is attained.

Route: Bzdęga's bound settles the classes of (q⁻¹, r⁻¹) mod 17 where it gives at most 10.
In the 52 other classes, Kaplan's lemma writes the coefficient as a gated sum `F` at a point
(X, Y) (`coeff_eq_F`); the cell lemma moves it to a sample point (`exists_sample`,
`F_transfer'`); the finite check (`check17`, by `native_decide`) bounds every gated sum there
(`checkPoint_sound`).
-/
import Math.NumberTheory.Cyclotomic.M17.Check17
import Math.NumberTheory.Cyclotomic.M17.Cells
import Math.NumberTheory.Cyclotomic.M17.Sound
import Math.NumberTheory.Cyclotomic.TernaryTwoThirds.Coefficients

open Polynomial

namespace M17

open M17C

lemma dtA_r_eq (q r : ℕ) (hq : (q : ZMod 17) ≠ 0) (hr : (r : ZMod 17) ≠ 0) :
    dtA 17 q r r = inv 17 q := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  unfold dtA inv
  congr 1
  push_cast
  field_simp

lemma dtA_q_eq (q r : ℕ) (hq : (q : ZMod 17) ≠ 0) (hr : (r : ZMod 17) ≠ 0) :
    dtA 17 q r q = inv 17 r := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  unfold dtA inv
  congr 1
  push_cast
  field_simp

lemma natCast_ne_zero_of_prime {q : ℕ} (hq : q.Prime) (hne : q ≠ 17) : (q : ZMod 17) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 h).symm

/-- b = r⁻¹ mod 17q is not divisible by q. -/
lemma bq_coprime (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (h17 : (17 : ℕ) ≠ r) (hqr : q ≠ r)
    (hq17 : q ≠ 17) : ¬ q ∣ bq 17 q r := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro h
  have h1 := r_mul_inv 17 q r h17 hqr
  have h2 := congrArg (ZMod.castHom (dvd_mul_left q 17) (ZMod q)) h1
  rw [map_mul, map_one, map_natCast] at h2
  have h3 : (ZMod.castHom (dvd_mul_left q 17) (ZMod q)) ((r : ZMod (17 * q))⁻¹) = 0 := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, show ((r : ZMod (17 * q))⁻¹).val = bq 17 q r from rfl,
      ZMod.natCast_eq_zero_iff]
    exact h
  rw [h3, mul_zero] at h2
  exact zero_ne_one h2

theorem coeff_abs_le_ten {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h17q : 17 < q) (hqr : q < r)
    (n : ℕ) : |(cyclotomic (17 * q * r) ℤ).coeff n| ≤ 10 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact r.Prime := ⟨hr⟩
  have hq0 := natCast_ne_zero_of_prime hq (by omega)
  have hr0 := natCast_ne_zero_of_prime hr (by omega)
  have hA1 := dtA_r_eq q r hq0 hr0
  have hA2 := dtA_q_eq q r hq0 hr0
  set u := inv 17 q with hu
  set v := inv 17 r with hv
  by_cases hh : hard17 u v = true
  swap
  · -- Bzdęga's bound
    simp only [hard17, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hh
    have up := dt_bzdega_upper (by norm_num : Nat.Prime 17) hq hr (by omega) (by omega)
      (by omega) n
    have lo := dt_bzdega_lower (by norm_num : Nat.Prime 17) hq hr (by omega) (by omega)
      (by omega) n
    rw [hA1, hA2] at up lo
    have e1 : ((bzU 17 u v : ℕ) : ℤ) ≤ 10 := by exact_mod_cast hh.1
    have e2 : ((bzL 17 u v : ℕ) : ℤ) ≤ 10 := by exact_mod_cast hh.2
    unfold bzU at e1
    unfold bzL at e2
    rw [abs_le]
    constructor <;> linarith
  · -- the cell scan
    rw [show 17 * q * r = 17 * q * r from rfl, coeff_eq_F 17 q r h17q (by omega) (by omega) n]
    set α := alpha 17 q r n with hα
    set b := bq 17 q r with hb
    have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hαlt : α < 17 * q := Nat.mod_lt _ (by positivity)
    have hblt : b < 17 * q := ZMod.val_lt _
    have hX0 : (0 : ℚ) ≤ (α : ℚ) / q := by positivity
    have hXp : (α : ℚ) / q < (17 : ℕ) := by
      rw [div_lt_iff₀ hqpos]
      have : (α : ℚ) < 17 * q := by exact_mod_cast hαlt
      push_cast; linarith
    have hY0 : (0 : ℚ) ≤ (b : ℚ) / q := by positivity
    have hYp : (b : ℚ) / q < (17 : ℕ) := by
      rw [div_lt_iff₀ hqpos]
      have : (b : ℚ) < 17 * q := by exact_mod_cast hblt
      push_cast; linarith
    have hY : ∀ (k : ℤ) (m : ℕ), 0 < m → m < 17 → (m : ℚ) * ((b : ℚ) / q) ≠ k := by
      intro k m hm hm17 h
      have h' : ((m * b : ℕ) : ℤ) = k * q := by
        have : (m : ℚ) * b = k * q := by
          field_simp at h; linarith
        exact_mod_cast this
      have hdvd : (q : ℤ) ∣ ((m * b : ℕ) : ℤ) := ⟨k, by rw [h']; ring⟩
      have hdvd' : q ∣ m * b := by exact_mod_cast hdvd
      rcases (Nat.Prime.dvd_mul hq).1 hdvd' with h1 | h1
      · have := Nat.le_of_dvd hm h1; omega
      · exact bq_coprime q r (by omega) (by omega) (by omega) h1
    obtain ⟨c, d, c', d', Y0, a, bb, X0, -, hcd, hcd', hgap, hY0p, ha, hbb, hxg, hX0p, P1, P2⟩ :=
      exists_sample 17 (by norm_num) _ _ hX0 hXp hY0 hYp hY
    obtain ⟨G', hG'⟩ := F_transfer' 17 (by norm_num) _ _ _ _ P1 P2 v ((n : ℚ) / (q * r))
    rw [hG' u (α % 17)]
    -- unpack the finite check at this sample point
    have hc := check17
    unfold check at hc
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    have hc1 := hc (c, d) hcd (c', d') hcd'
    rcases hc1 with hng | hc1
    · rw [hgap] at hng; exact absurd hng (by decide)
    have hc2 := hc1 Y0 (List.mem_range.2 hY0p) a (List.mem_range.2 ha) bb (List.mem_range.2 hbb)
    rcases hc2 with hnx | hc2
    · rw [hxg] at hnx; exact absurd hnx (by decide)
    have hc3 := hc2 X0 (List.mem_range.2 hX0p)
    have hW : (2 * (2 * (d : ℤ) * d')) = ((4 * d * d' : ℕ) : ℤ) := by push_cast; ring
    have hd := ((mem_cand 17 c d).1 hcd).2.2.1
    have hd' := ((mem_cand 17 c' d').1 hcd').2.2.1
    rw [hW] at hc3
    have hu0 : 0 < u := by
      rw [hu, inv, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact inv_ne_zero hq0
    have hv0 : 0 < v := by
      rw [hv, inv, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact inv_ne_zero hr0
    have key := checkPoint_sound 17 10 (by norm_num) hard17 _ _ (4 * d * d') (by positivity) hc3
      u v (α % 17) hu0 (ZMod.val_lt _) hv0 (ZMod.val_lt _) hh (Nat.mod_lt _ (by norm_num)) G'
    have hWq : (((2 * (2 * d * d') : ℤ)) : ℚ) = (((4 * d * d' : ℕ) : ℤ) : ℚ) := by
      push_cast; ring
    rw [hWq]
    push_cast at key ⊢
    rw [show (X0 : ℚ) * (2 * (2 * d * d')) = X0 * (4 * d * d') by ring]
    exact key

set_option trustEvalAsAxioms true in
/-- Leher's example: the coefficient of x^4801 in Φ_{17·29·41} is −10. -/
theorem coeff_17_29_41 : (cyclotomic (17 * 29 * 41) ℤ).coeff 4801 = -10 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [coeff_eq_F 17 29 41 (by norm_num) (by norm_num) (by norm_num) 4801]
  native_decide

/-- **M(17) = 10.** For all primes 17 < q < r, every coefficient of Φ_{17qr} has absolute
value at most 10, and the value 10 occurs. -/
theorem M17_eq_ten :
    (∀ q r n : ℕ, q.Prime → r.Prime → 17 < q → q < r →
      |(cyclotomic (17 * q * r) ℤ).coeff n| ≤ 10) ∧
    |(cyclotomic (17 * 29 * 41) ℤ).coeff 4801| = 10 :=
  ⟨fun _ _ n hq hr h1 h2 => coeff_abs_le_ten hq hr h1 h2 n, by rw [coeff_17_29_41]; rfl⟩

end M17
