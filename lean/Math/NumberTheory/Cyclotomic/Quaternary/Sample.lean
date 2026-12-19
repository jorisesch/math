/-
The cell lemma of `M17` applied to X = B_0 / r, Y = s̄ / r: a sample point in `QuatC.samples`
with the same floors ⌊X − eY⌋ and the same order of the remainders (B_0 − e s̄) mod r, e ≤ D.
-/
import QuatChecker
import Math.NumberTheory.Cyclotomic.M17.Cells

namespace Quaternary

open QuatC

lemma floor_div_eq (m : ℤ) (n : ℕ) : ⌊(m : ℚ) / (n : ℚ)⌋ = m / (n : ℤ) := by
  have := Rat.floor_intCast_div_natCast m n
  simpa using this

lemma fract_div_eq (m : ℤ) (n : ℕ) : Int.fract ((m : ℚ) / (n : ℚ)) = ((m % (n : ℤ) : ℤ) : ℚ) / n :=
  Int.fract_div_intCast_eq_div_intCast_mod

lemma lin_eq (xn yn w : ℤ) (e : ℕ) :
    (xn : ℚ) / (w : ℚ) - (e : ℚ) * ((yn : ℚ) / (w : ℚ)) = ((xn - e * yn : ℤ) : ℚ) / (w : ℚ) := by
  push_cast; ring

lemma floor_lin (xn yn w : ℤ) (hw : 0 < w) (e : ℕ) :
    ⌊(xn : ℚ) / (w : ℚ) - (e : ℚ) * ((yn : ℚ) / (w : ℚ))⌋ = (xn - e * yn) / w := by
  rw [lin_eq]
  obtain ⟨wn, rfl⟩ := Int.eq_ofNat_of_zero_le hw.le
  have := floor_div_eq (xn - e * yn) wn
  simpa using this

lemma fract_lin (xn yn w : ℤ) (hw : 0 < w) (e : ℕ) :
    Int.fract ((xn : ℚ) / (w : ℚ) - (e : ℚ) * ((yn : ℚ) / (w : ℚ))) =
      (((xn - e * yn) % w : ℤ) : ℚ) / (w : ℚ) := by
  rw [lin_eq]
  obtain ⟨wn, rfl⟩ := Int.eq_ofNat_of_zero_le hw.le
  have := fract_div_eq (xn - e * yn) wn
  simpa using this

lemma fract_le_iff (a b w : ℤ) (hw : 0 < w) :
    ((a : ℚ) / (w : ℚ) ≤ (b : ℚ) / (w : ℚ)) ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hw)]
  exact Int.cast_le

theorem sample_exists (D r B0 sb : ℕ) (hD : 1 ≤ D) (hrp : r.Prime) (hDr : D < r) (hB0 : B0 < r)
    (hsb0 : 0 < sb) (hsb : sb < r) :
    ∃ S ∈ samples (D + 1), 0 < S.2.2 ∧
      (∀ e < D + 1, ((B0 : ℤ) - e * sb) / r = (S.1 - e * S.2.1) / S.2.2) ∧
      (∀ e < D + 1, ∀ e' < D + 1, (((B0 : ℤ) - e * sb) % r ≤ ((B0 : ℤ) - e' * sb) % r ↔
        (S.1 - e * S.2.1) % S.2.2 ≤ (S.1 - e' * S.2.1) % S.2.2)) := by
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hrp.pos
  set X : ℚ := (B0 : ℚ) / r with hX
  set Y : ℚ := (sb : ℚ) / r with hY
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X < 1 := by rw [hX, div_lt_one hr0]; exact_mod_cast hB0
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y < 1 := by rw [hY, div_lt_one hr0]; exact_mod_cast hsb
  have hXp : X < (D + 1 : ℕ) := by push_cast; linarith
  have hYp : Y < (D + 1 : ℕ) := by push_cast; linarith
  have hav : ∀ (n : ℤ) (m : ℕ), 0 < m → m < D + 1 → (m : ℚ) * Y ≠ n := by
    intro n m hm hmD h
    rw [hY, mul_div_assoc', div_eq_iff hr0.ne'] at h
    have h' : ((m * sb : ℕ) : ℤ) = n * r := by exact_mod_cast h
    have hdvd : (r : ℤ) ∣ ((m * sb : ℕ) : ℤ) := ⟨n, by rw [h']; ring⟩
    have hdvd' : r ∣ m * sb := by exact_mod_cast hdvd
    rcases (Nat.Prime.dvd_mul hrp).1 hdvd' with h1 | h1
    · have := Nat.le_of_dvd hm h1; omega
    · have := Nat.le_of_dvd hsb0 h1; omega
  obtain ⟨c, d, c', d', Y0, a, b, X0, ⟨hX0d, hY0d⟩, hcd, hcd', hgap, hY0p, ha, hb, hxg, hX0p, P1, P2⟩ :=
    M17.exists_sample (D + 1) (by omega) X Y hX0 hXp hY0 hYp hav
  have hXf : ⌊X⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hX0, hX1⟩
  have hYf : ⌊Y⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hY0, hY1⟩
  rw [hXf] at hX0d; rw [hYf] at hY0d
  simp only [Int.toNat_zero] at hX0d hY0d
  subst hX0d hY0d
  have hd := ((M17.mem_cand _ c d).1 hcd).2.2.1
  have hd' := ((M17.mem_cand _ c' d').1 hcd').2.2.1
  set W0 : ℤ := 2 * d * d' with hW0
  set YN : ℤ := (c : ℤ) * d' + c' * d with hYN
  set XN : ℤ := M17C.phi (D + 1) YN W0 a + M17C.phi (D + 1) YN W0 b with hXN
  refine ⟨(XN, 2 * YN, 2 * W0), ?_, ?_, ?_, ?_⟩
  · -- membership in the sample list
    unfold samples
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    refine ⟨(c, d), ?_, (c', d'), ?_, ?_⟩
    · simpa [M17.mem_cand, cand] using hcd
    · simpa [M17.mem_cand, cand] using hcd'
    · have hg : isGap (D + 1) c d c' d' = true := by simpa [isGap, M17C.isGap, cand, M17C.cand] using hgap
      rw [if_pos hg]
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      refine ⟨a, ha, b, hb, ?_⟩
      have hx : xgap (D + 1) YN W0 a b = true := by simpa [xgap, M17C.xgap, phi, M17C.phi] using hxg
      rw [if_pos hx]
      simp [hXN, phi, M17C.phi, hW0, hYN]
  · show (0 : ℤ) < 2 * W0
    rw [hW0]; positivity
  · intro e he
    have h1 := P1 e he
    have hl : X - e * Y = ((B0 : ℤ) : ℚ) / ((r : ℤ) : ℚ) - (e : ℚ) * (((sb : ℤ) : ℚ) / ((r : ℤ) : ℚ)) := by
      rw [hX, hY]; push_cast; ring
    rw [hl, floor_lin _ _ _ (by exact_mod_cast hrp.pos), floor_lin _ _ _ (by positivity)] at h1
    rw [h1]
    simp [hXN, hYN, hW0]
  · intro e he e' he'
    have h2 := P2 e he e' he'
    have hl : ∀ e : ℕ, X - e * Y = ((B0 : ℤ) : ℚ) / ((r : ℤ) : ℚ) - (e : ℚ) * (((sb : ℤ) : ℚ) / ((r : ℤ) : ℚ)) := by
      intro e; rw [hX, hY]; push_cast; ring
    rw [hl e, hl e', fract_lin _ _ _ (by exact_mod_cast hrp.pos), fract_lin _ _ _ (by exact_mod_cast hrp.pos),
      fract_lin _ _ _ (by positivity), fract_lin _ _ _ (by positivity),
      fract_le_iff _ _ _ (by exact_mod_cast hrp.pos), fract_le_iff _ _ _ (by positivity)] at h2
    rw [h2]
    simp [hXN, hYN, hW0]

end Quaternary
