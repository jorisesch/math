import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Arc

/-!
# Caps for one coefficient and for a pair

Consequences of the arc bounds (`ArcSign`), following Sections 3 and 4 of an OpenAI model's draft:

* a coefficient of the given sign is at most the longer arc (`ArcSign.le_max`) and at most
  ⌊k/Q⌋ + 1 + h, h the difference of the arc lengths (`ArcSign.le_floor`);
* for a pair of indices lo, hi with hi ≡ lo + dQ modulo m, the two floor bounds, one of them
  reflected by the palindromy, add up to at most p − d + h₁ + h₂ (`pair_floor`);
* a pair that is not split by the cut is at most 2d in absolute value (`pair_nonsplit`).
-/

open Finset

namespace QuaternaryBound

lemma ArcSign.le_max {p q r a lenA lenB : ℕ} {S : ℕ → ℤ} (h : ArcSign p q r a lenA lenB S)
    (k : ℕ) : S k ≤ (max lenA lenB : ℕ) := by
  obtain ⟨Xf, wf, -, inj, -, hc⟩ := h
  obtain ⟨c, hcp, hS, hl⟩ := hc k
  refine hS.trans ?_
  have : c.card ≤ (range (max lenA lenB)).card := by
    apply Finset.card_le_card_of_injOn (wf k)
    · intro l hlc
      rw [Finset.coe_range, Set.mem_Iio]
      rcases hl l hlc with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · exact lt_of_lt_of_le h1 (le_max_left _ _)
      · exact lt_of_lt_of_le h1 (le_max_right _ _)
    · intro l hlc l' hlc' e
      exact inj k l l' (Finset.mem_range.1 (hcp hlc)) (Finset.mem_range.1 (hcp hlc')) e
  rw [Finset.card_range] at this
  exact_mod_cast this

lemma ArcSign.le_floor {p q r a lenA lenB : ℕ} {S : ℕ → ℤ} (h : ArcSign p q r a lenA lenB S)
    (hq : 0 < q) (hr : 0 < r) (k : ℕ) :
    S k ≤ ((k / (q * r) + 1 + (max lenA lenB - min lenA lenB) : ℕ) : ℤ) := by
  obtain ⟨Xf, wf, -, inj, -, hc⟩ := h
  obtain ⟨c, hcp, hS, hl⟩ := hc k
  refine hS.trans ?_
  have hQ : 0 < q * r := Nat.mul_pos hq hr
  have hA1 := le_max_left lenA lenB
  have hB1 := le_max_right lenA lenB
  have hA2 := min_le_left lenA lenB
  have hB2 := min_le_right lenA lenB
  generalize max lenA lenB = mx at *
  generalize min lenA lenB = mn at *
  have : c.card ≤ (Ico (mn - 1 - k / (q * r)) mx).card := by
    apply Finset.card_le_card_of_injOn (wf k)
    · intro l hlc
      rw [Finset.coe_Ico, Set.mem_Ico]
      rcases hl l hlc with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · have h3 : (lenA - 1 - wf k l) * (q * r) ≤ k := by
          refine le_trans ?_ h2
          rw [show (lenA - 1 - wf k l) * (q * r) = r * (q * (lenA - 1 - wf k l)) by ring]
          exact Nat.mul_le_mul_left r (Nat.le_add_right _ _)
        have h4 := (Nat.le_div_iff_mul_le hQ).2 h3
        generalize k / (q * r) = K at h4 ⊢
        constructor <;> omega
      · have h3 : (lenB - 1 - wf k l) * (q * r) ≤ k := by
          refine le_trans ?_ h2
          rw [show (lenB - 1 - wf k l) * (q * r) = r * (q * (lenB - 1 - wf k l)) by ring]
          exact Nat.mul_le_mul_left r (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have h4 := (Nat.le_div_iff_mul_le hQ).2 h3
        generalize k / (q * r) = K at h4 ⊢
        constructor <;> omega
    · intro l hlc l' hlc' e
      exact inj k l l' (Finset.mem_range.1 (hcp hlc)) (Finset.mem_range.1 (hcp hlc')) e
  rw [Nat.card_Ico] at this
  have : c.card ≤ k / (q * r) + 1 + (mx - mn) := by
    generalize k / (q * r) = K at this ⊢
    omega
  exact_mod_cast this

/-- Two floor bounds, one reflected, for a pair of indices at distance dQ modulo M. -/
lemma pair_floor {U V : ℕ → ℤ} {p Q M Dg d pB h1 h2 : ℕ} (hQ : 0 < Q) (hM : M = p * Q)
    (hDg : Dg + Q < M) (hdB : d + pB ≤ p) (h2d : 2 * d ≤ p)
    (hU : ∀ k, U k ≤ ((k / Q + 1 + h1 : ℕ) : ℤ)) (hUc : ∀ k, U k ≤ pB)
    (hUs : ∀ k, k ≤ Dg → U (Dg - k) = U k) (hUz : ∀ k, Dg < k → U k = 0)
    (hV : ∀ k, V k ≤ ((k / Q + 1 + h2 : ℕ) : ℤ)) (hVc : ∀ k, V k ≤ pB)
    (hVs : ∀ k, k ≤ Dg → V (Dg - k) = V k) (hVz : ∀ k, Dg < k → V k = 0)
    {lo hi : ℕ} (hrel : hi = lo + d * Q ∨ hi + M = lo + d * Q) :
    U lo + V hi ≤ ((p + h1 + h2 : ℕ) : ℤ) - d := by
  have hpB : (pB : ℤ) ≤ (p : ℤ) - d := by
    have : (d : ℤ) + pB ≤ p := by exact_mod_cast hdB
    linarith
  have hh : (0 : ℤ) ≤ (h1 : ℤ) + h2 := by positivity
  push_cast
  rcases hrel with hnw | hw
  · by_cases hhi : Dg < hi
    · have := hVz hi hhi
      have := hUc lo
      linarith
    · push Not at hhi
      have b1 := hU lo
      have b2 := hV (Dg - hi)
      rw [hVs hi hhi] at b2
      set x := lo / Q with hx
      set y := (Dg - hi) / Q with hy
      have x1 : x * Q ≤ lo := Nat.div_mul_le_self _ _
      have y1 : y * Q ≤ Dg - hi := Nat.div_mul_le_self _ _
      have hlt : (x + y + d + 1) * Q < p * Q := by
        have : (x + y + d + 1) * Q = x * Q + y * Q + d * Q + Q := by ring
        rw [this, ← hM]; omega
      have hfin : x + y + d + 1 < p := Nat.lt_of_mul_lt_mul_right hlt
      have hfin' : (x : ℤ) + y + d + 1 < p := by exact_mod_cast hfin
      push_cast at b1 b2
      linarith
  · by_cases hlo : Dg < lo
    · have := hUz lo hlo
      have := hVc hi
      linarith
    · push Not at hlo
      have b1 := hU (Dg - lo)
      rw [hUs lo hlo] at b1
      have b2 := hV hi
      set x := (Dg - lo) / Q with hx
      set y := hi / Q with hy
      have x1 : x * Q ≤ Dg - lo := Nat.div_mul_le_self _ _
      have y1 : y * Q ≤ hi := Nat.div_mul_le_self _ _
      have hlt : (x + y + 1) * Q < d * Q := by
        have : (x + y + 1) * Q = x * Q + y * Q + Q := by ring
        rw [this]; omega
      have hfin : x + y + 1 < d := Nat.lt_of_mul_lt_mul_right hlt
      have hfin' : (x : ℤ) + y + 1 < d := by exact_mod_cast hfin
      have h2d' : (2 : ℤ) * d ≤ p := by exact_mod_cast h2d
      push_cast at b1 b2
      linarith

/-- A pair that the cut does not split is at most 2d in absolute value. -/
lemma pair_nonsplit {T : ℕ → ℤ} {Q M d : ℕ} (hQ : 0 < Q)
    (hlow : ∀ N k, k < N * Q → |T k| ≤ 2 * N)
    (hhigh : ∀ N k, M ≤ k + (N + 1) * Q → |T k| ≤ 2 * N)
    (hdiff : ∀ N k, |T (k + N * Q) - T k| ≤ 2 * N)
    {lo hi : ℕ} (hlo : lo < M) {σl σh : ℤ} (hσl : σl = 1 ∨ σl = -1) (hσh : σh = 1 ∨ σh = -1)
    (hrel : (hi = lo + d * Q ∧ σl = σh) ∨ hi + M = lo + d * Q) :
    |σl * T lo - σh * T hi| ≤ 2 * d := by
  rcases hrel with ⟨rfl, hsame⟩ | hw
  · have hd := hdiff d lo
    rw [abs_le] at hd ⊢
    subst hsame
    rcases hσl with rfl | rfl <;> constructor <;> linarith
  · have hdm := Nat.div_add_mod hi Q
    have hmod := Nat.mod_lt hi hQ
    set c := hi / Q with hc
    have e1 : (c + 1) * Q = Q * c + Q := by ring
    have h1 : hi < (c + 1) * Q := by rw [e1]; omega
    have hcd : c < d := by
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm]; omega
    have e2 : (d - (c + 1) + 1) * Q = d * Q - Q * c := by
      have : d - (c + 1) + 1 = d - c := by omega
      rw [this, Nat.sub_mul, mul_comm c Q]
    have hcQ : Q * c ≤ d * Q := by
      rw [mul_comm Q c]; exact Nat.mul_le_mul_right Q hcd.le
    have h2 : M ≤ lo + (d - (c + 1) + 1) * Q := by rw [e2]; omega
    have a := hlow (c + 1) hi h1
    have b := hhigh (d - (c + 1)) lo h2
    have hsum : ((d - (c + 1) : ℕ) : ℤ) + ((c + 1 : ℕ) : ℤ) = d := by
      have : d - (c + 1) + (c + 1) = d := by omega
      exact_mod_cast this
    rw [abs_le] at a b ⊢
    rcases hσl with rfl | rfl <;> rcases hσh with rfl | rfl <;> constructor <;> linarith

end QuaternaryBound
