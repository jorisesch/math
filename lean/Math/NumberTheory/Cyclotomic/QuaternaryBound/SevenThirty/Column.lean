import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Pair

/-!
# The column count

Section 4 of an OpenAI model's draft, in abstract form. A column is a family of W pairs whose lower
indices agree modulo p and are distinct modulo q. On a split pair the score is at most the number
of contributing arc positions at the lower index plus a cap Mc; other pairs score at most C0.
Because the coordinates X of the entries of a column are distinct, only `Acnt` of them can
contribute at a given distance from an arc start, so many positions are missing. Deducting the
missing ones on a selected set of positions gives `column_bound`.
-/

open Finset

namespace QuaternaryBound

/-- The number of X ≥ 0 with pX + qt below half the degree: at most this many entries of a
column contribute at distance t from the start of an arc. -/
def Acnt (p q t : ℕ) : ℕ := (q * ((p - 1) / 2 - t) + (p + 1) / 2) / p

/-- The number of entries of a column that can contribute at the position w, counted back
from the common end of the two arcs. -/
def posCnt (p q lenA lenB w : ℕ) : ℕ :=
  (if w < lenA then Acnt p q (lenA - 1 - w) else 0)
    + (if w < lenB then Acnt p q (lenB - 1 - w) else 0)

lemma Acnt_bound {p q r t x e lo : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (h : r * (q * t + p * x + e) ≤ lo) (hlo : 2 * lo ≤ (p - 1) * (q - 1) * (r - 1)) :
    x < Acnt p q t := by
  obtain ⟨P, rfl⟩ : ∃ P, p = 2 * P + 1 := ⟨p / 2, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlo
  have hP : 1 ≤ P := by omega
  have hq' : 1 ≤ q' := by omega
  have hlt : (q' + 1) * t + (2 * P + 1) * x < P * q' := by
    by_contra hc
    push Not at hc
    have h1 : (r' + 1) * (P * q') ≤ lo :=
      le_trans (Nat.mul_le_mul_left _ (le_trans hc (Nat.le_add_right _ _))) h
    have h2 : 0 < P * q' := Nat.mul_pos hP hq'
    have e3 : 2 * P * q' * r' = 2 * (r' * (P * q')) := by ring
    have e4 : (r' + 1) * (P * q') = r' * (P * q') + P * q' := by ring
    omega
  have ht : t < P := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left (q' + 1) hc
    have e5 : (q' + 1) * P = P * q' + P := by ring
    omega
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ht.le
  subst hc
  unfold Acnt
  have e1 : (2 * (t + c) + 1 - 1) / 2 - t = c := by omega
  have e2 : (2 * (t + c) + 1 + 1) / 2 = t + c + 1 := by omega
  rw [e1, e2, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
  nlinarith [hlt]

/-- **The column bound.** -/
theorem column_bound {p q r a lenA lenB : ℕ} {S : ℕ → ℤ} (hS : ArcSign p q r a lenA lenB S)
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r)
    {W : ℕ} (lo : ℕ → ℕ) (split : ℕ → Prop) (sc : ℕ → ℤ) {Mc C0 : ℕ}
    (hsplit : ∀ α, α < W → split α →
      sc α ≤ S (lo α) + Mc ∧ 2 * lo α ≤ (p - 1) * (q - 1) * (r - 1))
    (hnon : ∀ α, α < W → ¬ split α → sc α ≤ C0)
    (hmodp : ∀ α β, α < W → β < W → lo α ≡ lo β [MOD p])
    (hmodq : ∀ α β, α < W → β < W → lo α ≡ lo β [MOD q] → α = β)
    (Sel : Finset ℕ) (hSel : Sel ⊆ range (max lenA lenB))
    (hbud : Sel.card + C0 ≤ max lenA lenB + Mc) :
    ∑ α ∈ range W, sc α ≤ ((W * (max lenA lenB + Mc) : ℕ) : ℤ)
      - ((∑ w ∈ Sel, (W - posCnt p q lenA lenB w) : ℕ) : ℤ) := by
  classical
  obtain ⟨Xf, wf, hw1, hw2, hX, hc⟩ := hS
  choose cf hcf using hc
  generalize hL : max lenA lenB = L at *
  have hLA : lenA ≤ L := hL ▸ le_max_left _ _
  have hLB : lenB ≤ L := hL ▸ le_max_right _ _
  let P : ℕ → Finset ℕ := fun α => (cf (lo α)).image (wf (lo α))
  have hPmem : ∀ α w, w ∈ P α ↔ ∃ l ∈ cf (lo α), wf (lo α) l = w := fun α w => Finset.mem_image
  have hPcard : ∀ α, (P α).card = (cf (lo α)).card := by
    intro α
    apply Finset.card_image_of_injOn
    intro l hl l' hl' e
    exact hw2 (lo α) l l' (Finset.mem_range.1 ((hcf (lo α)).1 hl))
      (Finset.mem_range.1 ((hcf (lo α)).1 hl')) e
  have hPsub : ∀ α, P α ⊆ range L := by
    intro α w hw
    obtain ⟨l, hl, rfl⟩ := (hPmem α w).1 hw
    rw [Finset.mem_range]
    rcases (hcf (lo α)).2.2 l hl with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact lt_of_lt_of_le h hLA
    · exact lt_of_lt_of_le h hLB
  let ind : ℕ → ℕ → ℕ := fun α w => if split α ∧ w ∈ P α then 0 else 1
  -- one entry
  have hentry : ∀ α, α < W →
      sc α ≤ ((L + Mc : ℕ) : ℤ) - ((∑ w ∈ Sel, ind α w : ℕ) : ℤ) := by
    intro α hα
    by_cases hs : split α
    · have h1 := (hsplit α hα hs).1
      have h2 := (hcf (lo α)).2.1
      have h3 : (∑ w ∈ Sel, ind α w) + (P α).card ≤ L := by
        have e : ∑ w ∈ Sel, ind α w = (Sel.filter (fun w => w ∉ P α)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro w _
          show (if split α ∧ w ∈ P α then 0 else 1) = _
          by_cases hw : w ∈ P α <;> simp [hw, hs]
        rw [e, ← Finset.card_union_of_disjoint]
        · have hsub : Sel.filter (fun w => w ∉ P α) ∪ P α ⊆ range L :=
            Finset.union_subset ((Finset.filter_subset _ _).trans hSel) (hPsub α)
          simpa using Finset.card_le_card hsub
        · rw [Finset.disjoint_left]
          intro w hw
          exact (Finset.mem_filter.1 hw).2
      rw [← hPcard α] at h2
      have h3' : ((∑ w ∈ Sel, ind α w : ℕ) : ℤ) + ((P α).card : ℤ) ≤ (L : ℤ) := by
        exact_mod_cast h3
      push_cast at h3' ⊢
      linarith
    · have h1 := hnon α hα hs
      have e : ∑ w ∈ Sel, ind α w = Sel.card := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_congr rfl
        intro w _
        show (if split α ∧ w ∈ P α then 0 else 1) = _
        simp [hs]
      rw [e]
      have : ((Sel.card : ℕ) : ℤ) + C0 ≤ ((L + Mc : ℕ) : ℤ) := by exact_mod_cast hbud
      linarith
  -- one position
  have hcount : ∀ w ∈ Sel, W - posCnt p q lenA lenB w ≤ ∑ α ∈ range W, ind α w := by
    intro w _
    set N := (range W).filter (fun α => split α ∧ w ∈ P α) with hN
    have e : ∑ α ∈ range W, ind α w + N.card = W := by
      have h := Finset.card_filter_add_card_filter_not (s := range W)
        (p := fun α => split α ∧ w ∈ P α)
      rw [Finset.card_range] at h
      beta_reduce at h
      have e2 : ∑ α ∈ range W, ind α w
          = ((range W).filter (fun α => ¬(split α ∧ w ∈ P α))).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro α _
        show (if split α ∧ w ∈ P α then 0 else 1) = _
        by_cases h : split α ∧ w ∈ P α <;> simp [h]
      rw [e2, add_comm]
      exact h
    suffices hNc : N.card ≤ posCnt p q lenA lenB w by omega
    rcases Finset.eq_empty_or_nonempty N with hN0 | ⟨α0, hα0⟩
    · rw [hN0]; simp
    have hNmem : ∀ α, α ∈ N ↔ α < W ∧ split α ∧ w ∈ P α := by
      intro α; rw [hN, Finset.mem_filter, Finset.mem_range]
    obtain ⟨hα0W, -, hα0P⟩ := (hNmem α0).1 hα0
    obtain ⟨l0, hl0c, hl0w⟩ := (hPmem α0 w).1 hα0P
    have hl0 : l0 < p := Finset.mem_range.1 ((hcf (lo α0)).1 hl0c)
    have key : ∀ α ∈ N, l0 ∈ cf (lo α) ∧ wf (lo α) l0 = w := by
      intro α hα
      obtain ⟨hαW, -, hαP⟩ := (hNmem α).1 hα
      obtain ⟨l, hlc, hlw⟩ := (hPmem α w).1 hαP
      have hl : l < p := Finset.mem_range.1 ((hcf (lo α)).1 hlc)
      have h1 : wf (lo α0) l = wf (lo α) l := hw1 _ _ l hl (hmodp α0 α hα0W hαW)
      have h2 : l = l0 := hw2 (lo α0) l l0 hl hl0 (by rw [h1, hlw, hl0w])
      subst h2
      exact ⟨hlc, hlw⟩
    have hinj : ∀ α ∈ N, ∀ β ∈ N, Xf (lo α) l0 = Xf (lo β) l0 → α = β := by
      intro α hα β hβ hXe
      exact hmodq α β ((hNmem α).1 hα).1 ((hNmem β).1 hβ).1 (hX _ _ l0 hl0 hXe)
    have hsplitN : ∀ α ∈ N, 2 * lo α ≤ (p - 1) * (q - 1) * (r - 1) := fun α hα =>
      (hsplit α ((hNmem α).1 hα).1 ((hNmem α).1 hα).2.1).2
    have hsum := Finset.card_filter_add_card_filter_not (s := N)
      (p := fun α => Xf (lo α) l0 < a)
    beta_reduce at hsum
    have hA : (N.filter (fun α => Xf (lo α) l0 < a)).card
        ≤ if w < lenA then Acnt p q (lenA - 1 - w) else 0 := by
      by_cases hwA : w < lenA
      · rw [if_pos hwA, ← Finset.card_range (Acnt p q (lenA - 1 - w))]
        apply Finset.card_le_card_of_injOn (fun α => Xf (lo α) l0)
        · intro α hα
          rw [Finset.coe_filter, Set.mem_setOf_eq] at hα
          rw [Finset.coe_range, Set.mem_Iio]
          obtain ⟨hk1, hk2⟩ := key α hα.1
          have hb := (hcf (lo α)).2.2 l0 hk1
          rw [hk2] at hb
          rcases hb with ⟨-, -, hg⟩ | ⟨hXa, -, -⟩
          · exact Acnt_bound (e := 0) hp hp3 hq hr hg (hsplitN α hα.1)
          · exact absurd hα.2 (by omega)
        · intro α hα β hβ hXe
          rw [Finset.coe_filter, Set.mem_setOf_eq] at hα hβ
          exact hinj α hα.1 β hβ.1 hXe
      · rw [if_neg hwA, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro α hα hXa
        obtain ⟨hk1, hk2⟩ := key α hα
        have hb := (hcf (lo α)).2.2 l0 hk1
        rw [hk2] at hb
        rcases hb with ⟨-, h, -⟩ | ⟨h, -, -⟩
        · exact hwA h
        · omega
    have hB : (N.filter (fun α => ¬ Xf (lo α) l0 < a)).card
        ≤ if w < lenB then Acnt p q (lenB - 1 - w) else 0 := by
      by_cases hwB : w < lenB
      · rw [if_pos hwB, ← Finset.card_range (Acnt p q (lenB - 1 - w))]
        apply Finset.card_le_card_of_injOn (fun α => Xf (lo α) l0 - a)
        · intro α hα
          rw [Finset.coe_filter, Set.mem_setOf_eq] at hα
          rw [Finset.coe_range, Set.mem_Iio]
          obtain ⟨hk1, hk2⟩ := key α hα.1
          have hb := (hcf (lo α)).2.2 l0 hk1
          rw [hk2] at hb
          rcases hb with ⟨hXa, -, -⟩ | ⟨-, -, hg⟩
          · exact absurd hXa hα.2
          · exact Acnt_bound hp hp3 hq hr hg (hsplitN α hα.1)
        · intro α hα β hβ hXe
          rw [Finset.coe_filter, Set.mem_setOf_eq] at hα hβ
          have h1 : ¬ Xf (lo α) l0 < a := hα.2
          have h2 : ¬ Xf (lo β) l0 < a := hβ.2
          have hXe' : Xf (lo α) l0 - a = Xf (lo β) l0 - a := hXe
          exact hinj α hα.1 β hβ.1 (by omega)
      · rw [if_neg hwB, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro α hα hXa
        obtain ⟨hk1, hk2⟩ := key α hα
        have hb := (hcf (lo α)).2.2 l0 hk1
        rw [hk2] at hb
        rcases hb with ⟨h, -, -⟩ | ⟨-, h, -⟩
        · exact hXa h
        · exact hwB h
    unfold posCnt
    omega
  -- summing up
  have hsum1 : ∑ α ∈ range W, sc α
      ≤ ∑ α ∈ range W, (((L + Mc : ℕ) : ℤ) - ((∑ w ∈ Sel, ind α w : ℕ) : ℤ)) :=
    Finset.sum_le_sum (fun α hα => hentry α (Finset.mem_range.1 hα))
  have hsum2 : ∑ w ∈ Sel, (W - posCnt p q lenA lenB w) ≤ ∑ α ∈ range W, ∑ w ∈ Sel, ind α w := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hcount
  have hsum2' : ((∑ w ∈ Sel, (W - posCnt p q lenA lenB w) : ℕ) : ℤ)
      ≤ ∑ α ∈ range W, ((∑ w ∈ Sel, ind α w : ℕ) : ℤ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
  push_cast at hsum1 hsum2' ⊢
  linarith

end QuaternaryBound
