import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Column

/-!
# The bound for one column of pairs

Combines the caps for a pair (`pair_floor`, `pair_nonsplit`) with the column count
(`column_bound`): the sum of the scores σl·S(lo) − σh·S(hi) over a column is at most `Jgen`.
This is the function J of Section 4 of an OpenAI model's draft.
-/

open Finset

namespace QuaternaryBound

/-- The difference of two arc lengths. -/
def hgt (x y : ℕ) : ℕ := max x y - min x y

/-- The cap M on one coefficient: the longer arc, or p − B. -/
def McG (p B lenA lenB : ℕ) : ℕ := min (max lenA lenB) (p - B)

/-- The cap C₁ on a split pair. -/
def C1g (p B d lenA lenB : ℕ) : ℕ := min (2 * McG p B lenA lenB) (p - d + 2 * hgt lenA lenB)

/-- The cap C₀ on a pair that is not split. -/
def C0g (p d lenA lenB lenA' lenB' : ℕ) : ℕ :=
  min (2 * d) (p - d + 2 * max (hgt lenA lenB) (hgt lenA' lenB'))

/-- The bound for a column of W pairs, with the deficits of the selected positions deducted. -/
def Jgen (p q B d lenA lenB lenA' lenB' W : ℕ) (Sel : Finset ℕ) : ℕ :=
  min (W * max (C0g p d lenA lenB lenA' lenB') (C1g p B d lenA lenB))
    (W * (max lenA lenB + McG p B lenA lenB) - ∑ w ∈ Sel, (W - posCnt p q lenA lenB w))

lemma Dg_add_lt {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (p - 1) * (q - 1) * (r - 1) + q * r < p * (q * r) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 0 < p' := by omega
  have : p' * q' * r' < p' * ((q' + 1) * (r' + 1)) := by
    have : q' * r' < (q' + 1) * (r' + 1) := by nlinarith
    calc p' * q' * r' = p' * (q' * r') := by ring
      _ < p' * ((q' + 1) * (r' + 1)) := Nat.mul_lt_mul_of_pos_left this h1
  nlinarith

lemma signed_floor {S : ℕ → ℤ} {Q h h' H : ℕ} (fS : ∀ k, S k ≤ ((k / Q + 1 + h : ℕ) : ℤ))
    (fS' : ∀ k, -S k ≤ ((k / Q + 1 + h' : ℕ) : ℤ)) (hH : h ≤ H) (hH' : h' ≤ H) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (k : ℕ) : σ * S k ≤ ((k / Q + 1 + H : ℕ) : ℤ) := by
  have e1 : ((k / Q + 1 + h : ℕ) : ℤ) ≤ ((k / Q + 1 + H : ℕ) : ℤ) := by exact_mod_cast (by omega)
  have e2 : ((k / Q + 1 + h' : ℕ) : ℤ) ≤ ((k / Q + 1 + H : ℕ) : ℤ) := by exact_mod_cast (by omega)
  rcases hσ with rfl | rfl
  · have := fS k; linarith
  · have := fS' k; linarith

/-- **The bound for one column of pairs.** -/
theorem column_pairs {p q r a B d lenA lenB lenA' lenB' : ℕ} {S : ℕ → ℤ}
    (hS : ArcSign p q r a lenA lenB S) (hS' : ArcSign p q r a lenA' lenB' (fun k => -S k))
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    {M Dg : ℕ} (hM : M = p * (q * r)) (hDg : Dg = (p - 1) * (q - 1) * (r - 1))
    (hdB : d ≤ B) (hB : 2 * B ≤ p)
    (hcap : ∀ k, |S k| ≤ ((p - B : ℕ) : ℤ))
    (hsym : ∀ k, k ≤ Dg → S (Dg - k) = S k) (hzero : ∀ k, Dg < k → S k = 0)
    (hlow : ∀ N k, k < N * (q * r) → |S k| ≤ 2 * N)
    (hhigh : ∀ N k, M ≤ k + (N + 1) * (q * r) → |S k| ≤ 2 * N)
    (hdiff : ∀ N k, |S (k + N * (q * r)) - S k| ≤ 2 * N)
    {W : ℕ} (lo hi : ℕ → ℕ) (σl σh : ℕ → ℤ)
    (hlo : ∀ α, α < W → lo α < M)
    (hσl : ∀ α, α < W → σl α = 1 ∨ σl α = -1) (hσh : ∀ α, α < W → σh α = 1 ∨ σh α = -1)
    (hrel : ∀ α, α < W → (hi α = lo α + d * (q * r) ∧ (σh α = 1 → σl α = 1)) ∨
      hi α + M = lo α + d * (q * r))
    (hlow2 : ∀ α, α < W → σl α = 1 → 2 * lo α ≤ Dg)
    (hmodp : ∀ α β, α < W → β < W → lo α ≡ lo β [MOD p])
    (hmodq : ∀ α β, α < W → β < W → lo α ≡ lo β [MOD q] → α = β)
    (Sel : Finset ℕ) (hSel : Sel ⊆ range (max lenA lenB))
    (hbud : Sel.card + C0g p d lenA lenB lenA' lenB' ≤ max lenA lenB + McG p B lenA lenB) :
    ∑ α ∈ range W, (σl α * S (lo α) - σh α * S (hi α))
      ≤ (Jgen p q B d lenA lenB lenA' lenB' W Sel : ℕ) := by
  classical
  have hQ : 0 < q * r := Nat.mul_pos (by omega) (by omega)
  have hDgM : Dg + q * r < M := by rw [hDg, hM]; exact Dg_add_lt (by omega) hq hr
  set h := hgt lenA lenB with hh
  set h' := hgt lenA' lenB' with hh'
  set H := max h h' with hH
  have fS : ∀ k, S k ≤ ((k / (q * r) + 1 + h : ℕ) : ℤ) := hS.le_floor (by omega) (by omega)
  have fS' : ∀ k, -S k ≤ ((k / (q * r) + 1 + h' : ℕ) : ℤ) :=
    hS'.le_floor (by omega) (by omega)
  have mS : ∀ k, S k ≤ (max lenA lenB : ℕ) := hS.le_max
  have capS : ∀ k, S k ≤ ((p - B : ℕ) : ℤ) := fun k => (abs_le.1 (hcap k)).2
  have capS' : ∀ k, -S k ≤ ((p - B : ℕ) : ℤ) := fun k => by
    have := (abs_le.1 (hcap k)).1; linarith
  have hMc : ∀ k, S k ≤ (McG p B lenA lenB : ℕ) := by
    intro k
    unfold McG
    rw [Nat.cast_min]
    exact le_min (mS k) (capS k)
  have hpd : ((p - d : ℕ) : ℤ) = (p : ℤ) - d := Nat.cast_sub (by omega)
  have signcap : ∀ {σ : ℤ}, σ = 1 ∨ σ = -1 → ∀ k, σ * S k ≤ ((p - B : ℕ) : ℤ) := by
    intro σ hσ k
    rcases hσ with rfl | rfl
    · have := capS k; linarith
    · have := capS' k; linarith
  have signsym : ∀ (σ : ℤ) k, k ≤ Dg → σ * S (Dg - k) = σ * S k := fun σ k hk => by
    rw [hsym k hk]
  have signzero : ∀ (σ : ℤ) k, Dg < k → σ * S k = 0 := fun σ k hk => by
    rw [hzero k hk, mul_zero]
  have hdpB : d + (p - B) ≤ p := by omega
  have h2d : 2 * d ≤ p := by omega
  -- a pair that is not split
  have hnon : ∀ α, α < W → ¬(hi α = lo α + d * (q * r) ∧ σl α = 1 ∧ σh α = -1) →
      σl α * S (lo α) - σh α * S (hi α) ≤ (C0g p d lenA lenB lenA' lenB' : ℕ) := by
    intro α hα hns
    unfold C0g
    rw [Nat.cast_min]
    apply le_min
    · have hrel' : (hi α = lo α + d * (q * r) ∧ σl α = σh α) ∨
          hi α + M = lo α + d * (q * r) := by
        rcases hrel α hα with ⟨h1, h2⟩ | h1
        · left
          refine ⟨h1, ?_⟩
          rcases hσl α hα with e1 | e1 <;> rcases hσh α hα with e2 | e2
          · rw [e1, e2]
          · exact absurd ⟨h1, e1, e2⟩ hns
          · have := h2 e2; rw [e1] at this; norm_num at this
          · rw [e1, e2]
        · right; exact h1
      have := pair_nonsplit hQ hlow hhigh hdiff (hlo α hα) (hσl α hα) (hσh α hα) hrel'
      have := (abs_le.1 this).2
      push_cast; linarith
    · have hσh' : -σh α = 1 ∨ -σh α = -1 := by
        rcases hσh α hα with e | e
        · right; rw [e]
        · left; rw [e]; norm_num
      have hrel' : hi α = lo α + d * (q * r) ∨ hi α + M = lo α + d * (q * r) := by
        rcases hrel α hα with ⟨h1, -⟩ | h1
        · exact Or.inl h1
        · exact Or.inr h1
      have := pair_floor (U := fun k => σl α * S k) (V := fun k => -σh α * S k) hQ hM hDgM
        hdpB h2d
        (signed_floor fS fS' (le_max_left _ _) (le_max_right _ _) (hσl α hα))
        (signcap (hσl α hα)) (signsym _) (signzero _)
        (signed_floor fS fS' (le_max_left _ _) (le_max_right _ _) hσh')
        (signcap hσh') (signsym _) (signzero _) hrel'
      push_cast at this ⊢
      rw [hpd]
      linarith
  -- a split pair
  have hsp1 : ∀ α, α < W → (hi α = lo α + d * (q * r) ∧ σl α = 1 ∧ σh α = -1) →
      σl α * S (lo α) - σh α * S (hi α) ≤ (C1g p B d lenA lenB : ℕ) := by
    intro α hα ⟨h1, e1, e2⟩
    rw [e1, e2]
    unfold C1g
    rw [Nat.cast_min]
    apply le_min
    · have a1 := hMc (lo α)
      have a2 := hMc (hi α)
      push_cast; linarith
    · have := pair_floor (U := S) (V := S) hQ hM hDgM hdpB h2d fS capS hsym hzero fS capS
        hsym hzero (lo := lo α) (hi := hi α) (Or.inl h1)
      push_cast at this ⊢
      rw [hpd]
      linarith
  have hcol := column_bound hS hp hp3 hq (by omega : 1 ≤ r) lo
    (fun α => hi α = lo α + d * (q * r) ∧ σl α = 1 ∧ σh α = -1)
    (fun α => σl α * S (lo α) - σh α * S (hi α)) (W := W)
    (Mc := McG p B lenA lenB) (C0 := C0g p d lenA lenB lenA' lenB')
    (by
      intro α hα ⟨h1, e1, e2⟩
      refine ⟨?_, by rw [← hDg]; exact hlow2 α hα e1⟩
      show σl α * S (lo α) - σh α * S (hi α) ≤ _
      rw [e1, e2]
      have := hMc (hi α)
      linarith)
    hnon hmodp hmodq Sel hSel hbud
  have hall : ∑ α ∈ range W, (σl α * S (lo α) - σh α * S (hi α))
      ≤ ((W * max (C0g p d lenA lenB lenA' lenB') (C1g p B d lenA lenB) : ℕ) : ℤ) := by
    have : ∀ α ∈ range W, σl α * S (lo α) - σh α * S (hi α)
        ≤ ((max (C0g p d lenA lenB lenA' lenB') (C1g p B d lenA lenB) : ℕ) : ℤ) := by
      intro α hα
      rw [Finset.mem_range] at hα
      rw [Nat.cast_max]
      by_cases hs : hi α = lo α + d * (q * r) ∧ σl α = 1 ∧ σh α = -1
      · exact le_trans (hsp1 α hα hs) (le_max_right _ _)
      · exact le_trans (hnon α hα hs) (le_max_left _ _)
    have h2 := Finset.sum_le_card_nsmul _ _ _ this
    rw [Finset.card_range, nsmul_eq_mul] at h2
    push_cast at h2 ⊢
    exact h2
  unfold Jgen
  rw [Nat.cast_min]
  apply le_min hall
  refine le_trans hcol ?_
  omega

end QuaternaryBound
