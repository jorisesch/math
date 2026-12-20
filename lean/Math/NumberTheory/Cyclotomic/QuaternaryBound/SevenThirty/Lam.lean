import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Score

/-!
# Columns of the signed class sum

The signed class sum `lam` of f(X^s)·(1 − X^Q)·X^e is one pair of coefficients of f (`lam_pair`,
as in the proof of the constant 1/4). For the exponents e = e₀ + pα, α < W ≤ q, the lower indices
of these pairs agree modulo p and are distinct modulo q (`column_congr`), so they form a column
and `column_pairs` bounds their sum (`column_lam_abs`).
-/

open Polynomial Finset

namespace QuaternaryBound

/-- The signed class sum of f(X^s)·(1 − X^Q)·X^e as a pair of coefficients of f. -/
lemma lam_pair {p Q M s t : ℕ} (hMQ : M = p * Q) (hQ : 0 < Q) (hcop : Nat.Coprime s M)
    {f : ℤ[X]} (hdeg : f.natDegree < M) (hp2 : 2 ≤ p) (hst : s * t ≡ 1 [MOD p])
    (n K e : ℕ) (hK : s * M + (e + Q) ≤ M * K) :
    ∃ f0 g0, f0 < M ∧ g0 < M ∧ s * f0 + e ≡ n [MOD M] ∧ s * g0 + (e + Q) ≡ n [MOD M] ∧
      g0 + t * Q ≡ f0 [MOD M] ∧
      lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * X ^ e)
        = (if s * f0 + e ≤ n then 1 else -1) * f.coeff f0
          - (if s * g0 + (e + Q) ≤ n then 1 else -1) * f.coeff g0 := by
  have hM1 : 1 < M := by
    have : 2 * 1 ≤ p * Q := Nat.mul_le_mul hp2 hQ
    omega
  have hM : 0 < M := by omega
  obtain ⟨f0, hf0, hfm⟩ := exists_class_index hM1 hcop n e
  obtain ⟨g0, hg0, hgm⟩ := exists_class_index hM1 hcop n (e + Q)
  refine ⟨f0, g0, hf0, hg0, hfm, hgm, ?_, ?_⟩
  · have h1 : s * f0 + e ≡ s * g0 + Q + e [MOD M] := by
      have := hfm.trans hgm.symm
      rwa [show s * g0 + (e + Q) = s * g0 + Q + e by ring] at this
    have h2 : s * f0 ≡ s * g0 + Q [MOD M] := Nat.ModEq.add_right_cancel' e h1
    have h3 : s * t * Q ≡ 1 * Q [MOD p * Q] := Nat.ModEq.mul_right' Q hst
    rw [← hMQ, one_mul] at h3
    have h4 : s * (g0 + t * Q) ≡ s * f0 [MOD M] := by
      rw [show s * (g0 + t * Q) = s * g0 + s * t * Q by ring]
      exact (h3.add_left (s * g0)).trans h2.symm
    exact Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.coprime_comm] at hcop) h4
  · have e1 : expand ℤ s f * (1 - X ^ Q) * X ^ e
        = expand ℤ s f * X ^ e - expand ℤ s f * X ^ (e + Q) := by ring
    rw [e1, lam_sub, lam_expand hM hcop hdeg n K e hf0 hfm (by omega),
      lam_expand hM hcop hdeg n K (e + Q) hg0 hgm hK]

/-- In a column the lower indices agree modulo p and are distinct modulo q. -/
lemma column_congr {p q r s c e0 n W : ℕ} (csp : Nat.Coprime s p) (cpq : Nat.Coprime p q)
    (hWq : W ≤ q) (lo : ℕ → ℕ)
    (h : ∀ α, α < W → s * lo α + (e0 + p * α + c) ≡ n [MOD p * (q * r)]) :
    (∀ α β, α < W → β < W → lo α ≡ lo β [MOD p]) ∧
      (∀ α β, α < W → β < W → lo α ≡ lo β [MOD q] → α = β) := by
  constructor
  · intro α β hα hβ
    have h1 : s * lo α + (e0 + p * α + c) ≡ s * lo β + (e0 + p * β + c) [MOD p] :=
      ((h α hα).trans (h β hβ).symm).of_mul_right (q * r)
    have key : ∀ γ, s * lo γ + (e0 + p * γ + c) ≡ s * lo γ + (e0 + c) [MOD p] := by
      intro γ
      rw [show s * lo γ + (e0 + p * γ + c) = s * lo γ + (e0 + c) + p * γ by ring]
      exact Nat.add_mul_mod_self_left _ _ _
    have h2 : s * lo α + (e0 + c) ≡ s * lo β + (e0 + c) [MOD p] :=
      (key α).symm.trans (h1.trans (key β))
    exact Nat.ModEq.cancel_left_of_coprime csp.symm (Nat.ModEq.add_right_cancel' _ h2)
  · intro α β hα hβ hlo
    have h1 : s * lo α + (e0 + p * α + c) ≡ s * lo β + (e0 + p * β + c) [MOD q] :=
      (((h α hα).trans (h β hβ).symm).of_mul_left p).of_mul_right r
    have h2 : e0 + p * α + c ≡ e0 + p * β + c [MOD q] :=
      Nat.ModEq.add_left_cancel (hlo.mul_left s) h1
    rw [show e0 + p * α + c = p * α + (e0 + c) by ring,
      show e0 + p * β + c = p * β + (e0 + c) by ring] at h2
    have h3 : α ≡ β [MOD q] :=
      Nat.ModEq.cancel_left_of_coprime cpq.symm (Nat.ModEq.add_right_cancel' _ h2)
    exact h3.eq_of_lt_of_lt (by omega) (by omega)

/-- The column bound for both signs of the score. -/
theorem column_pairs_both {p q r a B d lA lB lA' lB' : ℕ} {T : ℕ → ℤ}
    (hT : ArcSign p q r a lA lB T) (hN : ArcSign p q r a lA' lB' (fun k => -T k))
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    {M Dg : ℕ} (hM : M = p * (q * r)) (hDg : Dg = (p - 1) * (q - 1) * (r - 1))
    (hdB : d ≤ B) (hB : 2 * B ≤ p)
    (hcap : ∀ k, |T k| ≤ ((p - B : ℕ) : ℤ))
    (hsym : ∀ k, k ≤ Dg → T (Dg - k) = T k) (hzero : ∀ k, Dg < k → T k = 0)
    (hlow : ∀ N k, k < N * (q * r) → |T k| ≤ 2 * N)
    (hhigh : ∀ N k, M ≤ k + (N + 1) * (q * r) → |T k| ≤ 2 * N)
    (hdiff : ∀ N k, |T (k + N * (q * r)) - T k| ≤ 2 * N)
    {W : ℕ} (lo hi : ℕ → ℕ) (σl σh : ℕ → ℤ)
    (hlo : ∀ α, α < W → lo α < M)
    (hσl : ∀ α, α < W → σl α = 1 ∨ σl α = -1) (hσh : ∀ α, α < W → σh α = 1 ∨ σh α = -1)
    (hrel : ∀ α, α < W → (hi α = lo α + d * (q * r) ∧ (σh α = 1 → σl α = 1)) ∨
      hi α + M = lo α + d * (q * r))
    (hlow2 : ∀ α, α < W → σl α = 1 → 2 * lo α ≤ Dg)
    (hmodp : ∀ α β, α < W → β < W → lo α ≡ lo β [MOD p])
    (hmodq : ∀ α β, α < W → β < W → lo α ≡ lo β [MOD q] → α = β)
    (SelT SelN : Finset ℕ) (hSelT : SelT ⊆ range (max lA lB))
    (hbudT : SelT.card + C0g p d lA lB lA' lB' ≤ max lA lB + McG p B lA lB)
    (hSelN : SelN ⊆ range (max lA' lB'))
    (hbudN : SelN.card + C0g p d lA' lB' lA lB ≤ max lA' lB' + McG p B lA' lB') :
    ∑ α ∈ range W, (σl α * T (lo α) - σh α * T (hi α))
        ≤ (Jgen p q B d lA lB lA' lB' W SelT : ℕ) ∧
      -((Jgen p q B d lA' lB' lA lB W SelN : ℕ) : ℤ)
        ≤ ∑ α ∈ range W, (σl α * T (lo α) - σh α * T (hi α)) := by
  constructor
  · exact column_pairs hT hN hp hp3 hq hr hM hDg hdB hB hcap hsym hzero hlow hhigh hdiff lo hi
      σl σh hlo hσl hσh hrel hlow2 hmodp hmodq SelT hSelT hbudT
  · have hnn : (fun k => - -T k) = T := by funext k; simp
    have := column_pairs (S := fun k => -T k) hN (by rw [hnn]; exact hT) hp hp3 hq hr hM hDg
      hdB hB (fun k => by rw [abs_neg]; exact hcap k)
      (fun k hk => by show -T (Dg - k) = -T k; rw [hsym k hk])
      (fun k hk => by show -T k = 0; rw [hzero k hk, neg_zero])
      (fun N k hk => by rw [abs_neg]; exact hlow N k hk)
      (fun N k hk => by rw [abs_neg]; exact hhigh N k hk)
      (fun N k => by rw [neg_sub_neg, abs_sub_comm]; exact hdiff N k)
      lo hi σl σh hlo hσl hσh hrel hlow2 hmodp hmodq SelN hSelN hbudN
    have e : ∑ α ∈ range W, (σl α * -T (lo α) - σh α * -T (hi α))
        = -∑ α ∈ range W, (σl α * T (lo α) - σh α * T (hi α)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun α _ => by ring)
    rw [e] at this
    linarith

/-- **A column of the signed class sum.** For d = p − t the column sum lies between −J' and J,
for d = t between −J and J', where J is the column bound for the sign of T and J' the one for
the sign of −T. -/
theorem column_lam_abs {p q r a B d lA lB lA' lB' s t : ℕ} {f : ℤ[X]}
    (hT : ArcSign p q r a lA lB (fun k => f.coeff k))
    (hN : ArcSign p q r a lA' lB' (fun k => -f.coeff k))
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (cpq : Nat.Coprime p q) (csp : Nat.Coprime s p) (hcop : Nat.Coprime s (p * (q * r)))
    (hs : 0 < s) {Dg : ℕ} (hDg : Dg = (p - 1) * (q - 1) * (r - 1))
    (hdeg : f.natDegree < p * (q * r)) (hdB : d ≤ B) (hB : 2 * B ≤ p)
    (hcap : ∀ k, |f.coeff k| ≤ ((p - B : ℕ) : ℤ))
    (hsym : ∀ k, k ≤ Dg → f.coeff (Dg - k) = f.coeff k) (hzero : ∀ k, Dg < k → f.coeff k = 0)
    (hlow : ∀ N k, k < N * (q * r) → |f.coeff k| ≤ 2 * N)
    (hhigh : ∀ N k, p * (q * r) ≤ k + (N + 1) * (q * r) → |f.coeff k| ≤ 2 * N)
    (hdiff : ∀ N k, |f.coeff (k + N * (q * r)) - f.coeff k| ≤ 2 * N)
    (ht1 : 1 ≤ t) (htp : t < p) (hst : s * t ≡ 1 [MOD p])
    (n K e0 W : ℕ) (hn : 2 * n ≤ Dg * s) (hWq : W ≤ q)
    (hK : s * (p * (q * r)) + (e0 + p * W + q * r) ≤ p * (q * r) * K)
    (SelT SelN : Finset ℕ) (hSelT : SelT ⊆ range (max lA lB))
    (hbudT : SelT.card + C0g p d lA lB lA' lB' ≤ max lA lB + McG p B lA lB)
    (hSelN : SelN ⊆ range (max lA' lB'))
    (hbudN : SelN.card + C0g p d lA' lB' lA lB ≤ max lA' lB' + McG p B lA' lB') :
    (d = p - t →
      lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)
        ≤ (Jgen p q B d lA lB lA' lB' W SelT : ℕ) ∧
      -((Jgen p q B d lA' lB' lA lB W SelN : ℕ) : ℤ)
        ≤ lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)) ∧
    (d = t →
      lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)
        ≤ (Jgen p q B d lA' lB' lA lB W SelN : ℕ) ∧
      -((Jgen p q B d lA lB lA' lB' W SelT : ℕ) : ℤ)
        ≤ lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)) := by
  set M := p * (q * r) with hMdef
  set Q := q * r with hQdef
  have hQ : 0 < Q := Nat.mul_pos (by omega) (by omega)
  have hsum : lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * geomP p W * X ^ e0)
      = ∑ α ∈ range W, lam M K (n + 1) (n + M * K)
          (expand ℤ s f * (1 - X ^ Q) * X ^ (e0 + p * α)) := by
    rw [← lam_sum]
    congr 1
    unfold geomP
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    rw [← pow_mul, mul_assoc, ← pow_add, add_comm]
  have hex : ∀ α, α < W → ∃ f0 g0, f0 < M ∧ g0 < M ∧ s * f0 + (e0 + p * α) ≡ n [MOD M] ∧
      s * g0 + (e0 + p * α + Q) ≡ n [MOD M] ∧ g0 + t * Q ≡ f0 [MOD M] ∧
      lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * X ^ (e0 + p * α))
        = (if s * f0 + (e0 + p * α) ≤ n then 1 else -1) * f.coeff f0
          - (if s * g0 + (e0 + p * α + Q) ≤ n then 1 else -1) * f.coeff g0 := by
    intro α hα
    have hpα : p * α ≤ p * W := Nat.mul_le_mul_left p hα.le
    have hK' : s * M + (e0 + p * α + Q) ≤ M * K := by omega
    exact lam_pair (M := M) (Q := Q) rfl hQ hcop hdeg (by omega) hst n K (e0 + p * α) hK'
  choose! f0 g0 hfg using hex
  have htQ : t * Q < M := Nat.mul_lt_mul_of_pos_right htp hQ
  have hlowidx : ∀ x, s * x ≤ n → 2 * x ≤ Dg := by
    intro x hx
    have : s * (2 * x) ≤ s * Dg := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hs
  rw [hsum]
  constructor
  · -- d = p − t: lo = f0, hi = g0
    intro hd
    have hdQ : (p - t) * Q < M := Nat.mul_lt_mul_of_pos_right (by omega) hQ
    have hcong := column_congr (r := r) (c := 0) (e0 := e0) (n := n) csp cpq hWq f0
      (fun α hα => by simpa using (hfg α hα).2.2.1)
    have key := column_pairs_both hT hN hp hp3 hq hr hMdef hDg hdB hB hcap hsym hzero hlow hhigh
      hdiff (W := W) f0 g0
      (fun α => if s * f0 α + (e0 + p * α) ≤ n then 1 else -1)
      (fun α => if s * g0 α + (e0 + p * α + Q) ≤ n then 1 else -1)
      (fun α hα => (hfg α hα).1)
      (fun α _ => by split_ifs <;> simp) (fun α _ => by split_ifs <;> simp)
      (by
        intro α hα
        obtain ⟨hf0, hg0, -, -, hrel, -⟩ := hfg α hα
        have hrel2 : g0 α ≡ f0 α + (p - t) * Q [MOD M] := by
          have h1 := hrel.add_right ((p - t) * Q)
          have e2 : g0 α + t * Q + (p - t) * Q = g0 α + M * 1 := by
            have : t + (p - t) = p := by omega
            calc g0 α + t * Q + (p - t) * Q = g0 α + (t + (p - t)) * Q := by ring
              _ = g0 α + M * 1 := by rw [this, mul_one]
          rw [e2] at h1
          have h0 : g0 α ≡ g0 α + M * 1 [MOD M] := by
            show g0 α % M = (g0 α + M * 1) % M
            exact (Nat.add_mul_mod_self_left _ _ _).symm
          exact h0.trans h1
        rcases modEq_two_cases hg0 (by omega) hrel2 with h | h
        · left
          rw [hd]
          refine ⟨h, fun hσ => ?_⟩
          split_ifs at hσ with hh
          rw [if_pos]
          have a1 : s * f0 α ≤ s * g0 α := Nat.mul_le_mul_left s (by omega)
          omega
        · right; rw [hd]; exact h)
      (by
        intro α hα hσ
        split_ifs at hσ with hh
        exact hlowidx _ (by omega))
      hcong.1 hcong.2 SelT SelN hSelT hbudT hSelN hbudN
    have e : ∑ α ∈ range W, lam M K (n + 1) (n + M * K)
          (expand ℤ s f * (1 - X ^ Q) * X ^ (e0 + p * α))
        = ∑ α ∈ range W, ((if s * f0 α + (e0 + p * α) ≤ n then 1 else -1) * f.coeff (f0 α)
          - (if s * g0 α + (e0 + p * α + Q) ≤ n then 1 else -1) * f.coeff (g0 α)) :=
      Finset.sum_congr rfl (fun α hα => (hfg α (Finset.mem_range.1 hα)).2.2.2.2.2)
    rw [e]
    exact key
  · -- d = t: lo = g0, hi = f0
    intro hd
    have hcong := column_congr (r := r) (c := Q) (e0 := e0) (n := n) csp cpq hWq g0
      (fun α hα => (hfg α hα).2.2.2.1)
    have key := column_pairs_both hT hN hp hp3 hq hr hMdef hDg hdB hB hcap hsym hzero hlow hhigh
      hdiff (W := W) g0 f0
      (fun α => if s * g0 α + (e0 + p * α + Q) ≤ n then 1 else -1)
      (fun α => if s * f0 α + (e0 + p * α) ≤ n then 1 else -1)
      (fun α hα => (hfg α hα).2.1)
      (fun α _ => by split_ifs <;> simp) (fun α _ => by split_ifs <;> simp)
      (by
        intro α hα
        obtain ⟨hf0, hg0, -, -, hrel, -⟩ := hfg α hα
        rcases modEq_two_cases hf0 (by omega) hrel.symm with h | h
        · left
          rw [hd]
          refine ⟨h, fun hσ => ?_⟩
          split_ifs at hσ with hh
          rw [if_pos]
          have a1 : s * f0 α = s * g0 α + s * (t * Q) := by rw [h]; ring
          have a2 : Q ≤ t * Q := Nat.le_mul_of_pos_left Q ht1
          have a3 : t * Q ≤ s * (t * Q) := Nat.le_mul_of_pos_left _ hs
          omega
        · right; rw [hd]; exact h)
      (by
        intro α hα hσ
        split_ifs at hσ with hh
        exact hlowidx _ (by omega))
      hcong.1 hcong.2 SelT SelN hSelT hbudT hSelN hbudN
    have e : ∑ α ∈ range W, lam M K (n + 1) (n + M * K)
          (expand ℤ s f * (1 - X ^ Q) * X ^ (e0 + p * α))
        = -∑ α ∈ range W, ((if s * g0 α + (e0 + p * α + Q) ≤ n then 1 else -1) * f.coeff (g0 α)
          - (if s * f0 α + (e0 + p * α) ≤ n then 1 else -1) * f.coeff (f0 α)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun α hα => ?_)
      rw [(hfg α (Finset.mem_range.1 hα)).2.2.2.2.2]
      ring
    rw [e]
    constructor <;> linarith [key.1, key.2]

end QuaternaryBound
