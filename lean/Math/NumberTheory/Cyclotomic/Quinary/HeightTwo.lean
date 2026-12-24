import Math.NumberTheory.Cyclotomic.Quinary.Rectangle

/-!
# The family `±1/w` has height exactly two (formula (1), A2′(a))

Notes: `notes/coordinated-proof/a2-counterexample.md`, §3, and
`notes/coordinated-proof/README.md`, §4A.5. Write `n = pq`, `g = φ(pq)`, `b_e = a_pq(e)`,
`χ = ψ_pq` (read mod `pq`), `ρ = r mod pq`, `F_N(x) = Σ_{e<N} b_e χ(x - e)` and
`G_{M,N}(x) = Σ_{d<M} b_d F_N(x + ρ(M-1-d))`.

* `Base.coeff_eq_V` (the derivation of formula (1)): in the setting `Base` (`s w ≡ 1 mod pqr`,
  `w ≡ 1 mod pq`, `g w < r`), for any `r` and `q`, the coefficient of `Φ_pqrs` at `N` equals the
  double sum `V = Σ_{j,e} [cut] b_e χ(T - j) Σ_d b_d χ(ρ(j - d) + B - e)`, where
  `w N mod pqr = T r + B` and `k = ⌊N/s⌋`; the pair `(j, e)` stands for the index
  `i = j r + B - w e` of `Φ_pqr`. Proof: the class formula for `Φ_{pqr·s}`, the change of variable
  `u = N - s i` (so `i = w(N - u)`), `ψ_pqr(t r + c) = b_c ψ_pq(t)`, the change `t = T - j`, and
  the class formula for `Φ_{pq·r}` in each term.
* `HeightTwo.V_formula` (formula (1)): rows `j < J` give `b_j χ(T-j) F_{Ic}(B)` by the cyclic
  identity `F_{g+1} = 0`; row `J` gives the cut term; so `V = F_{J+1}(T) F_{Ic}(B) - χ(T-J)
  G_{J+1,Lc}(B)` if `Lc ≤ Ic` and `V = F_J(T) F_{Ic}(B) - χ(T-J) G_{J,Lc}(B+ρ)` if `Ic < Lc`.
* `HeightTwo.V_le_two`: hence `|V| ≤ 2` as soon as `|χ|, |F|, |G| ≤ 1`. No computer check of
  the bound is needed.
* `F_abs_le`, `G_abs_le_one`, `G_abs_le_neg_one`: for `q ≡ -1 (mod p)`, `F` and `G` are
  rectangle sums (`G` for `ρ = -1` after the palindrome of `Φ_pq`), so the rectangle lemma
  `rect_le_one` bounds them by `1`.
* `Base.coeff_abs_le_two`, `Base.coeff_eq_two` (the witness at `s((q-1)w+2)+1`, value `2`) and
  `height_eq_two`: for `q ≡ -1 (mod p)`, `r ≡ ±1 (mod pq)` and `s w ≡ ±1 (mod pqr)`, the height
  of `Φ_pqrs` is exactly `2` (the case `s w ≡ -1` by Kaplan's reflection).
* `Base.exists_coeff_eq` (the converse direction, any `r`, `q`): every value of formula (1), for
  `J ≤ g`, `1 ≤ I ≤ g`, `Lc ≤ g` (`Lc < I` or `1 ≤ J`) and any residues `x`, `T`, is a coefficient
  of `Φ_pqrs`. So a lower bound `A(pqrs) ≥ 3` in the family is a finite statement about `Φ_pq`.
-/

open Finset

namespace Quinary.HeightTwo

variable {n : ℕ} (b : ℕ → ℤ) (χ : ZMod n → ℤ) (ρ : ZMod n)

/-- `F_N(x) = Σ_{e < N} b_e χ(x - e)`. -/
def F (N : ℕ) (x : ZMod n) : ℤ := ∑ e ∈ range N, b e * χ (x - e)

/-- `G_{M,N}(x) = Σ_{d < M} b_d F_N(x + ρ (M - 1 - d))`. -/
def G (M N : ℕ) (x : ZMod n) : ℤ := ∑ d ∈ range M, b d * F b χ N (x + ρ * ((M - 1 - d : ℕ) : ZMod n))

/-- The cut of the double sum: the pair `(j, e)` stands for the index `i = j r + B - w e`. -/
def Valid (w r k B j e : ℕ) : Prop := (w * e ≤ B ∨ 1 ≤ j) ∧ j * r + B ≤ k + w * e

instance (w r k B j e : ℕ) : Decidable (Valid w r k B j e) := by unfold Valid; infer_instance

/-- The double sum of the coefficient of `Φ_{pqrs}` (formula (1) before the cuts are summed). -/
noncomputable def V (g K w r k B : ℕ) (T : ZMod n) : ℤ :=
  ∑ j ∈ range K, ∑ e ∈ range (g + 1),
    if Valid w r k B j e then
      b e * χ (T - j) * ∑ d ∈ range (if w * e ≤ B then j + 1 else j),
        b d * χ (ρ * ((j - d : ℕ) : ZMod n) + B - e)
    else 0

lemma sum_ite_le (f : ℕ → ℤ) {N M : ℕ} (h : N ≤ M) :
    ∑ e ∈ range M, (if N ≤ e then f e else 0) = ∑ e ∈ range M, f e - ∑ e ∈ range N, f e := by
  rw [← sum_filter, ← sum_range_add_sum_Ico f h, add_sub_cancel_left]
  congr 1
  ext e; simp only [mem_filter, mem_range, mem_Ico]; omega

lemma sum_ite_lt (f : ℕ → ℤ) {N M : ℕ} (h : N ≤ M) :
    ∑ e ∈ range M, (if e < N then f e else 0) = ∑ e ∈ range N, f e := by
  rw [← sum_filter]
  congr 1
  ext e; simp only [mem_filter, mem_range]; omega

/-- **One row.** If the cut of row `j` is `Lc ≤ e` (on top of `w e ≤ B` when `j = 0`), the row
sums to `χ(T - j) (-Σ_{d<j} b_d F_{Lc}(ρ(j-d)+B) + b_j (F_{Ic}(B) - F_{min(Lc,Ic)}(B)))`. -/
lemma row_eq {g w r k B j Lc Ic : ℕ} (T : ZMod n)
    (H1 : ∀ x, F b χ (g + 1) x = 0) (hLc : Lc ≤ g + 1) (hIc : Ic ≤ g + 1)
    (hI : ∀ e, e < g + 1 → (e < Ic ↔ w * e ≤ B))
    (hcut : ∀ e, e < g + 1 → (Valid w r k B j e ↔ (w * e ≤ B ∨ 1 ≤ j) ∧ Lc ≤ e)) :
    (∑ e ∈ range (g + 1), if Valid w r k B j e then
      b e * χ (T - j) * ∑ d ∈ range (if w * e ≤ B then j + 1 else j),
        b d * χ (ρ * ((j - d : ℕ) : ZMod n) + B - e) else 0)
      = χ (T - j) * (-(∑ d ∈ range j, b d * F b χ Lc (ρ * ((j - d : ℕ) : ZMod n) + B))
          + b j * (F b χ Ic B - F b χ (min Lc Ic) B)) := by
  classical
  have hrow : ∀ e ∈ range (g + 1), (if Valid w r k B j e then
      b e * χ (T - j) * ∑ d ∈ range (if w * e ≤ B then j + 1 else j),
        b d * χ (ρ * ((j - d : ℕ) : ZMod n) + B - e) else 0)
      = χ (T - j) * ((∑ d ∈ range j, b d * (if Lc ≤ e then b e * χ (ρ * ((j - d : ℕ) : ZMod n)
          + B - e) else 0)) + b j * (if Lc ≤ e then (if e < Ic then b e * χ ((B : ZMod n) - e)
          else 0) else 0)) := by
    intro e he
    have he' := mem_range.1 he
    rw [if_congr (hcut e he') rfl rfl]
    by_cases hL : Lc ≤ e
    · simp only [hL, if_true, and_true, mul_ite, mul_zero]
      by_cases hB : w * e ≤ B
      · rw [if_pos (Or.inl hB), if_pos hB, if_pos ((hI e he').2 hB), sum_range_succ, Nat.sub_self,
          Nat.cast_zero, mul_zero, zero_add]
        simp only [mul_add, mul_sum]
        congr 1
        · refine sum_congr rfl fun d _ => ?_; ring
        · ring
      · have hIe : ¬ e < Ic := fun h => hB ((hI e he').1 h)
        rw [if_neg hB, if_neg hIe, add_zero]
        by_cases hj : 1 ≤ j
        · rw [if_pos (Or.inr hj)]
          simp only [mul_sum]
          refine sum_congr rfl fun d _ => ?_; ring
        · rw [if_neg (by tauto), show j = 0 by omega]; simp
    · simp only [hL, and_false, if_false, mul_zero, if_false, sum_const_zero, zero_add]
  rw [sum_congr rfl hrow, ← mul_sum, sum_add_distrib, sum_comm, ← mul_sum]
  congr 1
  have hd : ∀ d ∈ range j, ∑ e ∈ range (g + 1), b d * (if Lc ≤ e then
      b e * χ (ρ * ((j - d : ℕ) : ZMod n) + B - e) else 0)
      = - (b d * F b χ Lc (ρ * ((j - d : ℕ) : ZMod n) + B)) := by
    intro d _
    rw [← mul_sum, sum_ite_le _ hLc]
    have h := H1 (ρ * ((j - d : ℕ) : ZMod n) + B)
    unfold F at h ⊢
    rw [h]; ring
  rw [sum_congr rfl hd, sum_neg_distrib]
  congr 2
  rw [sum_ite_le _ hLc, sum_ite_lt _ hIc]
  have : ∑ e ∈ range Lc, (if e < Ic then b e * χ ((B : ZMod n) - e) else 0)
      = ∑ e ∈ range (min Lc Ic), b e * χ ((B : ZMod n) - e) := by
    rw [← sum_filter]; congr 1; ext e; simp only [mem_filter, mem_range]; omega
  rw [this]; rfl

lemma abs_two (a b c d : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a * b - c * d| ≤ 2 := by
  have h1 : |a * b| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have h2 : |c * d| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg d]
  calc |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
    _ ≤ 2 := by linarith

lemma F_zero (x : ZMod n) : F b χ 0 x = 0 := by simp [F]

lemma V_zero {g K w r k B : ℕ} (T : ZMod n) (hB : k + g * w < B) : V b χ ρ g K w r k B T = 0 := by
  unfold V
  refine sum_eq_zero fun j _ => sum_eq_zero fun e he => if_neg fun ⟨_, h⟩ => ?_
  have : w * e ≤ g * w := by rw [mul_comm]; exact Nat.mul_le_mul_right w (by have := mem_range.1 he; omega)
  omega

/-- **Formula (1)** of the A2 counterexample note, in the form of the double sum `V`: with
`J = ⌊(k + g w - B)/r⌋`, `Lc = ⌈(J r + B - k)/w⌉` (cut of row `J`) and `Ic = min(g+1, ⌊B/w⌋+1)`
(cut of row `0`), `V = F_{J+1}(T) F_{Ic}(B) - χ(T-J) G_{J+1,Lc}(B)` if `Lc ≤ Ic`, and
`V = F_J(T) F_{Ic}(B) - χ(T-J) G_{J,Lc}(B+ρ)` if `Ic < Lc`. -/
theorem V_formula {g K w r k B : ℕ} (T : ZMod n) (hw : 1 ≤ w) (hgw : g * w < r)
    (hK : k + g * w < K * r) (H1 : ∀ x, F b χ (g + 1) x = 0) (hB : B ≤ k + g * w) :
    V b χ ρ g K w r k B T =
      if (((k + g * w - B) / r) * r + B - k + w - 1) / w ≤ min (g + 1) (B / w + 1) then
        F b χ ((k + g * w - B) / r + 1) T * F b χ (min (g + 1) (B / w + 1)) B
          - χ (T - (((k + g * w - B) / r : ℕ) : ZMod n))
            * G b χ ρ ((k + g * w - B) / r + 1) ((((k + g * w - B) / r) * r + B - k + w - 1) / w) B
      else
        F b χ ((k + g * w - B) / r) T * F b χ (min (g + 1) (B / w + 1)) B
          - χ (T - (((k + g * w - B) / r : ℕ) : ZMod n))
            * G b χ ρ ((k + g * w - B) / r) ((((k + g * w - B) / r) * r + B - k + w - 1) / w)
              (B + ρ) := by
  obtain ⟨J, hJ⟩ : ∃ J, J = (k + g * w - B) / r := ⟨_, rfl⟩
  obtain ⟨Ic, hIc⟩ : ∃ Ic, Ic = min (g + 1) (B / w + 1) := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ Lc, Lc = (J * r + B - k + w - 1) / w := ⟨_, rfl⟩
  rw [← hJ, ← hIc, ← hLc]
  have hr : 0 < r := by omega
  have hJr : J * r ≤ k + g * w - B := by rw [hJ]; exact Nat.div_mul_le_self _ _
  have hJr' : k + g * w - B < J * r + r := by rw [hJ]; exact Nat.lt_div_mul_add hr
  have hJK : J < K := by
    by_contra h
    have : K * r ≤ J * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hwe : ∀ e, e < g + 1 → w * e ≤ g * w := fun e he => by
    rw [mul_comm]; exact Nat.mul_le_mul_right w (by omega)
  have hIcg : Ic ≤ g + 1 := by rw [hIc]; exact min_le_left _ _
  have hIe : ∀ e, e < g + 1 → (e < Ic ↔ w * e ≤ B) := by
    intro e he
    rw [hIc, lt_min_iff, Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw, mul_comm]
    omega
  have hLce : ∀ e, (Lc ≤ e ↔ J * r + B ≤ k + w * e) := by
    intro e
    rw [hLc, show J * r + B - k + w - 1 = (J * r + B - k) + (w - 1) by omega,
      Nat.div_le_iff_le_mul_add_pred hw]
    omega
  have hLcg : Lc ≤ g + 1 := by
    have := (hLce g).2 (by rw [mul_comm w g]; omega)
    omega
  unfold V
  rw [← sum_range_add_sum_Ico _ (by omega : J + 1 ≤ K), sum_range_succ]
  have hhigh : ∑ j ∈ Ico (J + 1) K, ∑ e ∈ range (g + 1), (if Valid w r k B j e then
      b e * χ (T - j) * ∑ d ∈ range (if w * e ≤ B then j + 1 else j),
        b d * χ (ρ * ((j - d : ℕ) : ZMod n) + B - e) else 0) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun e he => if_neg fun ⟨_, h⟩ => ?_
    have hj' := (mem_Ico.1 hj).1
    have : (J + 1) * r ≤ j * r := Nat.mul_le_mul_right r hj'
    have := hwe e (mem_range.1 he)
    rw [add_mul, one_mul] at *
    omega
  have hlow : ∀ j ∈ range J, (∑ e ∈ range (g + 1), if Valid w r k B j e then
      b e * χ (T - j) * ∑ d ∈ range (if w * e ≤ B then j + 1 else j),
        b d * χ (ρ * ((j - d : ℕ) : ZMod n) + B - e) else 0)
      = b j * χ (T - j) * F b χ Ic B := by
    intro j hj
    rw [row_eq b χ ρ T H1 (by omega : 0 ≤ g + 1) hIcg hIe]
    · simp only [F_zero, mul_zero, sum_const_zero, neg_zero, zero_add, Nat.zero_min, sub_zero]
      ring
    · intro e he
      have hj' : j + 1 ≤ J := mem_range.1 hj
      have : (j + 1) * r ≤ J * r := Nat.mul_le_mul_right r hj'
      rw [add_mul, one_mul] at this
      unfold Valid
      constructor
      · rintro ⟨h, -⟩; exact ⟨h, Nat.zero_le _⟩
      · rintro ⟨h, -⟩; exact ⟨h, by omega⟩
  have hJrow := row_eq b χ ρ (g := g) (w := w) (r := r) (k := k) (B := B) (j := J) T H1 hLcg hIcg hIe
    (fun e _ => by unfold Valid; rw [hLce e])
  rw [hhigh, add_zero, sum_congr rfl hlow, hJrow]
  have hFJ : ∑ j ∈ range J, b j * χ (T - j) * F b χ Ic B = F b χ J T * F b χ Ic B := by
    unfold F; rw [sum_mul]
  rw [hFJ]
  split_ifs with hcase
  · rw [min_eq_left hcase]
    have hG : G b χ ρ (J + 1) Lc B
        = ∑ d ∈ range J, b d * F b χ Lc (ρ * ((J - d : ℕ) : ZMod n) + B) + b J * F b χ Lc B := by
      rw [G, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
      congr 1
      refine sum_congr rfl fun d hd => ?_
      rw [add_comm]
    rw [hG, show F b χ (J + 1) T = F b χ J T + b J * χ (T - J) by rw [F, F, sum_range_succ]]
    ring
  · rw [min_eq_right (by omega)]
    have hG : G b χ ρ J Lc (B + ρ)
        = ∑ d ∈ range J, b d * F b χ Lc (ρ * ((J - d : ℕ) : ZMod n) + B) := by
      rw [G]
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_range.1 hd
      congr 2
      rw [Nat.cast_sub (by omega : d ≤ J), Nat.cast_sub (by omega : d ≤ J - 1),
        Nat.cast_sub (by omega : 1 ≤ J)]
      push_cast
      ring
    rw [hG, sub_self]
    ring

/-- **The bound.** If `F_{g+1} = 0`, `|χ| ≤ 1`, `|F| ≤ 1` and `|G| ≤ 1`, the double sum `V` is at
most `2` in absolute value. -/
theorem V_le_two {g K w r k B : ℕ} (T : ZMod n) (hw : 1 ≤ w) (hgw : g * w < r)
    (hK : k + g * w < K * r) (H1 : ∀ x, F b χ (g + 1) x = 0) (Hχ : ∀ x, |χ x| ≤ 1)
    (HF : ∀ N x, |F b χ N x| ≤ 1) (HG : ∀ M N x, |G b χ ρ M N x| ≤ 1) :
    |V b χ ρ g K w r k B T| ≤ 2 := by
  by_cases hB : B ≤ k + g * w
  · rw [V_formula b χ ρ T hw hgw hK H1 hB]
    split_ifs
    · exact abs_two _ _ _ _ (HF _ _) (HF _ _) (Hχ _) (HG _ _ _)
    · exact abs_two _ _ _ _ (HF _ _) (HF _ _) (Hχ _) (HG _ _ _)
  · rw [V_zero b χ ρ T (by omega)]; simp


end Quinary.HeightTwo

namespace Quinary.Window

open Polynomial Finset

variable {p q r s w : ℕ}

lemma sum_range_mul_split {n r : ℕ} (f : ℕ → ℤ) :
    ∑ u ∈ range (n * r), f u = ∑ t ∈ range n, ∑ c ∈ range r, f (t * r + c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma cast_mul_right {n r a b : ℕ} (h : (a : ZMod n) = (b : ZMod n)) :
    ((a * r : ℕ) : ZMod (n * r)) = ((b * r : ℕ) : ZMod (n * r)) := by
  rw [ZMod.natCast_eq_natCast_iff] at h ⊢
  exact Nat.ModEq.mul_right' r h

/-- **Every coefficient of `Φ_{pqrs}` as the double sum `V`** (the derivation of formula (1) in
the A2 counterexample note). Write `w N mod pqr = T r + B` with `0 ≤ B < r`; the coefficient at
`N` is `V` with `k = ⌊N/s⌋`, `b = a_pq`, `χ = ψ_pq` and `ρ = r mod pq`. No condition on
`r mod pq` or `q mod p` is needed here. -/
theorem Base.coeff_eq_V (H : Base p q r s w) (N : ℕ)
    (hN : N / s + (p * q).totient * w < p * q * r) :
    (cyclotomic (p * q * r * s) ℤ).coeff N
      = HeightTwo.V (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q))
          (p * q).totient (p * q) w r (N / s) (w * N % (p * q * r) % r)
          (((w * N % (p * q * r)) / r : ℕ) : ZMod (p * q)) := by
  obtain ⟨hp, hq, hr, hs, hp3, hpq, hqr, hms, hw, hwn, hgw, hsw⟩ := H
  set n := p * q with hn
  set g := n.totient with hg
  set k := N / s with hk
  set y := N % s with hy
  set Zv := w * N % (n * r) with hZv
  set m := n * r with hm
  clear_value Zv y k g m n
  have hn2 : 2 ≤ n := by rw [hn]; nlinarith [hp.two_le, hq.two_le]
  have hm2 : 2 ≤ m := by rw [hm]; nlinarith [hr.two_le]
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hgn : g + 1 ≤ n := by
    rw [hg]; have := Nat.totient_lt n (by omega); omega
  have hgr : n.totient < r := by
    rw [← hg]; have : g * 1 ≤ g * w := Nat.mul_le_mul_left g (by omega); omega
  have hrdiv : ¬ r ∣ n := by rw [hn]; exact r_ndvd hp hq hpq hqr hr
  have hsdiv : ¬ s ∣ m := fun h => absurd (Nat.le_of_dvd hm0 h) (by omega)
  have hys : y < s := by rw [hy]; exact Nat.mod_lt _ hs.pos
  have hNk : N = s * k + y := by rw [hk, hy]; exact (Nat.div_add_mod N s).symm
  have hZm : Zv < m := by rw [hZv]; exact Nat.mod_lt _ hm0
  have hBr : Zv % r < r := Nat.mod_lt _ hr.pos
  have hZdec : Zv / r * r + Zv % r = Zv := Nat.div_add_mod' Zv r
  have hTn : Zv / r < n := by
    by_contra h
    have : n * r ≤ Zv / r * r := Nat.mul_le_mul_right r (by omega)
    omega
  set B := Zv % r with hB
  set Tn := Zv / r with hTn'
  clear_value B Tn
  -- casts
  have hws : (w : ZMod m) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    rw [mul_comm]; exact h
  have hwn1 : (w : ZMod n) = 1 := by rw [← ZMod.natCast_mod, hwn, Nat.cast_one]
  have hnr0 : (n : ZMod m) * r = 0 := by
    rw [hm]; exact_mod_cast ZMod.natCast_self (n * r)
  have hwr : (w : ZMod m) * r = r := by
    have h1 := Nat.div_add_mod w n
    rw [hwn] at h1
    have h2 : (w : ZMod m) = (n : ZMod m) * ((w / n : ℕ) : ZMod m) + 1 := by
      conv_lhs => rw [← h1]
      push_cast; ring
    rw [h2]
    linear_combination ((w / n : ℕ) : ZMod m) * hnr0
  have hZcast : (w : ZMod m) * (N : ZMod m) = ((Tn * r + B : ℕ) : ZMod m) := by
    rw [hZdec, hZv, ZMod.natCast_mod]; push_cast; ring
  have hzero_m : ∀ j, m ≤ j → (cyclotomic m ℤ).coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; have := Nat.totient_lt m (by omega); omega)
  have hzero_n : ∀ c, g < c → (cyclotomic n ℤ).coeff c = 0 := fun c hc =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic, ← hg]; exact hc)
  -- step 1: the class formula for `Φ_{m s}` and the range `[0, m)`
  rw [hNk, class_formula hm2 hs hsdiv k y hys]
  have hS1 : ∑ j ∈ range (k + 1), (cyclotomic m ℤ).coeff j * (psi m).coeff ((s * (k - j) + y) % m)
      = ∑ j ∈ range m, if j ≤ k then (cyclotomic m ℤ).coeff j * Ψ m ((N : ZMod m) - s * j)
          else 0 := by
    rw [← sum_filter, ← sum_filter_add_sum_filter_not (range (k + 1)) (fun j => j < m)]
    rw [sum_eq_zero (s := filter (fun j => ¬ j < m) (range (k + 1))) (fun j hj => by
      rw [hzero_m j (by simp only [mem_filter] at hj; omega), zero_mul]), add_zero]
    have hset : filter (fun j => j < m) (range (k + 1)) = filter (fun j => j ≤ k) (range m) := by
      ext j; simp only [mem_filter, mem_range]; omega
    rw [hset]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := (mem_filter.1 hj).2
    unfold Ψ
    congr 2
    rw [← ZMod.val_natCast, hNk]
    congr 1
    push_cast [Nat.cast_sub hj']
    ring
  rw [hS1]
  -- step 2: change of variable `u = N - s j`, so `j = w (N - u)`
  have hS2 : ∑ j ∈ range m, (if j ≤ k then (cyclotomic m ℤ).coeff j * Ψ m ((N : ZMod m) - s * j)
      else 0) = ∑ u ∈ range m, if ((w : ZMod m) * ((N : ZMod m) - u)).val ≤ k then
        (cyclotomic m ℤ).coeff ((w : ZMod m) * ((N : ZMod m) - u)).val * Ψ m (u : ZMod m)
        else 0 := by
    have key : ∀ j : ℕ, (w : ZMod m) * ((N : ZMod m) - ((N : ZMod m) - s * j)) = (j : ZMod m) :=
      fun j => by linear_combination (j : ZMod m) * hws
    refine sum_nbij' (fun j => ((N : ZMod m) - s * j).val)
      (fun u => ((w : ZMod m) * ((N : ZMod m) - u)).val) ?_ ?_ ?_ ?_ ?_
    · intro j _; exact mem_range.2 (ZMod.val_lt _)
    · intro u _; exact mem_range.2 (ZMod.val_lt _)
    · intro j hj
      rw [ZMod.natCast_zmod_val, key, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hj)]
    · intro u hu
      rw [ZMod.natCast_zmod_val, show (N : ZMod m) - s * ((w : ZMod m) * ((N : ZMod m) - u))
        = (u : ZMod m) by linear_combination (-((N : ZMod m) - u)) * hws, ZMod.val_natCast,
        Nat.mod_eq_of_lt (mem_range.1 hu)]
    · intro j hj
      rw [ZMod.natCast_zmod_val, key, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hj)]
  rw [hS2, show range m = range (n * r) by rw [hm], sum_range_mul_split]
  -- step 3: `ψ_m(t r + c) = a_n(c) ψ_n(t)`, and only `c ≤ g` survive
  have hΨm : ∀ t c, t < n → c < r → Ψ m ((t * r + c : ℕ) : ZMod m)
      = (cyclotomic n ℤ).coeff c * (psi n).coeff t := by
    intro t c ht hc
    have : (t + 1) * r ≤ n * r := Nat.mul_le_mul_right r ht
    rw [add_mul, one_mul] at this
    unfold Ψ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hm, psi_mul_prime_split hn0 hr hrdiv hgr t hc]
  have hS3 : ∀ t ∈ range n, (∑ c ∈ range r, if ((w : ZMod m) * ((N : ZMod m)
        - ((t * r + c : ℕ) : ZMod m))).val ≤ k then (cyclotomic m ℤ).coeff ((w : ZMod m)
          * ((N : ZMod m) - ((t * r + c : ℕ) : ZMod m))).val * Ψ m ((t * r + c : ℕ) : ZMod m)
        else 0)
      = ∑ c ∈ range (g + 1), if ((w : ZMod m) * ((N : ZMod m)
        - ((t * r + c : ℕ) : ZMod m))).val ≤ k then (cyclotomic m ℤ).coeff ((w : ZMod m)
          * ((N : ZMod m) - ((t * r + c : ℕ) : ZMod m))).val
          * ((cyclotomic n ℤ).coeff c * (psi n).coeff t) else 0 := by
    intro t ht
    rw [← sum_subset (range_subset_range.2 (by omega : g + 1 ≤ r))]
    · refine sum_congr rfl fun c hc => ?_
      rw [hΨm t c (mem_range.1 ht) (by have := mem_range.1 hc; omega)]
    · intro c hc hc'
      have : g < c := by simp only [mem_range] at hc'; omega
      rw [hΨm t c (mem_range.1 ht) (mem_range.1 hc), hzero_n c this]
      simp
  rw [sum_congr rfl hS3]
  -- step 4: change of variable `t = T - j` in `ZMod n`
  have hTj : ∀ t : ℕ, t < n → ((Tn : ZMod n) - (((Tn : ZMod n) - t).val : ZMod n)).val = t :=
    fun t ht => by rw [ZMod.natCast_zmod_val, sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  rw [sum_nbij' (fun t : ℕ => ((Tn : ZMod n) - (t : ZMod n)).val)
    (fun j : ℕ => ((Tn : ZMod n) - (j : ZMod n)).val)
    (fun t _ => mem_range.2 (ZMod.val_lt _)) (fun j _ => mem_range.2 (ZMod.val_lt _))
    (fun t ht => hTj t (mem_range.1 ht)) (fun j hj => hTj j (mem_range.1 hj))
    (g := fun j : ℕ => ∑ c ∈ range (g + 1), if ((w : ZMod m) * ((N : ZMod m)
        - (((((Tn : ZMod n) - j).val) * r + c : ℕ) : ZMod m))).val ≤ k then
        (cyclotomic m ℤ).coeff ((w : ZMod m) * ((N : ZMod m)
          - (((((Tn : ZMod n) - j).val) * r + c : ℕ) : ZMod m))).val
          * ((cyclotomic n ℤ).coeff c * (psi n).coeff (((Tn : ZMod n) - j).val)) else 0)
    (fun t ht => by rw [hTj t (mem_range.1 ht)])]
  -- step 5: each term
  unfold HeightTwo.V
  rw [neg_eq_iff_eq_neg, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun e he => ?_
  have hjn : j < n := mem_range.1 hj
  have heg : e ≤ g := by have := mem_range.1 he; omega
  obtain ⟨t, ht⟩ : ∃ t, t = ((Tn : ZMod n) - j).val := ⟨_, rfl⟩
  have htn : t < n := by rw [ht]; exact ZMod.val_lt _
  have htc : (t : ZMod n) = (Tn : ZMod n) - j := by rw [ht, ZMod.natCast_zmod_val]
  have hΨt : Ψ n ((Tn : ZMod n) - j) = (psi n).coeff t := by rw [ht]; rfl
  rw [← ht, hΨt]
  obtain ⟨I, hI⟩ : ∃ I, I = ((w : ZMod m) * ((N : ZMod m) - ((t * r + e : ℕ) : ZMod m))).val :=
    ⟨_, rfl⟩
  rw [← hI]
  have hIm : I < m := by rw [hI]; exact ZMod.val_lt _
  have hwe : w * e ≤ g * w := by rw [mul_comm]; exact Nat.mul_le_mul_right w heg
  have hTr : ((Tn * r : ℕ) : ZMod m) = (((t + j) * r : ℕ) : ZMod m) := by
    rw [hm]; apply cast_mul_right; push_cast; rw [htc]; ring
  have hIcast : (I : ZMod m) + (w : ZMod m) * e = (j : ZMod m) * r + B := by
    rw [hI, ZMod.natCast_zmod_val, mul_sub, hZcast]
    push_cast at hTr ⊢
    linear_combination hTr - (t : ZMod m) * hwr
  have hjr : (j + 1) * r ≤ n * r := Nat.mul_le_mul_right r hjn
  rw [add_mul, one_mul] at hjr
  by_cases hA : w * e ≤ B ∨ 1 ≤ j
  · have hI0 : w * e ≤ j * r + B := by
      rcases hA with h | h
      · omega
      · have : r ≤ j * r := Nat.le_mul_of_pos_left r h
        omega
    have hIeq : I = j * r + B - w * e := eq_of_cast hIm (by omega) (by
      rw [Nat.cast_sub hI0]; push_cast; linear_combination hIcast)
    by_cases hv : j * r + B ≤ k + w * e
    · rw [if_pos (by omega), if_pos ⟨hA, hv⟩]
      by_cases hB' : w * e ≤ B
      · have hc : B - w * e < r := by omega
        have hcf := class_formula hn2 hr hrdiv j (B - w * e) hc
        rw [← hm] at hcf
        rw [if_pos hB', show I = r * j + (B - w * e) by rw [hIeq, mul_comm]; omega, hcf]
        have hd : ∀ d ∈ range (j + 1), (cyclotomic n ℤ).coeff d
            * (psi n).coeff ((r * (j - d) + (B - w * e)) % n)
            = (cyclotomic n ℤ).coeff d * Ψ n ((r : ZMod n) * ((j - d : ℕ) : ZMod n) + B - e) := by
          intro d hd
          unfold Ψ
          congr 2
          rw [← ZMod.val_natCast]
          congr 1
          push_cast [Nat.cast_sub hB']
          rw [hwn1]; ring
        rw [sum_congr rfl hd]
        ring
      · have hj1 : 1 ≤ j := by tauto
        have hc : r + B - w * e < r := by omega
        have hcf := class_formula hn2 hr hrdiv (j - 1) (r + B - w * e) hc
        rw [← hm, Nat.sub_add_cancel hj1] at hcf
        have : I = r * (j - 1) + (r + B - w * e) := by
          rw [hIeq]
          have : r * (j - 1) + r = j * r := by
            rw [mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
          omega
        rw [if_neg hB', this, hcf]
        have hd : ∀ d ∈ range j, (cyclotomic n ℤ).coeff d
            * (psi n).coeff ((r * (j - 1 - d) + (r + B - w * e)) % n)
            = (cyclotomic n ℤ).coeff d * Ψ n ((r : ZMod n) * ((j - d : ℕ) : ZMod n) + B - e) := by
          intro d hd
          have hd' := mem_range.1 hd
          unfold Ψ
          congr 2
          rw [← ZMod.val_natCast]
          congr 1
          push_cast [Nat.cast_sub (by omega : w * e ≤ r + B), Nat.cast_sub (by omega : d ≤ j - 1),
            Nat.cast_sub hj1, Nat.cast_sub (by omega : d ≤ j)]
          rw [hwn1]; ring
        rw [sum_congr rfl hd]
        ring
    · rw [if_neg (by omega), if_neg (fun h => hv h.2)]
      simp
  · have hj0 : j = 0 := by omega
    have hBe : B < w * e := by omega
    have hIeq : I = m + B - w * e := eq_of_cast hIm (by omega) (by
      rw [Nat.cast_sub (by omega), hm]
      push_cast
      rw [show ((n : ZMod (n * r)) * r) = ((n * r : ℕ) : ZMod (n * r)) by push_cast; ring,
        ZMod.natCast_self, ← hm]
      rw [hj0] at hIcast
      push_cast at hIcast
      linear_combination hIcast)
    rw [if_neg (by omega), if_neg (fun h => hA h.1)]
    simp

section Bounds

variable {p q : ℕ}


lemma Psi_abs_le (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (x : ZMod (p * q)) :
    |Ψ (p * q) x| ≤ 1 := by
  unfold Ψ
  rw [psi_pq_coeff hp hq (by omega)]
  split_ifs <;> norm_num

lemma F_cyclic (hp : p.Prime) (hq : q.Prime) (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ((p * q).totient + 1) x = 0 :=
  cyclic (by nlinarith [hp.two_le, hq.two_le]) x

lemma F_eq_Rect (hp : p.Prime) (hq : q.Prime) (L : ℕ) (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) x = Rect p q 0 L x := by
  have : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ
    (by nlinarith [hp.two_le, hq.two_le])
  simp [HeightTwo.F, Rect, this]

lemma F_abs_le (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1) (N : ℕ)
    (x : ZMod (p * q)) : |HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N x| ≤ 1 := by
  rcases N with _ | L
  · simp [HeightTwo.F]
  · rw [F_eq_Rect hp hq]; exact rect_le_one hp hq hpq hq1 0 L x

lemma G_abs_le_one (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1)
    (hρ : ((r : ℕ) : ZMod (p * q)) = 1) (M N : ℕ) (x : ZMod (p * q)) :
    |HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) M N x| ≤ 1 := by
  rcases M with _ | M
  · simp [HeightTwo.G]
  rcases N with _ | L
  · simp [HeightTwo.G, HeightTwo.F]
  have : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (M + 1) (L + 1) x
      = Rect p q M L (x + (M : ZMod (p * q))) := by
    rw [HeightTwo.G, Rect]
    refine sum_congr rfl fun d hd => ?_
    have hd' : d ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hd)
    rw [HeightTwo.F, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [hρ, one_mul, Nat.add_sub_cancel, Nat.cast_sub hd']
    ring_nf
  rw [this]
  exact rect_le_one hp hq hpq hq1 M L _

lemma G_abs_le_neg_one (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1)
    (hρ : ((r : ℕ) : ZMod (p * q)) = -1) (M N : ℕ) (x : ZMod (p * q)) :
    |HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) M N x| ≤ 1 := by
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  set g := (p * q).totient with hg
  set y : ZMod (p * q) := x - ((M - 1 : ℕ) : ZMod (p * q)) with hy
  have hsym : ∀ i ≤ g, (cyclotomic (p * q) ℤ).coeff (g - i) = (cyclotomic (p * q) ℤ).coeff i :=
    fun i hi => Column.cyclotomic_coeff_symm hn2 hi
  have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) M N x
      = ∑ d ∈ range M, (cyclotomic (p * q) ℤ).coeff d
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N (y + (d : ZMod (p * q))) := by
    rw [HeightTwo.G]
    refine sum_congr rfl fun d hd => ?_
    have hd' := mem_range.1 hd
    congr 2
    rw [hρ, hy, Nat.cast_sub (by omega : d ≤ M - 1)]
    ring
  -- the full sum over `d ≤ g` vanishes (palindrome of `Φ_pq` and the cyclic identity)
  have hfull : ∑ d ∈ range (g + 1), (cyclotomic (p * q) ℤ).coeff d
      * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N (y + (d : ZMod (p * q))) = 0 := by
    rw [← sum_range_reflect]
    have h1 : ∀ d ∈ range (g + 1), (cyclotomic (p * q) ℤ).coeff (g + 1 - 1 - d)
        * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N (y + ((g + 1 - 1 - d : ℕ) : ZMod (p * q)))
        = ∑ e ∈ range N, (cyclotomic (p * q) ℤ).coeff e * ((cyclotomic (p * q) ℤ).coeff d
            * Ψ (p * q) ((y + g - e) - d)) := by
      intro d hd
      have hd' : d ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hd)
      rw [show g + 1 - 1 - d = g - d by omega, hsym d hd', HeightTwo.F, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [Nat.cast_sub hd']
      ring_nf
    rw [sum_congr rfl h1, sum_comm]
    refine sum_eq_zero fun e _ => ?_
    rw [← mul_sum, cyclic hn2, mul_zero]
  rw [hG]
  rcases Nat.lt_or_ge g M with hM | hM
  · rw [← sum_range_add_sum_Ico _ (by omega : g + 1 ≤ M), hfull, zero_add,
      sum_eq_zero fun d hd => by
        rw [coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_cyclotomic]; have := (mem_Ico.1 hd).1; omega), zero_mul]]
    simp
  · rcases N with _ | L
    · simp [HeightTwo.F]
    rw [← sum_range_add_sum_Ico _ (by omega : M ≤ g + 1)] at hfull
    rw [eq_neg_of_add_eq_zero_left hfull, abs_neg]
    have : ∑ d ∈ Ico M (g + 1), (cyclotomic (p * q) ℤ).coeff d
        * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (y + (d : ZMod (p * q)))
        = Rect p q (g - M) L (y + g) := by
      rw [sum_Ico_eq_sum_range, Rect, show g + 1 - M = g - M + 1 by omega, ← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [show M + (g - M + 1 - 1 - k) = g - k by omega, hsym k (by omega), HeightTwo.F, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [Nat.cast_sub (by omega : k ≤ g)]
      ring_nf
    rw [this]
    exact rect_le_one hp hq hpq hq1 _ _ _

end Bounds

/-- **The upper bound of A2′(a), height-two half.** In the setting `Base` (`s w ≡ 1 mod pqr`)
with `q ≡ -1 (mod p)` and `r ≡ ±1 (mod pq)`, every coefficient of `Φ_pqrs` is at most `2` in
absolute value. -/
theorem Base.coeff_abs_le_two (H : Base p q r s w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (N : ℕ) :
    |(cyclotomic (p * q * r * s) ℤ).coeff N| ≤ 2 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs
  have hpq := H.hpq; have hgw := H.hgw; have hw := H.hw; have hms := H.hms
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  by_cases hN : N / s + (p * q).totient * w < p * q * r
  · rw [H.coeff_eq_V N hN]
    refine HeightTwo.V_le_two _ _ _ _ (by omega) hgw hN (F_cyclic hp hq) (Psi_abs_le hp hq hpq)
      (F_abs_le hp hq hpq hq1) ?_
    rcases hr1 with h1 | h1
    · have hρ : ((r : ℕ) : ZMod (p * q)) = 1 := by
        rw [← ZMod.natCast_mod, h1, Nat.cast_one]
      exact G_abs_le_one hp hq hpq hq1 hρ
    · have hρ : ((r : ℕ) : ZMod (p * q)) = -1 := by
        rw [← ZMod.natCast_mod, h1, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
      exact G_abs_le_neg_one hp hq hpq hq1 hρ
  · rw [coeff_eq_zero_of_natDegree_lt]
    · simp
    rw [natDegree_cyclotomic]
    have hcop : Nat.Coprime (p * q * r) s := (Nat.coprime_comm).1
      ((Nat.Prime.coprime_iff_not_dvd hs).2 fun h => absurd (Nat.le_of_dvd (by
        have := hr.pos; positivity) h) (by omega))
    have hcop2 : Nat.Coprime (p * q) r := (Nat.coprime_comm).1
      ((Nat.Prime.coprime_iff_not_dvd hr).2 (r_ndvd hp hq hpq H.hqr hr))
    rw [Nat.totient_mul hcop, Nat.totient_mul hcop2, Nat.totient_prime hr, Nat.totient_prime hs]
    set g := (p * q).totient with hg
    have hgn : g + 1 ≤ p * q := by rw [hg]; have := Nat.totient_lt (p * q) (by omega); omega
    -- `φ(pqr) + g w ≤ pqr`
    have h1 : g * (r - 1) + g * w ≤ p * q * r := by
      have : (g + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r hgn
      have h2 : g * (r - 1) + g * w ≤ g * r + r := by
        have : g * (r - 1) + r = g * r + (r - g) := by
          have hgr : g ≤ r := by
            have : g * 1 ≤ g * w := Nat.mul_le_mul_left g (by omega)
            omega
          rcases Nat.eq_zero_or_pos g with h0 | h0
          · rw [h0]; simp
          · have : g * (r - 1) + g = g * r := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.pos]
            omega
        omega
      rw [add_mul, one_mul] at this
      omega
    have hk : p * q * r ≤ N / s + g * w := by omega
    have hNs : s * (N / s) ≤ N := Nat.mul_div_le N s
    have : g * (r - 1) * s ≤ (N / s) * s := Nat.mul_le_mul_right s (by omega)
    have : g * (r - 1) * (s - 1) < g * (r - 1) * s ∨ g * (r - 1) = 0 := by
      rcases Nat.eq_zero_or_pos (g * (r - 1)) with h0 | h0
      · right; exact h0
      · left; exact Nat.mul_lt_mul_of_pos_left (by have := hs.pos; omega) h0
    rcases this with h3 | h3
    · rw [mul_comm (N / s) s] at *; omega
    · rw [h3, zero_mul]
      by_contra hN0
      have : N = 0 := by omega
      rw [this, Nat.zero_div] at hk
      have : g * w < p * q * r := by
        have : r ≤ p * q * r := Nat.le_mul_of_pos_left r (by positivity)
        omega
      omega

/-- **The witness of A2′(a), height-two half.** In the setting `Base` with `q ≡ -1 (mod p)`,
the coefficient of `Φ_pqrs` at `s((q - 1) w + 2) + 1` is `2` (no condition on `r mod pq`). -/
theorem Base.coeff_eq_two (H : Base p q r s w) (hq1 : q % p = p - 1) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * ((q - 1) * w + 2) + 1) = 2 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs; have hp3 := H.hp3
  have hpq := H.hpq; have hgw := H.hgw; have hw := H.hw; have hms := H.hms; have hqr := H.hqr
  have hnw := H.n_lt_w
  have hg := H.totient_eq
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  set k := (q - 1) * w + 2 with hk
  set N := s * k + 1 with hN
  have hNs : N / s = k := by
    rw [hN, Nat.mul_add_div hs.pos, Nat.div_eq_of_lt (by have := hs.two_le; omega), add_zero]
  -- sizes: `(q + 1) w ≤ g w < r`
  have hq1g : q + 1 ≤ (p * q).totient := by
    rw [hg]
    have : 2 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hqw : (q + 1) * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w hq1g
  rw [add_mul, one_mul] at hqw
  have hBr : q * w + 2 < r := by omega
  have hrm : r ≤ p * q * r := Nat.le_mul_of_pos_left r (by omega)
  have hkw : k + w = q * w + 2 := by
    rw [hk]
    have : (q - 1) * w + w = q * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.pos]
    omega
  have h2r : 2 * r ≤ p * q * r := Nat.mul_le_mul_right r hn2
  have hNbound : N / s + (p * q).totient * w < p * q * r := by rw [hNs]; omega
  rw [H.coeff_eq_V N hNbound, hNs]
  -- `w N ≡ k + w = q w + 2 (mod pqr)`
  have hwN : w * N % (p * q * r) = q * w + 2 := by
    have hws : (w : ZMod (p * q * r)) * s = 1 := by
      have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
      linear_combination h
    have : ((w * N : ℕ) : ZMod (p * q * r)) = ((q * w + 2 : ℕ) : ZMod (p * q * r)) := by
      rw [← hkw, hN]
      push_cast
      linear_combination (k : ZMod (p * q * r)) * hws
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : q * w + 2 < p * q * r)] at this
    exact this
  rw [hwN, Nat.mod_eq_of_lt hBr, Nat.div_eq_of_lt hBr]
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  unfold HeightTwo.V
  rw [sum_eq_single 0]
  rotate_left
  · intro j _ hj
    refine sum_eq_zero fun e he => if_neg fun ⟨_, h⟩ => ?_
    have : r ≤ j * r := Nat.le_mul_of_pos_left r (by omega)
    have : w * e ≤ (p * q).totient * w := by rw [mul_comm]; exact Nat.mul_le_mul_right w (by
      have := mem_range.1 he; omega)
    omega
  · intro h; exact absurd (mem_range.2 (by omega)) h
  -- row `0`: the terms `1 ≤ e ≤ q`
  set x : ZMod (p * q) := ((q + 2 : ℕ) : ZMod (p * q)) with hx
  have hrow : ∀ e ∈ range ((p * q).totient + 1), (if HeightTwo.Valid w r k (q * w + 2) 0 e then
      (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q) (((0 : ℕ) : ZMod (p * q)) - ((0 : ℕ) : ZMod (p * q)))
        * ∑ d ∈ range (if w * e ≤ q * w + 2 then 0 + 1 else 0), (cyclotomic (p * q) ℤ).coeff d
          * Ψ (p * q) ((r : ZMod (p * q)) * ((0 - d : ℕ) : ZMod (p * q)) + ((q * w + 2 : ℕ) : ZMod (p * q)) - e)
      else 0)
      = if 1 ≤ e ∧ e ≤ q then -((cyclotomic (p * q) ℤ).coeff e * Ψ (p * q) (x - e)) else 0 := by
    intro e _
    have hΨ0 : Ψ (p * q) (((0 : ℕ) : ZMod (p * q)) - ((0 : ℕ) : ZMod (p * q))) = -1 := by
      unfold Ψ; simp [psi_coeff_zero hn2]
    have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn2
    have hBx : ((q * w + 2 : ℕ) : ZMod (p * q)) = x := by rw [hx]; push_cast; rw [hwn1, mul_one]
    by_cases he : 1 ≤ e ∧ e ≤ q
    · have h1 : w * e ≤ w * q := Nat.mul_le_mul_left w he.2
      have h2 : w * 1 ≤ w * e := Nat.mul_le_mul_left w he.1
      rw [if_pos ⟨Or.inl (by rw [mul_comm q w]; omega), by rw [mul_one] at h2; omega⟩,
        if_pos (by rw [mul_comm q w]; omega), if_pos he, hΨ0, sum_range_one, hb0, Nat.zero_sub,
        Nat.cast_zero, mul_zero, zero_add, hBx]
      ring
    · rw [if_neg he]
      refine if_neg fun ⟨hv1, hv2⟩ => he ?_
      rcases hv1 with hv1 | hv1
      · constructor
        · by_contra h0
          have : e = 0 := by omega
          rw [this, mul_zero] at hv2
          omega
        · by_contra hq'
          have : w * (q + 1) ≤ w * e := Nat.mul_le_mul_left w (by omega)
          rw [mul_add, mul_one, mul_comm w q] at this
          omega
      · omega
  rw [sum_congr rfl hrow, ← sum_filter, sum_neg_distrib]
  have hset : filter (fun e => 1 ≤ e ∧ e ≤ q) (range ((p * q).totient + 1)) = Ico 1 (q + 1) := by
    ext e; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hset]
  have hpre := prefix_T hp hq hpq (L := q) (by nlinarith) x
  rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ q + 1), sum_range_one] at hpre
  have hxv : x.val = q + 2 := by
    rw [hx, ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
  have hΨx : Ψ (p * q) (x - ((0 : ℕ) : ZMod (p * q))) = 1 := by
    rw [Nat.cast_zero, sub_zero]
    unfold Ψ
    rw [hxv, psi_pq_coeff hp hq (by omega), if_pos (by omega), if_neg (by omega)]
    norm_num
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hn2
  have hBv : Bv p q q = 1 := Bv_eq_one_iff.2 ⟨1, by omega, by omega, by simp⟩
  have hBv' : Bv p q (q + 2 - p) = 0 := by
    rcases Bv_cases (p := p) (q := q) (q + 2 - p) with h | h
    · exact h
    exfalso
    obtain ⟨j, hj, hjq, hd⟩ := Bv_eq_one_iff.1 h
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, zero_mul, Nat.sub_zero] at hd
      have hq' := Nat.div_add_mod q p
      rw [hq1] at hq'
      have : q + 2 - p = p * (q / p) + 1 := by omega
      rw [this] at hd
      have := (Nat.dvd_add_right (dvd_mul_right p (q / p))).1 hd
      exact absurd (Nat.le_of_dvd one_pos this) (by omega)
    · have : q ≤ j * q := Nat.le_mul_of_pos_left q hj0
      omega
  have hTz : Tz p q q (x.val : ℤ) = -1 := by
    rw [hxv]
    unfold Tz Ez
    rw [Nat.div_self hq.pos, if_neg (by omega), if_neg (by push_cast; omega),
      if_neg (by push_cast; omega), if_pos (by push_cast; omega)]
    have : Bz p q (((q + 2 : ℕ) : ℤ) - p) = 0 := by
      rw [Bz, if_neg (by push_cast; omega), show (((q + 2 : ℕ) : ℤ) - p).toNat = q + 2 - p by omega,
        hBv']
    rw [this, hBv]
    ring
  rw [hTz, hb0, hΨx, one_mul] at hpre
  linarith

/-- **A2′(a), the family `±1/w` has height exactly two** (§3 of the A2 counterexample note,
formula (1), now in Lean with the primes free). Let `3 ≤ p < q < r < s` be primes with
`q ≡ -1 (mod p)` and `r ≡ ±1 (mod pq)`, `w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and
`pqr < s` with `s w ≡ ±1 (mod pqr)`. Then every coefficient of `Φ_pqrs` is at most `2` in
absolute value, and one of them is `±2`. -/
theorem height_eq_two (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) :
    (∀ N, |(cyclotomic (p * q * r * s) ℤ).coeff N| ≤ 2)
      ∧ ∃ N, |(cyclotomic (p * q * r * s) ℤ).coeff N| = 2 := by
  rcases hsw with h1 | h1
  · have H := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    exact ⟨H.coeff_abs_le_two hq1 hr1, ⟨_, by rw [H.coeff_eq_two hq1]; norm_num⟩⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    refine ⟨fun N => ?_, ?_⟩
    · -- every coefficient for `s` is, up to sign, one for `s'`
      set m := p * q * r with hm
      have hm2 : 2 ≤ m := two_le_mul3 hp hq hr
      have hdiv : ∀ {x : ℕ}, m < x → ¬ x ∣ m := fun hxm h =>
        absurd (Nat.le_of_dvd (by omega) h) (by omega)
      have hsum : (s + s') % m = 0 := by
        have e1 : (s * w : ZMod m) = -1 := by
          have h := congrArg (fun x : ℕ => (x : ZMod m)) h1
          simp only [ZMod.natCast_mod] at h
          push_cast at h
          rw [h, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
        have e2 : (s' * w : ZMod m) = 1 := by
          have h := congrArg (fun x : ℕ => (x : ZMod m)) B'.hsw
          simp only [ZMod.natCast_mod] at h
          push_cast at h
          exact h
        have : ((s + s' : ℕ) : ZMod m) = 0 := by
          push_cast
          linear_combination (s' : ZMod m) * e1 - (s : ZMod m) * e2
        rw [ZMod.natCast_eq_zero_iff] at this
        exact Nat.mod_eq_zero_of_dvd this
      obtain ⟨N', hN'⟩ := KaplanReflect.exists_coeff_reflect hm2 hs B'.hs (hdiv hms) (hdiv B'.hms)
        hsum hms B'.hms N
      have := B'.coeff_abs_le_two hq1 hr1 N'
      rw [hN', abs_neg] at this
      exact this
    · obtain ⟨N', hN'⟩ := hrefl (s' * ((q - 1) * w + 2) + 1)
      exact ⟨N', by rw [hN', B'.coeff_eq_two hq1]; norm_num⟩

/-- **Every value of formula (1) is a coefficient** (any `r`, any `q`). In the setting `Base`, for
`J ≤ g`, `1 ≤ I ≤ g`, `Lc ≤ g` with `Lc < I` or `1 ≤ J`, and any residues `x`, `T` mod `pq`,
some coefficient of `Φ_pqrs` equals `F_{J+1}(T) F_I(x) - χ(T-J) G_{J+1,Lc}(x)` if `Lc ≤ I`, and
`F_J(T) F_I(x) - χ(T-J) G_{J,Lc}(x+ρ)` if `I < Lc`. So a lower bound for the height of the
family reduces to a finite statement about `Φ_pq` and `ψ_pq`. -/
theorem Base.exists_coeff_eq (H : Base p q r s w) {J Lc I : ℕ}
    (hJ : J ≤ (p * q).totient) (hI1 : 1 ≤ I) (hIg : I ≤ (p * q).totient)
    (hLc : Lc ≤ (p * q).totient) (hLJ : Lc < I ∨ 1 ≤ J) (x T : ZMod (p * q)) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N =
      if Lc ≤ I then
        HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (J + 1) T
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I x
          - Ψ (p * q) (T - (J : ZMod (p * q)))
            * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (J + 1) Lc x
      else
        HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) J T
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I x
          - Ψ (p * q) (T - (J : ZMod (p * q)))
            * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) J Lc
              (x + (r : ZMod (p * q))) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs
  have hpq := H.hpq; have hgw := H.hgw; have hw := H.hw; have hms := H.hms
  have hnw := H.n_lt_w
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  have : NeZero (p * q * r) := ⟨by have := hr.pos; positivity⟩
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  obtain ⟨g, hg⟩ : ∃ g, g = (p * q).totient := ⟨_, rfl⟩
  rw [← hg] at hJ hIg hLc hgw
  have hgn : g + 2 ≤ p * q := by
    rw [hg, H.totient_eq]
    have : (p - 1) * (q - 1) + p + q = p * q + 1 := by
      have h1 : (p - 1) * (q - 1) + (q - 1) = p * (q - 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
      have h2 : p * (q - 1) + p = p * q := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.pos]
      omega
    have := H.hp3
    omega
  -- the column: `B = (I - 1) w + β ≡ x`, `β < pq < w`
  obtain ⟨β, hβ⟩ : ∃ β, β = (x - ((I - 1 : ℕ) : ZMod (p * q))).val := ⟨_, rfl⟩
  have hβn : β < p * q := by rw [hβ]; exact ZMod.val_lt _
  obtain ⟨B, hB⟩ : ∃ B, B = (I - 1) * w + β := ⟨_, rfl⟩
  have hBx : (B : ZMod (p * q)) = x := by
    rw [hB, hβ]; push_cast; rw [hwn1, ZMod.natCast_zmod_val]; ring
  have hIw : I * w ≤ g * w := Nat.mul_le_mul_right w hIg
  have hIw' : (I - 1) * w + w = I * w := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hI1]
  have hBr : B < r := by omega
  have hBw : B / w = I - 1 := by
    rw [hB, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      zero_add]
  -- the row: `k = J r + B - Lc w`
  have hLw : Lc * w ≤ g * w := Nat.mul_le_mul_right w hLc
  have hLB : Lc * w ≤ J * r + B := by
    rcases hLJ with h | h
    · have : Lc * w ≤ (I - 1) * w := Nat.mul_le_mul_right w (by omega)
      omega
    · have : r ≤ J * r := Nat.le_mul_of_pos_left r h
      omega
  obtain ⟨k, hk⟩ : ∃ k, k = J * r + B - Lc * w := ⟨_, rfl⟩
  have hJr : (J + 2) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  rw [add_mul] at hJr
  have hkm : k + g * w < p * q * r := by omega
  have hJdiv : (k + g * w - B) / r = J := by
    rw [show k + g * w - B = J * r + (g * w - Lc * w) by omega, Nat.add_comm,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hLdiv : (J * r + B - k + w - 1) / w = Lc := by
    rw [show J * r + B - k + w - 1 = (w - 1) + Lc * w by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hIc : min (g + 1) (B / w + 1) = I := by rw [hBw]; omega
  -- the coefficient: `N = s k + y` with `w N ≡ T r + B (mod pqr)`
  obtain ⟨Tn, hTn⟩ : ∃ Tn, Tn = T.val := ⟨_, rfl⟩
  have hTnn : Tn < p * q := by rw [hTn]; exact ZMod.val_lt _
  have hTr : (Tn + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r hTnn
  rw [add_mul, one_mul] at hTr
  obtain ⟨y, hy⟩ : ∃ y, y = ((s : ZMod (p * q * r)) * (((Tn * r + B : ℕ) : ZMod (p * q * r))
    - (k : ZMod (p * q * r)))).val := ⟨_, rfl⟩
  have hym : y < p * q * r := by rw [hy]; exact ZMod.val_lt _
  refine ⟨s * k + y, ?_⟩
  have hNs : (s * k + y) / s = k := by
    rw [Nat.mul_add_div hs.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hws : (w : ZMod (p * q * r)) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    linear_combination h
  have hwN : w * (s * k + y) % (p * q * r) = Tn * r + B := by
    have : ((w * (s * k + y) : ℕ) : ZMod (p * q * r)) = ((Tn * r + B : ℕ) : ZMod (p * q * r)) := by
      have hyc : (y : ZMod (p * q * r)) = (s : ZMod (p * q * r))
          * (((Tn * r + B : ℕ) : ZMod (p * q * r)) - (k : ZMod (p * q * r))) := by
        rw [hy, ZMod.natCast_zmod_val]
      push_cast at hyc ⊢
      rw [hyc]
      linear_combination ((k : ZMod (p * q * r)) + ((Tn : ZMod (p * q * r)) * r + B - k)) * hws
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : Tn * r + B < p * q * r)] at this
    exact this
  have hBmod : (Tn * r + B) % r = B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hBr]
  have hTdiv : (Tn * r + B) / r = Tn := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt hBr, zero_add]
  have hTc : ((Tn : ℕ) : ZMod (p * q)) = T := by rw [hTn, ZMod.natCast_zmod_val]
  rw [H.coeff_eq_V _ (by rw [hNs, ← hg]; exact hkm), hNs, hwN, hBmod, hTdiv, hTc, ← hg,
    HeightTwo.V_formula _ _ _ T (by omega) hgw (by omega) (hg ▸ F_cyclic hp hq) (by omega),
    hJdiv, hIc, hLdiv, hBx]

end Quinary.Window
