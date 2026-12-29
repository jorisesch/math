import Math.NumberTheory.Cyclotomic.Quinary.InversePlus

/-!
# Variable inverse steps, the residues `q ≢ ±1 (mod p)`

Row II of `notes/quinary-inverses/variable.tex` (a note by a model of OpenAI), Sections 3–4:
for `q ≢ ±1 (mod p)` with `d p < 2 q` one of three rows F, B, B₂ gives a sampled window of
value `±2`. With row I (`not_flat_inv_row_one`) this covers every `q > d p / 2`.

The window sums are computed in `ZMod p`: along `k, k - d, k - 2d, …` the index `k - d j - c q`
is `≡ 0` (or `≡ 1`) for exactly one `j < p`, namely `j = [(k - c q) d⁻¹]_p`
(or `[(k - c q - 1) d⁻¹]_p`).
-/

open Polynomial Finset

namespace Quinary

namespace InvVar

open InvSample

section Count

variable {p q : ℕ}

/-- Below `pq`, `Φ_pq(N) = Σ_c e(N - c q)` over the translates `c q ≤ N`. -/
lemma apq_trans (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {N : ℕ} (hN : N < p * q) :
    (cyclotomic (p * q) ℤ).coeff N
      = ∑ c ∈ range p, if c * q ≤ N then e p (N - c * q) else 0 := by
  rw [apq_sum hp hq hpq hN]
  have hk : N / q < p := by rw [Nat.div_lt_iff_lt_mul hq.pos]; exact hN
  rw [← sum_filter, show (range p).filter (fun c => c * q ≤ N) = range (N / q + 1) by
    ext c
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      have := (Nat.le_div_iff_mul_le hq.pos).2 h
      omega
    · intro h
      exact ⟨by omega, (Nat.le_div_iff_mul_le hq.pos).1 (by omega)⟩]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 1
  have h1 := Nat.div_add_mod N q
  generalize N / q = Q at h1 hj
  have h2 : q * (Q + 1 - 1 - j) = q * Q - q * j := by
    rw [Nat.add_sub_cancel, Nat.mul_sub]
  have h3 : q * j ≤ q * Q := Nat.mul_le_mul_left q (by omega)
  have h4 : Q * q = q * Q := mul_comm _ _
  have h5 : j * q = q * j := mul_comm _ _
  omega

variable [Fact p.Prime]

/-- The unique step `j < p` with `X - d j ≡ c (mod p)`. -/
noncomputable def J (p d X c : ℕ) : ℕ := ((((X : ℕ) : ZMod p) - c) * ((d : ℕ) : ZMod p)⁻¹).val

lemma J_lt (d X c : ℕ) : J p d X c < p := ZMod.val_lt _

/-- `X - d j ≡ c (mod p)` exactly at `j = J`. -/
lemma mod_iff_J {d X c j : ℕ} (hd : ((d : ℕ) : ZMod p) ≠ 0) (hc : c < p) (hj : j < p)
    (hdj : d * j ≤ X) : (X - d * j) % p = c ↔ j = J p d X c := by
  have key : (X - d * j) % p = c ↔ ((X - d * j : ℕ) : ZMod p) = (c : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  rw [key, Nat.cast_sub hdj, Nat.cast_mul]
  unfold J
  constructor
  · intro h
    have : (j : ZMod p) = ((X : ZMod p) - c) * (d : ZMod p)⁻¹ := by
      rw [← h]; field_simp; ring
    rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  · intro h
    have : (j : ZMod p) = ((X : ZMod p) - c) * (d : ZMod p)⁻¹ := by
      rw [h, ZMod.natCast_zmod_val]
    rw [this]; field_simp; ring

lemma sum_ind {d X c n : ℕ} (hd : ((d : ℕ) : ZMod p) ≠ 0) (hc : c < p) (hn : n ≤ p) :
    ∑ j ∈ range n, (if d * j ≤ X ∧ (X - d * j) % p = c then (1 : ℤ) else 0)
      = if J p d X c < n ∧ d * J p d X c ≤ X then 1 else 0 := by
  have : ∀ j ∈ range n, (if d * j ≤ X ∧ (X - d * j) % p = c then (1 : ℤ) else 0)
      = if J p d X c = j then (if d * J p d X c ≤ X then 1 else 0) else 0 := by
    intro j hj
    rw [mem_range] at hj
    by_cases hdj : d * j ≤ X
    · have hiff := mod_iff_J hd hc (by omega : j < p) hdj
      simp only [hiff]
      by_cases h : J p d X c = j
      · rw [if_pos ⟨hdj, h.symm⟩, if_pos h, if_pos (by rw [h]; exact hdj)]
      · rw [if_neg (fun h' => h h'.2.symm), if_neg h]
    · rw [if_neg (fun h' => hdj h'.1)]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; exact hdj (h1 ▸ h2))
  rw [sum_congr rfl this, sum_ite_eq]
  simp only [mem_range]
  split_ifs <;> simp_all

/-- **Counting along a line**: the window `X, X - d, …` of length `n ≤ p` sums `e` to
`[J₀ in the window] - [J₁ in the window]`. -/
lemma ap_count {d X n : ℕ} (hp2 : 2 ≤ p) (hd : ((d : ℕ) : ZMod p) ≠ 0) (hn : n ≤ p) :
    ∑ j ∈ range n, (if d * j ≤ X then e p (X - d * j) else 0)
      = (if J p d X 0 < n ∧ d * J p d X 0 ≤ X then 1 else 0)
        - (if J p d X 1 < n ∧ d * J p d X 1 ≤ X then 1 else 0) := by
  rw [← sum_ind hd (by omega) hn, ← sum_ind hd (by omega) hn, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold e
  by_cases h : d * j ≤ X
  · simp only [h, true_and, if_true]
  · simp only [h, false_and, if_false, sub_zero]

/-- The count along a line from `X`, with `n` steps. -/
noncomputable def A (p d X n : ℕ) : ℤ :=
  (if J p d X 0 < n ∧ d * J p d X 0 ≤ X then 1 else 0)
    - (if J p d X 1 < n ∧ d * J p d X 1 ≤ X then 1 else 0)

/-- **A window of `Φ_pq` below `3q`**: the base and the translates by `q` and `2q`. -/
lemma window_three (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d k n : ℕ}
    (hd : ((d : ℕ) : ZMod p) ≠ 0) (hn : n ≤ p) (hk : k < 3 * q) :
    ∑ j ∈ range n, (if d * j ≤ k then (cyclotomic (p * q) ℤ).coeff (k - d * j) else 0)
      = A p d k n + (if q ≤ k then A p d (k - q) n else 0)
        + (if 2 * q ≤ k then A p d (k - 2 * q) n else 0) := by
  have hkpq : k < p * q := lt_of_lt_of_le hk (Nat.mul_le_mul_right q hp3)
  have h1 : ∀ j ∈ range n, (if d * j ≤ k then (cyclotomic (p * q) ℤ).coeff (k - d * j) else 0)
      = ∑ c ∈ range p, if d * j + c * q ≤ k then e p ((k - c * q) - d * j) else 0 := by
    intro j _
    by_cases hj : d * j ≤ k
    · rw [if_pos hj, apq_trans hp hq hpq.ne (by omega)]
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c * q ≤ k - d * j
      · rw [if_pos hc, if_pos (by omega), show k - d * j - c * q = k - c * q - d * j by omega]
      · rw [if_neg hc, if_neg (by omega)]
    · rw [if_neg hj]
      symm
      exact sum_eq_zero fun c _ => if_neg (by omega)
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ c ∈ range p, (∑ j ∈ range n, if d * j + c * q ≤ k then e p ((k - c * q) - d * j)
      else 0) = if c * q ≤ k then A p d (k - c * q) n else 0 := by
    intro c _
    by_cases hc : c * q ≤ k
    · rw [if_pos hc, A, ← ap_count hp.two_le hd hn]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : d * j + c * q ≤ k
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj, if_neg (by omega)]
    · rw [if_neg hc]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  rw [sum_congr rfl h2, ← sum_subset (range_subset_range.2 hp3)]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_mul, zero_le, if_true, Nat.sub_zero,
      zero_add, one_mul]
  · intro c hc hc3
    rw [mem_range] at hc hc3
    rw [if_neg]
    have : 3 * q ≤ c * q := Nat.mul_le_mul_right q (by omega)
    omega

end Count

/-! ### The rows F, B and B₂ (Section 3) -/

section Rows

variable {p q : ℕ} [Fact p.Prime]

lemma J_eq {d X c v : ℕ} (hd : ((d : ℕ) : ZMod p) ≠ 0) (hv : v < p)
    (h : ((X : ℕ) : ZMod p) - (c : ℕ) = (v : ℕ) * (d : ℕ)) : J p d X c = v := by
  unfold J
  rw [h, mul_assoc, mul_inv_cancel₀ hd, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hv]

lemma cast_p_sub {x : ℕ} (hx : x ≤ p) : ((p - x : ℕ) : ZMod p) = -(x : ZMod p) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub]

lemma cast_p_add_sub {a x : ℕ} (hx : x ≤ p + a) :
    ((p + a - x : ℕ) : ZMod p) = (a : ZMod p) - x := by
  rw [Nat.cast_sub hx, Nat.cast_add, ZMod.natCast_self, zero_add]

/-- The window sum of `Φ_pq` from `k` with `n` steps. -/
noncomputable def Wn (p q d k n : ℕ) : ℤ :=
  ∑ j ∈ range n, (if d * j ≤ k then (cyclotomic (p * q) ℤ).coeff (k - d * j) else 0)

/-- **Row F**, `d λ ≡ 1`: `k = q + d L`, `n = p - λ` gives `2`. -/
lemma rowF_plus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d L lam : ℕ}
    (hd : ((d : ℕ) : ZMod p) ≠ 0) (hlam : ((d : ℕ) : ZMod p) * (lam : ℕ) = 1)
    (hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0) (hLl : L < lam) (h2l : 2 * lam < p)
    (hdL : d * L < q) : Wn p q d (q + d * L) (p - lam) = 2 := by
  have hk : q + d * L < 3 * q := by omega
  unfold Wn
  rw [window_three hp hq hpq hp3 hd (by omega) hk, if_pos (by omega), if_neg (by omega),
    show q + d * L - q = d * L by omega]
  have h1 : J p d (q + d * L) 0 = 0 := J_eq hd (by omega) (by push_cast; linear_combination hL)
  have h2 : J p d (q + d * L) 1 = p - lam :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination hL + hlam)
  have h3 : J p d (d * L) 0 = L := J_eq hd (by omega) (by push_cast; ring)
  have h4 : J p d (d * L) 1 = p + L - lam :=
    J_eq hd (by omega) (by rw [cast_p_add_sub (by omega)]; push_cast; linear_combination hlam)
  unfold A
  rw [h1, h2, h3, h4, if_pos (by omega), if_neg (by omega), if_pos ⟨by omega, le_refl _⟩,
    if_neg (by omega)]
  norm_num

/-- **Row F**, `d λ ≡ -1`: `k = q + d L + 1`, `n = p - λ` gives `-2`. -/
lemma rowF_minus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d L lam : ℕ}
    (hd : ((d : ℕ) : ZMod p) ≠ 0) (hlam : ((d : ℕ) : ZMod p) * (lam : ℕ) = -1)
    (hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0) (hLl : L < lam) (h2l : 2 * lam < p)
    (hdL : d * L + 1 < q) : Wn p q d (q + d * L + 1) (p - lam) = -2 := by
  have hk : q + d * L + 1 < 3 * q := by omega
  unfold Wn
  rw [window_three hp hq hpq hp3 hd (by omega) hk, if_pos (by omega), if_neg (by omega),
    show q + d * L + 1 - q = d * L + 1 by omega]
  have h1 : J p d (q + d * L + 1) 0 = p - lam :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination hL + hlam)
  have h2 : J p d (q + d * L + 1) 1 = 0 :=
    J_eq hd (by omega) (by push_cast; linear_combination hL)
  have h3 : J p d (d * L + 1) 0 = p + L - lam :=
    J_eq hd (by omega) (by rw [cast_p_add_sub (by omega)]; push_cast; linear_combination hlam)
  have h4 : J p d (d * L + 1) 1 = L := J_eq hd (by omega) (by push_cast; ring)
  unfold A
  rw [h1, h2, h3, h4, if_neg (by omega), if_pos (by omega), if_neg (by omega),
    if_pos ⟨by omega, by omega⟩]
  norm_num

/-- **Row B**, `d λ ≡ 1`: `k = q + 1`, `n = p + λ - L` gives `-2`. -/
lemma rowB_plus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d L lam : ℕ}
    (hd2 : 2 ≤ d) (hd : ((d : ℕ) : ZMod p) ≠ 0) (hlam : ((d : ℕ) : ZMod p) * (lam : ℕ) = 1)
    (hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0) (hlL : lam < L) (hLp : L < p)
    (hl1 : 1 ≤ lam) (hB : d * (p - L) ≤ q + 1) : Wn p q d (q + 1) (p + lam - L) = -2 := by
  have hk : q + 1 < 3 * q := by omega
  unfold Wn
  rw [window_three hp hq hpq hp3 hd (by omega) hk, if_pos (by omega), if_neg (by omega),
    show q + 1 - q = 1 by omega]
  have h1 : J p d (q + 1) 0 = p + lam - L :=
    J_eq hd (by omega) (by rw [cast_p_add_sub (by omega)]; push_cast; linear_combination hL - hlam)
  have h2 : J p d (q + 1) 1 = p - L :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination hL)
  have h3 : J p d 1 0 = lam := J_eq hd (by omega) (by push_cast; linear_combination -hlam)
  have h4 : J p d 1 1 = 0 := J_eq hd (by omega) (by push_cast; ring)
  have hdl : ¬ d * lam ≤ 1 := by
    have := Nat.mul_le_mul hd2 hl1; omega
  unfold A
  rw [h1, h2, h3, h4, if_neg (by omega), if_pos ⟨by omega, hB⟩, if_neg (fun h => hdl h.2),
    if_pos ⟨by omega, by omega⟩]
  norm_num

/-- **Row B**, `d λ ≡ -1`: `k = q`, `n = p + λ - L` gives `2`. -/
lemma rowB_minus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d L lam : ℕ}
    (hd2 : 2 ≤ d) (hd : ((d : ℕ) : ZMod p) ≠ 0) (hlam : ((d : ℕ) : ZMod p) * (lam : ℕ) = -1)
    (hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0) (hlL : lam < L) (hLp : L < p)
    (hl1 : 1 ≤ lam) (hB : d * (p - L) ≤ q) : Wn p q d q (p + lam - L) = 2 := by
  have hk : q < 3 * q := by omega
  unfold Wn
  rw [window_three hp hq hpq hp3 hd (by omega) hk, if_pos (le_refl _), if_neg (by omega),
    Nat.sub_self]
  have h1 : J p d q 0 = p - L :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination hL)
  have h2 : J p d q 1 = p + lam - L :=
    J_eq hd (by omega) (by rw [cast_p_add_sub (by omega)]; push_cast; linear_combination hL - hlam)
  have h3 : J p d 0 0 = 0 := J_eq hd (by omega) (by push_cast; ring)
  have h4 : J p d 0 1 = lam := J_eq hd (by omega) (by push_cast; linear_combination -hlam)
  have hdl : ¬ d * lam ≤ 0 := by
    have := Nat.mul_le_mul hd2 hl1; omega
  unfold A
  rw [h1, h2, h3, h4, if_pos ⟨by omega, hB⟩, if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    if_neg (fun h => hdl h.2)]
  norm_num

/-- **Row B₂**, `d λ ≡ 1`: `k = 2q + 1`, `n = p + 1 - 2L` gives `-2`. -/
lemma rowB2_plus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d L lam : ℕ}
    (hd2 : 2 ≤ d) (hd : ((d : ℕ) : ZMod p) ≠ 0) (hlam : ((d : ℕ) : ZMod p) * (lam : ℕ) = 1)
    (hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0) (hlL : lam < L) (h2L : 2 * L < p)
    (hl1 : 1 ≤ lam) (hB : d * (p - 2 * L) ≤ 2 * q + 1) :
    Wn p q d (2 * q + 1) (p + 1 - 2 * L) = -2 := by
  have hk : 2 * q + 1 < 3 * q := by omega
  unfold Wn
  rw [window_three hp hq hpq hp3 hd (by omega) hk, if_pos (by omega), if_pos (by omega),
    show 2 * q + 1 - q = q + 1 by omega, show 2 * q + 1 - 2 * q = 1 by omega]
  have h1 : J p d (2 * q + 1) 0 = p + lam - 2 * L :=
    J_eq hd (by omega) (by
      rw [cast_p_add_sub (by omega)]; push_cast; linear_combination 2 * hL - hlam)
  have h2 : J p d (2 * q + 1) 1 = p - 2 * L :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination 2 * hL)
  have h3 : J p d (q + 1) 0 = p + lam - L :=
    J_eq hd (by omega) (by rw [cast_p_add_sub (by omega)]; push_cast; linear_combination hL - hlam)
  have h4 : J p d (q + 1) 1 = p - L :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination hL)
  have h5 : J p d 1 0 = lam := J_eq hd (by omega) (by push_cast; linear_combination -hlam)
  have h6 : J p d 1 1 = 0 := J_eq hd (by omega) (by push_cast; ring)
  have hdl : ¬ d * lam ≤ 1 := by
    have := Nat.mul_le_mul hd2 hl1; omega
  unfold A
  rw [h1, h2, h3, h4, h5, h6, if_neg (by omega), if_pos ⟨by omega, hB⟩, if_neg (by omega),
    if_neg (by omega), if_neg (fun h => hdl h.2), if_pos ⟨by omega, by omega⟩]
  norm_num

/-- **Row B₂**, `d λ ≡ -1`: `k = 2q`, `n = p + 1 - 2L` gives `2`. -/
lemma rowB2_minus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {d L lam : ℕ}
    (hd2 : 2 ≤ d) (hd : ((d : ℕ) : ZMod p) ≠ 0) (hlam : ((d : ℕ) : ZMod p) * (lam : ℕ) = -1)
    (hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0) (hlL : lam < L) (h2L : 2 * L < p)
    (hl1 : 1 ≤ lam) (hB : d * (p - 2 * L) ≤ 2 * q) :
    Wn p q d (2 * q) (p + 1 - 2 * L) = 2 := by
  have hk : 2 * q < 3 * q := by omega
  unfold Wn
  rw [window_three hp hq hpq hp3 hd (by omega) hk, if_pos (by omega), if_pos (le_refl _),
    show 2 * q - q = q by omega, Nat.sub_self]
  have h1 : J p d (2 * q) 0 = p - 2 * L :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination 2 * hL)
  have h2 : J p d (2 * q) 1 = p + lam - 2 * L :=
    J_eq hd (by omega) (by
      rw [cast_p_add_sub (by omega)]; push_cast; linear_combination 2 * hL - hlam)
  have h3 : J p d q 0 = p - L :=
    J_eq hd (by omega) (by rw [cast_p_sub (by omega)]; push_cast; linear_combination hL)
  have h4 : J p d q 1 = p + lam - L :=
    J_eq hd (by omega) (by rw [cast_p_add_sub (by omega)]; push_cast; linear_combination hL - hlam)
  have h5 : J p d 0 0 = 0 := J_eq hd (by omega) (by push_cast; ring)
  have h6 : J p d 0 1 = lam := J_eq hd (by omega) (by push_cast; linear_combination -hlam)
  have hdl : ¬ d * lam ≤ 0 := by
    have := Nat.mul_le_mul hd2 hl1; omega
  unfold A
  rw [h1, h2, h3, h4, h5, h6, if_pos ⟨by omega, hB⟩, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (fun h => hdl h.2)]
  norm_num

end Rows

section Short

variable {p q r s : ℕ}

lemma sum_range_ext {m N : ℕ} (h : m ≤ N) (g : ℕ → ℤ) :
    ∑ j ∈ range m, g j = ∑ j ∈ range N, if j < m then g j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

/-- The sampled sum for `y = k + d z < d q`: a window of at most `p - z` values of `Φ_pqrs`,
read downwards from `k` in steps of `d` and stopping at `0`. -/
lemma sample_short (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {d k z : ℕ} (hd : 0 < d) (hy : k + d * z < d * q) :
    ∑ i ∈ range (k + 1), (cyclotomic (p * q * r * s) ℤ).coeff i *
        (if d ∣ (k + d * z - i) then (psi (p * q * r * s)).coeff ((k + d * z - i) / d) else 0)
      = - ∑ j ∈ range (p - z),
          (if d * j ≤ k then (cyclotomic (p * q * r * s) ℤ).coeff (k - d * j) else 0) := by
  rw [sum_line hd, sum_Ico_eq_sum_range]
  have hyd : (k + d * z) / d = k / d + z := by
    rw [mul_comm, Nat.add_mul_div_right _ _ hd]
  have hkq : k / d + z < q := by
    have h' : k + d * z < q * d := by rw [mul_comm q d]; exact hy
    have := (Nat.div_lt_iff_lt_mul hd).2 h'
    rw [hyd] at this; exact this
  have hjd : ∀ j, j < k / d + 1 ↔ d * j ≤ k := by
    intro j
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, mul_comm]
  rw [hyd]
  generalize k / d = K at hkq hjd
  rw [show K + z + 1 - z = K + 1 by omega,
    sum_range_ext (by omega : K + 1 ≤ p + K + 1),
    sum_range_ext (by omega : p - z ≤ p + K + 1), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hjd := hjd j
  by_cases h1 : j < K + 1
  · have h1' := hjd.1 h1
    rw [if_pos h1, psi_M_lt_q hp hq hr hs hpq hqr hrs (by omega : z + j < q), if_pos h1',
      show k + d * z - d * (z + j) = k - d * j by rw [mul_add]; omega]
    by_cases h2 : z + j < p
    · rw [if_pos h2, if_pos (by omega)]; ring
    · rw [if_neg h2, if_neg (by omega)]; simp
  · have h1' : ¬ d * j ≤ k := fun h => h1 (hjd.2 h)
    rw [if_neg h1]
    split_ifs <;> simp

/-- **From a short sampled window of size two to non-flatness**, any step `d`. -/
theorem not_flat_of_short {t d k z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1)
    (hzp : z < p) (hy : k + d * z < d * q) (hkr : k < r)
    (hF : 2 ≤ |∑ j ∈ range (p - z),
        (if d * j ≤ k then (cyclotomic (p * q) ℤ).coeff (k - d * j) else 0)|) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hp2 := hp.two_le
  have hsum := sample_short hp hq hr hs hpq hqr hrs (k := k) (z := z) (by omega) hy
  have hlow : ∑ j ∈ range (p - z),
        (if d * j ≤ k then (cyclotomic (p * q * r * s) ℤ).coeff (k - d * j) else 0)
      = ∑ j ∈ range (p - z),
        (if d * j ≤ k then (cyclotomic (p * q) ℤ).coeff (k - d * j) else 0) := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · exact aM_lt_r hp hq hr hs hpq hqr hrs (by omega)
    · rfl
  rw [hlow] at hsum
  have hM : 2 ≤ p * q * r * s :=
    le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)
  have hp5 : 5 ≤ p := by
    by_contra h0
    push Not at h0
    have h4 : p = 4 := by omega
    rw [h4] at hp
    norm_num at hp
  obtain ⟨hEq, -⟩ := E_bounds hp hq hr hs hp5 hpq hqr hrs
  have hqE : q + 1 ≤ (psi (p * q * r * s)).natDegree := by
    have : q * 3 ≤ q * (r * s) :=
      Nat.mul_le_mul_left q (le_trans (by omega : 3 ≤ r) (Nat.le_mul_of_pos_right _ hs.pos))
    rw [← mul_assoc] at this
    omega
  have hdqE : d * (q + 1) ≤ d * (psi (p * q * r * s)).natDegree := Nat.mul_le_mul_left d hqE
  have hdq1 : d * (q + 1) = d * q + d := by ring
  have hdiv : ¬ t ∣ p * q * r * s := by
    intro hdvd
    have hts : t ≤ s := by
      rcases (Nat.Prime.dvd_mul ht).1 hdvd with h | h
      · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
        · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq ht hp).1 h]; omega
          · rw [(Nat.prime_dvd_prime_iff_eq ht hq).1 h]; omega
        · rw [(Nat.prime_dvd_prime_iff_eq ht hr).1 h]; omega
      · rw [(Nat.prime_dvd_prime_iff_eq ht hs).1 h]
    have h1 : d * t ≤ p * s := Nat.mul_le_mul (by omega) hts
    have h2 : 2 * (p * s) ≤ p * q * r * s := by
      have : 2 ≤ q * r := le_trans hq.two_le (Nat.le_mul_of_pos_right _ hr.pos)
      calc 2 * (p * s) ≤ (q * r) * (p * s) := Nat.mul_le_mul_right _ this
        _ = p * q * r * s := by ring
    have h3 : 4 ≤ d * t := Nat.mul_le_mul hd2 ht.two_le
    rw [Nat.mod_eq_of_lt (by omega)] at hdt
    omega
  have htM : p * q * r * s - 1 ≤ d * t := by
    rcases hdt with h | h
    · by_contra hlt
      push Not at hlt
      rw [Nat.mod_eq_of_lt (by omega)] at h
      have := Nat.mul_le_mul hd2 ht.two_le
      omega
    · rw [← h]; exact Nat.mod_le _ _
  have htE : (psi (p * q * r * s)).natDegree < t := by
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul_left d h0
    omega
  rcases hdt with h1 | h1
  · have hc := coeff_inv_one hM ht hdiv h1 (by omega) k z (by omega) (by omega)
    have := hflat (t * k + z)
    rw [hc, abs_neg, hsum, abs_neg] at this
    linarith
  · have hc := coeff_inv_neg hM ht hdiv h1 (by omega) k z (by omega) (by omega) (by omega)
      (by omega)
    have := hflat (t * k + ((psi (p * q * r * s)).natDegree - z))
    rw [hc, hsum, abs_neg] at this
    linarith

end Short

/-! ### Row II (Section 4) -/

section RowTwo

variable {p q r s : ℕ}

lemma mod_of_succ {x : ℕ} (hp : 2 ≤ p) (h : (x + 1) % p = 0) : x % p = p - 1 := by
  have h1 := Nat.add_mod x 1 p
  rw [Nat.one_mod_eq_one.2 (by omega)] at h1
  have hlt := Nat.mod_lt x (by omega : 0 < p)
  rcases (show x % p + 1 < p ∨ x % p + 1 = p by omega) with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · omega

lemma ge_of_mod_one {x : ℕ} (hp : 2 ≤ p) (hx : x % p = 1) (h2 : 2 ≤ x) : p + 1 ≤ x := by
  by_contra h
  push Not at h
  rcases (show x < p ∨ x = p by omega) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at hx; omega
  · rw [h3, Nat.mod_self] at hx; omega

/-- A window of size two with `y < d q` gives non-flatness. -/
lemma not_flat_of_Wn {t d k z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1)
    (hzp : z < p) (hy : k + d * z < d * q) (hkr : k < r) {w : ℤ} (hw : w = 2 ∨ w = -2)
    (hW : Wn p q d k (p - z) = w) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  refine not_flat_of_short hp hq hr hs ht hpq hqr hrs hd2 hdp hE hdt hzp hy hkr ?_
  unfold Wn at hW
  rw [hW]
  rcases hw with h | h <;> rw [h] <;> norm_num

/-- **The window of row II.** For a prime `p < q` with `q ≢ ±1 (mod p)` and a step
`2 ≤ d ≤ p - 2` with `d p < 2 q`, one of the rows F, B, B₂ gives a short window
`Wn p q d k (p - z) = ±2` with `y = k + d z < d q` and `k ≤ 2q + 1` (`k ≤ 2q` when `d = 2`). The
bound on `k` is passed as `k < R`. -/
lemma exists_window_other {d R : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hq1 : q % p ≠ 1) (hqm : q % p ≠ p - 1) (hdq : d * p < 2 * q)
    (hR : 2 * q + 1 < R ∨ (d = 2 ∧ 2 * q < R)) :
    ∃ k z : ℕ, z < p ∧ k + d * z < d * q ∧ k < R ∧
      (Wn p q d k (p - z) = 2 ∨ Wn p q d k (p - z) = -2) := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hqodd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have hd : ((d : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hW : ∀ k z : ℕ, z < p → k + d * z < d * q → k < R → ∀ w : ℤ, (w = 2 ∨ w = -2) →
      Wn p q d k (p - z) = w → ∃ k z : ℕ, z < p ∧ k + d * z < d * q ∧ k < R ∧
        (Wn p q d k (p - z) = 2 ∨ Wn p q d k (p - z) = -2) := by
    rintro k z h1 h2 h3 w (rfl | rfl) hWn
    exacts [⟨k, z, h1, h2, h3, Or.inl hWn⟩, ⟨k, z, h1, h2, h3, Or.inr hWn⟩]
  -- `λ` with `d λ ≡ ±1`, `1 ≤ λ < p / 2`
  obtain ⟨lam, hl1, h2l, hsign⟩ : ∃ lam, 1 ≤ lam ∧ 2 * lam < p ∧
      (((d : ℕ) : ZMod p) * (lam : ℕ) = 1 ∨ ((d : ℕ) : ZMod p) * (lam : ℕ) = -1) := by
    obtain ⟨α, hαdef⟩ : ∃ α, α = (((d : ℕ) : ZMod p)⁻¹).val := ⟨_, rfl⟩
    have hα : ((d : ℕ) : ZMod p) * (α : ℕ) = 1 := by
      rw [hαdef, ZMod.natCast_zmod_val, mul_inv_cancel₀ hd]
    have hαp : α < p := by rw [hαdef]; exact ZMod.val_lt _
    have hα0 : α ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero, mul_zero] at hα; exact zero_ne_one hα
    rcases Nat.lt_or_ge (2 * α) p with h | h
    · exact ⟨α, by omega, h, Or.inl hα⟩
    · refine ⟨p - α, by omega, by omega, Or.inr ?_⟩
      rw [cast_p_sub hαp.le, mul_neg, hα]
  -- `L` with `q + d L ≡ 0`
  obtain ⟨L, hLdef⟩ : ∃ L, L = ((-((q : ℕ) : ZMod p)) * (((d : ℕ) : ZMod p))⁻¹).val := ⟨_, rfl⟩
  have hL : ((q : ℕ) : ZMod p) + (d : ℕ) * (L : ℕ) = 0 := by
    rw [hLdef, ZMod.natCast_zmod_val]; field_simp; ring
  have hLp : L < p := by rw [hLdef]; exact ZMod.val_lt _
  have hqT : p ∣ q + d * L := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact hL
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, mul_zero, add_zero] at hqT
      have := (Nat.prime_dvd_prime_iff_eq hp hq).1 hqT; omega
    · exact h0
  -- `d λ + 1 ≥ p`
  have hdl : p ≤ d * lam + 1 := by
    rcases hsign with h | h
    · have : (d * lam) % p = 1 := by
        rw [← Nat.mod_eq_of_lt (by omega : 1 < p), ← ZMod.natCast_eq_natCast_iff']
        push_cast; exact h
      have := ge_of_mod_one hp2 this (by nlinarith)
      omega
    · have : p ∣ d * lam + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h]; ring
      exact Nat.le_of_dvd (by omega) this
  have hLl : L ≠ lam := by
    intro hEq
    rw [hEq] at hL
    rcases hsign with h | h
    · apply hqm
      apply mod_of_succ hp2
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast; linear_combination hL - h
    · apply hq1
      rw [← Nat.mod_eq_of_lt (by omega : 1 < p), ← ZMod.natCast_eq_natCast_iff']
      push_cast; linear_combination hL - h
  have hdLl : ∀ {a b : ℕ}, a < b → d * a + d ≤ d * b := fun h => by nlinarith
  rcases Nat.lt_or_gt_of_ne hLl with hlt | hgt
  · -- row F
    have h2 : d * (2 * lam) ≤ d * p := Nat.mul_le_mul_left d (by omega)
    have hdL := hdLl hlt
    have hdLq : d * L + 1 < q := by nlinarith
    rcases hsign with h | h
    · refine hW (q + d * L) (lam) (by omega) ?_ (by omega) _ (Or.inl rfl)
        (rowF_plus hp hq hpq hp3 hd h hL hlt h2l (by nlinarith))
      by_cases hd3 : 3 ≤ d
      · have : 3 * q ≤ d * q := Nat.mul_le_mul_right q hd3
        nlinarith
      · -- `d = 2` has `d λ ≡ -1`
        exfalso
        have hd2' : d = 2 := by omega
        rw [hd2'] at h
        have : p ∣ 2 * lam - 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]; push_cast
          linear_combination h
        have := Nat.le_of_dvd (by omega) this
        omega
    · refine hW (q + d * L + 1) (lam) (by omega) ?_ (by omega) _ (Or.inr rfl)
        (rowF_minus hp hq hpq hp3 hd h hL hlt h2l (by nlinarith))
      by_cases hd3 : 3 ≤ d
      · have : 3 * q ≤ d * q := Nat.mul_le_mul_right q hd3
        nlinarith
      · -- `d = 2`: `q + 2 L` is an odd multiple of `p`, at least `3 p`
        have hd2' : d = 2 := by omega
        subst hd2'
        obtain ⟨m, hm⟩ := hqT
        have hm3 : 3 ≤ m := by
          have h1 : p * 1 < p * m := by omega
          have h2 := Nat.lt_of_mul_lt_mul_left h1
          rcases (show m = 2 ∨ 3 ≤ m by omega) with h3 | h3
          · rw [h3] at hm; omega
          · exact h3
        have : p * 3 ≤ p * m := Nat.mul_le_mul_left p hm3
        have hl : 2 * lam ≤ p := by omega
        have : 2 * lam + 1 = p := by
          have : p ∣ 2 * lam + 1 := by
            rw [← ZMod.natCast_eq_zero_iff]; push_cast; linear_combination h
          obtain ⟨c, hc⟩ := this
          rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with h0 | h0 | h0
          · rw [h0] at hc; omega
          · rw [h0] at hc; omega
          · have : p * 2 ≤ p * c := Nat.mul_le_mul_left p h0; omega
        omega
  · rcases Nat.lt_or_ge (d * (p - L)) (q + 1) with hB | hB
    · -- row B
      have hz : p - (L - lam) = p + lam - L := by omega
      have hy : d * (L - lam) + 1 ≤ (d - 1) * p := by
        have h1 : d * (L - lam) + d * lam = d * L := by rw [← mul_add]; congr 1; omega
        have h2 : d * L ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
        have h3 : d * (p - 1) = (d - 1) * p + (p - d) := by
          zify [show 1 ≤ p by omega, show 1 ≤ d by omega, show d ≤ p by omega]; ring
        omega
      have hdq' : (d - 1) * p < (d - 1) * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
      have hdq'' : (d - 1) * q + q = d * q := by
        zify [show 1 ≤ d by omega]; ring
      rcases hsign with h | h
      · refine hW (q + 1) (L - lam) (by omega) (by omega) (by omega) _ (Or.inr rfl) ?_
        rw [hz]; exact rowB_plus hp hq hpq hp3 hd2 hd h hL hgt hLp hl1 (by omega)
      · rcases Nat.lt_or_ge (d * (p - L)) q with hB' | hB'
        · refine hW (q) (L - lam) (by omega) (by omega) (by omega) _ (Or.inl rfl) ?_
          rw [hz]; exact rowB_minus hp hq hpq hp3 hd2 hd h hL hgt hLp hl1 hB'.le
        · exfalso
          -- `d (p - L) = q` would make `d ∣ q`
          have : d * (p - L) = q := by omega
          have hdvd : d ∣ q := ⟨_, this.symm⟩
          rcases (Nat.dvd_prime hq).1 hdvd with h0 | h0 <;> omega
    · -- row B₂: `T = q + d L = V p` with `3 ≤ V < d`
      obtain ⟨V, hV⟩ := hqT
      have hdL := hdLl hgt
      have h1 : d * (p - L) + d * L = d * p := by rw [← mul_add]; congr 1; omega
      have hVd : V < d := by
        have : p * V < p * d := by rw [← hV]; nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      have hV3 : 3 ≤ V := by
        have : p * 2 < p * V := by rw [← hV]; omega
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      have h2L : 2 * L < p := by
        have : d * (2 * L) < d * p := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      have hd4 : 4 ≤ d := by omega
      have h2V : 2 * (p * V) ≤ d * q := by
        have : p * V ≤ p * (d - 1) := Nat.mul_le_mul_left p (by omega)
        have : p * (d - 1) + p = d * p := by zify [show 1 ≤ d by omega]; ring
        have : 4 * q ≤ d * q := Nat.mul_le_mul_right q hd4
        nlinarith
      have hz : p - (2 * L - 1) = p + 1 - 2 * L := by omega
      have hdz : d * (2 * L - 1) + d = 2 * (d * L) := by
        rw [← Nat.mul_succ, show (2 * L - 1).succ = 2 * L by omega]; ring
      have h2B : d * (p - 2 * L) + 2 * (d * L) = d * p := by
        rw [show 2 * (d * L) = d * (2 * L) by ring, ← mul_add]; congr 1; omega
      have hr' : 2 * q + 1 < R := by
        rcases hR with h | h
        · exact h
        · omega
      rcases hsign with h | h
      · refine hW (2 * q + 1) (2 * L - 1) (by omega) (by omega) hr' _ (Or.inr rfl) ?_
        rw [hz]; exact rowB2_plus hp hq hpq hp3 hd2 hd h hL hgt h2L hl1 (by omega)
      · refine hW (2 * q) (2 * L - 1) (by omega) (by omega) (by omega) _ (Or.inl rfl) ?_
        rw [hz]; exact rowB2_minus hp hq hpq hp3 hd2 hd h hL hgt h2L hl1 (by omega)

/-- **Variable inverse steps, `q ≢ ±1 (mod p)`** (row II). For primes `p < q < r < s` with
`q ≢ ±1 (mod p)`, a step `2 ≤ d ≤ p - 2` with `d p < 2 q`, `r > 2q + 1` (or `d = 2`, `r > 2q`),
`d · deg ψ_pqrs + 1 < pqrs`, and a prime `t` with `d t ≡ ±1 (mod pqrs)`, `Φ_pqrst` is not flat. -/
theorem not_flat_inv_other {t d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hq1 : q % p ≠ 1) (hqm : q % p ≠ p - 1) (hdq : d * p < 2 * q)
    (hr2 : 2 * q + 1 < r ∨ (d = 2 ∧ 2 * q < r))
    (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, z, hz, hy, hk, hw⟩ := exists_window_other hp hq hpq hd2 hdp hq1 hqm hdq hr2
  exact not_flat_of_Wn hp hq hr hs ht hpq hqr hrs hd2 hdp hE hdt hz hy hk hw rfl

/-- **Variable inverse steps, every residue of `q`.** For primes `p < q < r < s` and `t`, a step
`2 ≤ d ≤ p - 2` with `d p < 2 q < d q < r` and `d · deg ψ_pqrs + 1 < pqrs`: if
`d t ≡ ±1 (mod pqrs)`, then `Φ_pqrst` is not flat. -/
theorem not_flat_inv_step {t d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hdq : d * p < 2 * q) (hdr : d * q < r)
    (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  by_cases hqp : q % p = 1 ∨ q % p = p - 1
  · exact not_flat_inv_row_one hp hq hr hs ht hpq hqr hrs hd2 hdp hqp hdr hE hdt
  · push Not at hqp
    refine not_flat_inv_other hp hq hr hs ht hpq hqr hrs hd2 hdp hqp.1 hqp.2 hdq ?_ hE hdt
    rcases (show d = 2 ∨ 3 ≤ d by omega) with h | h
    · right; exact ⟨h, by rw [h] at hdr; exact hdr⟩
    · left
      have : 3 * q ≤ d * q := Nat.mul_le_mul_right q h
      omega

/-- **Separation from sizes** (Section 2): for `2 ≤ d ≤ p - 3`, `d p < 2 q` and `d q < r`,
`d · deg ψ_pqrs + 1 < pqrs`. -/
lemma sep_of_sizes (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {d : ℕ} (hd2 : 2 ≤ d) (hdp : d + 3 ≤ p) (hdq : d * p < 2 * q)
    (hdr : d * q < r) : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s := by
  have hp5 : 5 ≤ p := by omega
  rcases (show d = 2 ∨ 3 ≤ d by omega) with h2 | h3
  · rw [h2]; have := (E_bounds hp hq hr hs hp5 hpq hqr hrs).2; omega
  have hM0 : 0 < p * q * r * s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos
  have hdeg := psi_natDegree hM0
  rw [totient_pqrs hp hq hr hs hpq hqr hrs] at hdeg
  -- `M - φ(M) ≤ qrs + prs + pqs + pqr`
  have hbon : p * q * r * s ≤ (p - 1) * (q - 1) * (r - 1) * (s - 1)
      + (q * r * s + p * r * s + p * q * s + p * q * r) := by
    have h1 : 1 ≤ p := by omega
    have h2 : 1 ≤ q := by omega
    have h3 : 1 ≤ r := by omega
    have h4 : 1 ≤ s := by omega
    zify [h1, h2, h3, h4]
    have e : ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)
        + (q * r * s + p * r * s + p * q * s + p * q * r) - p * q * r * s
        = (p * q - p) + (p * r - q) + (p * s - r) + (q * s - s) + q * r + r * s + 1 := by ring
    have a1 : p ≤ p * q := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : q ≤ p * r := le_trans hqr.le (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : r ≤ p * s := le_trans hrs.le (Nat.le_mul_of_pos_left _ (by omega))
    have a4 : s ≤ q * s := Nat.le_mul_of_pos_left _ (by omega)
    have b1 : (p : ℤ) ≤ p * q := by exact_mod_cast a1
    have b2 : (q : ℤ) ≤ p * r := by exact_mod_cast a2
    have b3 : (r : ℤ) ≤ p * s := by exact_mod_cast a3
    have b4 : (s : ℤ) ≤ q * s := by exact_mod_cast a4
    have b5 : (0 : ℤ) ≤ q * r := by positivity
    have b6 : (0 : ℤ) ≤ r * s := by positivity
    linarith
  obtain ⟨W, hW⟩ : ∃ W, W = (psi (p * q * r * s)).natDegree := ⟨_, rfl⟩
  rw [← hW] at hdeg ⊢
  have hWle : W ≤ q * r * s + p * r * s + p * q * s + p * q * r := by omega
  -- `(p - d) q > (d + 2) p`
  have hkey : d * q + (d + 2) * p + 1 ≤ p * q := by
    have h1 : 2 * (d + 2) ≤ d * (p - d) := by
      rcases (show d = 3 ∨ 4 ≤ d by omega) with h | h
      · subst h
        have : p ≠ 6 := by intro h6; rw [h6] at hp; norm_num at hp
        omega
      · have : d * 3 ≤ d * (p - d) := Nat.mul_le_mul_left d (by omega)
        omega
    have h2 : (p - d) * (d * p) < (p - d) * (2 * q) := Nat.mul_lt_mul_of_pos_left hdq (by omega)
    have h3 : 2 * (d + 2) * p ≤ d * (p - d) * p := Nat.mul_le_mul_right p h1
    have h4 : (p - d) * q + d * q = p * q := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  have hA : d * W ≤ r * s * (d * q) + r * s * (d * p) + p * s * (d * q) + p * r * (d * q) := by
    have := Nat.mul_le_mul_left d hWle
    nlinarith
  have hB : p * s * (d * q) ≤ p * s * r := Nat.mul_le_mul_left _ hdr.le
  have hC : p * r * (d * q) ≤ p * r * s := Nat.mul_le_mul_left _ (by omega)
  have hD : r * s * (d * q + (d + 2) * p + 1) ≤ r * s * (p * q) := Nat.mul_le_mul_left _ hkey
  have hrs2 : 2 ≤ r * s := le_trans (by omega : 2 ≤ r) (Nat.le_mul_of_pos_right _ hs.pos)
  nlinarith

/-- **Variable inverse steps, sizes only.** For primes `p < q < r < s` and `t`, a step
`2 ≤ d ≤ p - 3` with `d p < 2 q` and `d q < r`: if `d t ≡ ±1 (mod pqrs)`, `Φ_pqrst` is not flat. -/
theorem not_flat_inv_sizes {t d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 3 ≤ p) (hdq : d * p < 2 * q) (hdr : d * q < r)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 :=
  not_flat_inv_step hp hq hr hs ht hpq hqr hrs hd2 (by omega) hdq hdr
    (sep_of_sizes hp hq hr hs hpq hqr hrs hd2 hdp hdq hdr) hdt

end RowTwo

end InvVar

end Quinary
