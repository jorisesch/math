import Math.NumberTheory.Cyclotomic.Quinary.Prefix

/-!
# The rectangle lemma for `q ≡ -1 (mod p)` (§4A.5)

Notes: `notes/coordinated-proof/README.md`, §4A.5. Write `b_e = a_pq(e)`, `n = pq`,
`g = φ(pq)` and
`R_{J,L}(c) = Σ_{i ≤ J} Σ_{e ≤ L} b_i b_e ψ_pq(c - i - e)` on residues mod `pq`.

* `rect_le_one`: if `q ≡ -1 (mod p)`, then `|R_{J,L}(c)| ≤ 1` for all `J`, `L`, `c`.

The proof. By the symmetry `P_I(c) = P_{g-1-I}(-c)` of the prefix sums (`prefix_symm`) and the
antisymmetry of `ψ_pq`, `R_{J,L}(c) = -R_{g-1-J,g-1-L}(-c-(p+q-1))`, so `J + L ≤ g - 1`
(`rect_symm`). Then nothing wraps mod `pq`, and with `F(y) = B(min(y, J))`, `B` the indicator of
`p ℕ + q ℕ` (`0` below `0`),
`R = -(F(c) - F(c-1)) + (F(c-m) - F(c-m-1)) + (F(c-q-s₂) - F(c-q-s₁)) - (F(c-s₂) - F(c-s₁))`
(`rect_expand`), where `m = (⌊L/q⌋ + 1) q` and `s₁`, `s₂` are the ends of the one interval on
which `B` differs from `B(L)` in `(L - p, L]` (`Ez_eq`; it needs `q ≡ -1`). The eight values of
`B` satisfy a few semigroup facts, and `rect_core` (a linear statement, by `omega`) bounds the
sum by `1`.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q : ℕ}

/-- `B` on the integers: `0` below `0`. -/
noncomputable def Bz (p q : ℕ) (y : ℤ) : ℤ := if y < 0 then 0 else Bv p q y.toNat

/-- `F_J(y) = B(min(y, J))`, `0` below `0`. -/
noncomputable def Fz (p q J : ℕ) (y : ℤ) : ℤ := if y ≤ J then Bz p q y else Bv p q J

lemma Bv_cases (t : ℕ) : Bv p q t = 0 ∨ Bv p q t = 1 := by
  classical
  unfold Bv; split_ifs <;> simp

lemma Bz_cases (y : ℤ) : Bz p q y = 0 ∨ Bz p q y = 1 := by
  unfold Bz; split_ifs
  · left; rfl
  · exact Bv_cases _

lemma Bv_eq_one_iff {t : ℕ} : Bv p q t = 1 ↔ ∃ j, j < p ∧ j * q ≤ t ∧ p ∣ t - j * q := by
  classical
  unfold Bv; split_ifs with h <;> simp [h]

/-- The semigroup is closed under `+ p`. -/
lemma Bv_add_p {t : ℕ} (h : Bv p q t = 1) : Bv p q (t + p) = 1 := by
  obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h
  exact Bv_eq_one_iff.2 ⟨j, hj, by omega, by
    rw [show t + p - j * q = t - j * q + p by omega]; exact dvd_add hd (dvd_refl p)⟩

/-- The semigroup is closed under `+ q`. -/
lemma Bv_add_q {t : ℕ} (h : Bv p q t = 1) : Bv p q (t + q) = 1 := by
  obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h
  rcases Nat.lt_or_ge (j + 1) p with hj1 | hj1
  · exact Bv_eq_one_iff.2 ⟨j + 1, hj1, by rw [add_mul, one_mul]; omega, by
      rw [show t + q - (j + 1) * q = t - j * q by rw [add_mul, one_mul]; omega]; exact hd⟩
  · have hjp : j + 1 = p := by omega
    refine Bv_eq_one_iff.2 ⟨0, by omega, by simp, ?_⟩
    rw [zero_mul, Nat.sub_zero, show t + q = (t - j * q) + p * q by
      rw [← hjp, add_mul, one_mul]; omega]
    exact dvd_add hd (dvd_mul_right p q)

/-- The semigroup is closed under addition. -/
lemma Bv_add {t d : ℕ} (ht : Bv p q t = 1) (hd : Bv p q d = 1) : Bv p q (t + d) = 1 := by
  obtain ⟨j, hj, hjt, hdj⟩ := Bv_eq_one_iff.1 hd
  obtain ⟨k, hk⟩ := hdj
  have h1 : ∀ i, Bv p q (t + i * q) = 1 := by
    intro i; induction i with
    | zero => simpa using ht
    | succ i ih => rw [add_mul, one_mul, ← add_assoc]; exact Bv_add_q ih
  have h2 : ∀ i u, Bv p q u = 1 → Bv p q (u + p * i) = 1 := by
    intro i; induction i with
    | zero => intro u hu; simpa using hu
    | succ i ih => intro u hu; rw [mul_add, mul_one, ← add_assoc]; exact Bv_add_p (ih u hu)
  rw [show t + d = t + j * q + p * k by omega]
  exact h2 k _ (h1 j)

lemma Bz_nonneg (y : ℤ) : 0 ≤ Bz p q y := by rcases Bz_cases (p := p) (q := q) y with h | h <;> omega
lemma Bz_le_one (y : ℤ) : Bz p q y ≤ 1 := by rcases Bz_cases (p := p) (q := q) y with h | h <;> omega
lemma Bv_nonneg (t : ℕ) : 0 ≤ Bv p q t := by rcases Bv_cases (p := p) (q := q) t with h | h <;> omega
lemma Bv_le_one (t : ℕ) : Bv p q t ≤ 1 := by rcases Bv_cases (p := p) (q := q) t with h | h <;> omega

/-- `B(y - d) ≤ B(y)` when `d` is in the semigroup. -/
lemma Bz_sub_le {y : ℤ} {d : ℕ} (hd : Bv p q d = 1) : Bz p q (y - d) ≤ Bz p q y := by
  unfold Bz
  split_ifs with h1 h2
  · exact le_refl _
  · exact Bv_nonneg _
  · omega
  · rcases Bv_cases (p := p) (q := q) (y - d).toNat with h | h
    · rw [h]; exact Bv_nonneg _
    · have := Bv_add h hd
      rw [show (y - d).toNat + d = y.toNat by omega] at this
      rw [h, this]

lemma Bv_mul_p (k : ℕ) (hp : 0 < p) : Bv p q (p * k) = 1 :=
  Bv_eq_one_iff.2 ⟨0, hp, by simp, by simp⟩

lemma Bv_mul_q {k : ℕ} (hk : k < p) : Bv p q (k * q) = 1 :=
  Bv_eq_one_iff.2 ⟨k, hk, le_refl _, by simp⟩

lemma Bz_neg {y : ℤ} (hy : y < 0) : Bz p q y = 0 := by simp [Bz, hy]

lemma Bz_natCast (t : ℕ) : Bz p q t = Bv p q t := by
  simp [Bz]

/-- `B(y) - B(y - q) = 1` only for `p ∣ y`. -/
lemma dvd_of_Bz_sub_q {y : ℤ} (h : Bz p q y - Bz p q (y - q) = 1) : (p : ℤ) ∣ y := by
  have hy : 0 ≤ y := by
    by_contra hy; rw [Bz_neg (by omega), Bz_neg (by omega)] at h; omega
  have h1 : Bz p q y = 1 := by
    have := Bz_nonneg (p := p) (q := q) (y - q); have := Bz_le_one (p := p) (q := q) y; omega
  have h2 : Bz p q (y - q) = 0 := by
    have := Bz_nonneg (p := p) (q := q) (y - q); have := Bz_le_one (p := p) (q := q) y; omega
  rw [show y = (y.toNat : ℤ) by omega, Bz_natCast] at h1
  obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h1
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    rw [show y = (y.toNat : ℤ) by omega]
    exact Int.natCast_dvd_natCast.2 (by simpa using hd)
  · exfalso
    have hq : (j - 1) * q + q = j * q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj0]
    have : Bv p q (y.toNat - q) = 1 :=
      Bv_eq_one_iff.2 ⟨j - 1, by omega, by omega, by
        rw [show y.toNat - q - (j - 1) * q = y.toNat - j * q by omega]; exact hd⟩
    rw [show y - q = ((y.toNat - q : ℕ) : ℤ) by omega, Bz_natCast, this] at h2
    omega

/-- **Explicit `B` for `q ≡ -1 (mod p)`.** If `q + 1 = A p`, `r < p` and `y + r = p K`, then
`B(y) = [A r ≤ K]`. -/
lemma Bv_explicit (hp : 0 < p) {A r K y : ℕ} (hA : q + 1 = A * p) (hr : r < p)
    (hy : y + r = p * K) : Bv p q y = if A * r ≤ K then 1 else 0 := by
  have hrq : r * q + r = p * (A * r) := by
    calc r * q + r = r * (q + 1) := by ring
      _ = p * (A * r) := by rw [hA]; ring
  split_ifs with hAK
  · refine Bv_eq_one_iff.2 ⟨r, hr, ?_, ?_⟩
    · have : p * (A * r) ≤ p * K := Nat.mul_le_mul_left p hAK
      omega
    · refine ⟨K - A * r, ?_⟩
      rw [Nat.mul_sub]; omega
  · classical
    rcases Bv_cases (p := p) (q := q) y with h | h
    · exact h
    exfalso
    obtain ⟨j, hj, hjt, ⟨t, ht⟩⟩ := Bv_eq_one_iff.1 h
    have hjq : j * q + j = p * (A * j) := by
      calc j * q + j = j * (q + 1) := by ring
        _ = p * (A * j) := by rw [hA]; ring
    -- `y - j q = p t`, so `p (K - A j - t) = r - j` up to sign; hence `r = j`
    have hz : (p : ℤ) * (K - A * j - t) = r - j := by
      have e1 : (y : ℤ) + r = p * K := by exact_mod_cast hy
      have e2 : (y : ℤ) - j * q = p * t := by
        have h' := congrArg (fun x : ℕ => (x : ℤ)) ht
        push_cast [Nat.cast_sub hjt] at h'; linarith
      have e3 : (j : ℤ) * q + j = p * (A * j) := by exact_mod_cast hjq
      linear_combination -e1 + e2 + e3
    have hrj : r = j := by
      rcases lt_trichotomy (K - A * j - t : ℤ) 0 with hneg | hzero | hpos
      · have : (p : ℤ) * (K - A * j - t) ≤ -p := by nlinarith
        omega
      · rw [hzero, mul_zero] at hz; omega
      · have : (p : ℤ) ≤ p * (K - A * j - t) := by nlinarith
        omega
    subst hrj
    apply hAK
    have : p * (A * r) ≤ p * K := by omega
    exact Nat.le_of_mul_le_mul_left this hp

/-- **`B` in the window `(L - p, L]`** for `q + 1 = A p` and `L = j q + κ p + lm`
(`κ p + lm < q`, `lm < p`): `B(L - t) = [lm ≤ t + j ≤ lm + j, t ≤ lm] ∨ [lm + p ≤ t + j]`. -/
lemma Bz_window (hp : 0 < p) {A L j κ lm t : ℕ} (hA : q + 1 = A * p) (hpq : p < q)
    (hL : L = j * q + κ * p + lm) (hj : j + 2 ≤ p) (hlm : lm < p) (hℓ : κ * p + lm < q) (ht : t < p) :
    Bz p q ((L : ℤ) - t) = if (lm ≤ t + j ∧ t ≤ lm) ∨ lm + p ≤ t + j then 1 else 0 := by
  have hjq : j * q + j = p * (A * j) := by
    calc j * q + j = j * (q + 1) := by ring
      _ = p * (A * j) := by rw [hA]; ring
  have hκp : κ * p = p * κ := mul_comm _ _
  -- `κ < A`, and `κ + 1 = A` forces `lm ≤ p - 2`
  have hκA : κ * p + lm + 2 ≤ A * p := by omega
  have hκ : κ < A := by
    by_contra h
    have : A * p ≤ κ * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hκ2 : κ + 1 = A → lm + 2 ≤ p := by
    intro h; rw [← h, add_mul, one_mul] at hκA; omega
  by_cases hneg : (L : ℤ) - t < 0
  · rw [Bz_neg hneg, if_neg]
    have hj0 : j = 0 := by
      by_contra h
      have : q ≤ j * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    have hκ0 : κ = 0 := by
      by_contra h
      have : p ≤ κ * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    subst hj0 hκ0
    simp at hL
    omega
  rw [show (L : ℤ) - t = ((L - t : ℕ) : ℤ) by omega, Bz_natCast]
  rcases Nat.lt_or_ge (t + j) lm with h1 | h1
  · -- `u = lm - t - j > 0`: `r = p - u`, `K = A j + κ + 1`
    have hlt : ¬ A * (p - (lm - t - j)) ≤ A * j + κ + 1 := by
      rcases Nat.lt_or_ge (1 + j) (p - (lm - t - j)) with h2 | h2
      · have : A * (2 + j) ≤ A * (p - (lm - t - j)) := Nat.mul_le_mul_left A (by omega)
        rw [mul_add] at this
        omega
      · have he : p - (lm - t - j) = 1 + j := by omega
        rw [he, mul_add, mul_one]
        rcases Nat.lt_or_ge (κ + 1) A with h3 | h3
        · omega
        · have := hκ2 (by omega); omega
    rw [Bv_explicit hp (r := p - (lm - t - j)) (K := A * j + κ + 1) hA (by omega)
      (by rw [mul_add, mul_add, mul_one]; omega), if_neg hlt, if_neg (by omega)]
  rcases Nat.lt_or_ge (t + j) (lm + p) with h2 | h2
  · -- `r = t + j - lm`, `K = A j + κ`
    rw [Bv_explicit hp (r := t + j - lm) (K := A * j + κ) hA (by omega)
      (by rw [mul_add]; omega)]
    by_cases htlm : t ≤ lm
    · rw [if_pos (by
          have : A * (t + j - lm) ≤ A * j := Nat.mul_le_mul_left A (by omega)
          omega), if_pos (Or.inl ⟨h1, htlm⟩)]
    · rw [if_neg (by
          have : A * (j + 1) ≤ A * (t + j - lm) := Nat.mul_le_mul_left A (by omega)
          rw [mul_add, mul_one] at this
          omega), if_neg (by omega)]
  · -- `r = t + j - lm - p`, `K = A j + κ - 1`
    have hj1 : 1 ≤ j := by omega
    have hAj : A ≤ A * j := Nat.le_mul_of_pos_right A hj1
    have hA1 : 1 ≤ A := by omega
    rw [Bv_explicit hp (r := t + j - lm - p) (K := A * j + κ - 1) hA (by omega)
      (by
        have : p * (A * j + κ - 1) = p * (A * j) + p * κ - p := by
          rw [Nat.mul_sub, mul_add, mul_one]
        rw [this]
        have : p ≤ p * (A * j) := Nat.le_mul_of_pos_right p (by nlinarith)
        omega), if_pos, if_pos (Or.inr h2)]
    have := Nat.mul_le_mul_left A (show t + j - lm - p + 1 ≤ j by omega)
    rw [mul_add, mul_one] at this
    omega

/-- `E_L(a) = B(L) - B(a - p)` on `(L, L + p]`, `0` elsewhere. -/
noncomputable def Ez (p q L : ℕ) (a : ℤ) : ℤ :=
  if (L : ℤ) < a ∧ a ≤ L + p then Bv p q L - Bz p q (a - p) else 0

/-- The signed indicator of `[s₂, s₁)` (or minus that of `[s₁, s₂)`). -/
def Iv (s1 s2 a : ℤ) : ℤ :=
  (if s2 ≤ a ∧ a < s1 then 1 else 0) - (if s1 ≤ a ∧ a < s2 then 1 else 0)

/-- **`E_L` is one signed interval** for `q ≡ -1 (mod p)`: `s₁ = L + p - λ`, `s₂ = L + 1 + e`,
`e = (j - λ) mod p`. -/
lemma Ez_eq (hp : 0 < p) {A L j κ lm e : ℕ} (hA : q + 1 = A * p) (hpq : p < q)
    (hL : L = j * q + κ * p + lm) (hj : j + 2 ≤ p) (hlm : lm < p) (hℓ : κ * p + lm < q)
    (he : (lm ≤ j ∧ e + lm = j) ∨ (j < lm ∧ e + lm = j + p)) (a : ℤ) :
    Ez p q L a = Iv ((L : ℤ) + p - lm) ((L : ℤ) + 1 + e) a := by
  unfold Ez Iv
  by_cases ha : (L : ℤ) < a ∧ a ≤ L + p
  · rw [if_pos ha]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, a = (L : ℤ) + p - t := ⟨(L + p - a).toNat, by omega⟩
    have htp : t < p := by omega
    have hBL := Bz_window hp hA hpq hL hj hlm hℓ (show 0 < p from hp)
    rw [Nat.cast_zero, sub_zero, Bz_natCast] at hBL
    rw [hBL, show a - p = (L : ℤ) - t by omega, Bz_window hp hA hpq hL hj hlm hℓ htp]
    split_ifs <;> omega
  · rw [if_neg ha]
    split_ifs <;> omega

/-- `B(a) - B(a - p) = [q ∣ a]` for `a < pq`. -/
lemma diffB_gen (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {a : ℕ} (ha : a < p * q) :
    Bv p q a - (if p ≤ a then Bv p q (a - p) else 0) = if q ∣ a then 1 else 0 := by
  have hne : p ≠ q := by omega
  rcases Nat.lt_or_ge a p with hap | hap
  · rw [if_neg (by omega), sub_zero, B_lt_q hp (by omega)]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [if_neg (fun h => by have := Nat.le_of_dvd (by omega) h; omega),
        if_neg (fun h => by have := Nat.le_of_dvd (by omega) h; omega)]
  rw [if_pos hap]
  by_cases hqa : q ∣ a
  · obtain ⟨k, rfl⟩ := hqa
    rw [mul_comm q k] at ha hap ⊢
    have hk : k < p := by
      by_contra h
      have : p * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
      omega
    rw [if_pos (dvd_mul_left q k), Bv_mul_q hk,
      Bv_zero_of_eq hp hq hne (k0 := k) (K := 1) (M := 0) hk (by have := hp.pos; omega)
        (by have := hp.pos; omega)]
    norm_num
  · rw [if_neg hqa]
    rcases Bv_cases (p := p) (q := q) (a - p) with h | h
    · rcases Bv_cases (p := p) (q := q) a with h' | h'
      · rw [h, h']; norm_num
      · exfalso
        obtain ⟨j, hj, hjt, hd⟩ := Bv_eq_one_iff.1 h'
        have hpos : 0 < a - j * q := by
          by_contra h0
          exact hqa ⟨j, by rw [mul_comm]; omega⟩
        have := Nat.le_of_dvd hpos hd
        have h1 : Bv p q (a - p) = 1 := Bv_eq_one_iff.2 ⟨j, hj, by omega, by
          rw [show a - p - j * q = a - j * q - p by omega]; exact Nat.dvd_sub hd (dvd_refl p)⟩
        omega
    · have := Bv_add_p h
      rw [Nat.sub_add_cancel hap] at this
      rw [h, this]; norm_num

/-- `S_L(a) = [a ≤ L, q ∣ a] + E_L(a)` for `a < pq`. -/
lemma Sv_eq (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {L a : ℕ} (ha : a < p * q) :
    Sv p q L a = (if a ≤ L ∧ q ∣ a then 1 else 0) + Ez p q L a := by
  unfold Sv Ez
  have hd := diffB_gen hp hq hpq ha
  by_cases haL : a ≤ L
  · have h2 : ¬ ((L : ℤ) < a ∧ (a : ℤ) ≤ L + p) := by omega
    rw [min_eq_left haL, if_neg h2, add_zero]
    by_cases hpa : p ≤ a
    · rw [if_pos hpa, min_eq_left (show a - p ≤ L by omega)]
      rw [if_pos hpa] at hd; rw [hd]
      by_cases hqa : q ∣ a <;> simp [hqa, haL]
    · rw [if_neg hpa]; rw [if_neg hpa] at hd; rw [hd]
      by_cases hqa : q ∣ a <;> simp [hqa, haL]
  · have h3 : ¬ (a ≤ L ∧ q ∣ a) := fun h => haL h.1
    rw [min_eq_right (by omega), if_neg h3, zero_add]
    by_cases haLp : a ≤ L + p
    · have h4 : (L : ℤ) < a ∧ (a : ℤ) ≤ L + p := ⟨by omega, by omega⟩
      rw [if_pos h4]
      by_cases hpa : p ≤ a
      · rw [if_pos hpa, min_eq_left (show a - p ≤ L by omega),
          show (a : ℤ) - p = ((a - p : ℕ) : ℤ) by omega, Bz_natCast]
      · rw [if_neg hpa, Bz_neg (by omega)]
    · have h4 : ¬ ((L : ℤ) < a ∧ (a : ℤ) ≤ L + p) := by omega
      rw [if_neg h4, if_pos (show p ≤ a by omega), min_eq_right (show L ≤ a - p by omega),
        sub_self]

/-- `T_L(y)`: `P_L` read at `y`, for `q ≡ -1` or not. -/
noncomputable def Tz (p q L : ℕ) (y : ℤ) : ℤ :=
  -(if y = 0 then 1 else 0) + (if y = ((L / q + 1) * q : ℕ) then 1 else 0)
    + Ez p q L (y - q) - Ez p q L y

/-- **`P_L` in closed form**: `P_L(y) = -[y = 0] + [y = m] + E_L(y - q) - E_L(y)`,
`m = (⌊L/q⌋ + 1) q`. -/
lemma prefix_T (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {L : ℕ} (hL : L + p + q ≤ p * q)
    (x : ZMod (p * q)) :
    ∑ e ∈ range (L + 1), (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q) (x - (e : ZMod (p * q)))
      = Tz p q L x.val := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hx := ZMod.val_lt x
  have h := prefix_P hp hq hpq hL hx
  rw [ZMod.natCast_zmod_val] at h
  rw [h, Tz]
  set y := x.val with hy
  have hdm := Nat.div_add_mod L q
  have hmL : L < (L / q + 1) * q := by
    rw [add_mul, one_mul]; have := Nat.mod_lt L hq.pos; nlinarith
  have hmL' : (L / q) * q ≤ L := Nat.div_mul_le_self L q
  by_cases hqy : q ≤ y
  · rw [if_pos hqy, Sv_eq hp hq hpq (by omega), Sv_eq hp hq hpq hx,
      Nat.cast_sub hqy]
    have hm : (if (y - q ≤ L ∧ q ∣ y - q) then (1 : ℤ) else 0)
        - (if y ≤ L ∧ q ∣ y then 1 else 0)
        = -(if (y : ℤ) = 0 then 1 else 0) + (if (y : ℤ) = ((L / q + 1) * q : ℕ) then 1 else 0) := by
      rw [if_neg (show ¬ ((y : ℤ) = 0) by omega)]
      by_cases hqd : q ∣ y
      · obtain ⟨k, hk⟩ := hqd
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; omega
          · exact h0
        have hdq : q ∣ y - q := ⟨k - 1, by rw [Nat.mul_sub, mul_one]; omega⟩
        simp only [hdq, and_true, show q ∣ y from ⟨k, hk⟩]
        have e1 : y - q = (k - 1) * q := by rw [Nat.sub_mul, one_mul, mul_comm]; omega
        have e2 : y = k * q := by rw [mul_comm]; exact hk
        rw [e1, e2]
        by_cases hkL : k * q ≤ L
        · have : (k - 1) * q ≤ L := le_trans (Nat.mul_le_mul_right q (by omega)) hkL
          rw [if_pos this, if_pos hkL, if_neg]
          · ring
          · intro hc
            have : k * q = (L / q + 1) * q := by exact_mod_cast hc
            omega
        · rw [if_neg hkL]
          by_cases hk1L : (k - 1) * q ≤ L
          · rw [if_pos hk1L, if_pos]
            · ring
            · -- `k - 1 = L / q`
              have hk' : k - 1 = L / q := by
                apply le_antisymm
                · exact (Nat.le_div_iff_mul_le hq.pos).2 hk1L
                · by_contra hc
                  have : k * q ≤ (L / q) * q := Nat.mul_le_mul_right q (by omega)
                  omega
              rw [show L / q + 1 = k by omega]
          · rw [if_neg hk1L, if_neg]
            · ring
            · intro hc
              have : k * q = (L / q + 1) * q := by exact_mod_cast hc
              have : (k - 1) * q = L / q * q := by
                rw [Nat.sub_mul, one_mul, this, add_mul, one_mul]; omega
              omega
      · have hdq : ¬ q ∣ y - q := fun h => hqd (by
          have := Nat.dvd_add h (dvd_refl q); rwa [Nat.sub_add_cancel hqy] at this)
        simp only [hdq, hqd, and_false, if_false]
        rw [if_neg]
        · ring
        · intro hc
          exact hqd ⟨L / q + 1, by rw [mul_comm]; exact_mod_cast hc⟩
    linear_combination hm
  · rw [if_neg hqy]
    have hS0 : Sv p q L (y + p * q - q) = 0 := by
      unfold Sv
      rw [min_eq_right (show L ≤ y + p * q - q by omega), if_pos (show p ≤ y + p * q - q by omega),
        min_eq_right (show L ≤ y + p * q - q - p by omega), sub_self]
    rw [hS0, Sv_eq hp hq hpq hx]
    have hE : Ez p q L ((y : ℤ) - q) = 0 := by
      unfold Ez; rw [if_neg (show ¬ ((L : ℤ) < (y : ℤ) - q ∧ (y : ℤ) - q ≤ L + p) by omega)]
    rw [hE]
    have hm : ¬ (y : ℤ) = ((L / q + 1) * q : ℕ) := by
      intro hc
      have : y = (L / q + 1) * q := by exact_mod_cast hc
      have : q ≤ (L / q + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos _)
      omega
    rw [if_neg hm]
    by_cases hy0 : y = 0
    · rw [hy0]; simp; ring
    · rw [if_neg (show ¬ (y ≤ L ∧ q ∣ y) from fun h => hy0 (Nat.eq_zero_of_dvd_of_lt h.2 (by omega))),
        if_neg (by exact_mod_cast hy0)]
      ring

lemma Tz_eq_zero (hp : 0 < p) (hq : 0 < q) {L : ℕ} {y : ℤ} (hy : y < 0 ∨ (L : ℤ) + p + q ≤ y) :
    Tz p q L y = 0 := by
  have h1 : (L / q) * q ≤ L := Nat.div_mul_le_self L q
  have h2 : q ≤ (L / q + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos _)
  have h3 : (L / q + 1) * q ≤ L + q := by rw [add_mul, one_mul]; omega
  have h2' : (q : ℤ) ≤ ((L / q + 1) * q : ℕ) := by exact_mod_cast h2
  have h3' : (((L / q + 1) * q : ℕ) : ℤ) ≤ L + q := by exact_mod_cast h3
  unfold Tz Ez
  rw [if_neg (show ¬ y = 0 by omega), if_neg (show ¬ y = ((L / q + 1) * q : ℕ) by omega),
    if_neg (show ¬ ((L : ℤ) < y ∧ y ≤ L + p) by omega)]
  split_ifs with h
  · rw [show y - q - p = (L : ℤ) by omega, Bz_natCast]; ring
  · ring

/-- `[u < i ≤ v] - [v < i ≤ u]`. -/
def Dv (u v i : ℤ) : ℤ := (if u < i ∧ i ≤ v then 1 else 0) - (if v < i ∧ i ≤ u then 1 else 0)

lemma sum_le (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {J : ℕ} (hJ : J < p * q) (v : ℤ) :
    ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i * (if (i : ℤ) ≤ v then 1 else 0)
      = Fz p q J v := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, Fz]
  by_cases hv : v < 0
  · rw [if_pos (by omega), Bz_neg hv, sum_eq_zero]
    intro i hi; simp only [mem_filter] at hi; omega
  by_cases hvJ : v ≤ J
  · rw [if_pos hvJ, show v = (v.toNat : ℤ) by omega, Bz_natCast]
    have : (range (J + 1)).filter (fun i : ℕ => (i : ℤ) ≤ (v.toNat : ℤ)) = range (v.toNat + 1) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, prefix_B hp hq hpq _ (by omega)]
  · rw [if_neg hvJ]
    have : (range (J + 1)).filter (fun i : ℕ => (i : ℤ) ≤ v) = range (J + 1) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, prefix_B hp hq hpq _ hJ]

/-- **Interval sums**: `Σ_{i ≤ J} b_i ([u < i ≤ v] - [v < i ≤ u]) = F_J(v) - F_J(u)`. -/
lemma sum_Dv (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {J : ℕ} (hJ : J < p * q) (u v : ℤ) :
    ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i * Dv u v i = Fz p q J v - Fz p q J u := by
  have : ∀ i : ℕ, Dv u v i = (if (i : ℤ) ≤ v then 1 else 0) - (if (i : ℤ) ≤ u then 1 else 0) := by
    intro i; unfold Dv; split_ifs <;> omega
  simp only [this, mul_sub, sum_sub_distrib]
  rw [sum_le hp hq hpq hJ, sum_le hp hq hpq hJ]

lemma ind_eq_Dv (x i u : ℤ) : (if x - i = u then (1 : ℤ) else 0) = Dv (x - u - 1) (x - u) i := by
  unfold Dv; split_ifs <;> omega

lemma Iv_eq_Dv (s1 s2 x i : ℤ) : Iv s1 s2 (x - i) = Dv (x - s1) (x - s2) i := by
  unfold Iv Dv; split_ifs <;> omega

/-- The rectangle sum `R_{J,L}(c)`. -/
noncomputable def Rect (p q J L : ℕ) (c : ZMod (p * q)) : ℤ :=
  ∑ i ∈ range (J + 1), ∑ e ∈ range (L + 1),
    (cyclotomic (p * q) ℤ).coeff i * (cyclotomic (p * q) ℤ).coeff e
      * Ψ (p * q) (c - (i : ZMod (p * q)) - (e : ZMod (p * q)))

lemma Rect_eq (J L : ℕ) (c : ZMod (p * q)) :
    Rect p q J L c = ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i
      * ∑ e ∈ range (L + 1), (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) ((c - (i : ZMod (p * q))) - (e : ZMod (p * q))) := by
  unfold Rect
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  ring

/-- **The expansion** of `R_{J,L}(c)` into eight values of `F_J`, when nothing wraps
(`min(J, g) + L < c + g`) and `E_L` is the signed interval of `[s₂, s₁)`. -/
theorem rect_expand (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {J L : ℕ} {s1 s2 : ℤ}
    (hL : L + 1 ≤ (p * q).totient) (hJ : J < p * q) (c : ZMod (p * q))
    (hw : min J (p * q).totient + L < c.val + (p * q).totient)
    (hE : ∀ a, Ez p q L a = Iv s1 s2 a) :
    Rect p q J L c
      = -Fz p q J (c.val : ℤ) + Fz p q J ((c.val : ℤ) - s2 - q) + Fz p q J ((c.val : ℤ) - 1)
        - Fz p q J ((c.val : ℤ) - s2) + Fz p q J ((c.val : ℤ) - s1)
        - Fz p q J ((c.val : ℤ) - ((L / q + 1) * q : ℕ) - 1)
        + Fz p q J ((c.val : ℤ) - ((L / q + 1) * q : ℕ)) - Fz p q J ((c.val : ℤ) - s1 - q) := by
  have hne : p ≠ q := by omega
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hg := totient_pq hp hq hne
  set g := (p * q).totient with hgdef
  set C : ℤ := (c.val : ℤ) with hC
  set m : ℕ := (L / q + 1) * q with hm
  have hcv := ZMod.val_lt c
  have hLn : L + p + q ≤ p * q := by omega
  -- each term becomes `b_i T_L(c - i)`
  have hterm : ∀ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i
      * ∑ e ∈ range (L + 1), (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) ((c - (i : ZMod (p * q))) - (e : ZMod (p * q)))
      = (cyclotomic (p * q) ℤ).coeff i * Tz p q L (C - i) := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [prefix_T hp hq hpq hLn]
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [cast_sub_val hcv (by omega)]
    split_ifs with hic
    · rw [hC, Nat.cast_sub hic]
    · by_cases hig : i ≤ g
      · rw [Tz_eq_zero hp.pos hq.pos (Or.inr (by omega)),
          Tz_eq_zero hp.pos hq.pos (Or.inl (by omega))]
      · rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic (p * q) ℤ)
          (by rw [natDegree_cyclotomic]; omega), zero_mul, zero_mul]
  -- `T_L(c - i)` as interval indicators in `i`
  have hT : ∀ i : ℕ, Tz p q L (C - i) = -Dv (C - 0 - 1) (C - 0) i + Dv (C - m - 1) (C - m) i
      + Dv (C - q - s1) (C - q - s2) i - Dv (C - s1) (C - s2) i := by
    intro i
    unfold Tz
    rw [hE, hE, show C - i - q = (C - q) - i by ring, ind_eq_Dv, ind_eq_Dv, Iv_eq_Dv, Iv_eq_Dv]
  rw [Rect_eq, sum_congr rfl hterm]
  simp only [hT, mul_add, mul_sub, mul_neg, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
    sum_Dv hp hq hne hJ, sub_zero, show C - q - s2 = C - s2 - q by ring,
    show C - q - s1 = C - s1 - q by ring]
  ring

set_option maxHeartbeats 4000000 in
/-- **The core lemma**, linear: eight `0/1` values with the semigroup relations. -/
theorem rect_core_aux (c J q p L M0 s1 s2 A3 A0 B1 B0 C2 C1 D3 D2 β : ℤ)
    (hA3 : 0 ≤ A3 ∧ A3 ≤ 1) (hA0 : 0 ≤ A0 ∧ A0 ≤ 1) (hB1 : 0 ≤ B1 ∧ B1 ≤ 1)
    (hB0 : 0 ≤ B0 ∧ B0 ≤ 1) (hC2 : 0 ≤ C2 ∧ C2 ≤ 1) (hC1 : 0 ≤ C1 ∧ C1 ≤ 1)
    (hD3 : 0 ≤ D3 ∧ D3 ≤ 1) (hD2 : 0 ≤ D2 ∧ D2 ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hp : 2 ≤ p) (hqp : p < q) (hM0 : 0 ≤ M0) (hML : M0 ≤ L) (hLm : L < M0 + q)
    (hs1 : L < s1) (hs1' : s1 ≤ L + p) (hs2 : L < s2) (hs2' : s2 ≤ L + p)
    (hk1 : p ≤ s1 - M0) (hk2 : s1 - M0 = q + 1 ∨ s1 - M0 ≤ q + 1 - p)
    (vA : A0 ≤ A3) (vB : B0 ≤ B1) (vC : C1 ≤ C2) (vD : D2 ≤ D3)
    (hz3 : D3 ≤ A3) (hz2 : D2 ≤ C2) (hz1 : C1 ≤ B1) (hz0 : A0 ≤ B0)
    (ident : -(A3 - D3) + (C2 - D2) + (B1 - C1) - (B0 - A0) = 0)
    (excl : ¬ (B0 - A0 = 1 ∧ C2 - D2 = 1))
    (tA3 : c = J → A3 = β) (tA0 : c - s2 - q = J → A0 = β) (tB1 : c - 1 = J → B1 = β)
    (tB0 : c - s2 = J → B0 = β) (tC2 : c - s1 = J → C2 = β) (tC1 : c - (M0 + q) - 1 = J → C1 = β)
    (tD3 : c - (M0 + q) = J → D3 = β) (tD2 : c - s1 - q = J → D2 = β)
    (coC : c - s1 = c - (M0 + q) - 1 → C2 = C1)
    (block : c - s2 ≤ J → J < c - s1 → β ≤ B1) :
    |(-(if c ≤ J then A3 else β) + (if c - s2 - q ≤ J then A0 else β)
      + (if c - 1 ≤ J then B1 else β) - (if c - s2 ≤ J then B0 else β)
      + (if c - s1 ≤ J then C2 else β) - (if c - (M0 + q) - 1 ≤ J then C1 else β)
      + (if c - (M0 + q) ≤ J then D3 else β) - (if c - s1 - q ≤ J then D2 else β))| ≤ 1 := by
  rw [abs_le]
  split_ifs <;> omega

/-- The core lemma for `F(y) = [y ≤ J] V(y) + [y > J] β`. -/
theorem rect_core (f V : ℤ → ℤ) (c J q p L M0 s1 s2 β : ℤ)
    (hf : ∀ y, f y = if y ≤ J then V y else β) (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hp : 2 ≤ p) (hqp : p < q) (hM0 : 0 ≤ M0) (hML : M0 ≤ L) (hLm : L < M0 + q)
    (hs1 : L < s1) (hs1' : s1 ≤ L + p) (hs2 : L < s2) (hs2' : s2 ≤ L + p)
    (hk1 : p ≤ s1 - M0) (hk2 : s1 - M0 = q + 1 ∨ s1 - M0 ≤ q + 1 - p)
    (vA : V (c - s2 - q) ≤ V c) (vB : V (c - s2) ≤ V (c - 1))
    (vC : V (c - (M0 + q) - 1) ≤ V (c - s1)) (vD : V (c - s1 - q) ≤ V (c - (M0 + q)))
    (hz3 : V (c - (M0 + q)) ≤ V c) (hz2 : V (c - s1 - q) ≤ V (c - s1))
    (hz1 : V (c - (M0 + q) - 1) ≤ V (c - 1)) (hz0 : V (c - s2 - q) ≤ V (c - s2))
    (ident : -(V c - V (c - (M0 + q))) + (V (c - s1) - V (c - s1 - q))
      + (V (c - 1) - V (c - (M0 + q) - 1)) - (V (c - s2) - V (c - s2 - q)) = 0)
    (excl : ¬ (V (c - s2) - V (c - s2 - q) = 1 ∧ V (c - s1) - V (c - s1 - q) = 1))
    (tie : ∀ y, y = J → V y = β)
    (block : c - s2 ≤ J → J < c - s1 → β ≤ V (c - 1)) :
    |-f c + f (c - s2 - q) + f (c - 1) - f (c - s2) + f (c - s1) - f (c - (M0 + q) - 1)
      + f (c - (M0 + q)) - f (c - s1 - q)| ≤ 1 := by
  simp only [hf]
  exact rect_core_aux c J q p L M0 s1 s2 _ _ _ _ _ _ _ _ β (hV _) (hV _) (hV _) (hV _) (hV _)
    (hV _) (hV _) (hV _) hβ hp hqp hM0 hML hLm hs1 hs1' hs2 hs2' hk1 hk2 vA vB vC vD hz3 hz2 hz1
    hz0 ident excl (tie _) (tie _) (tie _) (tie _) (tie _) (tie _) (tie _) (tie _)
    (fun h => by rw [h]) block

/-- `P_J = 0` for `J ≥ g`. -/
lemma prefix_full (hp : p.Prime) (hq : q.Prime) {J : ℕ} (hJ : (p * q).totient ≤ J)
    (x : ZMod (p * q)) :
    ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i * Ψ (p * q) (x - (i : ZMod (p * q))) = 0 := by
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  rw [← sum_range_add_sum_Ico _ (by omega : (p * q).totient + 1 ≤ J + 1), cyclic hn2 x, zero_add]
  refine sum_eq_zero fun i hi => ?_
  rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic (p * q) ℤ)
    (by rw [natDegree_cyclotomic]; exact (mem_Ico.1 hi).1), zero_mul]

lemma Rect_comm (J L : ℕ) (c : ZMod (p * q)) : Rect p q J L c = Rect p q L J c := by
  unfold Rect
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  rw [show c - (e : ZMod (p * q)) - (i : ZMod (p * q)) = c - (i : ZMod (p * q)) - (e : ZMod (p * q))
    by ring]
  ring

lemma Rect_full (hp : p.Prime) (hq : q.Prime) {J L : ℕ} (hL : (p * q).totient ≤ L)
    (c : ZMod (p * q)) : Rect p q J L c = 0 := by
  rw [Rect_eq]
  exact sum_eq_zero fun i _ => by rw [prefix_full hp hq hL, mul_zero]

/-- **The symmetry** `R_{J,L}(c) = -R_{g-1-J,g-1-L}(-c-(q+p-1))`. -/
lemma Rect_symm (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {J L : ℕ}
    (hJ : J + 1 ≤ (p * q).totient) (hL : L + 1 ≤ (p * q).totient) (c : ZMod (p * q)) :
    Rect p q J L c = -Rect p q ((p * q).totient - 1 - J) ((p * q).totient - 1 - L)
      (-c - ((q + p - 1 : ℕ) : ZMod (p * q))) := by
  set g := (p * q).totient with hg
  set K : ZMod (p * q) := ((q + p - 1 : ℕ) : ZMod (p * q)) with hK
  -- `R_{J,L}(c) = Σ_{i ≤ J} b_i P_{L'}(i - c)`
  have h1 : Rect p q J L c = ∑ i ∈ range (J + 1), ∑ e ∈ range (g - 1 - L + 1),
      (cyclotomic (p * q) ℤ).coeff i * (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) (-(c - (i : ZMod (p * q))) - (e : ZMod (p * q))) := by
    rw [Rect_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [prefix_symm hp hq hpq hL, show g - 1 - L + 1 = g - L by omega, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    ring
  -- reflect `ψ` and apply the symmetry to the sum over `i`
  have h2 : ∀ e : ℕ, ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i
      * Ψ (p * q) (-(c - (i : ZMod (p * q))) - (e : ZMod (p * q)))
      = -∑ i ∈ range (g - 1 - J + 1), (cyclotomic (p * q) ℤ).coeff i
          * Ψ (p * q) ((-c - K - (e : ZMod (p * q))) - (i : ZMod (p * q))) := by
    intro e
    have : ∀ i : ℕ, Ψ (p * q) (-(c - (i : ZMod (p * q))) - (e : ZMod (p * q)))
        = -Ψ (p * q) ((K + c + (e : ZMod (p * q))) - (i : ZMod (p * q))) := by
      intro i
      rw [Psi_antisymm hp hq hpq, ← hK]
      congr 2; ring
    simp only [this, mul_neg, sum_neg_distrib]
    rw [prefix_symm hp hq hpq hJ, show g - 1 - J + 1 = g - J by omega]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 2; ring
  rw [h1, sum_comm, Rect_comm]
  unfold Rect
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h2e := h2 e
  calc ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i * (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) (-(c - (i : ZMod (p * q))) - (e : ZMod (p * q)))
      = (cyclotomic (p * q) ℤ).coeff e * ∑ i ∈ range (J + 1), (cyclotomic (p * q) ℤ).coeff i
        * Ψ (p * q) (-(c - (i : ZMod (p * q))) - (e : ZMod (p * q))) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
    _ = _ := by
        rw [h2e, mul_neg, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        ring

lemma Fz_neg {J : ℕ} {y : ℤ} (hy : y < 0) : Fz p q J y = 0 := by
  unfold Fz; rw [if_pos (by omega), Bz_neg hy]

lemma Fz_bounds (J : ℕ) (y : ℤ) : 0 ≤ Fz p q J y ∧ Fz p q J y ≤ 1 := by
  unfold Fz; split_ifs
  · exact ⟨Bz_nonneg _, Bz_le_one _⟩
  · exact ⟨Bv_nonneg _, Bv_le_one _⟩

lemma not_dvd_small {p : ℕ} {x : ℤ} (h0 : x ≠ 0) (h1 : -(p : ℤ) < x) (h2 : x < p) :
    ¬ (p : ℤ) ∣ x := by
  rintro ⟨k, hk⟩
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (p : ℤ) * k ≤ -p := by nlinarith
    omega
  · subst hk0; simp at hk; exact h0 hk
  · have : (p : ℤ) ≤ p * k := by nlinarith
    omega

/-- **The rectangle lemma for `J + L < g`.** -/
theorem rect_le_one_lin (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {A : ℕ} (hA : q + 1 = A * p)
    {J L : ℕ} (hJL : J + L + 1 ≤ (p * q).totient) (c : ZMod (p * q)) :
    |Rect p q J L c| ≤ 1 := by
  have hne : p ≠ q := by omega
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hg := totient_pq hp hq hne
  have hp2 := hp.two_le
  have hcv := ZMod.val_lt c
  -- the data of `L`: `L = j q + κ p + λ`
  obtain ⟨j, hj⟩ : ∃ j, j = L / q := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = L % q := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ℓ / p := ⟨_, rfl⟩
  obtain ⟨lm, hlmdef⟩ : ∃ lm, lm = ℓ % p := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod L q
  have h2 := Nat.div_add_mod ℓ p
  rw [← hj, ← hℓdef] at h1; rw [← hκ, ← hlmdef] at h2
  have hL : L = j * q + κ * p + lm := by rw [mul_comm j q, mul_comm κ p]; omega
  have hℓq : ℓ < q := by rw [hℓdef]; exact Nat.mod_lt L hq.pos
  have hlm : lm < p := by rw [hlmdef]; exact Nat.mod_lt ℓ hp.pos
  have hℓ : κ * p + lm < q := by rw [mul_comm κ p]; omega
  have hj2 : j + 2 ≤ p := by
    have h1 : (j + 1) * q < p * q := by rw [add_mul, one_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hjq : j * q + j = p * (A * j) := by
    calc j * q + j = j * (q + 1) := by ring
      _ = p * (A * j) := by rw [hA]; ring
  have hκA : κ * p + lm + 2 ≤ A * p := by omega
  have hκlt : κ < A := by
    by_contra h
    have : A * p ≤ κ * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨e, he⟩ : ∃ e : ℕ, (lm ≤ j ∧ e + lm = j) ∨ (j < lm ∧ e + lm = j + p) := by
    by_cases h : lm ≤ j
    · exact ⟨j - lm, Or.inl ⟨h, by omega⟩⟩
    · exact ⟨j + p - lm, Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨N, hN, hNj⟩ : ∃ N : ℕ, L + e = p * N ∧ A * j ≤ N := by
    have hpk : p * κ = κ * p := mul_comm _ _
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A * j + κ, by rw [mul_add]; omega, by omega⟩
    · exact ⟨A * j + κ + 1, by rw [mul_add, mul_add, mul_one]; omega, by omega⟩
  have hE := Ez_eq hp.pos hA hpq hL hj2 hlm hℓ he
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℤ, s1 = (L : ℤ) + p - lm := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℤ, s2 = (L : ℤ) + 1 + e := ⟨_, rfl⟩
  rw [← hs1, ← hs2] at hE
  have hJn : J < p * q := by omega
  have hw : min J (p * q).totient + L < c.val + (p * q).totient := by
    have := min_le_left J (p * q).totient; omega
  rw [rect_expand hp hq hpq (by omega) hJn c hw hE, ← hj]
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℤ, M0 = ((j * q : ℕ) : ℤ) := ⟨_, rfl⟩
  have hm : (((j + 1) * q : ℕ) : ℤ) = M0 + q := by rw [hM0]; push_cast; ring
  rw [hm]
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = (c.val : ℤ) := ⟨_, rfl⟩
  rw [← hC]
  -- integer forms of the data
  obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, kp = ((κ * p : ℕ) : ℤ) := ⟨_, rfl⟩
  have hLz : (L : ℤ) = M0 + kp + lm := by rw [hM0, hkp]; exact_mod_cast hL
  have hkp0 : 0 ≤ kp := by rw [hkp]; positivity
  have hAz : (q : ℤ) + 1 = ((A * p : ℕ) : ℤ) := by exact_mod_cast hA
  have hκAz : kp + lm + 2 ≤ ((A * p : ℕ) : ℤ) := by rw [hkp]; exact_mod_cast hκA
  have hℓz : kp + lm < q := by rw [hkp]; exact_mod_cast hℓ
  have hCv : C < p * q := by rw [hC]; exact_mod_cast hcv
  -- `s₁ - M₀ = (κ + 1) p`, which is `q + 1` or at most `q + 1 - p`
  have hk2 : s1 - M0 = q + 1 ∨ s1 - M0 ≤ q + 1 - p := by
    rcases Nat.lt_or_ge (κ + 1) A with h | h
    · right
      have : κ * p + p + p ≤ A * p := by
        have := Nat.mul_le_mul_right p (show κ + 2 ≤ A by omega)
        rw [add_mul] at this; omega
      have hz : (((κ * p : ℕ) : ℤ) + p + p) ≤ ((A * p : ℕ) : ℤ) := by exact_mod_cast this
      rw [← hkp] at hz
      omega
    · left
      have hκA' : κ + 1 = A := by omega
      have : κ * p + p = A * p := by rw [← hκA', add_mul, one_mul]
      have hz : ((κ * p : ℕ) : ℤ) + p = ((A * p : ℕ) : ℤ) := by exact_mod_cast this
      rw [← hkp] at hz
      omega
  by_cases hcL : C ≤ L
  · -- only `c` and `c - 1` are not negative
    have hm0 : (L : ℤ) < M0 + q := by rw [hLz]; omega
    rw [Fz_neg (by omega : C - s2 - q < 0), Fz_neg (by omega : C - s2 < 0),
      Fz_neg (by omega : C - s1 < 0), Fz_neg (by omega : C - (M0 + q) - 1 < 0),
      Fz_neg (by omega : C - (M0 + q) < 0), Fz_neg (by omega : C - s1 - q < 0)]
    have h1 := Fz_bounds (p := p) (q := q) J C
    have h2 := Fz_bounds (p := p) (q := q) J (C - 1)
    rw [abs_le]; constructor <;> linarith
  rw [not_le] at hcL
  have hm0 : (L : ℤ) < M0 + q := by omega
  -- the semigroup steps between the eight points
  have step : ∀ (y : ℤ) (d : ℕ), Bv p q d = 1 → ∀ x : ℤ, x = y - d → Bz p q x ≤ Bz p q y := by
    intro y d hd x hx; rw [hx]; exact Bz_sub_le hd
  have hNz : (L : ℤ) + e = ((p * N : ℕ) : ℤ) := by exact_mod_cast hN
  have hjq1 : ((j + 1) * q : ℕ) = (M0 + q : ℤ) := hm
  have hBq : Bv p q (1 * q) = 1 := Bv_mul_q (by omega)
  have hBm : Bv p q ((j + 1) * q) = 1 := Bv_mul_q (by omega)
  -- `p N + A p = s₂ + q`, `A p - (κ + 1) p = M₀ + q + 1 - s₁`
  have hAkp : (((A - (κ + 1)) * p : ℕ) : ℤ) = M0 + q + 1 - s1 := by
    have : (A - (κ + 1)) * p + (κ * p + p) = A * p := by
      rw [show κ * p + p = (κ + 1) * p by ring, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hz : ((((A - (κ + 1)) * p : ℕ) : ℤ)) + (((κ * p : ℕ) : ℤ) + p) = ((A * p : ℕ) : ℤ) := by
      exact_mod_cast this
    rw [← hkp] at hz; omega
  have hk1p : (((κ + 1) * p : ℕ) : ℤ) = s1 - M0 := by
    rw [add_mul, one_mul]; rw [Nat.cast_add, ← hkp]; omega
  have hNA : ((p * (N + A) : ℕ) : ℤ) = s2 + q := by
    rw [mul_add]; push_cast; rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm p A]; omega
  -- `ident`: the expansion with `J = pq - 1` and `R_{pq-1,L} = 0`
  have hident := rect_expand hp hq hpq (J := p * q - 1) (by omega) (by omega) c
    (by have := min_le_right (p * q - 1) (p * q).totient; omega) hE
  have h0 : Rect p q (p * q - 1) L c = 0 := by
    rw [Rect_comm]; exact Rect_full hp hq (by omega) c
  rw [h0, ← hj, hm, ← hC] at hident
  have hFB : ∀ y : ℤ, y ≤ C → Fz p q (p * q - 1) y = Bz p q y := by
    intro y hy; unfold Fz; rw [if_pos (by omega)]
  rw [hFB _ le_rfl, hFB _ (by omega), hFB _ (by omega), hFB _ (by omega), hFB _ (by omega),
    hFB _ (by omega), hFB _ (by omega), hFB _ (by omega)] at hident
  refine rect_core (Fz p q J) (Bz p q) C J q p L M0 s1 s2 (Bv p q J) (fun y => rfl)
    (fun y => ⟨Bz_nonneg y, Bz_le_one y⟩) ⟨Bv_nonneg J, Bv_le_one J⟩ (by omega) (by omega)
    (by rw [hM0]; positivity) (by omega) hm0 (by omega) (by omega) (by omega) (by omega)
    (by omega) hk2
    (step C _ (Bv_mul_p (N + A) hp.pos) _ (by omega))
    (step (C - 1) _ (Bv_mul_p N hp.pos) _ (by omega))
    (step (C - s1) _ (Bv_mul_p (A - (κ + 1)) hp.pos |> fun h => by rwa [mul_comm] at h) _
      (by omega))
    (step (C - (M0 + q)) _ (Bv_mul_p (κ + 1) hp.pos |> fun h => by rwa [mul_comm] at h) _
      (by omega))
    (step C _ hBm _ (by omega)) (step (C - s1) _ hBq _ (by push_cast; omega))
    (step (C - 1) _ hBm _ (by omega)) (step (C - s2) _ hBq _ (by push_cast; omega))
    (by linarith) ?_ ?_ ?_
  · -- `excl`: both differences force `p ∣ c - s₂` and `p ∣ c - s₁`
    rintro ⟨h1, h2⟩
    have d1 := dvd_of_Bz_sub_q h1
    have d2 := dvd_of_Bz_sub_q h2
    have := dvd_sub d2 d1
    rw [show C - s1 - (C - s2) = s2 - s1 by ring] at this
    refine not_dvd_small ?_ ?_ ?_ this <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro y hy; rw [hy, Bz_natCast]
  · -- `block`: `c - 1 - J` is in the semigroup
    intro hJ1 hJ2
    rcases Bv_cases (p := p) (q := q) J with h | h
    · rw [h]; exact Bz_nonneg _
    · have hlj : j < lm := by rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      have he' : e + lm = j + p := by rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = C - 1 - J := ⟨(C - 1 - J).toNat, by omega⟩
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = s2 - 1 - d := ⟨(s2 - 1 - d).toNat, by omega⟩
      have hij : i ≤ j := by omega
      have hdi : d + i = p * N := by
        have : (d : ℤ) + i = ((p * N : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hBd : Bv p q d = 1 := by
        rw [Bv_explicit hp.pos hA (by omega) hdi, if_pos]
        exact le_trans (Nat.mul_le_mul_left A hij) hNj
      have := Bv_add h hBd
      rw [show C - 1 = ((J + d : ℕ) : ℤ) by push_cast; omega, Bz_natCast, this, h]

/-- **The rectangle lemma (§4A.5, the "if" direction).** If `q ≡ -1 (mod p)`, then
`|R_{J,L}(c)| = |Σ_{i ≤ J} Σ_{e ≤ L} a_pq(i) a_pq(e) ψ_pq(c - i - e)| ≤ 1` for all `J`, `L`, `c`. -/
theorem rect_le_one (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1)
    (J L : ℕ) (c : ZMod (p * q)) : |Rect p q J L c| ≤ 1 := by
  have hA : q + 1 = (q / p + 1) * p := by
    have := Nat.div_add_mod q p
    have := hp.pos
    rw [add_mul, one_mul, mul_comm]; omega
  by_cases hL : (p * q).totient ≤ L
  · rw [Rect_full hp hq hL]; simp
  by_cases hJ : (p * q).totient ≤ J
  · rw [Rect_comm, Rect_full hp hq hJ]; simp
  by_cases hJL : J + L + 1 ≤ (p * q).totient
  · exact rect_le_one_lin hp hq hpq hA hJL c
  · rw [Rect_symm hp hq hpq (by omega) (by omega), abs_neg]
    exact rect_le_one_lin hp hq hpq hA (by omega) _

end Quinary.Window
