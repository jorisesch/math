import Math.NumberTheory.Cyclotomic.Quinary.SmallFourPairs

/-!
# A monotonicity inequality at degree `p r`

Put `Λ(z) = λ(z)` for `z > 0` and `Λ(0) = 0` (`Lam`). If a center `c₀ = α₀ r + β₀ s` has
remaining degree `x = p r - c₀ ≥ r + g` and every other center is farther than `g` from `c₀`,
then

  `∑_{d=1}^{g} (1 + U_{x-d}(p r)) = Λ(x) - Λ(x - r) - Λ(x - s) + Λ(x - r - s)`,

so with flat prefixes the right side is nonnegative (`mono`). `mono_at` gives the centers at
which this applies.
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

variable {p q r s : ℕ}

/-! ### The centers are distinct -/

lemma rs_indep (B : Base p q r s) {a b a' b' : ℕ} (ha : a ≤ p) (ha' : a' ≤ p)
    (h : a * r + b * s = a' * r + b' * s) : a = a' ∧ b = b' := by
  have hps : p < s := by have := B.pq; have := B.qr; have := B.rs; omega
  have key : ∀ a b a' b' : ℕ, a ≤ a' → a' ≤ p → a * r + b * s = a' * r + b' * s →
      a = a' ∧ b = b' := by
    intro a b a' b' hle ha' h
    have e1 : (a' - a) * r = a' * r - a * r := Nat.sub_mul a' a r
    have h1 : a * r ≤ a' * r := Nat.mul_le_mul_right r hle
    have e2 : (b - b') * s = b * s - b' * s := Nat.sub_mul b b' s
    have h3 : s ∣ (a' - a) * r := by
      rw [show (a' - a) * r = (b - b') * s by omega]
      exact Dvd.intro_left _ rfl
    have hcop : Nat.Coprime s r := (Nat.coprime_primes B.hs B.hr).2 (by have := B.rs; omega)
    have h5 : a' - a = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right h3) (by omega)
    rw [h5, zero_mul] at e1
    exact ⟨by omega, Nat.eq_of_mul_eq_mul_right B.hs.pos (by omega)⟩
  rcases Nat.le_total a a' with hle | hle
  · exact key a b a' b' hle ha' h
  · obtain ⟨h1, h2⟩ := key a' b' a b hle ha h.symm
    exact ⟨h1.symm, h2.symm⟩

/-! ### The function `Λ` -/

/-- `Λ(z) = λ(z)` for `z > 0`, and `Λ(0) = 0`. -/
def Lam (p q z : ℕ) : ℤ := if z = 0 then 0 else lam p q z

lemma Lam_zero (p q : ℕ) : Lam p q 0 = 0 := by rw [Lam, if_pos rfl]

lemma sum_Wt' (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (z : ℕ) :
    ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), Wt p q z d = Lam p q z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [Lam_zero]
    refine sum_eq_zero fun d hd => ?_
    rw [mem_Ico] at hd
    exact Wt_of_lt (by omega)
  · rw [Lam, if_neg (by omega), sum_Wt hp hq hpq hz]

lemma Lam_unit {z : ℕ} (hpz : ¬ p ∣ z) (hqz : ¬ q ∣ z) : Lam p q z = -1 := by
  rw [Lam, if_neg (fun h : z = 0 => hpz (h ▸ dvd_zero p)), lam_unit hpz hqz]

lemma Lam_p {z : ℕ} (hz : 0 < z) (hpz : p ∣ z) (hqz : ¬ q ∣ z) : Lam p q z = (p : ℤ) - 1 := by
  rw [Lam, if_neg (by omega), lam, if_pos hpz, if_neg hqz,
    if_neg (fun h => hqz (dvd_trans (Dvd.intro_left p rfl) h))]
  ring

lemma Lam_q {z : ℕ} (hz : 0 < z) (hpz : ¬ p ∣ z) (hqz : q ∣ z) : Lam p q z = (q : ℤ) - 1 := by
  rw [Lam, if_neg (by omega), lam, if_neg hpz, if_pos hqz,
    if_neg (fun h => hpz (dvd_trans (Dvd.intro q rfl) h))]
  ring

lemma Lam_pq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z : ℕ} (hz : 0 < z) (hpz : p ∣ z)
    (hqz : q ∣ z) : Lam p q z = (p : ℤ) + q - p * q - 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  rw [Lam, if_neg (by omega), lam, if_pos hpz, if_pos hqz,
    if_pos (hcop.mul_dvd_of_dvd_of_dvd hpz hqz)]
  push_cast
  ring

/-- `Λ ≤ q - 1`. -/
lemma Lam_le (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (z : ℕ) : Lam p q z ≤ (q : ℤ) - 1 := by
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (p : ℤ) < q := by exact_mod_cast hlt
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [Lam_zero]; linarith
  by_cases hpz : p ∣ z
  · by_cases hqz : q ∣ z
    · rw [Lam_pq hp hq hlt.ne hz hpz hqz]
      nlinarith
    · rw [Lam_p hz hpz hqz]; linarith
  · by_cases hqz : q ∣ z
    · rw [Lam_q hz hpz hqz]
    · rw [Lam_unit hpz hqz]; linarith

/-- `Λ ≥ -1` away from the positive multiples of `pq`. -/
lemma Lam_ge (hp : p.Prime) (hq : q.Prime) {z : ℕ} (h : z = 0 ∨ ¬ p ∣ z ∨ ¬ q ∣ z) :
    -1 ≤ Lam p q z := by
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [Lam_zero]; norm_num
  by_cases hpz : p ∣ z
  · by_cases hqz : q ∣ z
    · rcases h with h | h | h
      · omega
      · exact absurd hpz h
      · exact absurd hqz h
    · rw [Lam_p hz hpz hqz]; linarith
  · by_cases hqz : q ∣ z
    · rw [Lam_q hz hpz hqz]; linarith
    · rw [Lam_unit hpz hqz]

/-- `Λ ≤ 0` at `0` and at the integers prime to `pq`. -/
lemma Lam_le_zero {z : ℕ} (h : z = 0 ∨ (¬ p ∣ z ∧ ¬ q ∣ z)) : Lam p q z ≤ 0 := by
  rcases h with rfl | ⟨h1, h2⟩
  · rw [Lam_zero]
  · rw [Lam_unit h1 h2]; norm_num

/-! ### The prefix coefficients at degree `p r` -/

/-- At an isolated center with remaining degree `x ≥ r + g`, only that center and the center
`(p - 1) r` contribute to `U_{x-d}(p r)`. -/
theorem U_at_pr (B : Base p q r s) {α0 β0 x d : ℕ} (hα0 : α0 < p) (hβ0 : β0 < p)
    (hx : x + (α0 * r + β0 * s) = p * r) (hxr : r + (p - 1) * (q - 1) ≤ x) (hd1 : 1 ≤ d)
    (hdg : d ≤ (p - 1) * (q - 1))
    (hiso : ∀ α β, α < p → β < p → ¬ (α = α0 ∧ β = β0) →
      p * r < α * r + β * s ∨ α0 * r + β0 * s + (p - 1) * (q - 1) < α * r + β * s
        ∨ α * r + β * s + (p - 1) * (q - 1) < α0 * r + β0 * s) :
    U p q r s (x - d) (p * r) = T p q r s x d - 1 := by
  have hp3 := B.p3
  have hrs := B.rs
  have hr0 := B.hr.pos
  have e1 : (p - 1) * r = p * r - r := Nat.sub_one_mul p r
  have hrp : r ≤ p * r := Nat.le_mul_of_pos_left r B.hp.pos
  have hne : ¬ (p - 1 = α0 ∧ 0 = β0) := by
    rintro ⟨rfl, rfl⟩
    rw [zero_mul, add_zero] at hx
    omega
  rw [U, sum2_two _ hα0 hβ0 (by omega : p - 1 < p) (by omega : 0 < p) hne,
    if_pos (by omega : α0 * r + β0 * s ≤ p * r),
    if_pos (by rw [zero_mul, add_zero]; omega : (p - 1) * r + 0 * s ≤ p * r),
    show p * r - (α0 * r + β0 * s) = x by omega,
    show p * r - ((p - 1) * r + 0 * s) = r by rw [zero_mul, add_zero]; omega,
    G_mid (by omega : x - d < x), show x - (x - d) = d by omega, G,
    if_pos (by omega : r ≤ x - d), SmallFour.e, E3, if_neg (by omega : ¬ r = 0), if_pos rfl,
    if_neg (by omega : ¬ s ≤ r)]
  · ring
  · intro α β hα hβ n0 n1
    by_cases hc : α * r + β * s ≤ p * r
    · rw [if_pos hc]
      rcases hiso α β hα hβ n0 with h | h | h
      · omega
      · -- a later center: its remaining degree is below the prefix
        refine G_low (by omega) ?_ ?_ ?_ ?_
        · intro h0
          have := (rs_indep B hα.le le_rfl
            (by rw [zero_mul, add_zero]; omega : α * r + β * s = p * r + 0 * s)).1
          omega
        · intro h0
          obtain ⟨h1, h2⟩ := rs_indep B hα.le (by omega : p - 1 ≤ p)
            (by rw [zero_mul, add_zero]; omega : α * r + β * s = (p - 1) * r + 0 * s)
          exact n1 ⟨h1, h2⟩
        · intro h0
          have := (rs_indep B hα.le le_rfl
            (by rw [zero_mul, add_zero, add_one_mul]; omega :
              α * r + (β + 1) * s = p * r + 0 * s)).2
          omega
        · intro h0
          have := (rs_indep B (by omega : α + 1 ≤ p) le_rfl
            (by rw [zero_mul, add_zero, add_one_mul, add_one_mul]; omega :
              (α + 1) * r + (β + 1) * s = p * r + 0 * s)).2
          omega
      · exact G_high B.hp B.hq B.pq.ne (by omega)
    · rw [if_neg hc]

/-- **Monotonicity at degree `p r`.** -/
theorem mono (B : Base p q r s) (hPF : PrefixFlat p q r s) {α0 β0 x : ℕ} (hα0 : α0 < p)
    (hβ0 : β0 < p) (hx : x + (α0 * r + β0 * s) = p * r) (hxr : r + (p - 1) * (q - 1) ≤ x)
    (hiso : ∀ α β, α < p → β < p → ¬ (α = α0 ∧ β = β0) →
      p * r < α * r + β * s ∨ α0 * r + β0 * s + (p - 1) * (q - 1) < α * r + β * s
        ∨ α * r + β * s + (p - 1) * (q - 1) < α0 * r + β0 * s) :
    0 ≤ Lam p q x - Lam p q (x - r) - Lam p q (x - s) + Lam p q (x - r - s) := by
  have hlt := B.pq
  have hsum : ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), T p q r s x d
      = Lam p q x - Lam p q (x - r) - Lam p q (x - s) + Lam p q (x - r - s) := by
    simp only [T]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_Wt' B.hp B.hq hlt.ne,
      sum_Wt' B.hp B.hq hlt.ne, sum_Wt' B.hp B.hq hlt.ne, sum_Wt' B.hp B.hq hlt.ne]
  rw [← hsum]
  refine sum_nonneg fun d hd => ?_
  rw [mem_Ico] at hd
  have h1 := U_at_pr B hα0 hβ0 hx hxr hd.1 (by omega) hiso
  have h2 := hPF (x - d) (p * r) (by omega) le_rfl
  rw [h1, abs_le] at h2
  linarith [h2.1]

/-! ### Where the inequality applies -/

lemma iso_sep {r s H ℓ B0 p α0 β0 α β : ℕ} (hHr : H < r) (hrs : r < s)
    (P7 : ∀ j k, 1 ≤ j → j ≤ p - 1 → 1 ≤ k → (j < ℓ ∨ k < B0) →
      j * r + H < k * s ∨ k * s + H < j * r)
    (hα0 : α0 < ℓ) (hα0p : α0 < p) (hb : β0 < B0 ∨ (β0 ≤ B0 ∧ p ≤ α0 + ℓ)) (hα : α < p)
    (hne : ¬ (α = α0 ∧ β = β0)) :
    α0 * r + β0 * s + H < α * r + β * s ∨ α * r + β * s + H < α0 * r + β0 * s := by
  rcases Nat.lt_trichotomy α α0 with hαα | hαα | hαα
  · have h1 : (α + 1) * r ≤ α0 * r := Nat.mul_le_mul_right r hαα
    rw [add_one_mul] at h1
    rcases Nat.lt_or_ge β0 β with hβ | hβ
    · have e1 : (α0 - α) * r = α0 * r - α * r := Nat.sub_mul α0 α r
      have e2 : (β - β0) * s = β * s - β0 * s := Nat.sub_mul β β0 s
      have h2 : β0 * s ≤ β * s := Nat.mul_le_mul_right s hβ.le
      have A := P7 (α0 - α) (β - β0) (by omega) (by omega) (by omega) (Or.inl (by omega))
      rw [e1, e2] at A
      clear hne P7 hb
      omega
    · have h2 : β * s ≤ β0 * s := Nat.mul_le_mul_right s hβ
      right; omega
  · subst hαα
    rcases Nat.lt_trichotomy β β0 with hβ | hβ | hβ
    · have h1 : (β + 1) * s ≤ β0 * s := Nat.mul_le_mul_right s hβ
      rw [add_one_mul] at h1
      right; omega
    · exact absurd ⟨rfl, hβ⟩ hne
    · have h1 : (β0 + 1) * s ≤ β * s := Nat.mul_le_mul_right s hβ
      rw [add_one_mul] at h1
      left; omega
  · have h1 : (α0 + 1) * r ≤ α * r := Nat.mul_le_mul_right r hαα
    rw [add_one_mul] at h1
    rcases Nat.lt_or_ge β β0 with hβ | hβ
    · have e1 : (α - α0) * r = α * r - α0 * r := Nat.sub_mul α α0 r
      have e2 : (β0 - β) * s = β0 * s - β * s := Nat.sub_mul β0 β s
      have h2 : β * s ≤ β0 * s := Nat.mul_le_mul_right s hβ.le
      have A := P7 (α - α0) (β0 - β) (by omega) (by omega) (by omega) (by omega)
      rw [e1, e2] at A
      clear hne P7 hb
      omega
    · have h2 : β0 * s ≤ β * s := Nat.mul_le_mul_right s hβ
      left; omega

/-- **The inequality at the centers near the corner.** -/
theorem mono_at (B : Base p q r s) (hPF : PrefixFlat p q r s) {ℓ B0 α0 β0 x : ℕ}
    (P7 : ∀ j k, 1 ≤ j → j ≤ p - 1 → 1 ≤ k → (j < ℓ ∨ k < B0) →
      j * r + (p - 1) * q < k * s ∨ k * s + (p - 1) * q < j * r)
    (hα0 : α0 < ℓ) (hα0p : α0 < p) (hβ0 : β0 < p)
    (hb : β0 < B0 ∨ (β0 ≤ B0 ∧ p ≤ α0 + ℓ))
    (hx : x + (α0 * r + β0 * s) = p * r) (hxr : r < x) :
    0 ≤ Lam p q x - Lam p q (x - r) - Lam p q (x - s) + Lam p q (x - r - s) := by
  have hrH := r_gt B hPF
  have hrs := B.rs
  have hp3 := B.p3
  have hg := g_add p B.hq.pos
  have e1 : (p - 1) * r = p * r - r := Nat.sub_one_mul p r
  have hrp : r ≤ p * r := Nat.le_mul_of_pos_left r B.hp.pos
  have hiso : ∀ α β, α < p → β < p → ¬ (α = α0 ∧ β = β0) →
      α0 * r + β0 * s + (p - 1) * q < α * r + β * s
        ∨ α * r + β * s + (p - 1) * q < α0 * r + β0 * s :=
    fun α β hα _ hne => iso_sep hrH hrs P7 hα0 hα0p hb hα hne
  have hxg : r + (p - 1) * (q - 1) ≤ x := by
    have hne : ¬ (p - 1 = α0 ∧ 0 = β0) := by
      rintro ⟨rfl, rfl⟩
      rw [zero_mul, add_zero] at hx
      omega
    have h := hiso (p - 1) 0 (by omega) (by omega) hne
    rw [zero_mul, add_zero] at h
    omega
  refine mono B hPF hα0p hβ0 hx hxg (fun α β hα hβ hne => ?_)
  rcases hiso α β hα hβ hne with h | h
  · right; left; omega
  · right; right; omega

end Quinary.SmallFour
