import Math.NumberTheory.Cyclotomic.Quinary.CornerAny

/-!
# The corner inequality with one surviving relation term

Setting of `CornerAny.lean`. At `n = k s t + i t + j s + b` with a relation `ℓ s - t = δ`, the
relation term `z = -1` (columns `i - 1`, `j + ℓ`, offset `b - δ`) can survive in the second
difference `V`: there `ψ_m(i - 1) a_m(b - δ)` need not vanish. `GoodZA1` is `GoodZA` with that
one exception, provided `ψ_m(j + ℓ) = 0` (which kills the term in `U` and in the mixed
difference). `corner_flat_goodA1` is then the corner inequality with the extra term
`a_m(b - δ) ψ_m(i - 1) [X^{t k + j + ℓ}]Φ_{mt}`.

Notes: notes/coordinated-proof/step-one.md, "Common localization", (5).
-/

open Polynomial Finset

namespace Quinary

namespace CornerShift

open Corner

/-- **One corner, two terms.** If every term `(j', k', b')` of `Φ_{mu}(X^v) ψ_{mu}(X)` at `n`
other than `(jB, k0, b0)` and `(jB2, k1, b1)` has `ψ_m(k') a_m(b') = 0`, then `f(n) - f(n - mu)`
is minus the sum of the two terms. -/
theorem coeff_one_shift_two {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hv : v.Prime)
    (hdiv : ¬ u ∣ m) (hvdiv : ¬ v ∣ m * u) {n jB k0 b0 jB2 k1 b1 : ℕ}
    (hn : n = v * jB + u * k0 + b0) (hn2 : n = v * jB2 + u * k1 + b1) (hne : jB ≠ jB2)
    (H : ∀ j' k' b' : ℕ, v * j' + u * k' + b' = n → (j' ≠ jB ∨ k' ≠ k0) → (j' ≠ jB2 ∨ k' ≠ k1) →
      (psi m).coeff k' * (cyclotomic m ℤ).coeff b' = 0) :
    U m u v n = -(cyclotomic m ℤ).coeff b0 * (psi m).coeff k0 * (cyclotomic (m * u) ℤ).coeff jB
      - (cyclotomic m ℤ).coeff b1 * (psi m).coeff k1 * (cyclotomic (m * u) ℤ).coeff jB2 := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < m * u := Nat.mul_pos hm0 hu.pos
  have hAB : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1)
      = expand ℤ v (cyclotomic (m * u) ℤ) * psi (m * u) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hn0]
    ring
  have h := congrArg (fun f => f.coeff n) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  have hjB : v * jB ≤ n := by omega
  have hjB2 : v * jB2 ≤ n := by omega
  have hjBn : jB ∈ range (n + 1) := mem_range.2 (by
    have : jB ≤ v * jB := Nat.le_mul_of_pos_left _ hv.pos
    omega)
  have hjBn2 : jB2 ∈ range (n + 1) := mem_range.2 (by
    have : jB2 ≤ v * jB2 := Nat.le_mul_of_pos_left _ hv.pos
    omega)
  have hk0 : k0 ≤ u * k0 := Nat.le_mul_of_pos_left _ hu.pos
  have hk1 : k1 ≤ u * k1 := Nat.le_mul_of_pos_left _ hu.pos
  -- the inner sum at a fixed `j'` with one surviving `k`
  have hin : ∀ j' kk bb, n = v * j' + u * kk + bb →
      (∀ k', k' ≠ kk → (psi m).coeff k' * (cyclotomic m ℤ).coeff (n - v * j' - u * k') = 0 ∨
        ¬ u * k' ≤ n - v * j') →
      (psi (m * u)).coeff (n - v * j') = (psi m).coeff kk * (cyclotomic m ℤ).coeff bb := by
    intro j' kk bb hj' hz
    have hkk : kk ≤ u * kk := Nat.le_mul_of_pos_left _ hu.pos
    rw [psi_mul_coeff hm0 hu hdiv, sum_eq_single_of_mem kk (mem_range.2 (by omega))]
    · rw [if_pos (show u * kk ≤ n - v * j' by omega), show n - v * j' - u * kk = bb by omega]
    · intro k' _ hk'
      split_ifs with hle
      · rcases hz k' hk' with h0 | h0
        · exact h0
        · exact absurd hle h0
      · rfl
  rw [coeff_expand_mul hv.pos _ _ (le_refl n), sum_eq_add_of_mem jB jB2 hjBn hjBn2 hne] at h
  · rw [if_pos hjB, if_pos hjB2,
      hin jB k0 b0 hn (fun k' hk' => by
        by_cases hle : u * k' ≤ n - v * jB
        · exact Or.inl (H jB k' _ (by omega) (Or.inr hk') (Or.inl hne))
        · exact Or.inr hle),
      hin jB2 k1 b1 hn2 (fun k' hk' => by
        by_cases hle : u * k' ≤ n - v * jB2
        · exact Or.inl (H jB2 k' _ (by omega) (Or.inl hne.symm) (Or.inr hk'))
        · exact Or.inr hle)] at h
    unfold U
    linear_combination -h
  · intro j' _ ⟨hj1, hj2⟩
    split_ifs with hle
    · rw [psi_mul_coeff hm0 hu hdiv, sum_eq_zero, mul_zero]
      intro k' _
      split_ifs with hle'
      · rw [H j' k' (n - v * j' - u * k') (by omega) (Or.inl hj1) (Or.inl hj2)]
      · rfl
    · rfl

/-- `GoodZA` with one exception: the relation term `z = -1`, `(x, y, e) = (-ℓ, -1, -δ)`, may
survive, provided `ψ_m(j + ℓ) = 0`. -/
def GoodZA1 (m D E s t k i j b ℓ : ℕ) (δ : ℤ) : Prop :=
  ∀ x y e : ℤ, x * s - y * t = e → |y| ≤ E → |e| ≤ D → 0 ≤ (b : ℤ) + e → (b : ℤ) + e ≤ D →
    (x = 0 ∧ y = 0 ∧ e = 0)
      ∨ (∀ n : ℕ, (n : ℤ) = b + e → (cyclotomic m ℤ).coeff n = 0)
      ∨ ((∀ n : ℕ, (n : ℤ) = i + y → (psi m).coeff n = 0)
        ∧ (∀ n : ℕ, (n : ℤ) = j - x → (psi m).coeff n = 0 ∨
            ∀ N : ℕ, (N : ℤ) = s * k + i + y → (cyclotomic (m * s) ℤ).coeff N = 0))
      ∨ (x = -ℓ ∧ y = -1 ∧ e = -δ ∧ ∀ n : ℕ, (n : ℤ) = j - x → (psi m).coeff n = 0)

section termsZA1

variable {m s t D E k i j b ℓ : ℕ} {δ : ℤ}

lemma termsZA1_U (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (hEs : E < s)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZA1 m D E s t k i j b ℓ δ) :
    ∀ j' k' b' : ℕ, t * j' + s * k' + b' = k * s * t + i * t + j * s + b →
      (j' ≠ s * k + i ∨ k' ≠ j) →
        (cyclotomic (m * s) ℤ).coeff j' * ((psi m).coeff k' * (cyclotomic m ℤ).coeff b') = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro j' k' b' heq hne
  by_contra hc'
  have hc := right_ne_zero_of_mul hc'
  have hk' : k' ≤ E := hDE ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul hc)
  have hb' : b' ≤ D := by
    have := le_natDegree_of_ne_zero (right_ne_zero_of_mul hc)
    rwa [natDegree_cyclotomic, ← hD] at this
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht.pos
  have hst' : (s : ℤ) < t := by exact_mod_cast hst
  have hDs' : (D : ℤ) < s := by exact_mod_cast hDs
  have hrel : ((j : ℤ) - k') * s - ((j' : ℤ) - (s * k + i)) * t = (b' : ℤ) - b := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast at this
    linear_combination -this
  have he : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hy : |(j' : ℤ) - (s * k + i)| ≤ E := by
    rw [abs_le]
    constructor
    · by_contra hc'
      push_neg at hc'
      have h1 : ((j' : ℤ) - (s * k + i)) * t ≤ (-(E : ℤ) - 1) * t :=
        mul_le_mul_of_nonneg_right (by omega) ht0.le
      have h3 : -(E : ℤ) * s ≤ ((j : ℤ) - k') * s :=
        mul_le_mul_of_nonneg_right (by omega) hs0.le
      nlinarith
    · by_contra hc'
      push_neg at hc'
      have h1 : ((E : ℤ) + 1) * t ≤ ((j' : ℤ) - (s * k + i)) * t :=
        mul_le_mul_of_nonneg_right (by omega) ht0.le
      have h3 : ((j : ℤ) - k') * s ≤ (E : ℤ) * s :=
        mul_le_mul_of_nonneg_right (by omega) hs0.le
      nlinarith
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h | h
  · rcases hne with hne | hne <;> omega
  · exact hc (by rw [h b' (by omega), mul_zero])
  · rcases h.2 k' (by omega) with h0 | h0
    · exact hc (by rw [h0, zero_mul])
    · exact hc' (by rw [h0 j' (by push_cast; omega), zero_mul])
  · exact hc (by rw [h.2.2.2 k' (by omega), zero_mul])

/-- The terms of `V` vanish except the intended one. -/
lemma termsZA1_V (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZA1 m D E s t k i j b ℓ δ) :
    ∀ j' k' b' : ℕ, s * j' + t * k' + b' = k * s * t + i * t + j * s + b →
      (j' ≠ t * k + j ∨ k' ≠ i) → (j' ≠ t * k + j + ℓ ∨ k' ≠ i - 1) →
        (psi m).coeff k' * (cyclotomic m ℤ).coeff b' = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro j' k' b' heq hne hne2
  by_contra hc
  have hk' : k' ≤ E := hDE ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul hc)
  have hb' : b' ≤ D := by
    have := le_natDegree_of_ne_zero (right_ne_zero_of_mul hc)
    rwa [natDegree_cyclotomic, ← hD] at this
  have hrel : ((t * k + j : ℤ) - j') * s - ((k' : ℤ) - i) * t = (b' : ℤ) - b := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast at this
    linear_combination -this
  have he : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hy : |(k' : ℤ) - i| ≤ E := abs_le.2 ⟨by omega, by omega⟩
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h | h
  · rcases hne with hne | hne
    · have : (j' : ℤ) = ((t * k + j : ℕ) : ℤ) := by push_cast; omega
      exact hne (by exact_mod_cast this)
    · omega
  · exact hc (by rw [h b' (by omega), mul_zero])
  · exact hc (by rw [h.1 k' (by omega), zero_mul])
  · obtain ⟨hx, hy1, -, -⟩ := h
    rcases hne2 with hne2 | hne2
    · have : (j' : ℤ) = ((t * k + j + ℓ : ℕ) : ℤ) := by push_cast; omega
      exact hne2 (by exact_mod_cast this)
    · omega

/-- The terms of `W` vanish except the intended one. -/
lemma termsZA1_W (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (h2E : 2 * E + 1 ≤ s)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZA1 m D E s t k i j b ℓ δ) :
    ∀ k'' i' k' b' : ℕ, t * (s * k'' + i') + s * k' + b' = k * s * t + i * t + j * s + b →
      (k'' ≠ k ∨ i' ≠ i ∨ k' ≠ j) →
      (cyclotomic m ℤ).coeff k'' * (psi m).coeff i' * ((psi m).coeff k' * (cyclotomic m ℤ).coeff b')
        = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro k'' i' k' b' heq hne
  by_contra hc
  have hk' : k' ≤ E := hDE ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hc))
  have hb' : b' ≤ D := by
    have := le_natDegree_of_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hc))
    rwa [natDegree_cyclotomic, ← hD] at this
  have hi' : i' ≤ E := hDE ▸ le_natDegree_of_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hc))
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht.pos
  have hst' : (s : ℤ) < t := by exact_mod_cast hst
  have hDs' : (D : ℤ) < s := by exact_mod_cast hDs
  have h2E' : 2 * (E : ℤ) + 1 ≤ s := by exact_mod_cast h2E
  have heqZ : ((k : ℤ) - k'') * (s * t) = ((i' : ℤ) - i) * t + ((k' : ℤ) - j) * s
      + ((b' : ℤ) - b) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast at this
    linear_combination -this
  have hkk : k'' = k := by
    by_contra hkk
    have h1 : (s : ℤ) * t ≤ |((k : ℤ) - k'') * (s * t)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < s * t)]
      have : 1 ≤ |(k : ℤ) - k''| := Int.one_le_abs (by omega)
      exact le_mul_of_one_le_left (by positivity) this
    rw [heqZ] at h1
    have h3 : |((i' : ℤ) - i) * t| ≤ E * t := by
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by omega, by omega⟩) ht0.le
    have h4 : |((k' : ℤ) - j) * s| ≤ E * s := by
      rw [abs_mul, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by omega, by omega⟩) hs0.le
    have h5 : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
    have h6 := abs_add_three (((i' : ℤ) - i) * t) (((k' : ℤ) - j) * s) ((b' : ℤ) - b)
    nlinarith
  subst hkk
  have hrel : ((j : ℤ) - k') * s - ((i' : ℤ) - i) * t = (b' : ℤ) - b := by
    linear_combination heqZ
  have he : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hy : |(i' : ℤ) - i| ≤ E := abs_le.2 ⟨by omega, by omega⟩
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h | h
  · rcases hne with hne | hne | hne <;> omega
  · exact hc (by rw [h b' (by omega), mul_zero, mul_zero])
  · exact hc (by rw [h.1 i' (by omega), mul_zero, zero_mul])
  · exact hc (by rw [h.2.2.2 k' (by omega), zero_mul, mul_zero])

end termsZA1

/-- **The corner inequality with the surviving term `z = -1`.** As `corner_flat_goodA`, with
`GoodZA1`; the second difference gains `a_m(b - δ) ψ_m(i - 1) [X^{t k + j + ℓ}]Φ_{mt}`. -/
theorem corner_flat_goodA1 {m s t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m) (hst : s < t)
    (h2 : 2 * m.totient * (m - m.totient) < s)
    (hflat : ∀ x, |(cyclotomic (m * s * t) ℤ).coeff x| ≤ 1) (k i j : ℕ)
    (hi : i ≤ m - m.totient) (hj : j ≤ m - m.totient) {b : ℕ} (hb : b ≤ m.totient)
    {ℓ b1 : ℕ} {δ : ℤ} (hi1 : 1 ≤ i) (hℓ : 1 ≤ ℓ) (hδ : (ℓ : ℤ) * s - t = δ)
    (hb1 : (b1 : ℤ) = b - δ)
    (hG : GoodZA1 m m.totient (m - m.totient) s t k i j b ℓ δ) :
    |(cyclotomic m ℤ).coeff b * ((psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i))
        - ((cyclotomic m ℤ).coeff b * ((psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j))
          + (cyclotomic m ℤ).coeff b1 * ((psi m).coeff (i - 1)
            * (cyclotomic (m * t) ℤ).coeff (t * k + j + ℓ)))| ≤ 2
    ∧ |(cyclotomic m ℤ).coeff b * ((psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i))
        + (cyclotomic m ℤ).coeff b * ((psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j))
        + (cyclotomic m ℤ).coeff b1 * ((psi m).coeff (i - 1)
            * (cyclotomic (m * t) ℤ).coeff (t * k + j + ℓ))
        + (cyclotomic m ℤ).coeff b * ((cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j)|
          ≤ 2 := by
  have hm0 : 0 < m := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = m.totient := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = m - m.totient := ⟨_, rfl⟩
  rw [← hE, ← hD] at h2
  rw [← hE] at hi hj hG
  rw [← hD] at hb hG
  have hD1 : 1 ≤ D := hD ▸ Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by have := Nat.totient_lt m (by omega); omega
  have hEs : E < s := by
    have : E ≤ 2 * D * E := by nlinarith
    omega
  have hDs : D < s := by
    have : D ≤ 2 * D * E := by nlinarith
    omega
  have h2E : 2 * E + 1 ≤ s := by
    have : 2 * E ≤ 2 * D * E := by nlinarith
    omega
  have htms : ¬ t ∣ m * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact htm h
    · exact hst.ne' ((Nat.prime_dvd_prime_iff_eq ht hs).1 h)
  have hsmt : ¬ s ∣ m * t := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact hsm h
    · exact hst.ne ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
  have hbD : b ≤ D := hb
  set n := k * s * t + i * t + j * s + b with hn
  have hU : U m s t n = -((cyclotomic m ℤ).coeff b * ((psi m).coeff j
      * (cyclotomic (m * s) ℤ).coeff (s * k + i))) := by
    rw [coeff_one_shift' hm hs ht hsm htms (jB := s * k + i) (k0 := j) (b0 := b) (by ring)
      (termsZA1_U hm hD hE hs ht hst hDs hEs hi hj hbD hG)]
    ring
  have hn2 : n = s * (t * k + j + ℓ) + t * (i - 1) + b1 := by
    have : (n : ℤ) = ((s * (t * k + j + ℓ) + t * (i - 1) + b1 : ℕ) : ℤ) := by
      rw [hn]; push_cast [Nat.cast_sub hi1]; rw [hb1, ← hδ]; ring
    exact_mod_cast this
  have hV : U m t s n = -((cyclotomic m ℤ).coeff b * ((psi m).coeff i
      * (cyclotomic (m * t) ℤ).coeff (t * k + j)) + (cyclotomic m ℤ).coeff b1 * ((psi m).coeff (i - 1)
            * (cyclotomic (m * t) ℤ).coeff (t * k + j + ℓ))) := by
    rw [coeff_one_shift_two hm ht hs htm hsmt (jB := t * k + j) (k0 := i) (b0 := b) (by ring)
      hn2 (by omega) (termsZA1_V hm hD hE hi hj hbD hG)]
    ring
  have hW : U m s t n - (if m * t ≤ n then U m s t (n - m * t) else 0)
      = (cyclotomic m ℤ).coeff b * ((cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j) := by
    rw [coeff_four_shift hm hs ht hsm htms (k0 := k) (i0 := i) (j0 := j) (b0 := b)
      (by ring) (termsZA1_W hm hD hE hs ht hst hDs h2E hi hj hbD hG)]
    ring
  -- flatness
  unfold U at hU hV hW
  rw [mul_right_comm m t s] at hV
  have h0 := abs_le.1 (hflat n)
  constructor
  · rw [abs_le]
    split_ifs at hU hV with h1 h2 h2
    · have := abs_le.1 (hflat (n - m * s)); have := abs_le.1 (hflat (n - m * t))
      constructor <;> linarith
    · have := abs_le.1 (hflat (n - m * s)); constructor <;> linarith
    · have := abs_le.1 (hflat (n - m * t)); constructor <;> linarith
    · constructor <;> linarith
  · rw [abs_le]
    split_ifs at hU hV hW with h1 h2 h3 h4 <;>
    (have := abs_le.1 (hflat (n - m * t - m * s)); constructor <;> linarith)

/-- `GoodZA` with one exception: the relation term `z = 1`, `(x, y, e) = (ℓ, 1, δ)`, may
survive, provided `ψ_m(j - ℓ) = 0`. -/
def GoodZA2 (m D E s t k i j b ℓ : ℕ) (δ : ℤ) : Prop :=
  ∀ x y e : ℤ, x * s - y * t = e → |y| ≤ E → |e| ≤ D → 0 ≤ (b : ℤ) + e → (b : ℤ) + e ≤ D →
    (x = 0 ∧ y = 0 ∧ e = 0)
      ∨ (∀ n : ℕ, (n : ℤ) = b + e → (cyclotomic m ℤ).coeff n = 0)
      ∨ ((∀ n : ℕ, (n : ℤ) = i + y → (psi m).coeff n = 0)
        ∧ (∀ n : ℕ, (n : ℤ) = j - x → (psi m).coeff n = 0 ∨
            ∀ N : ℕ, (N : ℤ) = s * k + i + y → (cyclotomic (m * s) ℤ).coeff N = 0))
      ∨ (x = ℓ ∧ y = 1 ∧ e = δ ∧ ∀ n : ℕ, (n : ℤ) = j - x → (psi m).coeff n = 0)

section termsZA2'

variable {m s t D E k i j b ℓ : ℕ} {δ : ℤ}

lemma termsZA2_U (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (hEs : E < s)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZA2 m D E s t k i j b ℓ δ) :
    ∀ j' k' b' : ℕ, t * j' + s * k' + b' = k * s * t + i * t + j * s + b →
      (j' ≠ s * k + i ∨ k' ≠ j) →
        (cyclotomic (m * s) ℤ).coeff j' * ((psi m).coeff k' * (cyclotomic m ℤ).coeff b') = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro j' k' b' heq hne
  by_contra hc'
  have hc := right_ne_zero_of_mul hc'
  have hk' : k' ≤ E := hDE ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul hc)
  have hb' : b' ≤ D := by
    have := le_natDegree_of_ne_zero (right_ne_zero_of_mul hc)
    rwa [natDegree_cyclotomic, ← hD] at this
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht.pos
  have hst' : (s : ℤ) < t := by exact_mod_cast hst
  have hDs' : (D : ℤ) < s := by exact_mod_cast hDs
  have hrel : ((j : ℤ) - k') * s - ((j' : ℤ) - (s * k + i)) * t = (b' : ℤ) - b := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast at this
    linear_combination -this
  have he : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hy : |(j' : ℤ) - (s * k + i)| ≤ E := by
    rw [abs_le]
    constructor
    · by_contra hc'
      push_neg at hc'
      have h1 : ((j' : ℤ) - (s * k + i)) * t ≤ (-(E : ℤ) - 1) * t :=
        mul_le_mul_of_nonneg_right (by omega) ht0.le
      have h3 : -(E : ℤ) * s ≤ ((j : ℤ) - k') * s :=
        mul_le_mul_of_nonneg_right (by omega) hs0.le
      nlinarith
    · by_contra hc'
      push_neg at hc'
      have h1 : ((E : ℤ) + 1) * t ≤ ((j' : ℤ) - (s * k + i)) * t :=
        mul_le_mul_of_nonneg_right (by omega) ht0.le
      have h3 : ((j : ℤ) - k') * s ≤ (E : ℤ) * s :=
        mul_le_mul_of_nonneg_right (by omega) hs0.le
      nlinarith
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h | h
  · rcases hne with hne | hne <;> omega
  · exact hc (by rw [h b' (by omega), mul_zero])
  · rcases h.2 k' (by omega) with h0 | h0
    · exact hc (by rw [h0, zero_mul])
    · exact hc' (by rw [h0 j' (by push_cast; omega), zero_mul])
  · exact hc (by rw [h.2.2.2 k' (by omega), zero_mul])

/-- The terms of `V` vanish except the intended one. -/
lemma termsZA2_V (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZA2 m D E s t k i j b ℓ δ) :
    ∀ j' k' b' : ℕ, s * j' + t * k' + b' = k * s * t + i * t + j * s + b →
      (j' ≠ t * k + j ∨ k' ≠ i) → (j' + ℓ ≠ t * k + j ∨ k' ≠ i + 1) →
        (psi m).coeff k' * (cyclotomic m ℤ).coeff b' = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro j' k' b' heq hne hne2
  by_contra hc
  have hk' : k' ≤ E := hDE ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul hc)
  have hb' : b' ≤ D := by
    have := le_natDegree_of_ne_zero (right_ne_zero_of_mul hc)
    rwa [natDegree_cyclotomic, ← hD] at this
  have hrel : ((t * k + j : ℤ) - j') * s - ((k' : ℤ) - i) * t = (b' : ℤ) - b := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast at this
    linear_combination -this
  have he : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hy : |(k' : ℤ) - i| ≤ E := abs_le.2 ⟨by omega, by omega⟩
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h | h
  · rcases hne with hne | hne
    · have : (j' : ℤ) = ((t * k + j : ℕ) : ℤ) := by push_cast; omega
      exact hne (by exact_mod_cast this)
    · omega
  · exact hc (by rw [h b' (by omega), mul_zero])
  · exact hc (by rw [h.1 k' (by omega), zero_mul])
  · obtain ⟨hx, hy1, -, -⟩ := h
    rcases hne2 with hne2 | hne2
    · have : ((j' + ℓ : ℕ) : ℤ) = ((t * k + j : ℕ) : ℤ) := by push_cast; omega
      exact hne2 (by exact_mod_cast this)
    · omega

/-- The terms of `W` vanish except the intended one. -/
lemma termsZA2_W (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (h2E : 2 * E + 1 ≤ s)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZA2 m D E s t k i j b ℓ δ) :
    ∀ k'' i' k' b' : ℕ, t * (s * k'' + i') + s * k' + b' = k * s * t + i * t + j * s + b →
      (k'' ≠ k ∨ i' ≠ i ∨ k' ≠ j) →
      (cyclotomic m ℤ).coeff k'' * (psi m).coeff i' * ((psi m).coeff k' * (cyclotomic m ℤ).coeff b')
        = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro k'' i' k' b' heq hne
  by_contra hc
  have hk' : k' ≤ E := hDE ▸ le_natDegree_of_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hc))
  have hb' : b' ≤ D := by
    have := le_natDegree_of_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hc))
    rwa [natDegree_cyclotomic, ← hD] at this
  have hi' : i' ≤ E := hDE ▸ le_natDegree_of_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hc))
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have ht0 : (0 : ℤ) < t := by exact_mod_cast ht.pos
  have hst' : (s : ℤ) < t := by exact_mod_cast hst
  have hDs' : (D : ℤ) < s := by exact_mod_cast hDs
  have h2E' : 2 * (E : ℤ) + 1 ≤ s := by exact_mod_cast h2E
  have heqZ : ((k : ℤ) - k'') * (s * t) = ((i' : ℤ) - i) * t + ((k' : ℤ) - j) * s
      + ((b' : ℤ) - b) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    push_cast at this
    linear_combination -this
  have hkk : k'' = k := by
    by_contra hkk
    have h1 : (s : ℤ) * t ≤ |((k : ℤ) - k'') * (s * t)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < s * t)]
      have : 1 ≤ |(k : ℤ) - k''| := Int.one_le_abs (by omega)
      exact le_mul_of_one_le_left (by positivity) this
    rw [heqZ] at h1
    have h3 : |((i' : ℤ) - i) * t| ≤ E * t := by
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by omega, by omega⟩) ht0.le
    have h4 : |((k' : ℤ) - j) * s| ≤ E * s := by
      rw [abs_mul, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by omega, by omega⟩) hs0.le
    have h5 : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
    have h6 := abs_add_three (((i' : ℤ) - i) * t) (((k' : ℤ) - j) * s) ((b' : ℤ) - b)
    nlinarith
  subst hkk
  have hrel : ((j : ℤ) - k') * s - ((i' : ℤ) - i) * t = (b' : ℤ) - b := by
    linear_combination heqZ
  have he : |(b' : ℤ) - b| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hy : |(i' : ℤ) - i| ≤ E := abs_le.2 ⟨by omega, by omega⟩
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h | h
  · rcases hne with hne | hne | hne <;> omega
  · exact hc (by rw [h b' (by omega), mul_zero, mul_zero])
  · exact hc (by rw [h.1 i' (by omega), mul_zero, zero_mul])
  · exact hc (by rw [h.2.2.2 k' (by omega), zero_mul, mul_zero])

end termsZA2'

/-- **The corner inequality with the surviving term `z = 1`.** As `corner_flat_goodA`, with
`GoodZA2`; the second difference gains `a_m(b + δ) ψ_m(i + 1) [X^{t k + j - ℓ}]Φ_{mt}`. -/
theorem corner_flat_goodA2 {m s t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m) (hst : s < t)
    (h2 : 2 * m.totient * (m - m.totient) < s)
    (hflat : ∀ x, |(cyclotomic (m * s * t) ℤ).coeff x| ≤ 1) (k i j : ℕ)
    (hi : i ≤ m - m.totient) (hj : j ≤ m - m.totient) {b : ℕ} (hb : b ≤ m.totient)
    {ℓ b1 : ℕ} {δ : ℤ} (hℓt : ℓ ≤ t * k + j) (hℓ : 1 ≤ ℓ) (hδ : (ℓ : ℤ) * s - t = δ)
    (hb1 : (b1 : ℤ) = b + δ)
    (hG : GoodZA2 m m.totient (m - m.totient) s t k i j b ℓ δ) :
    |(cyclotomic m ℤ).coeff b * ((psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i))
        - ((cyclotomic m ℤ).coeff b * ((psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j))
          + (cyclotomic m ℤ).coeff b1 * ((psi m).coeff (i + 1)
            * (cyclotomic (m * t) ℤ).coeff (t * k + j - ℓ)))| ≤ 2
    ∧ |(cyclotomic m ℤ).coeff b * ((psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i))
        + (cyclotomic m ℤ).coeff b * ((psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j))
        + (cyclotomic m ℤ).coeff b1 * ((psi m).coeff (i + 1)
            * (cyclotomic (m * t) ℤ).coeff (t * k + j - ℓ))
        + (cyclotomic m ℤ).coeff b * ((cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j)|
          ≤ 2 := by
  have hm0 : 0 < m := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = m.totient := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = m - m.totient := ⟨_, rfl⟩
  rw [← hE, ← hD] at h2
  rw [← hE] at hi hj hG
  rw [← hD] at hb hG
  have hD1 : 1 ≤ D := hD ▸ Nat.totient_pos.2 hm0
  have hE1 : 1 ≤ E := by have := Nat.totient_lt m (by omega); omega
  have hEs : E < s := by
    have : E ≤ 2 * D * E := by nlinarith
    omega
  have hDs : D < s := by
    have : D ≤ 2 * D * E := by nlinarith
    omega
  have h2E : 2 * E + 1 ≤ s := by
    have : 2 * E ≤ 2 * D * E := by nlinarith
    omega
  have htms : ¬ t ∣ m * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact htm h
    · exact hst.ne' ((Nat.prime_dvd_prime_iff_eq ht hs).1 h)
  have hsmt : ¬ s ∣ m * t := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact hsm h
    · exact hst.ne ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
  have hbD : b ≤ D := hb
  set n := k * s * t + i * t + j * s + b with hn
  have hU : U m s t n = -((cyclotomic m ℤ).coeff b * ((psi m).coeff j
      * (cyclotomic (m * s) ℤ).coeff (s * k + i))) := by
    rw [coeff_one_shift' hm hs ht hsm htms (jB := s * k + i) (k0 := j) (b0 := b) (by ring)
      (termsZA2_U hm hD hE hs ht hst hDs hEs hi hj hbD hG)]
    ring
  have hn2 : n = s * (t * k + j - ℓ) + t * (i + 1) + b1 := by
    have : (n : ℤ) = ((s * (t * k + j - ℓ) + t * (i + 1) + b1 : ℕ) : ℤ) := by
      rw [hn]; push_cast [Nat.cast_sub hℓt]; rw [hb1, ← hδ]; ring
    exact_mod_cast this
  have hV : U m t s n = -((cyclotomic m ℤ).coeff b * ((psi m).coeff i
      * (cyclotomic (m * t) ℤ).coeff (t * k + j)) + (cyclotomic m ℤ).coeff b1 * ((psi m).coeff (i + 1)
            * (cyclotomic (m * t) ℤ).coeff (t * k + j - ℓ))) := by
    rw [coeff_one_shift_two hm ht hs htm hsmt (jB := t * k + j) (k0 := i) (b0 := b) (by ring)
      hn2 (by omega) (fun j' k' b' h1 h2 h3 => termsZA2_V hm hD hE hi hj hbD hG j' k' b' h1 h2
        (by rcases h3 with h3 | h3; · left; omega
            · right; exact h3))]
    ring
  have hW : U m s t n - (if m * t ≤ n then U m s t (n - m * t) else 0)
      = (cyclotomic m ℤ).coeff b * ((cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j) := by
    rw [coeff_four_shift hm hs ht hsm htms (k0 := k) (i0 := i) (j0 := j) (b0 := b)
      (by ring) (termsZA2_W hm hD hE hs ht hst hDs h2E hi hj hbD hG)]
    ring
  -- flatness
  unfold U at hU hV hW
  rw [mul_right_comm m t s] at hV
  have h0 := abs_le.1 (hflat n)
  constructor
  · rw [abs_le]
    split_ifs at hU hV with h1 h2 h2
    · have := abs_le.1 (hflat (n - m * s)); have := abs_le.1 (hflat (n - m * t))
      constructor <;> linarith
    · have := abs_le.1 (hflat (n - m * s)); constructor <;> linarith
    · have := abs_le.1 (hflat (n - m * t)); constructor <;> linarith
    · constructor <;> linarith
  · rw [abs_le]
    split_ifs at hU hV hW with h1 h2 h3 h4 <;>
    (have := abs_le.1 (hflat (n - m * t - m * s)); constructor <;> linarith)

end CornerShift

end Quinary
