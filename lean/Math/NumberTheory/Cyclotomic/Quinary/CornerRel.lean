import Math.NumberTheory.Cyclotomic.Quinary.CornerShift

/-!
# The corner inequality when the relation terms meet zeros of `ψ_m`

`CornerShift.corner_flat_shift` removes the relation terms of the corner identities at
`n = kst + it + js + b` by their columns: the shifted columns fall outside `[0, E]`. Here the
hypothesis is only that `ψ_m` vanishes there (`GoodZ`): a relation `x s - y t = e` that lands in
`[0, D]` after the offset `b` meets a zero of `ψ_m` at `j - x` (the terms of `U` and `W`) and at
`i + y` (the terms of `V`). `corner_flat_good` is the corner inequality under that hypothesis.

Notes: notes/coordinated-proof/README.md, Theorem 4A.6i.
-/

open Polynomial Finset

namespace Quinary

namespace CornerShift

open Corner

/-- An offset `b` whose relation terms all meet zeros of `ψ_m`. -/
def GoodZ (m D E s t i j b : ℕ) : Prop :=
  ∀ x y e : ℤ, x * s - y * t = e → |y| ≤ E → |e| ≤ D → 0 ≤ (b : ℤ) + e → (b : ℤ) + e ≤ D →
    (x = 0 ∧ y = 0 ∧ e = 0)
      ∨ ((∀ n : ℕ, (n : ℤ) = j - x → (psi m).coeff n = 0)
        ∧ (∀ n : ℕ, (n : ℤ) = i + y → (psi m).coeff n = 0))

section termsZ

variable {m s t D E k i j b : ℕ}

/-- The terms of `U` vanish except the intended one. -/
lemma termsZ_U (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (hEs : E < s)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZ m D E s t i j b) :
    ∀ j' k' b' : ℕ, t * j' + s * k' + b' = k * s * t + i * t + j * s + b →
      (j' ≠ s * k + i ∨ k' ≠ j) → (psi m).coeff k' * (cyclotomic m ℤ).coeff b' = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro j' k' b' heq hne
  by_contra hc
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
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h
  · rcases hne with hne | hne <;> omega
  · exact hc (by rw [h.1 k' (by omega), zero_mul])

/-- The terms of `V` vanish except the intended one. -/
lemma termsZ_V (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZ m D E s t i j b) :
    ∀ j' k' b' : ℕ, s * j' + t * k' + b' = k * s * t + i * t + j * s + b →
      (j' ≠ t * k + j ∨ k' ≠ i) → (psi m).coeff k' * (cyclotomic m ℤ).coeff b' = 0 := by
  have hm0 : 0 < m := by omega
  have hDE : (psi m).natDegree = E := by have := psi_natDegree hm0; omega
  intro j' k' b' heq hne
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
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h
  · rcases hne with hne | hne
    · have : (j' : ℤ) = ((t * k + j : ℕ) : ℤ) := by push_cast; omega
      exact hne (by exact_mod_cast this)
    · omega
  · exact hc (by rw [h.2 k' (by omega), zero_mul])

/-- The terms of `W` vanish except the intended one. -/
lemma termsZ_W (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (h2E : 2 * E + 1 ≤ s)
    (hi : i ≤ E) (hj : j ≤ E) (hbD : b ≤ D)
    (hG : GoodZ m D E s t i j b) :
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
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h
  · rcases hne with hne | hne | hne <;> omega
  · exact hc (by rw [h.1 k' (by omega), zero_mul, mul_zero])

end termsZ

/-- **The corner inequality with relation terms killed by zeros of `ψ_m`.** Same as
`corner_flat_shift`, with the hypothesis on the offset `b ∈ {0, D}` stated directly: every
relation term that lands in `[0, D]` is trivial or meets a zero of `ψ_m` at both shifted
columns `j - x` and `i + y` (`GoodZ`). -/
theorem corner_flat_good {m s t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m) (hst : s < t)
    (h2 : 2 * m.totient * (m - m.totient) < s)
    (hflat : ∀ x, |(cyclotomic (m * s * t) ℤ).coeff x| ≤ 1) (k i j : ℕ)
    (hi : i ≤ m - m.totient) (hj : j ≤ m - m.totient) {b : ℕ} (hb : b = 0 ∨ b = m.totient)
    (hG : GoodZ m m.totient (m - m.totient) s t i j b) :
    |(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
        - (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)| ≤ 2
    ∧ |(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
        + (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)
        + (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j| ≤ 2 := by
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
  have hbD : b ≤ D := by omega
  have hab : (cyclotomic m ℤ).coeff b = 1 := by
    rcases hb with h | h
    · rw [h]; exact cyclotomic_coeff_zero ℤ hm
    · rw [h, hD, ← natDegree_cyclotomic m ℤ]; exact (cyclotomic.monic m ℤ).coeff_natDegree
  set n := k * s * t + i * t + j * s + b with hn
  have hU : U m s t n = -(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i) := by
    rw [coeff_one_shift hm hs ht hsm htms (jB := s * k + i) (k0 := j) (b0 := b) (by ring)
      (termsZ_U hm hD hE hs ht hst hDs hEs hi hj hbD hG), hab]
    ring
  have hV : U m t s n = -(psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j) := by
    rw [coeff_one_shift hm ht hs htm hsmt (jB := t * k + j) (k0 := i) (b0 := b) (by ring)
      (termsZ_V hm hD hE hi hj hbD hG), hab]
    ring
  have hW : U m s t n - (if m * t ≤ n then U m s t (n - m * t) else 0)
      = (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j := by
    rw [coeff_four_shift hm hs ht hsm htms (k0 := k) (i0 := i) (j0 := j) (b0 := b)
      (by ring) (termsZ_W hm hD hE hs ht hst hDs h2E hi hj hbD hG), hab, mul_one]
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
