import Math.NumberTheory.Cyclotomic.Quinary.Corner

/-!
# Four corners at an offset, with the relation terms

Setting of `Corner.lean`: `m ≥ 2`, `D = φ(m)`, `E = m - D`, `A = Φ_m` with coefficients `a`,
`ψ = ψ_m`, primes `s < t` not dividing `m`, `F = Φ_{mst}` with coefficients `f`.
At a position `n = k s t + i t + j s + b` (eq:corner of notes/quinary-not-flat, §"Two
differences at once") the three values
`U = f(n) - f(n - ms)`, `V = f(n) - f(n - mt)` and `W = U(n) - U(n - mt)`
are sums over the terms of
`(X^{ms} - 1) F = Φ_{ms}(X^t) A(X) ψ(X^s)` and
`(X^{ms} - 1)(X^{mt} - 1) F = A(X^{st}) ψ(X^t) ψ(X^s) A(X)`.

* `coeff_one_shift`, `coeff_four_shift`: if every term other than the intended one has a zero
  factor `ψ(·) a(·)`, then `U = -a(b) ψ(j) [X^{sk+i}]Φ_{ms}` and
  `W = a(k) ψ(i) ψ(j) a(b)`. No spacing hypothesis: the hypothesis is exactly that the other
  terms vanish.
* `rel_cases` (Lemma lem:direction, in the form used here): for `s > 2DE` all relations
  `x s - y t = e` with `|y| ≤ E`, `|e| ≤ D` have `x, y, e` of one sign pattern: `y ≥ 1` forces
  `x ≥ y` and one fixed sign of `e` (and `y ≤ -1` the opposite), and `y` is beyond `i₀` when
  there is no relation with `1 ≤ y ≤ i₀` (`Spacing D i₀ s t`).
* `corner_flat_shift`: **the corner inequality without the spacing hypothesis.** For
  `s > 2DE`, `Spacing D i₀ s t` (no relation `|d t - c s| ≤ D` with `1 ≤ d ≤ i₀`), and columns
  `(i, j)` in `[0, E]` with `i ≤ i₀`, `E ≤ j + i₀` (the class of `s` at the low column) or
  `j ≤ i₀`, `E ≤ i + i₀` (at the high column): if `F` is flat then
  `|ψ(j) [X^{sk+i}]Φ_{ms} + ψ(i) [X^{tk+j}]Φ_{mt} + a(k) ψ(i) ψ(j)| ≤ 2`.
  The offset is `b = 0` or `b = D` (`a(0) = a(D) = 1`): Joris's endpoint observation, one
  offset removes the relation terms of one sign, the columns remove the other sign.
* `spacing_of_primitive`: a primitive relation `l s - d t = δ` (`gcd(l, d) = 1`) with
  `i₀ < d ≤ E`, `|δ| ≤ D` gives `Spacing D i₀ s t` for `s > 2DE`; so the hypothesis reads
  "the primitive relation has `d > i₀`", as in Theorem 4A.6e.

Notes: notes/coordinated-proof/README.md, Theorems 4A.6e, 4A.6f.
-/

open Polynomial Finset

namespace Quinary

namespace CornerShift

open Corner

/-- `ψ_{mu}(x) = Σ_{k'} ψ_m(k') a_m(x - u k')`. -/
lemma psi_mul_coeff {m u : ℕ} (hm0 : 0 < m) (hu : u.Prime) (hdiv : ¬ u ∣ m) (x : ℕ) :
    (psi (m * u)).coeff x = ∑ k' ∈ range (x + 1),
      if u * k' ≤ x then (psi m).coeff k' * (cyclotomic m ℤ).coeff (x - u * k') else 0 := by
  rw [psi_mul_prime hm0 hu hdiv, mul_comm, coeff_expand_mul hu.pos _ _ le_rfl]

/-- **One corner at an offset.** If every term `(j', k', b')` of `Φ_{mu}(X^v) ψ_{mu}(X)` at `n`
other than `(jB, k0, b0)` has `ψ_m(k') a_m(b') = 0`, then
`f(n) - f(n - mu) = -a_m(b0) ψ_m(k0) [X^{jB}]Φ_{mu}`. -/
theorem coeff_one_shift {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hv : v.Prime) (hdiv : ¬ u ∣ m)
    (hvdiv : ¬ v ∣ m * u) {n jB k0 b0 : ℕ} (hn : n = v * jB + u * k0 + b0)
    (H : ∀ j' k' b' : ℕ, v * j' + u * k' + b' = n → (j' ≠ jB ∨ k' ≠ k0) →
      (psi m).coeff k' * (cyclotomic m ℤ).coeff b' = 0) :
    U m u v n = -(cyclotomic m ℤ).coeff b0 * (psi m).coeff k0 * (cyclotomic (m * u) ℤ).coeff jB := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < m * u := Nat.mul_pos hm0 hu.pos
  have hAB : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1)
      = expand ℤ v (cyclotomic (m * u) ℤ) * psi (m * u) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hn0]
    ring
  have h := congrArg (fun f => f.coeff n) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  have hjB : v * jB ≤ n := by omega
  have hjBn : jB ∈ range (n + 1) := mem_range.2 (by
    have : jB ≤ v * jB := Nat.le_mul_of_pos_left _ hv.pos
    omega)
  have hk0 : k0 ≤ u * k0 := Nat.le_mul_of_pos_left _ hu.pos
  rw [coeff_expand_mul hv.pos _ _ (le_refl n), sum_eq_single_of_mem jB hjBn] at h
  · rw [if_pos hjB, psi_mul_coeff hm0 hu hdiv,
      sum_eq_single_of_mem k0 (mem_range.2 (by omega))] at h
    · rw [if_pos (show u * k0 ≤ n - v * jB by omega), show n - v * jB - u * k0 = b0 by omega] at h
      unfold U
      linear_combination -h
    · intro k' _ hk'
      split_ifs with hle
      · rw [H jB k' (n - v * jB - u * k') (by omega) (Or.inr hk')]
      · rfl
  · intro j' _ hj'
    split_ifs with hle
    · rw [psi_mul_coeff hm0 hu hdiv, sum_eq_zero, mul_zero]
      intro k' _
      split_ifs with hle'
      · rw [H j' k' (n - v * j' - u * k') (by omega) (Or.inl hj')]
      · rfl
    · rfl

/-- **Four corners at an offset.** If every term `(k'', i', k', b')` of
`Φ_m(X^{uv}) ψ_m(X^v) ψ_m(X^u) Φ_m(X)` at `n` other than `(k0, i0, j0, b0)` vanishes, then
`U(n) - U(n - mv) = a_m(k0) ψ_m(i0) ψ_m(j0) a_m(b0)`. -/
theorem coeff_four_shift {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hv : v.Prime)
    (hdiv : ¬ u ∣ m) (hvdiv : ¬ v ∣ m * u) {n k0 i0 j0 b0 : ℕ}
    (hn : n = v * (u * k0 + i0) + u * j0 + b0)
    (H : ∀ k'' i' k' b' : ℕ, v * (u * k'' + i') + u * k' + b' = n →
      (k'' ≠ k0 ∨ i' ≠ i0 ∨ k' ≠ j0) →
      (cyclotomic m ℤ).coeff k'' * (psi m).coeff i' * ((psi m).coeff k' * (cyclotomic m ℤ).coeff b')
        = 0) :
    U m u v n - (if m * v ≤ n then U m u v (n - m * v) else 0)
      = (cyclotomic m ℤ).coeff k0 * (psi m).coeff i0 * (psi m).coeff j0
          * (cyclotomic m ℤ).coeff b0 := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < m * u := Nat.mul_pos hm0 hu.pos
  have hAB : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1)
      = expand ℤ v (cyclotomic (m * u) ℤ) * psi (m * u) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hn0]
    ring
  have hQ : cyclotomic (m * u) ℤ * (X ^ m - 1) = expand ℤ u (cyclotomic m ℤ) * psi m := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hu hdiv, ← cyclotomic_mul_psi hm0]
    ring
  have hG : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1) * (X ^ (m * v) - 1)
      = expand ℤ v (expand ℤ u (cyclotomic m ℤ) * psi m) * psi (m * u) := by
    rw [hAB, ← hQ, map_mul, map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm v m]
    ring
  have hL : (cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1) * (X ^ (m * v) - 1)).coeff n
      = U m u v n - (if m * v ≤ n then U m u v (n - m * v) else 0) := by
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', U]
    split_ifs <;> ring
  -- the coefficient of `expand u Φ_m * ψ_m` at `j'` times that of `ψ_{mu}` at `n - v j'`
  have hprod : ∀ j', v * j' ≤ n →
      (expand ℤ u (cyclotomic m ℤ) * psi m).coeff j' * (psi (m * u)).coeff (n - v * j')
        = ∑ k'' ∈ range (j' + 1), ∑ k' ∈ range (n - v * j' + 1),
            (if u * k'' ≤ j' then (cyclotomic m ℤ).coeff k'' * (psi m).coeff (j' - u * k'') else 0)
            * (if u * k' ≤ n - v * j' then
                (psi m).coeff k' * (cyclotomic m ℤ).coeff (n - v * j' - u * k') else 0) := by
    intro j' _
    rw [coeff_expand_mul hu.pos _ _ le_rfl, psi_mul_coeff hm0 hu hdiv, sum_mul_sum]
  rw [← hL, hG, coeff_expand_mul hv.pos _ _ (le_refl n)]
  have hjB : v * (u * k0 + i0) ≤ n := by omega
  have hjBn : u * k0 + i0 ∈ range (n + 1) := mem_range.2 (by
    have : u * k0 + i0 ≤ v * (u * k0 + i0) := Nat.le_mul_of_pos_left _ hv.pos
    omega)
  have hk0 : k0 ≤ u * k0 := Nat.le_mul_of_pos_left _ hu.pos
  have hj0 : j0 ≤ u * j0 := Nat.le_mul_of_pos_left _ hu.pos
  rw [sum_eq_single_of_mem (u * k0 + i0) hjBn]
  · rw [if_pos hjB, hprod _ hjB,
      sum_eq_single_of_mem k0 (mem_range.2 (by omega))]
    · rw [sum_eq_single_of_mem j0 (mem_range.2 (by omega)),
        if_pos (show u * k0 ≤ u * k0 + i0 by omega),
        if_pos (show u * j0 ≤ n - v * (u * k0 + i0) by omega), show u * k0 + i0 - u * k0 = i0 by omega,
        show n - v * (u * k0 + i0) - u * j0 = b0 by omega]
      · ring
      · intro k' _ hk'
        rw [if_pos (by omega)]
        split_ifs with hle
        · have := H k0 (u * k0 + i0 - u * k0) k' (n - v * (u * k0 + i0) - u * k')
            (by rw [show u * k0 + i0 - u * k0 = i0 by omega]; omega) (Or.inr (Or.inr hk'))
          linear_combination this
        · rw [mul_zero]
    · intro k'' _ hk''
      refine sum_eq_zero fun k' _ => ?_
      split_ifs with h1 h2
      · have := H k'' (u * k0 + i0 - u * k'') k' (n - v * (u * k0 + i0) - u * k')
          (by rw [show u * k'' + (u * k0 + i0 - u * k'') = u * k0 + i0 by omega]; omega)
          (Or.inl hk'')
        linear_combination this
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  · intro j' _ hj'
    split_ifs with hle
    · rw [hprod _ hle]
      refine sum_eq_zero fun k'' _ => sum_eq_zero fun k' _ => ?_
      split_ifs with h1 h2
      · have hne : k'' ≠ k0 ∨ j' - u * k'' ≠ i0 := by
          by_contra hc
          push_neg at hc
          obtain ⟨rfl, hc2⟩ := hc
          exact hj' (by omega)
        have := H k'' (j' - u * k'') k' (n - v * j' - u * k')
          (by rw [show u * k'' + (j' - u * k'') = j' by omega]; omega)
          (hne.elim Or.inl (fun h => Or.inr (Or.inl h)))
        linear_combination this
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · rfl

/-! ## Relations `x s - y t = e` -/

/-- The relations with `y ≥ 1`. -/
lemma rel_pos {D E i0 s t : ℕ} (hDs : D < s) (hst : s < t) (h2 : 2 * D * E < s)
    (hsp : Spacing D i0 s t) (hcop : Nat.Coprime s t) (hEs : E < s)
    {x y e : ℤ} (hrel : x * s - y * t = e) (hy1 : 1 ≤ y) (hyE : y ≤ E) (he : |e| ≤ D) :
    i0 < y ∧ y ≤ x ∧ e ≠ 0 ∧
      ∀ x' y' e' : ℤ, x' * s - y' * t = e' → 1 ≤ y' → y' ≤ E → |e'| ≤ D → 0 < e' → 0 < e := by
  have hs0 : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
  have hst' : (s : ℤ) < t := by exact_mod_cast hst
  have hDs' : (D : ℤ) < s := by exact_mod_cast hDs
  have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
  have heD := abs_le.1 he
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have := hsp y x hy1 hc
    rw [show y * (t : ℤ) - x * s = -e by linarith, abs_neg] at this
    linarith
  · by_contra hc
    push_neg at hc
    have h1 : x * (s : ℤ) ≤ (y - 1) * s := mul_le_mul_of_nonneg_right (by omega) hs0.le
    have h3 : y * (s : ℤ) + y ≤ y * t := by nlinarith
    nlinarith
  · intro he0
    rw [he0] at hrel
    have hdvd : (s : ℤ) ∣ y * t := ⟨x, by linarith⟩
    have hcop' : IsCoprime (s : ℤ) t := Nat.isCoprime_iff_coprime.2 hcop
    have hsy : (s : ℤ) ∣ y := hcop'.dvd_of_dvd_mul_right hdvd
    have := Int.le_of_dvd (by omega) hsy
    have hE : (E : ℤ) < s := by exact_mod_cast hEs
    omega
  · intro x' y' e' hrel' hy1' hyE' he' he'0
    have he'D := abs_le.1 he'
    have hkey : y * e' - y' * e = (y * x' - y' * x) * s := by
      rw [← hrel, ← hrel']; ring
    have hb1 : |y * e'| ≤ (E : ℤ) * D := by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < y)]
      exact mul_le_mul (by omega) he' (abs_nonneg _) (by positivity)
    have hb2 : |y' * e| ≤ (E : ℤ) * D := by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < y')]
      exact mul_le_mul (by omega) he (abs_nonneg _) (by positivity)
    have hz : y * x' - y' * x = 0 := by
      by_contra hc
      have h3 : (s : ℤ) ≤ |(y * x' - y' * x) * s| := by
        rw [abs_mul, abs_of_pos hs0]
        have : 1 ≤ |y * x' - y' * x| := Int.one_le_abs hc
        nlinarith
      rw [← hkey] at h3
      have h4 := abs_sub (y * e') (y' * e)
      linarith
    rw [hz, zero_mul] at hkey
    have : 0 < y * e' := mul_pos (by omega) he'0
    by_contra hc
    push_neg at hc
    have : y' * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hc
    linarith

/-- **Relations, all cases.** With `P` = "some relation with `1 ≤ y ≤ E` has `e > 0`": a
relation `x s - y t = e` with `|y| ≤ E`, `|e| ≤ D` is trivial, or has `i₀ < y ≤ x` and
`e > 0 ↔ P`, or has `x ≤ y < -i₀` and `e < 0 ↔ P`. -/
lemma rel_cases {D E i0 s t : ℕ} (hDs : D < s) (hst : s < t) (h2 : 2 * D * E < s)
    (hsp : Spacing D i0 s t) (hcop : Nat.Coprime s t) (hEs : E < s)
    {x y e : ℤ} (hrel : x * s - y * t = e) (hy : |y| ≤ E) (he : |e| ≤ D) :
    (x = 0 ∧ y = 0 ∧ e = 0)
    ∨ (i0 < y ∧ y ≤ x ∧
        ((∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e') → 0 < e) ∧
        (¬ (∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e') → e < 0))
    ∨ (y < -i0 ∧ x ≤ y ∧
        ((∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e') → e < 0) ∧
        (¬ (∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e') → 0 < e)) := by
  have hyE := abs_le.1 hy
  rcases lt_trichotomy y 0 with hneg | hzero | hpos
  · have hrel' : (-x) * s - (-y) * t = -e := by rw [← hrel]; ring
    obtain ⟨h1, h2', h3, h4⟩ := rel_pos hDs hst h2 hsp hcop hEs hrel' (by omega) (by omega)
      (by rw [abs_neg]; exact he)
    refine Or.inr (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
    · rintro ⟨x', y', e', hr, hy1, hyE', he', he0⟩
      have := h4 x' y' e' hr hy1 hyE' he' he0
      omega
    · intro hP
      by_contra hc
      push_neg at hc
      have he0 : e < 0 := lt_of_le_of_ne hc (fun h => h3 (by rw [h]; simp))
      exact hP ⟨-x, -y, -e, hrel', by omega, by omega, by rw [abs_neg]; exact he, by omega⟩
  · subst hzero
    have hs0 : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
    have hDs' : (D : ℤ) < s := by exact_mod_cast hDs
    have hx : x = 0 := by
      by_contra hc
      have : (s : ℤ) ≤ |x * s| := by
        rw [abs_mul, abs_of_pos hs0]
        have : 1 ≤ |x| := Int.one_le_abs hc
        nlinarith
      rw [show x * (s : ℤ) = e by linarith] at this
      linarith
    subst hx
    exact Or.inl ⟨rfl, rfl, by linarith⟩
  · obtain ⟨h1, h2', h3, h4⟩ := rel_pos hDs hst h2 hsp hcop hEs hrel (by omega) (by omega) he
    refine Or.inr (Or.inl ⟨h1, h2', ?_, ?_⟩)
    · rintro ⟨x', y', e', hr, hy1, hyE', he', he0⟩
      exact h4 x' y' e' hr hy1 hyE' he' he0
    · intro hP
      by_contra hc
      push_neg at hc
      exact hP ⟨x, y, e, hrel, by omega, by omega, he, lt_of_le_of_ne hc (Ne.symm h3)⟩

/-- A primitive relation with `d > i₀` leaves no relation with `1 ≤ d ≤ i₀`. -/
theorem spacing_of_primitive {D E i0 s t : ℕ} (h2 : 2 * D * E < s) (hi0 : i0 ≤ E)
    {l d δ : ℤ} (hrel : l * s - d * t = δ) (hcop : IsCoprime l d) (hd : (i0 : ℤ) < d)
    (hdE : d ≤ E) (hδ : |δ| ≤ D) : Spacing D i0 s t := by
  intro d' c hd1 hdi
  by_contra hc
  push_neg at hc
  have hs0 : (0 : ℤ) < s := by omega
  have h2' : 2 * (D : ℤ) * E < s := by exact_mod_cast h2
  set e' := d' * (t : ℤ) - c * s with he'
  have hkey : d' * δ + d * e' = (d' * l - d * c) * s := by rw [← hrel, he']; ring
  have hb1 : |d' * δ| ≤ (E : ℤ) * D := by
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d')]
    exact mul_le_mul (by omega) hδ (abs_nonneg _) (by positivity)
  have hb2 : |d * e'| ≤ (E : ℤ) * D := by
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d)]
    exact mul_le_mul (by omega) hc (abs_nonneg _) (by positivity)
  have hz : d' * l - d * c = 0 := by
    by_contra hz
    have h3 : (s : ℤ) ≤ |(d' * l - d * c) * s| := by
      rw [abs_mul, abs_of_pos hs0]
      have : 1 ≤ |d' * l - d * c| := Int.one_le_abs hz
      nlinarith
    rw [← hkey] at h3
    have h4 := abs_add_le (d' * δ) (d * e')
    linarith
  have hdvd : d ∣ d' * l := ⟨c, by linarith⟩
  have : d ∣ d' := hcop.symm.dvd_of_dvd_mul_right hdvd
  have := Int.le_of_dvd (by omega) this
  omega

/-- `Spacing` for all `d ≤ i₁` gives it for all `d ≤ i₀ ≤ i₁`. -/
lemma spacing_mono {D i0 i1 s t : ℕ} (h : i0 ≤ i1) (hsp : Spacing D i1 s t) : Spacing D i0 s t :=
  fun d c hd1 hd => hsp d c hd1 (by omega)

/-- `Spacing D i₀ s t` passes to `t' ≡ -t (mod s)`. -/
lemma spacing_neg {D i0 s t t' : ℕ} (hsp : Spacing D i0 s t) (h : (s : ℤ) ∣ t + t') :
    Spacing D i0 s t' := by
  obtain ⟨K, hK⟩ := h
  intro d c hd1 hd
  have := hsp d (d * K - c) hd1 hd
  rw [show d * (t' : ℤ) - c * s = -(d * t - (d * K - c) * s) by linear_combination d * hK,
    abs_neg]
  exact this

/-! ## The corner inequality at offset `0` or `D` -/

lemma coprime_of_lt {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s < t) : Nat.Coprime s t :=
  (Nat.coprime_primes hs ht).2 hst.ne

/-- The low column condition: the class of `s` sits at `i ≤ i₀`, the class of `t` at
`j ≥ E - i₀`. -/
def Low (E i0 i j : ℕ) : Prop := i ≤ i0 ∧ E ≤ j + i0

/-- An offset `b` is **good** when every relation term that lands in `[0, D]` is trivial or of
the sign the columns remove: `y < -i₀` for low columns, `y > i₀` otherwise. -/
def Good (D E i0 s t i j b : ℕ) : Prop :=
  ∀ x y e : ℤ, x * s - y * t = e → |y| ≤ E → |e| ≤ D → 0 ≤ (b : ℤ) + e → (b : ℤ) + e ≤ D →
    (x = 0 ∧ y = 0 ∧ e = 0) ∨ (Low E i0 i j ∧ y < -(i0 : ℤ) ∧ x ≤ y)
      ∨ (¬ Low E i0 i j ∧ (i0 : ℤ) < y ∧ y ≤ x)

/-- **The offset.** One of `b = 0`, `b = D` is good (Joris's endpoint observation). -/
lemma exists_good {D E i0 s t : ℕ} (hDs : D < s) (hst : s < t) (h2 : 2 * D * E < s)
    (hsp : Spacing D i0 s t) (hcop : Nat.Coprime s t) (hEs : E < s) (i j : ℕ) :
    ∃ b, (b = 0 ∨ b = D) ∧ Good D E i0 s t i j b := by
  classical
  set P := ∃ x' y' e' : ℤ, x' * s - y' * t = e' ∧ 1 ≤ y' ∧ y' ≤ E ∧ |e'| ≤ D ∧ 0 < e' with hP
  by_cases hlow : Low E i0 i j
  · refine ⟨if P then D else 0, by split_ifs <;> simp, fun x y e hrel hy he hb0 hbD => ?_⟩
    rcases rel_cases hDs hst h2 hsp hcop hEs hrel hy he with h | h | h
    · exact Or.inl h
    · exfalso
      by_cases hp : P
      · have := h.2.2.1 hp; rw [if_pos hp] at hbD; omega
      · have := h.2.2.2 hp; rw [if_neg hp] at hb0; push_cast at hb0; omega
    · exact Or.inr (Or.inl ⟨hlow, h.1, h.2.1⟩)
  · refine ⟨if P then 0 else D, by split_ifs <;> simp, fun x y e hrel hy he hb0 hbD => ?_⟩
    rcases rel_cases hDs hst h2 hsp hcop hEs hrel hy he with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hlow, h.1, h.2.1⟩)
    · exfalso
      by_cases hp : P
      · have := h.2.2.1 hp; rw [if_pos hp] at hb0; push_cast at hb0; omega
      · have := h.2.2.2 hp; rw [if_neg hp] at hbD; omega

section terms

variable {m s t D E i0 k i j b : ℕ}

/-- The terms of `U` vanish except the intended one. -/
lemma terms_U (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (hEs : E < s)
    (hi : i ≤ E) (hj : j ≤ E) (hcol : Low E i0 i j ∨ (j ≤ i0 ∧ E ≤ i + i0)) (hbD : b ≤ D)
    (hG : Good D E i0 s t i j b) :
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
  unfold Low at hcol
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h
  · rcases hne with hne | hne <;> omega
  · unfold Low at h; omega
  · unfold Low at h; omega

/-- The terms of `V` vanish except the intended one. -/
lemma terms_V (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hi : i ≤ E) (hj : j ≤ E) (hcol : Low E i0 i j ∨ (j ≤ i0 ∧ E ≤ i + i0)) (hbD : b ≤ D)
    (hG : Good D E i0 s t i j b) :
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
  unfold Low at hcol
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h
  · rcases hne with hne | hne
    · have : (j' : ℤ) = ((t * k + j : ℕ) : ℤ) := by push_cast; omega
      exact hne (by exact_mod_cast this)
    · omega
  · unfold Low at h; omega
  · unfold Low at h; omega

/-- The terms of `W` vanish except the intended one. -/
lemma terms_W (hm : 2 ≤ m) (hD : D = m.totient) (hE : E = m - m.totient)
    (hs : s.Prime) (ht : t.Prime) (hst : s < t) (hDs : D < s) (h2E : 2 * E + 1 ≤ s)
    (hi : i ≤ E) (hj : j ≤ E) (hcol : Low E i0 i j ∨ (j ≤ i0 ∧ E ≤ i + i0)) (hbD : b ≤ D)
    (hG : Good D E i0 s t i j b) :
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
  unfold Low at hcol
  rcases hG _ _ _ hrel hy he (by omega) (by omega) with h | h | h
  · rcases hne with hne | hne | hne <;> omega
  · unfold Low at h; omega
  · unfold Low at h; omega

end terms

/-- **The corner inequality without spacing.** Let `m ≥ 2`, `D = φ(m)`, `E = m - D`, primes
`s < t` not dividing `m` with `2DE < s`, and `Spacing D i₀ s t` (no `|d t - c s| ≤ D` with
`1 ≤ d ≤ i₀`). Let the columns `i, j ≤ E` satisfy `i ≤ i₀`, `E ≤ j + i₀` or `j ≤ i₀`,
`E ≤ i + i₀`. If `Φ_{mst}` is flat then, for every row `k`,
`|ψ(j) [X^{sk+i}]Φ_{ms} - ψ(i) [X^{tk+j}]Φ_{mt}| ≤ 2` and
`|ψ(j) [X^{sk+i}]Φ_{ms} + ψ(i) [X^{tk+j}]Φ_{mt} + a(k) ψ(i) ψ(j)| ≤ 2`. -/
theorem corner_flat_shift {m s t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m) (hst : s < t)
    (h2 : 2 * m.totient * (m - m.totient) < s) {i0 : ℕ}
    (hsp : Spacing m.totient i0 s t)
    (hflat : ∀ x, |(cyclotomic (m * s * t) ℤ).coeff x| ≤ 1) (k i j : ℕ)
    (hi : i ≤ m - m.totient) (hj : j ≤ m - m.totient)
    (hcol : (i ≤ i0 ∧ m - m.totient ≤ j + i0) ∨ (j ≤ i0 ∧ m - m.totient ≤ i + i0)) :
    |(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
        - (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)| ≤ 2
    ∧ |(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
        + (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)
        + (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j| ≤ 2 := by
  have hm0 : 0 < m := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = m.totient := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = m - m.totient := ⟨_, rfl⟩
  rw [← hE, ← hD] at h2
  rw [← hD] at hsp
  rw [← hE] at hi hj hcol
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
  have hcop := coprime_of_lt hs ht hst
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
  obtain ⟨b, hb, hG⟩ := exists_good hDs hst h2 hsp hcop hEs i j
  have hbD : b ≤ D := by omega
  have hab : (cyclotomic m ℤ).coeff b = 1 := by
    rcases hb with h | h
    · rw [h]; exact cyclotomic_coeff_zero ℤ hm
    · rw [h, hD, ← natDegree_cyclotomic m ℤ]; exact (cyclotomic.monic m ℤ).coeff_natDegree
  have hcol' : Low E i0 i j ∨ (j ≤ i0 ∧ E ≤ i + i0) := hcol
  set n := k * s * t + i * t + j * s + b with hn
  have hU : U m s t n = -(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i) := by
    rw [coeff_one_shift hm hs ht hsm htms (jB := s * k + i) (k0 := j) (b0 := b) (by ring)
      (terms_U hm hD hE hs ht hst hDs hEs hi hj hcol' hbD hG), hab]
    ring
  have hV : U m t s n = -(psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j) := by
    rw [coeff_one_shift hm ht hs htm hsmt (jB := t * k + j) (k0 := i) (b0 := b) (by ring)
      (terms_V hm hD hE hi hj hcol' hbD hG), hab]
    ring
  have hW : U m s t n - (if m * t ≤ n then U m s t (n - m * t) else 0)
      = (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j := by
    rw [coeff_four_shift hm hs ht hsm htms (k0 := k) (i0 := i) (j0 := j) (b0 := b)
      (by ring) (terms_W hm hD hE hs ht hst hDs h2E hi hj hcol' hbD hG), hab, mul_one]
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
