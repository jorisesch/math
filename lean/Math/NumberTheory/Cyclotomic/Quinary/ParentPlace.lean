import Math.NumberTheory.Cyclotomic.Quinary.ParentLone

/-!
# Parents at a lone place (Case III)

`ParentLone.lean` finds a monomial of `ψ_{mu}` alone in its class modulo `v` at a vertex of a
box, which needs `v` above the box bound (at least `2 φ(m) (m - φ(m))` for `ψ_{mu} =
Φ_m(X) ψ_m(X^u)`). Here the lone monomial may sit anywhere.

Write `ψ_{mu} = Φ_m(X) ψ_m(X^u)`, so the coefficient of `X^h` is
`∑_{i + uj = h} a_m(i) ψ_m(j)`. Call `(i₀, j₀)` a *lone place* modulo `v` when
`a_m(i₀) ψ_m(j₀) ≠ 0` and no other pair `(i, j)` with `a_m(i) ψ_m(j) ≠ 0` has
`i + uj ≡ i₀ + uj₀ (mod v)`. Then `e = i₀ + uj₀` is a monomial of `ψ_{mu}` with coefficient
`a_m(i₀) ψ_m(j₀) ≠ 0` alone in its class, and the parent identity gives
`c a_{mu}(k) = a_{muv}(·) - a_{muv}(·)` with an integer `c ≠ 0`. So a flat `Φ_{muv}` forces
`A(mu) ≤ 2` (`parent_height_place`). No bound on `v` is needed.

Case III of the coordinated proof (§4B) asks for such places in both directions,
`(u, v) = (s, t)` and `(t, s)`. The explicit criterion of §4B uses an end `i₀ ∈ {0, φ(m)}` of
`Φ_m` and only `supp Φ_m ⊆ [0, φ(m)]` (`parent_height_end`).
-/

open Polynomial Finset

namespace Quinary

/-- The coefficients of `ψ_{mu} = Φ_m(X) ψ_m(X^u)`. -/
lemma psi_mul_coeff {m u : ℕ} (hm : 0 < m) (hu : u.Prime) (hdiv : ¬ u ∣ m) (h : ℕ) :
    (psi (m * u)).coeff h
      = ∑ j ∈ range (h + 1),
          if u * j ≤ h then (psi m).coeff j * (cyclotomic m ℤ).coeff (h - u * j) else 0 := by
  rw [psi_mul_prime hm hu hdiv, mul_comm, coeff_expand_mul hu.pos _ _ (le_refl h)]

/-- **Parents at a lone place.** Let `m ≥ 2`, `u ∤ m` and `v ∤ mu` be primes. If `(i₀, j₀)` is a
lone place modulo `v` (see the module docstring) and `Φ_{muv}` is flat, then `Φ_{mu}` has
height at most `2`. -/
theorem parent_height_place {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvdiv : ¬ v ∣ m * u) {i₀ j₀ : ℕ}
    (hi₀ : (cyclotomic m ℤ).coeff i₀ ≠ 0) (hj₀ : (psi m).coeff j₀ ≠ 0)
    (hlone : ∀ i j, (cyclotomic m ℤ).coeff i ≠ 0 → (psi m).coeff j ≠ 0 →
      (i + u * j) % v = (i₀ + u * j₀) % v → i = i₀ ∧ j = j₀)
    (hflat : ∀ k, |(cyclotomic (m * u * v) ℤ).coeff k| ≤ 1) (k : ℕ) :
    |(cyclotomic (m * u) ℤ).coeff k| ≤ 2 := by
  have hm0 : 0 < m := by omega
  set e := i₀ + u * j₀ with he
  -- every monomial of `ψ_{mu}` comes from a pair `(i, j)` with `a_m(i) ψ_m(j) ≠ 0`
  have hsupp : ∀ h, (psi (m * u)).coeff h ≠ 0 → ∃ j, u * j ≤ h ∧ (psi m).coeff j ≠ 0 ∧
      (cyclotomic m ℤ).coeff (h - u * j) ≠ 0 := by
    intro h hh
    rw [psi_mul_coeff hm0 hu hdiv] at hh
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    split_ifs at hj with hle
    · exact ⟨j, hle, left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩
    · exact absurd rfl hj
  have halone : ∀ h, (psi (m * u)).coeff h ≠ 0 → h % v = e % v → h = e := by
    intro h hh hmod
    obtain ⟨j, hle, hj, hi⟩ := hsupp h hh
    have hh' : h - u * j + u * j = h := Nat.sub_add_cancel hle
    obtain ⟨h1, h2⟩ := hlone _ _ hi hj (by rw [hh', hmod])
    rw [← hh', h1, h2]
  have hval : (psi (m * u)).coeff e = (psi m).coeff j₀ * (cyclotomic m ℤ).coeff i₀ := by
    rw [psi_mul_coeff hm0 hu hdiv, sum_eq_single j₀]
    · rw [if_pos (by omega), show e - u * j₀ = i₀ by omega]
    · intro j _ hj
      split_ifs with hle
      · by_contra hne
        have hh' : e - u * j + u * j = e := Nat.sub_add_cancel hle
        obtain ⟨-, h2⟩ := hlone _ _ (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne)
          (by rw [hh'])
        exact hj h2
      · rfl
    · intro hj
      exact absurd (mem_range.2 (by
        have : j₀ ≤ u * j₀ := Nat.le_mul_of_pos_left j₀ hu.pos
        omega)) hj
  have hc : (psi (m * u)).coeff e ≠ 0 := by rw [hval]; exact mul_ne_zero hj₀ hi₀
  have h := coeff_parent_lone (Nat.mul_pos hm0 hu.pos) hv hvdiv halone k
  set c := (psi (m * u)).coeff e
  have h1 := hflat (e + v * k)
  have h2 := hflat (e + v * k - m * u)
  have hd : |c * (cyclotomic (m * u) ℤ).coeff k| ≤ 2 := by
    rw [h]
    split_ifs
    · calc _ ≤ |(cyclotomic (m * u * v) ℤ).coeff (e + v * k - m * u)|
              + |(cyclotomic (m * u * v) ℤ).coeff (e + v * k)| := abs_sub _ _
        _ ≤ 2 := by linarith
    · rw [zero_sub, abs_neg]; linarith
  have hc1 : 1 ≤ |c| := Int.one_le_abs hc
  rw [abs_mul] at hd
  nlinarith [abs_nonneg ((cyclotomic (m * u) ℤ).coeff k)]

/-- **Parents at an end of `Φ_m`** (the explicit criterion of §4B). Let `m ≥ 2`, `u ∤ m` and
`v ∤ mu` be primes with `φ(m) < v`, let `i₀ ∈ {0, φ(m)}` and `ψ_m(j₀) ≠ 0`. Suppose no other
`j` with `ψ_m(j) ≠ 0` and no `i ≤ φ(m)` have `i + uj ≡ i₀ + uj₀ (mod v)`. If `Φ_{muv}` is flat,
then `Φ_{mu}` has height at most `2`. This uses only `supp Φ_m ⊆ [0, φ(m)]`. -/
theorem parent_height_end {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvdiv : ¬ v ∣ m * u) (hDv : m.totient < v) {i₀ j₀ : ℕ}
    (hi₀ : i₀ = 0 ∨ i₀ = m.totient) (hj₀ : (psi m).coeff j₀ ≠ 0)
    (hlone : ∀ j, (psi m).coeff j ≠ 0 → j ≠ j₀ → ∀ i ≤ m.totient,
      (i + u * j) % v ≠ (i₀ + u * j₀) % v)
    (hflat : ∀ k, |(cyclotomic (m * u * v) ℤ).coeff k| ≤ 1) (k : ℕ) :
    |(cyclotomic (m * u) ℤ).coeff k| ≤ 2 := by
  have hend : (cyclotomic m ℤ).coeff i₀ ≠ 0 := by
    rcases hi₀ with rfl | rfl
    · rw [cyclotomic_coeff_zero ℤ (by omega : 1 < m)]; exact one_ne_zero
    · have := (cyclotomic.monic m ℤ).leadingCoeff
      rw [leadingCoeff, natDegree_cyclotomic] at this
      rw [this]; exact one_ne_zero
  have hi₀D : i₀ ≤ m.totient := by rcases hi₀ with rfl | rfl <;> omega
  refine parent_height_place hm hu hdiv hv hvdiv hend hj₀ (fun i j hi hj hmod => ?_) hflat k
  have hiD : i ≤ m.totient := by
    by_contra hlt
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega))
  by_cases hjj : j = j₀
  · subst hjj
    refine ⟨?_, rfl⟩
    -- `i ≡ i₀ (mod v)` with both below `v`
    have key : i ≡ i₀ [MOD v] := Nat.ModEq.add_right_cancel' (u * j) hmod
    unfold Nat.ModEq at key
    rwa [Nat.mod_eq_of_lt (by omega : i < v), Nat.mod_eq_of_lt (by omega : i₀ < v)] at key
  · exact absurd hmod (hlone j hj hjj i hiD)

end Quinary
