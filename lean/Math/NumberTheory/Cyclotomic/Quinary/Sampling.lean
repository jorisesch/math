import Math.NumberTheory.Cyclotomic.Quinary.Basic

/-!
# The low part of `Φ_{mt}` samples `Φ_m(X^u) / Φ_m(X)`

Let `m ≥ 2`, `t` a prime not dividing `m`, and `u = t mod m`. Let `G` be a polynomial with
`Φ_m(X^u) = Φ_m(X) G(X)` (for `gcd(u, m) = 1` it exists: for a prime `ℓ ∤ m` it is `Φ_{mℓ}`).

**Theorem** (`coeff_sample`). For `0 ≤ c < u` and `u k + c < m`,

  `[X^{t k + c}] Φ_{mt} = [X^{u k + c}] G`.

Proof: by the residue-class formula the left side is `-Σ_{j ≤ k} a_m(j) ψ_m(u(k - j) + c)`,
which is minus the coefficient of `X^{uk+c}` in `Φ_m(X^u) ψ_m(X) = (X^m - 1) G(X)`.

So, for every prime `t ≡ u (mod m)`, the coefficients of `Φ_{mt}` contain those of `G` of degree
below `m`.

**The class of `-u`** (`coeff_sample_neg`). For a prime `t ≡ -u (mod m)` with `m < t`, the top
blocks give, for `c < u`, `u L + c < m`, `L ≤ φ(m)`:

  `[X^{t (φ(m) - L) + c}] Φ_{mt} = - [X^{u L + c}] G - a_m(L) ψ_m(c)`.

**Height inheritance** (`not_flat_of_class`). For a prime `ℓ ∤ m` with `(ℓ - 1) φ(m) < 2m`
(always true for `ℓ = 2, 3`), `G = Φ_{mℓ}` and, by palindromy, every coefficient of `Φ_{mℓ}`
appears below degree `m`. So if `Φ_{mℓ}` is not flat, neither is `Φ_{mt}` for any prime
`t ≡ ℓ (mod m)`. Examples:

* `ℓ = 2`, `m` odd: `Φ_{2m}(X) = Φ_m(-X)`, so a non-flat `Φ_m` forces a non-flat `Φ_{mt}` for
  every prime `t ≡ 2 (mod m)`;
* `ℓ = 3`, `m = pqrs` with `p ≥ 5`: a flat `Φ_{pqrst}` with `t ≡ 3 (mod pqrs)` forces a flat
  `Φ_{3pqrs}`. So the class `t ≡ 3` of Elder's conjecture for `pqrs` reduces to Elder's
  conjecture for the five primes `3, p, q, r, s`.
-/

open Polynomial Finset

namespace Quinary
namespace Sampling

/-- **Sampling.** -/
theorem coeff_sample {m t u : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (hdiv : ¬ t ∣ m)
    (hu : t % m = u) (G : ℤ[X]) (hG : expand ℤ u (cyclotomic m ℤ) = cyclotomic m ℤ * G)
    {k c : ℕ} (hcu : c < u) (hn : u * k + c < m) :
    (cyclotomic (m * t) ℤ).coeff (t * k + c) = G.coeff (u * k + c) := by
  have hm0 : 0 < m := by omega
  have hut : u ≤ t := by rw [← hu]; exact Nat.mod_le t m
  have hum : u < m := by rw [← hu]; exact Nat.mod_lt t hm0
  rw [class_formula hm ht hdiv k c (by omega)]
  -- the indices do not wrap
  have hidx : ∀ j ∈ range (k + 1),
      (cyclotomic m ℤ).coeff j * (psi m).coeff ((t * (k - j) + c) % m)
        = if u * j ≤ u * k + c then
            (cyclotomic m ℤ).coeff j * (psi m).coeff (u * k + c - u * j) else 0 := by
    intro j hj
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have h1 : u * j ≤ u * k := Nat.mul_le_mul_left u hjk
    have h2 : u * (k - j) = u * k - u * j := Nat.mul_sub u k j
    rw [if_pos (by omega)]
    congr 2
    have hmod : t * (k - j) + c ≡ u * (k - j) + c [MOD m] := by
      refine Nat.ModEq.add_right _ (Nat.ModEq.mul_right _ ?_)
      rw [Nat.ModEq, hu, Nat.mod_eq_of_lt hum]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [sum_congr rfl hidx]
  -- the sum is a coefficient of `Φ_m(X^u) ψ_m`
  have hcoeff := coeff_expand_mul (ℓ := u) (by omega) (cyclotomic m ℤ) (psi m)
    (x := u * k + c) (N := u * k + c) le_rfl
  have hk : k ≤ u * k + c := by
    have : k ≤ u * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  rw [← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ u * k + c + 1))] at hcoeff
  swap
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    have : u * (k + 1) ≤ u * j := Nat.mul_le_mul_left u hj
    rw [Nat.mul_succ] at this
    rw [if_neg (by omega)]
  rw [← hcoeff, hG, mul_assoc, mul_comm G, ← mul_assoc, cyclotomic_mul_psi hm0, sub_mul,
    one_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega)]
  ring

/-- For a prime `ℓ ∤ m` and a prime `t ≡ ℓ (mod m)`:
`[X^{t k + c}] Φ_{mt} = [X^{ℓ k + c}] Φ_{mℓ}` for `c < ℓ`, `ℓ k + c < m`. -/
theorem coeff_sample_prime {m t ℓ : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (hdiv : ¬ t ∣ m)
    (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (hu : t % m = ℓ) {k c : ℕ} (hcu : c < ℓ)
    (hn : ℓ * k + c < m) :
    (cyclotomic (m * t) ℤ).coeff (t * k + c) = (cyclotomic (m * ℓ) ℤ).coeff (ℓ * k + c) :=
  coeff_sample hm ht hdiv hu _ (by rw [cyclotomic_expand_eq_cyclotomic_mul hℓ hℓm, mul_comm])
    hcu hn

/-- **Inheritance through the class of `ℓ`.** If `Φ_{mℓ}` has a coefficient of absolute value
at least `2` below degree `m`, then so has `Φ_{mt}` for every prime `t ≡ ℓ (mod m)`. -/
theorem not_flat_of_sample {m t ℓ : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (hdiv : ¬ t ∣ m)
    (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (hu : t % m = ℓ) {n : ℕ} (hn : n < m)
    (h2 : 2 ≤ |(cyclotomic (m * ℓ) ℤ).coeff n|) :
    ∃ N, 2 ≤ |(cyclotomic (m * t) ℤ).coeff N| := by
  refine ⟨t * (n / ℓ) + n % ℓ, ?_⟩
  rw [coeff_sample_prime hm ht hdiv hℓ hℓm hu (Nat.mod_lt _ hℓ.pos)
    (by rw [Nat.div_add_mod]; exact hn), Nat.div_add_mod]
  exact h2

/-- `Φ_m` is palindromic. -/
lemma cyc_symm {m : ℕ} (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m.totient) :
    (cyclotomic m ℤ).coeff (m.totient - i) = (cyclotomic m ℤ).coeff i := by
  have h := congrArg (fun f => f.coeff i) (QuaternaryBound.cyclotomic_reverse m hm)
  simp only [coeff_reverse, natDegree_cyclotomic, revAt_le hi] at h
  exact h

/-- **Sampling, the class of `-u`.** For a prime `t ≡ -u (mod m)`, `c < u`, `u L + c < m` and
`L ≤ φ(m)`:

  `[X^{t (φ(m) - L) + c}] Φ_{mt} = - [X^{u L + c}] G - a_m(L) ψ_m(c)`. -/
theorem coeff_sample_neg {m t u : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (hdiv : ¬ t ∣ m)
    (hu : t % m = m - u) (G : ℤ[X]) (hG : expand ℤ u (cyclotomic m ℤ) = cyclotomic m ℤ * G)
    (hum : u < m) (hmt : m < t) {L c : ℕ} (hcu : c < u) (hn : u * L + c < m) (hL : L ≤ m.totient) :
    (cyclotomic (m * t) ℤ).coeff (t * (m.totient - L) + c)
      = - G.coeff (u * L + c) - (cyclotomic m ℤ).coeff L * (psi m).coeff c := by
  have hm0 : 0 < m := by omega
  set d := m.totient with hd
  have hdm : d < m := Nat.totient_lt m (by omega)
  have htu : (t + u) % m = 0 := by
    rw [Nat.add_mod, hu, Nat.mod_eq_of_lt (show u < m by omega), Nat.sub_add_cancel hum.le,
      Nat.mod_self]
  have hct : c < t := by omega
  set k := d - L with hk
  set K := k + m with hK
  -- the full sum at `K` vanishes: `t K + c` is above the degree of `Φ_{mt}`
  have hcop : Nat.Coprime m t := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd ht).2 hdiv))
  have hzero : (cyclotomic (m * t) ℤ).coeff (t * K + c) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_prime ht]
    have h1 : d * (t - 1) ≤ d * t := Nat.mul_le_mul_left d (by omega)
    have h2 : d * t < m * t := Nat.mul_lt_mul_of_pos_right hdm ht.pos
    have h3 : m * t ≤ t * K := by rw [mul_comm]; exact Nat.mul_le_mul_left t (by omega)
    change d * (t - 1) < t * K + c
    omega
  rw [class_formula hm ht hdiv K c hct, neg_eq_zero] at hzero
  rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ K + 1 by omega)] at hzero
  have hfirst : ∑ j ∈ range (k + 1), (cyclotomic m ℤ).coeff j
        * (psi m).coeff ((t * (K - j) + c) % m)
      = ∑ j ∈ range (k + 1), (cyclotomic m ℤ).coeff j
        * (psi m).coeff ((t * (k - j) + c) % m) := by
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rw [show t * (K - j) + c = t * (k - j) + c + m * t by
      rw [show K - j = (k - j) + m by omega, mul_add]; ring, Nat.add_mul_mod_self_left]
  rw [hfirst] at hzero
  rw [class_formula hm ht hdiv k c hct]
  -- the tail, reflected
  have htail : ∑ j ∈ Ico (k + 1) (K + 1), (cyclotomic m ℤ).coeff j
        * (psi m).coeff ((t * (K - j) + c) % m)
      = ∑ i ∈ range L, (cyclotomic m ℤ).coeff i * (psi m).coeff (u * (L - i) + c) := by
    rw [← sum_Ico_consecutive _ (show k + 1 ≤ d + 1 by omega) (show d + 1 ≤ K + 1 by omega)]
    rw [sum_eq_zero (s := Ico (d + 1) (K + 1)), add_zero]
    swap
    · intro j hj
      rw [mem_Ico] at hj
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega), zero_mul]
    rw [sum_Ico_eq_sum_range, show d + 1 - (k + 1) = L by omega, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show k + 1 + (L - 1 - i) = d - i by omega, cyc_symm hm (by omega)]
    congr 2
    -- `t (K - (d - i)) + c ≡ u (L - i) + c (mod m)`
    set w := K - (d - i) with hw
    have hw' : w = m - (L - i) := by omega
    have h1 : t * w + c + u * w ≡ u * (L - i) + c + u * w [MOD m] := by
      have e1 : t * w + c + u * w = (t + u) * w + c := by ring
      have e2 : u * (L - i) + c + u * w = u * m + c := by
        rw [hw', show u * (L - i) + c + u * (m - (L - i)) = u * ((L - i) + (m - (L - i))) + c
          by ring, show L - i + (m - (L - i)) = m by omega]
      rw [e1, e2]
      obtain ⟨Q, hQ⟩ := Nat.dvd_of_mod_eq_zero htu
      rw [hQ, Nat.ModEq, show m * Q * w + c = c + m * (Q * w) by ring,
        show u * m + c = c + m * u by ring, Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left]
    have h2 := Nat.ModEq.add_right_cancel' (u * w) h1
    rw [h2, Nat.mod_eq_of_lt]
    have : u * (L - i) ≤ u * L := Nat.mul_le_mul_left u (by omega)
    omega
  rw [htail] at hzero
  -- compare with `Φ_m(X^u) ψ_m = (X^m - 1) G`
  have hcoeff := coeff_expand_mul (ℓ := u) (by omega) (cyclotomic m ℤ) (psi m)
    (x := u * L + c) (N := u * L + c) le_rfl
  have hLx : L ≤ u * L + c := by
    have : L ≤ u * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  rw [← sum_subset (range_subset_range.2 (by omega : L + 1 ≤ u * L + c + 1))] at hcoeff
  swap
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    have : u * (L + 1) ≤ u * j := Nat.mul_le_mul_left u hj
    rw [Nat.mul_succ] at this
    rw [if_neg (by omega)]
  rw [sum_range_succ, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hcoeff
  have hsum : ∑ i ∈ range L, (if u * i ≤ u * L + c then (cyclotomic m ℤ).coeff i
        * (psi m).coeff (u * L + c - u * i) else 0)
      = ∑ i ∈ range L, (cyclotomic m ℤ).coeff i * (psi m).coeff (u * (L - i) + c) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have h1 : u * i ≤ u * L := Nat.mul_le_mul_left u (by omega)
    rw [if_pos (by omega), Nat.mul_sub u L i]
    congr 2
    omega
  rw [hsum, hG, mul_assoc, mul_comm G, ← mul_assoc, cyclotomic_mul_psi hm0, sub_mul,
    one_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega)] at hcoeff
  linarith

/-- **Height inheritance through the class of `ℓ`.** Let `ℓ` be a prime not dividing `m` with
`(ℓ - 1) φ(m) < 2m` (for example `ℓ = 2` or `ℓ = 3`). If `Φ_{mℓ}` has a coefficient of absolute
value at least `2`, then so has `Φ_{mt}` for every prime `t ≡ ℓ (mod m)`. (Half of the
palindromic `Φ_{mℓ}` lies below degree `m`.) -/
theorem not_flat_of_class {m t ℓ : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (hdiv : ¬ t ∣ m)
    (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (hu : t % m = ℓ) (hsmall : (ℓ - 1) * m.totient < 2 * m)
    {n : ℕ} (h2 : 2 ≤ |(cyclotomic (m * ℓ) ℤ).coeff n|) :
    ∃ N, 2 ≤ |(cyclotomic (m * t) ℤ).coeff N| := by
  have hcop : Nat.Coprime m ℓ := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓm))
  have hD : (m * ℓ).totient = m.totient * (ℓ - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hℓ]
  have hmℓ : 2 ≤ m * ℓ := le_trans hm (Nat.le_mul_of_pos_right m hℓ.pos)
  have hnD : n ≤ (m * ℓ).totient := by
    by_contra h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega)] at h2
    norm_num at h2
  by_cases hn : n < m
  · exact not_flat_of_sample hm ht hdiv hℓ hℓm hu hn h2
  · refine not_flat_of_sample hm ht hdiv hℓ hℓm hu (n := (m * ℓ).totient - n) ?_ ?_
    · rw [hD]
      have : m.totient * (ℓ - 1) = (ℓ - 1) * m.totient := mul_comm _ _
      omega
    · rw [cyc_symm hmℓ hnD]; exact h2

end Sampling
end Quinary
