import Math.NumberTheory.Cyclotomic.Quinary.Sampling
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Kaplan's reflection: the classes `u` and `-u` have the same height

Let `m ≥ 2` and let `t, t'` be primes not dividing `m`, both larger than `m`, with
`t + t' ≡ 0 (mod m)`. Write `D = deg ψ_m = m - φ(m)`.

**Theorem** (`coeff_reflect`). If `c < t`, `c' < t'` and `c + c' ≡ D (mod m)`, then

  `[X^{t' k + c'}] Φ_{mt'} = - [X^{t k + c}] Φ_{mt}`.

Proof: in the residue-class formula the indices of `ψ_m` add up to `(t + t')(k - j) + c + c'`,
which is `D` mod `m`, and `ψ_m` is anti-palindromic (`psi_coeff_mod_symm`).

So `Φ_{mt}` and `Φ_{mt'}` have the same coefficients up to sign (`exists_coeff_reflect`), and
the same height. This is the reflection half of Kaplan's periodicity, for any base `m`.

**Corollary** (`not_flat_of_class_neg`). With the sampling theorem (`Sampling.lean`) and
Dirichlet's theorem: for a prime `ℓ ∤ m` with `(ℓ - 1) φ(m) < 2m`, if `Φ_{mℓ}` is not flat then
`Φ_{mt}` is not flat for every prime `t > m` with `t ≡ ± ℓ (mod m)`.
-/

open Polynomial Finset

namespace Quinary
namespace KaplanReflect

/-- **Reflection.** -/
theorem coeff_reflect {m t t' : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (ht' : t'.Prime)
    (hdiv : ¬ t ∣ m) (hdiv' : ¬ t' ∣ m) (hsum : (t + t') % m = 0) (k : ℕ) {c c' : ℕ}
    (hc : c < t) (hc' : c' < t') (hcc : (c + c') % m = (psi m).natDegree) :
    (cyclotomic (m * t') ℤ).coeff (t' * k + c') = - (cyclotomic (m * t) ℤ).coeff (t * k + c) := by
  rw [class_formula hm ht' hdiv' k c' hc', class_formula hm ht hdiv k c hc, neg_neg,
    ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [psi_coeff_mod_symm hm (x := t' * (k - j) + c') (y := t * (k - j) + c)]
  · ring
  · obtain ⟨Q, hQ⟩ := Nat.dvd_of_mod_eq_zero hsum
    have : t' * (k - j) + c' + (t * (k - j) + c) = (c + c') + m * (Q * (k - j)) := by
      rw [← mul_assoc, ← hQ]; ring
    rw [this, Nat.add_mul_mod_self_left, hcc]

/-- Every coefficient of `Φ_{mt}` is, up to sign, a coefficient of `Φ_{mt'}`. -/
theorem exists_coeff_reflect {m t t' : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (ht' : t'.Prime)
    (hdiv : ¬ t ∣ m) (hdiv' : ¬ t' ∣ m) (hsum : (t + t') % m = 0) (hmt : m < t)
    (hmt' : m < t') (N : ℕ) :
    ∃ N', (cyclotomic (m * t') ℤ).coeff N' = - (cyclotomic (m * t) ℤ).coeff N := by
  have hm0 : 0 < m := by omega
  set D := (psi m).natDegree with hD
  have hDm : D < m := psi_natDegree_lt hm0
  set k := N / t
  set c := N % t
  have hc : c < t := Nat.mod_lt _ ht.pos
  have hN : N = t * k + c := (Nat.div_add_mod N t).symm
  -- move `c` into `[0, m)`: the class formula only sees `c mod m`
  have hcm : (cyclotomic (m * t) ℤ).coeff (t * k + c)
      = (cyclotomic (m * t) ℤ).coeff (t * k + c % m) := by
    rw [class_formula hm ht hdiv k c hc,
      class_formula hm ht hdiv k (c % m) (lt_trans (Nat.mod_lt _ hm0) hmt)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_mod (t * (k - j)) c, Nat.add_mod (t * (k - j)) (c % m), Nat.mod_mod]
  set c' := (D + m - c % m) % m
  have hc' : c' < t' := lt_trans (Nat.mod_lt _ hm0) hmt'
  have hcm' : c % m < m := Nat.mod_lt _ hm0
  have hcc : (c % m + c') % m = D := by
    simp only [c']
    rw [Nat.add_mod_mod, show c % m + (D + m - c % m) = D + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hDm]
  refine ⟨t' * k + c', ?_⟩
  rw [coeff_reflect hm ht ht' hdiv hdiv' hsum k (lt_trans hcm' hmt) hc' hcc, hN, hcm]

/-- Non-flatness passes from the class `t` to the class `-t`. -/
theorem not_flat_reflect {m t t' : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (ht' : t'.Prime)
    (hdiv : ¬ t ∣ m) (hdiv' : ¬ t' ∣ m) (hsum : (t + t') % m = 0) (hmt : m < t)
    (hmt' : m < t') (h : ∃ N, 2 ≤ |(cyclotomic (m * t) ℤ).coeff N|) :
    ∃ N, 2 ≤ |(cyclotomic (m * t') ℤ).coeff N| := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := exists_coeff_reflect hm ht ht' hdiv hdiv' hsum hmt hmt' N
  exact ⟨N', by rw [hN', abs_neg]; exact hN⟩

/-- **The class of `-ℓ`.** For a prime `ℓ ∤ m` with `(ℓ - 1) φ(m) < 2m` and a non-flat
`Φ_{mℓ}`, the polynomial `Φ_{mt}` is not flat for every prime `t > m` with
`t ≡ -ℓ (mod m)`. -/
theorem not_flat_of_class_neg {m t ℓ : ℕ} (hm : 2 ≤ m) (ht : t.Prime) (hmt : m < t)
    (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (hℓlt : ℓ < m) (hu : (t + ℓ) % m = 0)
    (hsmall : (ℓ - 1) * m.totient < 2 * m) {n : ℕ}
    (h2 : 2 ≤ |(cyclotomic (m * ℓ) ℤ).coeff n|) :
    ∃ N, 2 ≤ |(cyclotomic (m * t) ℤ).coeff N| := by
  have hcop : ℓ.Coprime m := (Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓm
  obtain ⟨t₀, ht₀m, ht₀, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m (by omega) hcop
  have hdiv_of : ∀ {x : ℕ}, x.Prime → m < x → ¬ x ∣ m := fun hx hxm h =>
    absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hu₀ : t₀ % m = ℓ := by rw [hmod, Nat.mod_eq_of_lt hℓlt]
  have h₀ := Sampling.not_flat_of_class hm ht₀ (hdiv_of ht₀ ht₀m) hℓ hℓm hu₀ hsmall h2
  refine not_flat_reflect hm ht₀ ht (hdiv_of ht₀ ht₀m) (hdiv_of ht hmt) ?_ ht₀m hmt h₀
  rw [Nat.add_mod, Nat.mod_eq_of_lt hℓlt] at hu
  rw [Nat.add_mod, hu₀, add_comm]
  exact hu

/-- **The classes `±2` and `±3`.** Let `ℓ ∈ {2, 3}` be a prime not dividing `m`. If `Φ_{mℓ}` is
not flat, then `Φ_{mt}` is not flat for every prime `t > m` with `t ≡ ±ℓ (mod m)`. For
`m = pqrs`: in the classes `t ≡ ±2`, `±3 (mod pqrs)`, Elder's conjecture for `p, q, r, s, t`
follows from the non-flatness of `Φ_{2pqrs}` (that is, of `Φ_pqrs`), resp. of `Φ_{3pqrs}`. -/
theorem not_flat_of_class_pm {m t ℓ : ℕ} (hm : 3 < m) (ht : t.Prime) (hmt : m < t)
    (hℓ : ℓ.Prime) (hℓ3 : ℓ ≤ 3) (hℓm : ¬ ℓ ∣ m)
    (hu : t % m = ℓ ∨ (t + ℓ) % m = 0) {n : ℕ}
    (h2 : 2 ≤ |(cyclotomic (m * ℓ) ℤ).coeff n|) :
    ∃ N, 2 ≤ |(cyclotomic (m * t) ℤ).coeff N| := by
  have hφ : m.totient < m := Nat.totient_lt m (by omega)
  have hsmall : (ℓ - 1) * m.totient < 2 * m := by
    have : (ℓ - 1) * m.totient ≤ 2 * m.totient := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases hu with hu | hu
  · exact Sampling.not_flat_of_class (by omega) ht
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)) hℓ hℓm hu hsmall h2
  · exact not_flat_of_class_neg (by omega) ht hmt hℓ hℓm (by omega) hu hsmall h2

end KaplanReflect
end Quinary
