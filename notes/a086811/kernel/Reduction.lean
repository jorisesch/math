import Mathlib
/-!
# Reduction of the A086811 divisor sum (independent route)

Cyclotomic identities used to turn `b n q` into a finite sum over prime supports.
-/
open Polynomial

namespace MolRed

variable {R : Type*} [CommRing R]

/-- `Φ_{D t}(X) = Φ_D(X^t)` when every prime factor of `t` divides `D`. -/
theorem cyclotomic_mul_expand (D : ℕ) (hD : D ≠ 0) :
    ∀ t : ℕ, t ≠ 0 → (∀ p ∈ t.primeFactors, p ∣ D) →
      cyclotomic (D * t) R = expand R t (cyclotomic D R) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht hpf
    by_cases h1 : t = 1
    · subst h1; simp
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨t', rfl⟩ := hpt
    have ht' : t' ≠ 0 := by rintro rfl; simp at ht
    have hlt : t' < p * t' := by
      have := hp.two_le; nlinarith [Nat.pos_of_ne_zero ht']
    have hpf' : ∀ r ∈ t'.primeFactors, r ∣ D := by
      intro r hr
      apply hpf r
      rw [Nat.primeFactors_mul hp.ne_zero ht']
      exact Finset.mem_union_right _ hr
    have hpD : p ∣ D := hpf p (by
      rw [Nat.primeFactors_mul hp.ne_zero ht']
      exact Finset.mem_union_left _ (hp.primeFactors.symm ▸ Finset.mem_singleton_self p))
    have := ih t' hlt ht' hpf'
    calc cyclotomic (D * (p * t')) R = cyclotomic (D * t' * p) R := by ring_nf
      _ = expand R p (cyclotomic (D * t') R) :=
          (cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_left hpD t') R).symm
      _ = expand R (p * t') (cyclotomic D R) := by rw [this, expand_mul]

end MolRed
