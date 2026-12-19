/-
The coefficients of Φ_{pqrs} as a double periodic sum:
  a(n) = Σ_{x ≤ n/r} g(x mod P) Σ_{y ≤ (n−rx)/s} g(y mod P) · W(n − rx − sy),
  W = coefficients of f(X^{rs}) · f,  P = pq.
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Basic

open Polynomial Finset

namespace Quaternary

/-- coefficient of g. -/
noncomputable def gc (p q : ℕ) (x : ℕ) : ℤ := (gpoly p q).coeff x

lemma geom_coeff (p y : ℕ) : (∑ i ∈ range p, (X : ℤ[X]) ^ i).coeff y = if y < p then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

lemma gc_eq (p q x : ℕ) :
    gc p q x = (if x < p then 1 else 0) - (if q ≤ x ∧ x < q + p then 1 else 0) := by
  unfold gc gpoly
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', geom_coeff, geom_coeff]
  congr 1
  by_cases h : q ≤ x
  · simp only [h, ite_true, true_and]
    congr 1; apply propext; omega
  · simp [h]

lemma gc_zero_of_ge (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (x : ℕ) (hx : p * q ≤ x) : gc p q x = 0 := by
  rw [gc_eq]
  have : p + q ≤ p * q := by nlinarith
  simp only [show ¬ x < p by omega, ite_false, show ¬ (q ≤ x ∧ x < q + p) by omega]
  simp

/-- the periodic sum Σ_{x ≤ n/k} g(x mod P) V(n − kx). -/
noncomputable def per (p q k : ℕ) (V : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ range (n / k + 1), gc p q (x % (p * q)) * V (n - k * x)

lemma per_recurrence (p q k : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hk : 0 < k) (V : ℤ[X]) (n : ℕ) :
    per p q k V.coeff n = (expand ℤ k (gpoly p q) * V).coeff n +
      (if p * q * k ≤ n then per p q k V.coeff (n - p * q * k) else 0) := by
  unfold per
  rw [per_rec (p * q) k (by positivity) hk (gc p q) (gc_zero_of_ge p q hp hq) V.coeff n,
    coeff_expand_mul k hk]
  rfl

theorem coeff_formula1 (p q r s : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    [hs : Fact s.Prime] (hpq : p ≠ q) (hrs : r ≠ s) (hrP : ¬ r ∣ p * q) (hsP : ¬ s ∣ p * q)
    (n : ℕ) :
    (cyclotomic (p * q * r * s) ℤ).coeff n =
      per p q r (per p q s
        (expand ℤ (r * s) (cyclotomic (p * q) ℤ) * cyclotomic (p * q) ℤ).coeff) n := by
  have hp2 := hp.out.two_le
  have hq2 := hq.out.two_le
  have hr0 := hr.out.pos
  have hs0 := hs.out.pos
  set P := p * q with hP
  set Φ := cyclotomic (P * r * s) ℤ with hΦ
  set Wp := expand ℤ (r * s) (cyclotomic P ℤ) * cyclotomic P ℤ with hWp
  set V := expand ℤ s (gpoly p q) * Wp with hV
  have hid : Φ * (1 - X ^ (P * r)) * (1 - X ^ (P * s)) = expand ℤ r (gpoly p q) * V :=
    main_identity p q r s hpq hrs hrP hsP
  set R := Φ * (1 - X ^ (P * s)) with hR
  have hR' : R * (1 - X ^ (P * r)) = expand ℤ r (gpoly p q) * V := by rw [← hid]; ring
  -- R = per r V
  have hRper : ∀ n, R.coeff n = per p q r V.coeff n := by
    apply rec_unique (P * r) (by positivity) R.coeff (per p q r V.coeff)
      (fun n => (expand ℤ r (gpoly p q) * V).coeff n)
    · intro n
      have := congrArg (fun F => F.coeff n) hR'
      simp only [coeff_mul_one_sub] at this
      linarith
    · intro n; exact per_recurrence p q r hp2 hq2 hr0 V n
  -- D = per s Wp satisfies D(m) = V(m) + [Ps ≤ m] D(m − Ps)
  have hD : ∀ m, per p q s Wp.coeff m = V.coeff m +
      (if P * s ≤ m then per p q s Wp.coeff (m - P * s) else 0) :=
    fun m => per_recurrence p q s hp2 hq2 hs0 Wp m
  apply rec_unique (P * s) (by positivity) Φ.coeff (per p q r (per p q s Wp.coeff)) R.coeff
  · intro n
    have := congrArg (fun F => F.coeff n) hR
    simp only [coeff_mul_one_sub] at this
    linarith
  · intro n
    rw [hRper n]
    have outer : ∀ (W : ℕ → ℤ) m, per p q r W m =
        ∑ x ∈ range (m / r + 1), gc p q (x % P) * W (m - r * x) := fun _ _ => rfl
    rw [outer, outer, outer]
    rw [show (∑ x ∈ range (n / r + 1), gc p q (x % P) * per p q s Wp.coeff (n - r * x)) =
        ∑ x ∈ range (n / r + 1), (gc p q (x % P) * V.coeff (n - r * x) +
          gc p q (x % P) * (if P * s ≤ n - r * x then per p q s Wp.coeff (n - r * x - P * s) else 0))
        from sum_congr rfl (fun x _ => by rw [hD, mul_add]), sum_add_distrib]
    congr 1
    have e : ∀ x ∈ range (n / r + 1),
        gc p q (x % P) * (if P * s ≤ n - r * x then per p q s Wp.coeff (n - r * x - P * s) else 0) =
        if P * s + r * x ≤ n then gc p q (x % P) * per p q s Wp.coeff (n - P * s - r * x) else 0 := by
      intro x hx
      have hxr : r * x ≤ n := by
        have : x ≤ n / r := by have := mem_range.1 hx; omega
        have := (Nat.le_div_iff_mul_le hr0).1 this
        rw [mul_comm]; exact this
      have e1 : n - r * x - P * s = n - P * s - r * x := by omega
      by_cases hc : P * s + r * x ≤ n
      · rw [if_pos (by omega), if_pos hc, e1]
      · rw [if_neg (by omega), if_neg hc, mul_zero]
    rw [sum_congr rfl e, sum_shift_range r (P * s) n hr0]

end Quaternary
