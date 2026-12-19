/-
From the double periodic sum to one sum over e (the exponent taken from the factor f):
  a(n) = Σ_{e ≤ n} f_e · Q(n − e),
  Q(M) = Σ_{x,y,t} [r x + s y + r s t = M] g(x mod P) g(y mod P) f_t.
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Formula

open Polynomial Finset

namespace Quaternary

lemma range_ind (k m N : ℕ) (hk : 0 < k) (hm : m < N) (h : ℕ → ℤ) :
    ∑ x ∈ range (m / k + 1), h x = ∑ x ∈ range N, if k * x ≤ m then h x else 0 := by
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_range, mem_filter]
  constructor
  · intro hx
    have : x * k ≤ m := (Nat.le_div_iff_mul_le hk).1 (by omega)
    refine ⟨?_, by rw [mul_comm]; exact this⟩
    have : x ≤ x * k := Nat.le_mul_of_pos_right x hk
    omega
  · rintro ⟨_, hx⟩
    have : x ≤ m / k := (Nat.le_div_iff_mul_le hk).2 (by rw [mul_comm]; exact hx)
    omega

/-- lifting one level of a sum of indicators. -/
lemma lift_ind {ι : Type*} (Z : Finset ι) (φ : ι → ℕ) (c : ι → ℤ) (Fn : ℕ → ℤ) (N k m : ℕ)
    (hk : 0 < k) (hm : m < N)
    (hF : ∀ m' ≤ m, Fn m' = ∑ z ∈ Z, if φ z = m' then c z else 0) (a : ℕ → ℤ) :
    ∑ x ∈ range (m / k + 1), a x * Fn (m - k * x) =
      ∑ x ∈ range N, ∑ z ∈ Z, if φ z + k * x = m then a x * c z else 0 := by
  rw [range_ind k m N hk hm]
  apply sum_congr rfl
  intro x _
  split_ifs with hx
  · rw [hF (m - k * x) (by omega), mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases hz : φ z = m - k * x
    · rw [if_pos hz, if_pos (by omega)]
    · rw [if_neg hz, if_neg (by omega), mul_zero]
  · symm
    apply sum_eq_zero
    intro z _
    rw [if_neg (by omega)]

lemma base_ind (f : ℕ → ℤ) (N m : ℕ) (hm : m < N) :
    f m = ∑ e ∈ range N, if e = m then f e else 0 := by
  rw [sum_ite_eq']; simp [hm]

theorem coeff_flat (p q r s : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    [hs : Fact s.Prime] (hpq : p ≠ q) (hrs : r ≠ s) (hrP : ¬ r ∣ p * q) (hsP : ¬ s ∣ p * q)
    (n : ℕ) :
    (cyclotomic (p * q * r * s) ℤ).coeff n =
      ∑ e ∈ range (n + 1), (cyclotomic (p * q) ℤ).coeff e *
        ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), ∑ t ∈ range (n + 1),
          if r * x + s * y + r * s * t + e = n then
            gc p q (x % (p * q)) * gc p q (y % (p * q)) * (cyclotomic (p * q) ℤ).coeff t
          else 0 := by
  have hr0 := hr.out.pos
  have hs0 := hs.out.pos
  set P := p * q with hP
  set f := cyclotomic P ℤ with hf
  set N := n + 1 with hN
  rw [coeff_formula1 p q r s hpq hrs hrP hsP n]
  -- level t
  have hW : ∀ m ≤ n, (expand ℤ (r * s) f * f).coeff m =
      ∑ z ∈ range N ×ˢ range N, if z.2 + r * s * z.1 = m then f.coeff z.1 * f.coeff z.2 else 0 := by
    intro m hm
    rw [coeff_expand_mul (r * s) (by positivity),
      lift_ind (range N) id f.coeff f.coeff N (r * s) m (by positivity) (by omega)
        (fun m' hm' => base_ind f.coeff N m' (by omega)) f.coeff, sum_product]
    rfl
  -- level y
  have hV : ∀ m ≤ n, per p q s (expand ℤ (r * s) f * f).coeff m =
      ∑ z ∈ range N ×ˢ (range N ×ˢ range N),
        if z.2.2 + r * s * z.2.1 + s * z.1 = m then
          gc p q (z.1 % P) * (f.coeff z.2.1 * f.coeff z.2.2) else 0 := by
    intro m hm
    unfold per
    rw [lift_ind (range N ×ˢ range N) (fun z : ℕ × ℕ => z.2 + r * s * z.1)
        (fun z : ℕ × ℕ => f.coeff z.1 * f.coeff z.2) _ N s m hs0 (by omega)
        (fun m' hm' => hW m' (by omega)) (fun x => gc p q (x % P)), sum_product]
  have hU : per p q r (per p q s (expand ℤ (r * s) f * f).coeff) n =
      ∑ x ∈ range N, ∑ z ∈ range N ×ˢ (range N ×ˢ range N),
        if z.2.2 + r * s * z.2.1 + s * z.1 + r * x = n then
          gc p q (x % P) * (gc p q (z.1 % P) * (f.coeff z.2.1 * f.coeff z.2.2)) else 0 := by
    unfold per
    exact lift_ind _ (fun z : ℕ × ℕ × ℕ => z.2.2 + r * s * z.2.1 + s * z.1)
      (fun z : ℕ × ℕ × ℕ => gc p q (z.1 % P) * (f.coeff z.2.1 * f.coeff z.2.2)) _ N r n hr0 (by omega)
      (fun m' hm' => hV m' hm') (fun x => gc p q (x % P))
  rw [hU]
  simp only [sum_product]
  -- now Σ_x Σ_y Σ_t Σ_e; bring e to the front
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun e _ => ?_))
  by_cases h : r * x + s * y + r * s * t + e = n
  · rw [if_pos h, if_pos (by omega)]; ring
  · rw [if_neg h, if_neg (by omega), mul_zero]

end Quaternary
