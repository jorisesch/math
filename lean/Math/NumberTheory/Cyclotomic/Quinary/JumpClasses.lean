import Math.NumberTheory.Cyclotomic.Quinary.VariableJump

/-!
# A finite test for the entire last-prime direction

For t > deg ψ, test only nonzero entries of ψ and only one sign of t.
Small primes instead use the actual offsets 0 ≤ x < t.
-/

open Polynomial Finset
namespace Quinary.Jump

variable {M v t k x : ℕ}

/-- The exact test including a possible short first representative. -/
theorem finite_test (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M) :
    (∀ i, |(cyclotomic (M*t) ℤ).coeff i| ≤ 1) ↔
      ∀ k < M, ∀ x < t, |row M t k x| ≤ 1 := by
  constructor
  · intro h k _ x hx
    simpa only [class_formula hM ht hdiv k x hx, row] using h (t*k+x)
  intro h i
  by_cases hi : i < M*t
  · have hk := (Nat.div_lt_iff_lt_mul ht.pos).mpr hi
    have hx := Nat.mod_lt i ht.pos
    have he := class_formula hM ht hdiv (i/t) (i%t) hx
    rw [Nat.div_add_mod] at he
    rw [he]
    exact h _ hk _ hx
  · have hmt := Nat.mul_le_mul_left M ht.one_le
    have hd : (cyclotomic (M*t) ℤ).natDegree < i := by
      rw [natDegree_cyclotomic]
      exact lt_of_lt_of_le (Nat.totient_lt _ (by omega)) (by omega)
    simp [coeff_eq_zero_of_natDegree_lt hd]

lemma row_mod (M v k x : ℕ) : row M v k (x % M) = row M v k x := by
  unfold row
  simp only [Nat.add_mod_mod]

lemma row_step (M v k x : ℕ) :
    row M v (k+1) x = row M v k (v+x) -
      (cyclotomic M ℤ).coeff (k+1) * (psi M).coeff (x % M) := by
  unfold row
  rw [sum_range_succ, Nat.sub_self, mul_zero, zero_add, neg_add, sub_eq_add_neg]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show k+1-j = k-j+1 by omega, mul_add, mul_one, add_assoc]

/-- Every change that could first violate flatness occurs on this support. -/
def Pass (M v : ℕ) : Prop :=
  ∀ k < M, ∀ x ≤ (psi M).natDegree, (psi M).coeff x ≠ 0 → |row M v k x| ≤ 1

lemma all_offsets (h : Pass M v) (hk : k < M) (x : ℕ) : |row M v k x| ≤ 1 := by
  induction k generalizing x with
  | zero =>
    by_cases hw : (psi M).coeff (x % M) = 0
    · simp [row, hw]
    · rw [← row_mod]
      exact h 0 hk _ (le_of_not_gt (fun hh => hw (coeff_eq_zero_of_natDegree_lt hh))) hw
  | succ k ih =>
    by_cases hw : (psi M).coeff (x % M) = 0
    · rw [row_step, hw, mul_zero, sub_zero]
      exact ih (by omega) _
    · rw [← row_mod]
      exact h _ hk _ (le_of_not_gt (fun hh => hw (coeff_eq_zero_of_natDegree_lt hh))) hw

theorem support_test (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (he : (psi M).natDegree < t) :
    (∀ i, |(cyclotomic (M*t) ℤ).coeff i| ≤ 1) ↔ Pass M t := by
  rw [finite_test hM ht hdiv]
  exact ⟨fun h k hk x hx _ => h k hk x (by omega), fun h _ hk x _ => all_offsets h hk x⟩

lemma pass_of_direction (hM : 2 ≤ M) (h : Pass M v)
    (hd : t ≡ v [MOD M] ∨ t + v ≡ 0 [MOD M]) : Pass M t := by
  intro k hk x hx _
  rcases hd with hd | hd
  · rw [row_congr hd]
    exact all_offsets h hk x
  · rw [reflect hM hd k (y := (psi M).natDegree-x) (by rw [Nat.add_sub_of_le hx]), abs_neg]
    exact all_offsets h hk _

/-- One finite table for each unordered pair of opposite residues. -/
theorem grouped (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (he : (psi M).natDegree < t) (hd : t ≡ v [MOD M] ∨ t + v ≡ 0 [MOD M]) :
    (∀ i, |(cyclotomic (M*t) ℤ).coeff i| ≤ 1) ↔ Pass M v := by
  rw [support_test hM ht hdiv he]
  refine ⟨fun h => pass_of_direction hM h ?_, fun h => pass_of_direction hM h hd⟩
  exact hd.imp Nat.ModEq.symm (by rw [add_comm]; exact id)

end Quinary.Jump
