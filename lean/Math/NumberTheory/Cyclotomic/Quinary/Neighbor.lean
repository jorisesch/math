import Math.NumberTheory.Cyclotomic.Quinary.Low

/-!
# Two ingredients of the neighboring-support argument

The first lemma isolates the possible reciprocal indices after a Bézout change
of coordinates. The last theorem supplies a signed interval in the ternary
polynomials for every prime pair p,q and r > p+q. The note gives the
coefficient extraction and the separate computer-assisted classification.
-/

open Polynomial Finset

namespace Quinary.Neighbor

/-- If x,y are below the respective periods, no other nonnegative solution
    can contribute, even allowing a fourth term bST. -/
theorem isolate {S T U V σ x y i j b : ℤ}
    (hS : 0 < S) (hT : 0 < T) (hσ : σ * σ = 1) (hbez : U*T - V*S = σ)
    (hx : x < S) (hy : y < T) (hi : 0 ≤ i) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (he : i*T + j*S + b*S*T = x*T + y*S) :
    i = x ∧ j = y ∧ b = 0 := by
  let z := -σ * (U*(j-y+b*T) + V*(i-x))
  have hu : σ*(U*T-V*S) = 1 := by rw [hbez, hσ]
  have h1 : i-x = z*S := by
    unfold z
    linear_combination σ*U*he - (i-x)*hu
  have h2 : j-y = -(z+b)*T := by
    unfold z
    linear_combination -σ*V*he - (j-y+b*T)*hu
  have hz : 0 ≤ z := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) hS.le
    rw [neg_one_mul] at this
    omega
  have hzb : z+b ≤ 0 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show -(z+b) ≤ -1 by omega) hT.le
    rw [neg_one_mul] at this
    omega
  rw [show z = 0 by omega, zero_mul] at h1
  rw [show z+b = 0 by omega, neg_zero, zero_mul] at h2
  omega

variable {p q r : ℕ}

/-- A signed summand using H = -ψ, evaluated at the position q+p. -/
noncomputable def term (p q r i : ℕ) : ℤ :=
  (cyclotomic (p*q*r) ℤ).coeff i * (-(psi (p*q*r)).coeff (q+p-i))

private lemma low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : p < q) (hs : q+p < r) {i : ℕ} (hi : i ≤ q) :
    term p q r i =
      ((if i < p then 1 else 0) - (if i = q then 1 else 0)) *
      (cyclotomic (p*q) ℤ).coeff (q+p-i) := by
  have hq0 := hq.pos
  have hp0 := hp.pos
  have h1 := Nat.mul_le_mul_right q hp.two_le
  rw [term, psi_pqr_lt_r hp hq hr h (by omega) (by omega), neg_neg,
    apqr_lt_r hp hq hr h (by omega) (by omega),
    Nat.mod_eq_of_lt (by omega : i < p*q), psi_pq_coeff hp hq h.ne]
  congr 1
  split_ifs <;> omega

/-- The needed pair comes from the last one or two positive coefficients
    before the gap and the first negative coefficient at q. -/
theorem interval (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (h : p < q) (hs : q+p < r) :
    ∃ l ∈ ({p-2,p-1} : Finset ℕ), ∑ i ∈ Icc l q, term p q r i = -2 := by
  have hq0 := hq.pos
  have cq : term p q r q = -1 := by
    rw [low hp hq hr h hs le_rfl, Nat.add_sub_cancel_left, apq_lt_q hp hq h.ne h,
      e, Nat.mod_self, ite_eq_right (not_lt.mpr h.le)]
    norm_num
  have gap : ∀ i ∈ Ico p q, term p q r i = 0 := by
    intro i hi
    rw [mem_Ico] at hi
    rw [low hp hq hr h hs hi.2.le, ite_eq_right (not_lt.mpr hi.1), ite_eq_right hi.2.ne]
    simp
  have tail : ∑ i ∈ Icc p q, term p q r i = -1 := by
    rw [← sum_Ico_add_eq_sum_Icc h.le, sum_eq_zero gap, cq, zero_add]
  have hq1 : q % p ≠ 0 := by
    intro h0
    exact h.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0))
  have hq2 := Nat.mod_lt q hp.pos
  have t1 : term p q r (p-1) = e p (q+1) - 1 := by
    rw [low hp hq hr h hs (by omega), show q+p-(p-1) = q+1 by omega,
      apq_lt_two_q hp hq h.ne (by omega) (by omega), Nat.add_sub_cancel_left,
      ite_eq_left (by omega : p-1 < p), ite_eq_right (by omega : p-1 ≠ q)]
    have : e p 1 = -1 := by rw [e, Nat.mod_eq_of_lt (by omega)]; decide
    rw [this]
    ring
  have tail' : ∑ i ∈ Icc (p-1) q, term p q r i = e p (q+1) - 2 := by
    rw [← add_sum_Ioc_eq_sum_Icc (by omega : p-1 ≤ q), ← Icc_add_one_left_eq_Ioc, t1,
      show p-1+1 = p by omega, tail]
    ring
  by_cases hc : q % p = p-1
  · refine ⟨p-2, by simp, ?_⟩
    have c1 : (q+1)%p = 0 := by
      rw [Nat.add_mod, hc, Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.sub_add_cancel hp.one_le, Nat.mod_self]
    have c2 : (q+2)%p = 1 := by
      rw [show q+2=q+1+1 by omega, Nat.add_mod, c1, Nat.mod_eq_of_lt (by omega : 1 < p),
        zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [← add_sum_Ioc_eq_sum_Icc (by omega : p-2 ≤ q), ← Icc_add_one_left_eq_Ioc, show p-2+1 = p-1 by omega, tail',
      low hp hq hr h hs (by omega), show q+p-(p-2)=q+2 by omega,
      apq_lt_two_q hp hq h.ne (by omega) (by omega), Nat.add_sub_cancel_left,
      ite_eq_left (by omega : p-2 < p), ite_eq_right (by omega : p-2 ≠ q)]
    simp [e, c1, c2, Nat.mod_eq_of_lt (by omega : 2 < p)]
  · refine ⟨p-1, by simp, ?_⟩
    rw [tail', e, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p),
      Nat.mod_eq_of_lt (by omega : q%p+1 < p)]
    rw [ite_eq_right (by omega : q%p+1 ≠ 0), ite_eq_right (by omega : q%p+1 ≠ 1)]
    norm_num

end Quinary.Neighbor
