section Conclusion
open Finset MolRed MolCert MolDfs MolProof

theorem hrun1 : ∀ z, runAll 3076 1 128 80 z = ⟨Sv 1 z, Ev 1 z, true⟩ := by
  obtain ⟨hP, hnd, c1, c2, c4, c769, c1538, c3076, hfin, s1T, t1T, u1T, s1F, t1F, u1F,
    s2T, t2T, u2T, s2F, t2F, u2F, r4T, r4F, r769T, r769F, r1538T, r1538F, r3076T, r3076F⟩ := kernelFacts
  intro z
  cases z
  · exact run_of_facts 1 3 5 hP c1 false st1F v1F s1F t1F u1F
  · exact run_of_facts 1 3 5 hP c1 true st1T v1T s1T t1T u1T

theorem hrun2 : ∀ z, runAll 3076 2 128 80 z = ⟨Sv 2 z, Ev 2 z, true⟩ := by
  obtain ⟨hP, hnd, c1, c2, c4, c769, c1538, c3076, hfin, s1T, t1T, u1T, s1F, t1F, u1F,
    s2T, t2T, u2T, s2F, t2F, u2F, r4T, r4F, r769T, r769F, r1538T, r1538F, r3076T, r3076F⟩ := kernelFacts
  intro z
  cases z
  · exact run_of_facts 2 2 4 hP c2 false st2F v2F s2F t2F u2F
  · exact run_of_facts 2 2 4 hP c2 true st2T v2T s2T t2T u2T

theorem hruns : ∀ t ∈ tList, ∀ z, runAll 3076 t 128 80 z = ⟨Sv t z, Ev t z, true⟩ := by
  obtain ⟨hP, hnd, c1, c2, c4, c769, c1538, c3076, hfin, s1T, t1T, u1T, s1F, t1F, u1F,
    s2T, t2T, u2T, s2F, t2F, u2F, r4T, r4F, r769T, r769F, r1538T, r1538F, r3076T, r3076F⟩ := kernelFacts
  intro t ht z
  simp only [tList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hrun1 z
  · exact hrun2 z
  · cases z
    · exact r4F
    · exact r4T
  · cases z
    · exact r769F
    · exact r769T
  · cases z
    · exact r1538F
    · exact r1538T
  · cases z
    · exact r3076F
    · exact r3076T

theorem hchks : ∀ t ∈ tList,
    lvCheck 3076 t 128 80 (if t = 1 then 3 + 5 else if t = 2 then 2 + 4 else 0) = true := by
  obtain ⟨hP, hnd, c1, c2, c4, c769, c1538, c3076, hfin, s1T, t1T, u1T, s1F, t1F, u1F,
    s2T, t2T, u2T, s2F, t2F, u2F, r4T, r4F, r769T, r769F, r1538T, r1538F, r3076T, r3076F⟩ := kernelFacts
  intro t ht
  simp only [tList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c1
  · exact c2
  · exact c4
  · exact c769
  · exact c1538
  · exact c3076

theorem bsite_3076_neg : bsite 3076 3079 < 0 := by
  refine bsite_neg (D := fun t => if t = 1 then 3 + 5 else if t = 2 then 2 + 4 else 0) (S := Sv) (E := Ev) ?_ ?_ ?_ ?_ ?_
  · exact kernelFacts.1
  · exact kernelFacts.2.1
  · exact hchks
  · exact hruns
  · exact kernelFacts.2.2.2.2.2.2.2.2.1

end Conclusion

namespace OMA.S_oeis_a086811_c2

/-- `M_n = n * Prod_{p prime, p <= n} p`. -/
def M (n : ℕ) : ℕ := n * primorial n

/-- The explicit formula for A086811(n), `n >= 2`, using the prime `q > n`. -/
noncomputable def b (n q : ℕ) : ℚ :=
  (M n : ℚ) * ∑ d ∈ (M n).divisors,
    ((Polynomial.cyclotomic d ℚ).coeff n + (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
      (2 * (d : ℚ))

/-- Möller's conjecture fails: `A(3076) < 0` (take `q = 3079`). -/
theorem not_main : ¬ ∀ n q : ℕ, 2 ≤ n → q.Prime → n < q → 0 ≤ b n q := by
  intro h
  have hb : ∀ n q : ℕ, b n q = MolRed.bsite n q := fun n q => by unfold b M; rfl
  have := h 3076 3079 (by norm_num) (by norm_num) (by norm_num)
  rw [hb 3076 3079] at this
  exact absurd this (not_le.2 bsite_3076_neg)

end OMA.S_oeis_a086811_c2
