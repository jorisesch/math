import Final
/-!
# `b 3076 3079 < 0` from the kernel's facts
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

theorem res_eq {r : Res} {S : ℤ} {E : ℕ} (h1 : r.S = S) (h2 : r.E = E) (h3 : r.ok = true) :
    r = ⟨S, E, true⟩ := by
  cases r; simp_all

/-- a run given by stored states and tasks -/
theorem run_of_split (t W F : ℕ) (z : Bool) (k d : ℕ) (st : ℕ → St) (vals : ℕ → Res) {S : ℤ} {E : ℕ}
    (hAB : AllBranch (k + d) (setup 3076 t W F z).2.1)
    (h1 : ∀ j < 2 ^ k, stateAt 3076 t W F z (bitsOf k j) = some (levelsFrom 3076 t W F z k, st j))
    (h2 : ∀ i < 2 ^ (k + d), taskFrom 3076 t W F z k (st (i % 2 ^ k)) (bitsOf d (i / 2 ^ k)) = vals i)
    (hS : ∑ i ∈ range (2 ^ (k + d)), (vals i).S = S) (hE : ∑ i ∈ range (2 ^ (k + d)), (vals i).E = E)
    (hok : ∀ i < 2 ^ (k + d), (vals i).ok = true) : runAll 3076 t W F z = ⟨S, E, true⟩ := by
  obtain ⟨e1, e2, e3⟩ := runAll_split 3076 t W F z k d st vals hAB h1 h2
  exact res_eq (e1.trans hS) (e2.trans hE) (e3 hok)

def tList : List ℕ := [1, 2, 4, 769, 1538, 3076]

theorem divisors_3076 : Nat.divisors 3076 = tList.toFinset := by decide +kernel

theorem bsite_neg (hP : maskOf oddPrimes3076 = primesUpTo 3076) (hnd : nodupM oddPrimes3076 0 = true)
    (D : ℕ → ℕ) (hchk : ∀ t ∈ tList, lvCheck 3076 t 128 80 (D t) = true)
    (S : ℕ → Bool → ℤ) (E : ℕ → Bool → ℕ)
    (hrun : ∀ t ∈ tList, ∀ z, runAll 3076 t 128 80 z = ⟨S t z, E t z, true⟩)
    (hfin : (tList.map fun t => numT t * (S t true + S t false) +
      |numT t| * ((E t true : ℤ) + E t false)).sum < 0) :
    bsite 3076 3079 < 0 := by
  rw [b_formula (by norm_num) (by norm_num) (by norm_num), divisors_3076, mul_sum]
  have hle : ∀ t ∈ tList.toFinset, (3076 : ℚ) / 2 * ((1 / (t : ℚ)) * ((Vz 3076 t (3076 / t) true +
      Vz 3076 t (3076 / t) false) * ∏ p ∈ Bset 3076 (3076 / t), ((cost t p : ℚ) + lam (3076 / t) p)))
      ≤ ((numT t * (S t true + S t false) + |numT t| * ((E t true : ℤ) + E t false) : ℤ) : ℚ) / 2 ^ 81 := by
    intro t ht
    have ht' := List.mem_toFinset.1 ht
    have hdvd : t ∣ 3076 := by
      have : t ∈ Nat.divisors 3076 := by rw [divisors_3076]; exact ht
      exact Nat.dvd_of_mem_divisors this
    exact t_bound t (D t) hdvd hP hnd (hchk t ht') (hrun t ht' true) (hrun t ht' false)
  refine lt_of_le_of_lt (sum_le_sum hle) ?_
  rw [← sum_div, List.sum_toFinset _ (by decide)]
  apply div_neg_of_neg_of_pos _ (by positivity)
  simp only [tList, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hfin ⊢
  exact_mod_cast hfin

def AllLt (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n + 1 => AllLt P n ∧ P n

theorem AllLt.get {P : ℕ → Prop} : ∀ {n : ℕ}, AllLt P n → ∀ i < n, P i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact AllLt.get h.1 i h1
    · rw [h1]; exact h.2

/-- a run of divisor `t` from the kernel's stored states and tasks -/
theorem run_of_facts (t k d : ℕ) (hP : maskOf oddPrimes3076 = primesUpTo 3076)
    (hc : lvCheck 3076 t 128 80 (k + d) = true) (z : Bool) (st : ℕ → St) (vals : ℕ → Res)
    {S : ℤ} {E : ℕ}
    (h1 : AllLt (fun j => stateAt 3076 t 128 80 z (bitsOf k j) = some (levelsFrom 3076 t 128 80 z k, st j)) (2 ^ k))
    (h2 : AllLt (fun i => taskFrom 3076 t 128 80 z k (st (i % 2 ^ k)) (bitsOf d (i / 2 ^ k)) = vals i) (2 ^ (k + d)))
    (h3 : ∑ i ∈ range (2 ^ (k + d)), (vals i).S = S ∧ ∑ i ∈ range (2 ^ (k + d)), (vals i).E = E ∧
      ∀ i < 2 ^ (k + d), (vals i).ok = true) :
    runAll 3076 t 128 80 z = ⟨S, E, true⟩ := by
  obtain ⟨_, _, hAB, _⟩ := lvCheck_sound z hP hc
  exact run_of_split t 128 80 z k d st vals hAB (AllLt.get h1) (AllLt.get h2) h3.1 h3.2.1 h3.2.2

end MolProof
