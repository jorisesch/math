import Mathlib

/-!
# A lone vertex in a box modulo a prime

Let `v` be a prime, `w_1, …, w_n` integers prime to `v`, and `B_1, …, B_n ≥ 1` with
`n! · B_1 ⋯ B_n < v`. Then some vertex `x₀` of the box `∏ [0, B_k]` is alone in its class:
every point `x` of the box with `Σ w_k x_k ≡ Σ w_k x₀_k (mod v)` is `x₀`.

Proof. The differences `y = x - x'` of two points in one class lie in the lattice
`L = {y : Σ w_k y_k ≡ 0 (mod v)}` and satisfy `|y_k| ≤ B_k`. Any `n` such vectors have a
determinant that is a multiple of `v` (the vector `w` is a nonzero kernel vector modulo `v`)
and at most `n! · ∏ B_k < v` in absolute value (Leibniz formula), so it is `0`. Hence they
lie in a hyperplane `c · y = 0` (`exists_normal`). Take `x₀_k = B_k` where `c_k > 0` and
`x₀_k = 0` where `c_k < 0`: a point of the box in the class of `x₀` has `c · (x - x₀) ≤ 0`
term by term, so it agrees with `x₀` wherever `c_k ≠ 0`; on the face where it may differ,
induct on the number of free coordinates.

This is the Minkowski step of the argument for parents without spacing (café Galois,
lines 507–508, a model of OpenAI); the formalization and the face induction are ours.
-/

open Finset

namespace Quinary.Lone

/-- The vectors of the box `|y_k| ≤ B_k` (`k ∈ I`) in the lattice `Σ w_k y_k ≡ 0 (mod v)`
lie in a hyperplane, when `|I|! · ∏_{k ∈ I} B_k < v`. -/
theorem exists_normal {n : ℕ} (v : ℕ) [hv : Fact v.Prime] (w : Fin n → ℤ) (B : Fin n → ℕ)
    (I : Finset (Fin n)) (hI : I.Nonempty) (hw : ∀ k ∈ I, ¬ (v : ℤ) ∣ w k)
    (hB : I.card.factorial * ∏ k ∈ I, B k < v) :
    ∃ c : Fin n → ℚ, (∃ k ∈ I, c k ≠ 0) ∧ ∀ y : Fin n → ℤ, (∀ k ∈ I, |y k| ≤ B k) →
      (v : ℤ) ∣ ∑ k ∈ I, w k * y k → ∑ k ∈ I, c k * y k = 0 := by
  classical
  -- the admissible vectors, as vectors of `ℚ^I`
  let T : Set (I → ℚ) := {z | ∃ y : Fin n → ℤ, (∀ k ∈ I, |y k| ≤ B k) ∧
    (v : ℤ) ∣ ∑ k ∈ I, w k * y k ∧ z = fun i => ((y i.1 : ℤ) : ℚ)}
  have hlt : Submodule.span ℚ T < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent ℚ T
    have hb_top : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : b → I → ℚ)) := by
      rw [Subtype.range_coe, hspan, htop]
    let bas := Module.Basis.mk hli hb_top
    let _ : Fintype b := FiniteDimensional.fintypeBasisIndex bas
    have hcard : Fintype.card I = Fintype.card b := by
      rw [← Module.finrank_fintype_fun_eq_card ℚ, Module.finrank_eq_card_basis bas]
    let e : I ≃ b := Fintype.equivOfCardEq hcard
    let B' := bas.reindex e.symm
    have hB'T : ∀ j, (B' j) ∈ T := by
      intro j
      simp only [B', Module.Basis.reindex_apply, Equiv.symm_symm, bas, Module.Basis.mk_apply]
      exact hbT (e j).2
    choose y hyB hyv hyeq using hB'T
    -- the integer matrix whose columns are the vectors `y j`
    let A : Matrix I I ℤ := fun i j => y j i
    have hAq : (Pi.basisFun ℚ I).toMatrix B' = A.map (Int.cast : ℤ → ℚ) := by
      ext i j
      simp only [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.map_apply, A]
      rw [hyeq j]; rfl
    have hdet0 : (A.det : ℚ) ≠ 0 := by
      have h := (Pi.basisFun ℚ I).isUnit_det B'
      rw [Module.Basis.det_apply, hAq, ← Int.cast_det] at h
      exact h.ne_zero
    have hdetne : A.det ≠ 0 := by exact_mod_cast hdet0
    -- the determinant is a multiple of `v`
    have hdvd : (v : ℤ) ∣ A.det := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det]
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      obtain ⟨k0, hk0⟩ := hI
      refine ⟨fun i => (w i : ZMod v), ?_, ?_⟩
      · intro h0
        have := congrFun h0 ⟨k0, hk0⟩
        simp only [Pi.zero_apply] at this
        exact hw k0 hk0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
      · ext j
        simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
          eq_intCast, Pi.zero_apply, A]
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).2 (hyv j)
        push_cast at h
        rw [← h, ← Finset.sum_coe_sort I]
        rfl
    -- and it is smaller than `v`
    have hbound : |A.det| ≤ (I.card.factorial * ∏ k ∈ I, B k : ℕ) := by
      rw [Matrix.det_apply]
      calc |∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • ∏ i, A (σ i) i|
          ≤ ∑ σ : Equiv.Perm I, |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ σ : Equiv.Perm I, ((∏ k ∈ I, B k : ℕ) : ℤ) := by
            apply Finset.sum_le_sum
            intro σ _
            have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
              rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl
            rw [Units.smul_def, smul_eq_mul, abs_mul, hs, one_mul, Finset.abs_prod]
            push_cast
            rw [← Finset.prod_coe_sort I (fun k => (B k : ℤ))]
            calc ∏ i, |A (σ i) i| ≤ ∏ i, ((B (σ i : Fin n) : ℕ) : ℤ) :=
                  Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hyB i (σ i) (σ i).2)
              _ = ∏ i : I, ((B i : ℕ) : ℤ) := Equiv.prod_comp σ (fun i : I => ((B i : ℕ) : ℤ))
        _ = (I.card.factorial * ∏ k ∈ I, B k : ℕ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe]
            push_cast
            ring
    have hvpos : (I.card.factorial * ∏ k ∈ I, B k : ℕ) < (v : ℤ) := by exact_mod_cast hB
    obtain ⟨d, hd⟩ := hdvd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hdetne (by simpa using hd)
    have : (v : ℤ) ≤ |A.det| := by
      rw [hd, abs_mul, abs_of_pos (by exact_mod_cast hv.out.pos : (0 : ℤ) < v)]
      have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
      nlinarith [hv.out.pos]
    omega
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let c : Fin n → ℚ := fun k =>
    if h : k ∈ I then f (fun j => if (⟨k, h⟩ : I) = j then 1 else 0) else 0
  have hc : ∀ i : I, c i = f (fun j => if i = j then 1 else 0) := by
    intro i
    simp only [c, dite_cond_eq_true (eq_true i.2)]
  refine ⟨c, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hf0
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hc i, hall i i.2, smul_zero]
  · intro y hyB hyv
    have hmem : (fun i : I => ((y i.1 : ℤ) : ℚ)) ∈ Submodule.span ℚ T :=
      Submodule.subset_span ⟨y, hyB, hyv, rfl⟩
    have h0 := hker hmem
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at h0
    rw [← Finset.sum_coe_sort I]
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, smul_eq_mul, mul_comm]

/-- **Lone vertex**, with the free coordinates in `I` and the others fixed at `a`. -/
theorem exists_lone_face {n : ℕ} (v : ℕ) [Fact v.Prime] (w : Fin n → ℤ) (B : Fin n → ℕ)
    (hw : ∀ k, ¬ (v : ℤ) ∣ w k) (hB1 : ∀ k, 1 ≤ B k)
    (hB : n.factorial * ∏ k, B k < v) :
    ∀ (I : Finset (Fin n)) (a : Fin n → ℤ), ∃ x₀ : Fin n → ℤ, (∀ k ∉ I, x₀ k = a k) ∧
      (∀ k ∈ I, x₀ k = 0 ∨ x₀ k = B k) ∧
      ∀ x : Fin n → ℤ, (∀ k ∉ I, x k = a k) → (∀ k ∈ I, 0 ≤ x k ∧ x k ≤ B k) →
        (v : ℤ) ∣ ∑ k, w k * (x k - x₀ k) → x = x₀ := by
  classical
  intro I
  induction I using Finset.strongInduction with
  | H I ih =>
  intro a
  rcases I.eq_empty_or_nonempty with rfl | hI
  · refine ⟨a, fun _ _ => rfl, fun k hk => absurd hk (Finset.notMem_empty k), ?_⟩
    intro x hx _ _
    funext k
    exact hx k (Finset.notMem_empty k)
  -- the bound on the face `I`
  have hBI : I.card.factorial * ∏ k ∈ I, B k < v := by
    refine lt_of_le_of_lt ?_ hB
    apply Nat.mul_le_mul (Nat.factorial_le (by simpa using I.card_le_univ))
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ I)
      (fun k _ _ => hB1 k)
  obtain ⟨c, ⟨k1, hk1I, hk1c⟩, horth⟩ := exists_normal v w B I hI (fun k _ => hw k) hBI
  let J := I.filter (fun k => c k = 0)
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have hJ : J ⊂ I := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hJI, fun h => ?_⟩
    have : k1 ∈ J := h ▸ hk1I
    exact hk1c (Finset.mem_filter.1 this).2
  let a' : Fin n → ℤ := fun k =>
    if k ∈ I ∧ c k ≠ 0 then (if 0 < c k then (B k : ℤ) else 0) else a k
  obtain ⟨x₀, h1, h2, h3⟩ := ih J hJ a'
  have hnotJ : ∀ k, k ∈ I → c k ≠ 0 → k ∉ J := fun k _ hk hkJ =>
    hk (Finset.mem_filter.1 hkJ).2
  have hx₀I : ∀ k ∈ I, c k ≠ 0 → x₀ k = if 0 < c k then (B k : ℤ) else 0 := by
    intro k hk hc
    rw [h1 k (hnotJ k hk hc)]
    simp only [a', if_pos (And.intro hk hc)]
  have hvert : ∀ k ∈ I, x₀ k = 0 ∨ x₀ k = B k := by
    intro k hk
    by_cases hc : c k = 0
    · exact h2 k (Finset.mem_filter.2 ⟨hk, hc⟩)
    · rw [hx₀I k hk hc]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hout : ∀ k ∉ I, x₀ k = a k := by
    intro k hk
    rw [h1 k (fun h => hk (hJI h))]
    simp only [a', if_neg (fun h : k ∈ I ∧ c k ≠ 0 => hk h.1)]
  refine ⟨x₀, hout, hvert, ?_⟩
  intro x hxa hxB hdiv
  have hyB : ∀ k ∈ I, |x k - x₀ k| ≤ B k := by
    intro k hk
    obtain ⟨hx0, hxB'⟩ := hxB k hk
    rcases hvert k hk with h | h <;> rw [h] <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hyv : (v : ℤ) ∣ ∑ k ∈ I, w k * (x k - x₀ k) := by
    rw [Finset.sum_subset (Finset.subset_univ I) (fun k _ hk => by
      rw [hxa k hk, hout k hk, sub_self, mul_zero])]
    exact hdiv
  have hsum := horth (fun k => x k - x₀ k) hyB hyv
  have hterm : ∀ k ∈ I, c k * ((x k - x₀ k : ℤ) : ℚ) ≤ 0 := by
    intro k hk
    by_cases hc : c k = 0
    · rw [hc, zero_mul]
    · obtain ⟨hx0, hxB'⟩ := hxB k hk
      have hx := hx₀I k hk hc
      split_ifs at hx with hpos
      · have : ((x k - x₀ k : ℤ) : ℚ) ≤ 0 := by
          have : x k - x₀ k ≤ 0 := by rw [hx]; linarith
          exact_mod_cast this
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le this
      · have : (0 : ℚ) ≤ ((x k - x₀ k : ℤ) : ℚ) := by
          have : 0 ≤ x k - x₀ k := by rw [hx]; linarith
          exact_mod_cast this
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hpos) this
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hsum
  apply h3 x
  · intro k hk
    by_cases hkI : k ∈ I
    · have hc : c k ≠ 0 := fun hc => hk (Finset.mem_filter.2 ⟨hkI, hc⟩)
      have h0 := hzero k hkI
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hc
      · have : x k - x₀ k = 0 := by exact_mod_cast h
        rw [← h1 k hk]
        linarith
    · rw [hxa k hkI]
      simp only [a', if_neg (fun h : k ∈ I ∧ c k ≠ 0 => hkI h.1)]
  · exact fun k hk => hxB k (hJI hk)
  · exact hdiv

/-- **Lone vertex.** For a prime `v`, integers `w_k` prime to `v` and `B_k ≥ 1` with
`n! · ∏ B_k < v`, some vertex `x₀` of the box `∏ [0, B_k]` is alone in its class
`Σ w_k x_k mod v`. -/
theorem exists_lone {n : ℕ} (v : ℕ) [Fact v.Prime] (w : Fin n → ℤ) (B : Fin n → ℕ)
    (hw : ∀ k, ¬ (v : ℤ) ∣ w k) (hB1 : ∀ k, 1 ≤ B k)
    (hB : n.factorial * ∏ k, B k < v) :
    ∃ x₀ : Fin n → ℤ, (∀ k, x₀ k = 0 ∨ x₀ k = B k) ∧
      ∀ x : Fin n → ℤ, (∀ k, 0 ≤ x k ∧ x k ≤ B k) →
        (v : ℤ) ∣ ∑ k, w k * (x k - x₀ k) → x = x₀ := by
  obtain ⟨x₀, -, h2, h3⟩ := exists_lone_face v w B hw hB1 hB Finset.univ 0
  exact ⟨x₀, fun k => h2 k (Finset.mem_univ k), fun x hx hd =>
    h3 x (fun k hk => absurd (Finset.mem_univ k) hk) (fun k _ => hx k) hd⟩

end Quinary.Lone
