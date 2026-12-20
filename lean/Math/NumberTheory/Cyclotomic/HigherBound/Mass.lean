import Math.NumberTheory.Cyclotomic.QuaternaryBound.Third

/-!
# The mass of an integer polynomial

The mass S(f) of f is the sum of the absolute values of its coefficients. This file proves
S(fg) ≤ S(f)·S(g), S(f(X^ℓ)) = S(f), S(f) ≤ (deg f + 1)·H(f), and splits f as P − N with P, N
having nonnegative coefficients and P(1) + N(1) = S(f), the form `half_step` needs.
-/

open Polynomial Finset QuaternaryBound

namespace HigherBound

/-- The mass of `f`: the sum of the absolute values of its coefficients. -/
noncomputable def mass (f : ℤ[X]) : ℤ := (absPoly f).eval 1

/-- The polynomial with coefficients `g (f.coeff i)`, for `g 0 = 0`. -/
noncomputable def mapCoeff (g : ℤ → ℤ) (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (f.natDegree + 1), C (g (f.coeff i)) * X ^ i

lemma coeff_mapCoeff {g : ℤ → ℤ} (hg : g 0 = 0) (f : ℤ[X]) (j : ℕ) :
    (mapCoeff g f).coeff j = g (f.coeff j) := by
  rw [mapCoeff, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : j < f.natDegree + 1
  · rw [sum_eq_single_of_mem j (mem_range.2 hj) (fun i _ hij => by simp [Ne.symm hij])]
    simp
  · rw [sum_eq_zero (fun i hi => by
      have : j ≠ i := by have := mem_range.1 hi; omega
      simp [this])]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), hg]

lemma eval_one_mapCoeff (g : ℤ → ℤ) (f : ℤ[X]) :
    (mapCoeff g f).eval 1 = ∑ i ∈ range (f.natDegree + 1), g (f.coeff i) := by
  simp [mapCoeff, eval_finsetSum]

lemma absPoly_eq_mapCoeff (f : ℤ[X]) : absPoly f = mapCoeff (fun c => |c|) f := rfl

lemma mass_eq (f : ℤ[X]) : mass f = ∑ i ∈ range (f.natDegree + 1), |f.coeff i| := by
  rw [mass, absPoly_eq_mapCoeff, eval_one_mapCoeff]

lemma mass_nonneg (f : ℤ[X]) : 0 ≤ mass f := by
  rw [mass_eq]; exact sum_nonneg fun i _ => abs_nonneg _

/-- If every coefficient of `f` is bounded in size by that of `W`, a polynomial with
nonnegative coefficients, then S(f) ≤ W(1). -/
lemma mass_le_of_coeff {f W : ℤ[X]} (hW : Nonneg W) (h : ∀ i, |f.coeff i| ≤ W.coeff i) :
    mass f ≤ W.eval 1 := by
  rw [mass_eq]
  exact (sum_le_sum fun i _ => h i).trans (partial_le_eval hW _)

lemma mass_of_nonneg {f : ℤ[X]} (hf : Nonneg f) : mass f = f.eval 1 := by
  rw [mass_eq, eval_eq_sum_range]
  simp only [one_pow, mul_one]
  exact sum_congr rfl fun i _ => abs_of_nonneg (hf i)

lemma mass_le_sub {U V : ℤ[X]} (hU : Nonneg U) (hV : Nonneg V) :
    mass (U - V) ≤ U.eval 1 + V.eval 1 := by
  rw [← eval_add]
  refine mass_le_of_coeff (fun i => by rw [coeff_add]; exact add_nonneg (hU i) (hV i))
    fun i => ?_
  rw [coeff_sub, coeff_add]
  have := hU i; have := hV i
  rw [abs_le]; constructor <;> linarith

/-- S(fg) ≤ S(f)·S(g). -/
lemma mass_mul_le (f g : ℤ[X]) : mass (f * g) ≤ mass f * mass g := by
  simp only [mass]; rw [← eval_mul]
  refine mass_le_of_coeff ((nonneg_absPoly f).mul (nonneg_absPoly g)) fun i => ?_
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, coeff_absPoly, coeff_absPoly]

lemma mass_sub_le (f g : ℤ[X]) : mass (f - g) ≤ mass f + mass g := by
  simp only [mass]; rw [← eval_add]
  refine mass_le_of_coeff (fun i => by
    rw [coeff_add]; exact add_nonneg (nonneg_absPoly f i) (nonneg_absPoly g i)) fun i => ?_
  rw [coeff_sub, coeff_add, coeff_absPoly, coeff_absPoly]
  exact abs_sub _ _

/-- S(f(X^ℓ)) = S(f). -/
lemma mass_expand {ℓ : ℕ} (hℓ : 0 < ℓ) (f : ℤ[X]) : mass (expand ℤ ℓ f) = mass f := by
  have e : absPoly (expand ℤ ℓ f) = expand ℤ ℓ (absPoly f) := by
    ext j
    rw [coeff_absPoly, coeff_expand hℓ, coeff_expand hℓ]
    split_ifs
    · rw [coeff_absPoly]
    · simp
  rw [mass, mass, e, expand_eval, one_pow]

lemma mass_neg (f : ℤ[X]) : mass (-f) = mass f := by
  rw [mass_eq, mass_eq, natDegree_neg]
  simp

/-- S(f) ≤ (deg f + 1)·C when every coefficient of `f` is at most `C` in size. -/
lemma mass_le_height {f : ℤ[X]} {C : ℤ} (h : ∀ i, |f.coeff i| ≤ C) :
    mass f ≤ (f.natDegree + 1 : ℕ) * C := by
  rw [mass_eq]
  have := sum_le_card_nsmul (range (f.natDegree + 1)) (fun i => |f.coeff i|) C
    (fun i _ => h i)
  simpa using this

lemma mass_one_sub_X_pow (k : ℕ) : mass (1 - X ^ k) ≤ 2 := by
  refine (mass_sub_le _ _).trans ?_
  rw [mass_of_nonneg (by simpa using nonneg_X_pow 0), mass_of_nonneg (nonneg_X_pow k)]
  simp

/-- Every integer polynomial is P − N with P, N having nonnegative coefficients and
P(1) + N(1) = S(f). -/
lemma exists_pos_neg (f : ℤ[X]) :
    ∃ P N : ℤ[X], Nonneg P ∧ Nonneg N ∧ f = P - N ∧ P.eval 1 + N.eval 1 = mass f := by
  refine ⟨mapCoeff (fun c => max c 0) f, mapCoeff (fun c => max (-c) 0) f, fun i => ?_,
    fun i => ?_, ?_, ?_⟩
  · rw [coeff_mapCoeff (by simp)]; exact le_max_right _ _
  · rw [coeff_mapCoeff (by simp)]; exact le_max_right _ _
  · ext j
    rw [coeff_sub, coeff_mapCoeff (by simp), coeff_mapCoeff (by simp)]
    rcases le_total (f.coeff j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [eval_one_mapCoeff, eval_one_mapCoeff, ← sum_add_distrib, mass_eq]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (f.coeff i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring

/-- **Halving step, mass form.** If Φ·(1 − X^M) = f(X^ℓ)·W with deg f < M, ℓ prime to M and every
coefficient of f at most C in size, then 2·|coefficient of Φ| ≤ C·S(W). -/
theorem half_step_mass {M ℓ : ℕ} (hM : 0 < M) (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ M)
    {f Φ W : ℤ[X]} (hdeg : f.natDegree < M) {C : ℤ} (hC : ∀ j, |f.coeff j| ≤ C)
    (hid : Φ * (1 - X ^ M) = expand ℤ ℓ f * W) (n : ℕ) :
    2 * |Φ.coeff n| ≤ C * mass W := by
  obtain ⟨P, N, hP, hN, hW, hPN⟩ := exists_pos_neg W
  rw [hW] at hid
  rw [← hPN]
  exact half_step hM hℓ hcop hdeg hC hP hN hid n

/-- If Φ_n·W = 1 − X^n and ℓ is a prime not dividing n, then
Φ_{nℓ}·(1 − X^n) = Φ_n(X^ℓ)·W and Φ_{nℓ}·(Φ_n·W(X^ℓ)) = 1 − X^{nℓ}. -/
lemma cyclotomic_step {n ℓ : ℕ} (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ n) {W : ℤ[X]}
    (hW : cyclotomic n ℤ * W = 1 - X ^ n) :
    cyclotomic (n * ℓ) ℤ * (1 - X ^ n) = expand ℤ ℓ (cyclotomic n ℤ) * W ∧
      cyclotomic (n * ℓ) ℤ * (cyclotomic n ℤ * expand ℤ ℓ W) = 1 - X ^ (n * ℓ) := by
  have := Fact.mk hℓ
  have e := cyclotomic_expand_eq_cyclotomic_mul hℓ hn ℤ
  constructor
  · rw [e, ← hW]; ring
  · have h2 : expand ℤ ℓ (cyclotomic n ℤ * W) = expand ℤ ℓ (1 - X ^ n) := by rw [hW]
    rw [map_mul, e, map_sub, map_one, map_pow, expand_X, ← pow_mul] at h2
    rw [mul_comm ℓ n] at h2; rw [← h2]; ring

end HigherBound
