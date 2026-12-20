import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Reverse

/-!
# The residue-class formula for `Φ_{Mt}`

For `M ≥ 2` let `ψ_M = (X^M - 1)/Φ_M`, the product of the `Φ_d` over the proper divisors
`d` of `M`. For a prime `t` not dividing `M` and `0 ≤ c < t`,

  `a_{Mt}(t k + c) = - ∑_{j ≤ k} a_M(j) · ψ_M((t (k - j) + c) mod M)`

(`class_formula`). For `t ≡ 1 (mod M)` this collapses to a short sum,

  `a_{Mt}(t k + c) = ∑_{n < c} ψ_M(n) · a_M(k + c - n)`   (`coeff_mod_one`),

and for `t ≡ -1 (mod M)` the same short sum appears, with the opposite sign, at the position
`t k + (deg ψ_M - c)` (`coeff_mod_neg_one`). These are the tools of Elder (2012, §6),
written for an arbitrary modulus `M`.
-/

open Polynomial Finset

namespace Quinary

/-- `ψ_n`, the product of the cyclotomic polynomials of the proper divisors of `n`. -/
noncomputable def psi (n : ℕ) : ℤ[X] := ∏ d ∈ n.properDivisors, cyclotomic d ℤ

lemma cyclotomic_mul_psi {n : ℕ} (hn : 0 < n) : cyclotomic n ℤ * psi n = X ^ n - 1 := by
  rw [psi, ← prod_cyclotomic_eq_X_pow_sub_one hn, ← Nat.cons_self_properDivisors hn.ne',
    prod_cons]

lemma X_pow_sub_one_ne_zero_of_pos {n : ℕ} (hn : 0 < n) : (X : ℤ[X]) ^ n - 1 ≠ 0 :=
  QuaternaryBound.X_pow_sub_one_ne_zero' hn.ne'

lemma psi_ne_zero {n : ℕ} (hn : 0 < n) : psi n ≠ 0 := by
  intro h
  have := cyclotomic_mul_psi hn
  rw [h, mul_zero] at this
  exact X_pow_sub_one_ne_zero_of_pos hn this.symm

lemma psi_natDegree {n : ℕ} (hn : 0 < n) : (psi n).natDegree + n.totient = n := by
  have h := congrArg natDegree (cyclotomic_mul_psi hn)
  rw [natDegree_mul (cyclotomic_ne_zero n ℤ) (psi_ne_zero hn), natDegree_cyclotomic,
    show (X : ℤ[X]) ^ n - 1 = X ^ n - C 1 by simp, natDegree_X_pow_sub_C] at h
  omega

lemma psi_natDegree_lt {n : ℕ} (hn : 0 < n) : (psi n).natDegree < n := by
  have := psi_natDegree hn
  have := Nat.totient_pos.2 hn
  omega

lemma psi_coeff_of_ge {n i : ℕ} (hn : 0 < n) (hi : n ≤ i) : (psi n).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (psi_natDegree_lt hn) hi)

lemma psi_coeff_zero {n : ℕ} (hn : 2 ≤ n) : (psi n).coeff 0 = -1 := by
  have h := congrArg (fun f => f.coeff 0) (cyclotomic_mul_psi (by omega : 0 < n))
  simp only [mul_coeff_zero, cyclotomic_coeff_zero ℤ (by omega : 1 < n), one_mul, coeff_sub,
    coeff_X_pow, coeff_one] at h
  rw [h, if_neg (by omega)]
  norm_num

/-- `ψ_{Mℓ} = Φ_M(X) · ψ_M(X^ℓ)`. -/
lemma psi_mul_prime {M ℓ : ℕ} (hM : 0 < M) (hℓ : ℓ.Prime) (hdiv : ¬ ℓ ∣ M) :
    psi (M * ℓ) = cyclotomic M ℤ * expand ℤ ℓ (psi M) := by
  have hMℓ : 0 < M * ℓ := Nat.mul_pos hM hℓ.pos
  apply mul_left_cancel₀ (cyclotomic_ne_zero (M * ℓ) ℤ)
  rw [cyclotomic_mul_psi hMℓ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic_mul hℓ hdiv,
    ← map_mul, cyclotomic_mul_psi hM]
  simp [map_sub, expand_X, ← pow_mul, mul_comm]

/-- Below `ℓ`, `ψ_{Mℓ}` agrees with `-Φ_M` (for `M ≥ 2`). -/
lemma psi_mul_prime_coeff {M ℓ : ℕ} (hM : 2 ≤ M) (hℓ : ℓ.Prime) (hdiv : ¬ ℓ ∣ M) {n : ℕ}
    (hn : n < ℓ) : (psi (M * ℓ)).coeff n = - (cyclotomic M ℤ).coeff n := by
  rw [psi_mul_prime (by omega) hℓ hdiv, coeff_mul, sum_eq_single (n, 0)]
  · rw [coeff_expand hℓ.pos, if_pos (dvd_zero ℓ), Nat.zero_div, psi_coeff_zero hM]
    ring
  · rintro ⟨i, j⟩ hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    rw [coeff_expand hℓ.pos, if_neg, mul_zero]
    intro hdj
    exact hj (Nat.eq_zero_of_dvd_of_lt hdj (by omega))
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) h

/-! ### Unrolling a division by `X^M - 1` -/

lemma coeff_unroll {A B : ℤ[X]} {M : ℕ} (hM : 0 < M) (h : A * (X ^ M - 1) = B) (n : ℕ) :
    A.coeff n = - ∑ l ∈ range (n / M + 1), B.coeff (n - l * M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hB : B.coeff n = (if M ≤ n then A.coeff (n - M) else 0) - A.coeff n := by
      rw [← h, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    by_cases hn : M ≤ n
    · rw [if_pos hn] at hB
      rw [Nat.div_eq_sub_div hM hn, sum_range_succ', zero_mul, Nat.sub_zero]
      have hsum : ∑ l ∈ range ((n - M) / M + 1), B.coeff (n - (l + 1) * M)
          = ∑ l ∈ range ((n - M) / M + 1), B.coeff (n - M - l * M) := by
        refine sum_congr rfl fun l _ => ?_
        rw [add_one_mul, Nat.sub_sub, add_comm (l * M) M]
      rw [hsum, ← neg_neg (∑ l ∈ range ((n - M) / M + 1), B.coeff (n - M - l * M)),
        ← ih (n - M) (by omega)]
      linarith
    · rw [if_neg hn] at hB
      rw [Nat.div_eq_of_lt (by omega), zero_add, sum_range_one, zero_mul, Nat.sub_zero]
      linarith

/-- A sum of a polynomial of degree `< M` over the shifts by multiples of `M`. -/
lemma sum_shift_eq_mod {ψ : ℤ[X]} {M : ℕ} (hM : 0 < M) (hψ : ψ.natDegree < M) {y N : ℕ}
    (hy : y ≤ N) :
    ∑ l ∈ range (N / M + 1), (if l * M ≤ y then ψ.coeff (y - l * M) else 0)
      = ψ.coeff (y % M) := by
  rw [sum_eq_single (y / M)]
  · rw [if_pos (Nat.div_mul_le_self y M), ← Nat.mod_eq_sub_div_mul]
  · intro l _ hl
    split_ifs with h
    · have hle : l ≤ y / M := (Nat.le_div_iff_mul_le hM).2 h
      have hlt : l + 1 ≤ y / M := by omega
      have h2 : (l + 1) * M ≤ y := (Nat.le_div_iff_mul_le hM).1 hlt
      apply coeff_eq_zero_of_natDegree_lt
      rw [add_one_mul] at h2
      omega
    · rfl
  · intro h
    exact absurd (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hy))) h

/-- Coefficients of `expand ℓ P * Q`, as a sum over a fixed range. -/
lemma coeff_expand_mul {ℓ : ℕ} (hℓ : 0 < ℓ) (P Q : ℤ[X]) {x N : ℕ} (hx : x ≤ N) :
    (expand ℤ ℓ P * Q).coeff x
      = ∑ j ∈ range (N + 1), if ℓ * j ≤ x then P.coeff j * Q.coeff (x - ℓ * j) else 0 := by
  set L := N + 1 + P.natDegree with hL
  have hP : P = ∑ j ∈ range L, monomial j (P.coeff j) := as_sum_range' P L (by omega)
  have h1 : (expand ℤ ℓ P * Q).coeff x
      = ∑ j ∈ range L, if ℓ * j ≤ x then P.coeff j * Q.coeff (x - ℓ * j) else 0 := by
    conv_lhs => rw [hP]
    rw [map_sum, sum_mul, finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      mul_comm j ℓ]
    split_ifs <;> simp
  rw [h1]
  symm
  apply sum_subset (range_subset_range.2 (by omega))
  intro j _ hj
  rw [mem_range] at hj
  rw [if_neg]
  intro h
  have : j ≤ ℓ * j := Nat.le_mul_of_pos_left j hℓ
  omega

/-- **The residue-class formula.** -/
theorem class_formula {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M) (k c : ℕ)
    (hc : c < t) :
    (cyclotomic (M * t) ℤ).coeff (t * k + c)
      = - ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j
          * (psi M).coeff ((t * (k - j) + c) % M) := by
  have hM0 : 0 < M := by omega
  set N := t * k + c with hN
  clear_value N
  have hAB : cyclotomic (M * t) ℤ * (X ^ M - 1) = expand ℤ t (cyclotomic M ℤ) * psi M := by
    rw [cyclotomic_expand_eq_cyclotomic_mul ht hdiv, ← cyclotomic_mul_psi hM0]
    ring
  rw [coeff_unroll hM0 hAB N]
  congr 1
  -- expand every coefficient of B over j, then swap the sums
  have hB : ∀ l ∈ range (N / M + 1),
      (expand ℤ t (cyclotomic M ℤ) * psi M).coeff (N - l * M)
        = ∑ j ∈ range (N + 1), if t * j ≤ N - l * M then
            (cyclotomic M ℤ).coeff j * (psi M).coeff (N - l * M - t * j) else 0 :=
    fun l _ => coeff_expand_mul ht.pos _ _ (Nat.sub_le _ _)
  rw [sum_congr rfl hB, sum_comm]
  have hinner : ∀ j ∈ range (N + 1),
      (∑ l ∈ range (N / M + 1), if t * j ≤ N - l * M then
          (cyclotomic M ℤ).coeff j * (psi M).coeff (N - l * M - t * j) else 0)
        = if t * j ≤ N then (cyclotomic M ℤ).coeff j * (psi M).coeff ((N - t * j) % M)
          else 0 := by
    intro j _
    split_ifs with hj
    · have hh : N - t * j + t * j = N := Nat.sub_add_cancel hj
      rw [← sum_shift_eq_mod hM0 (psi_natDegree_lt hM0) (Nat.sub_le N (t * j)), mul_sum]
      refine sum_congr rfl fun l hlr => ?_
      have hlN : l * M ≤ N :=
        (Nat.le_div_iff_mul_le hM0).1 (Nat.lt_succ_iff.1 (mem_range.1 hlr))
      by_cases hl : l * M ≤ N - t * j
      · rw [if_pos (show t * j ≤ N - l * M by omega), if_pos hl]
        congr 2
        omega
      · rw [if_neg (show ¬ (t * j ≤ N - l * M) by omega), if_neg hl, mul_zero]
    · refine sum_eq_zero fun l _ => ?_
      rw [if_neg (by omega)]
  rw [sum_congr rfl hinner]
  -- keep only j ≤ k, then reflect j ↦ k - j? No: the statement already uses a_M(j).
  have hsub : range (k + 1) ⊆ range (N + 1) := by
    apply range_subset_range.2
    have : k ≤ t * k := Nat.le_mul_of_pos_left k ht.pos
    omega
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hjk : t * j ≤ t * k := Nat.mul_le_mul_left t (by omega)
    rw [if_pos (by omega)]
    congr 3
    rw [Nat.mul_sub]
    omega
  · intro j _ hj
    rw [mem_range] at hj
    rw [if_neg]
    intro h
    have : t * (k + 1) ≤ t * j := Nat.mul_le_mul_left t (by omega)
    rw [Nat.mul_succ] at this
    omega

/-! ### The vanishing periodic convolution -/

/-- `∑_{i ≤ N} a_M(N - i) ψ_M(i mod M) = 0` for `N ≥ 1`. -/
theorem periodic_convolution {M : ℕ} (hM : 2 ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ range (N + 1), (cyclotomic M ℤ).coeff (N - i) * (psi M).coeff (i % M) = 0 := by
  have hM0 : 0 < M := by omega
  have h1 : ∀ i ∈ range (N + 1), (cyclotomic M ℤ).coeff (N - i) * (psi M).coeff (i % M)
      = ∑ l ∈ range (N / M + 1),
          if l * M ≤ i then (cyclotomic M ℤ).coeff (N - i) * (psi M).coeff (i - l * M) else 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_shift_eq_mod hM0 (psi_natDegree_lt hM0) (by omega : i ≤ N), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  -- each inner sum is a coefficient of `a * ψ = X^M - 1`
  have h2 : ∀ l ∈ range (N / M + 1),
      (∑ i ∈ range (N + 1), if l * M ≤ i then (cyclotomic M ℤ).coeff (N - i) * (psi M).coeff (i - l * M) else 0)
        = ((X : ℤ[X]) ^ M - 1).coeff (N - l * M) := by
    intro l hl
    rw [mem_range] at hl
    have hlN : l * M ≤ N := by
      have := (Nat.le_div_iff_mul_le hM0).1 (Nat.lt_succ_iff.1 hl)
      exact this
    have hrhs : ((X : ℤ[X]) ^ M - 1).coeff (N - l * M)
        = ∑ i ∈ range (N - l * M + 1), (psi M).coeff i * (cyclotomic M ℤ).coeff (N - l * M - i) := by
      rw [← cyclotomic_mul_psi hM0, mul_comm, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (psi M).coeff x * (cyclotomic M ℤ).coeff y)]
    rw [hrhs, ← sum_range_add_sum_Ico _ (show l * M ≤ N + 1 by omega)]
    rw [sum_eq_zero (s := range (l * M)) (fun i hi => by
      rw [mem_range] at hi; rw [if_neg (by omega)]), zero_add]
    rw [sum_Ico_eq_sum_range]
    rw [show N + 1 - l * M = N - l * M + 1 by omega]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [if_pos (by omega), mul_comm]
    congr 2 <;> omega
  rw [sum_congr rfl h2]
  -- telescoping: the coefficient of X^M at N - lM is the indicator of N = (l+1) M
  have h3 : ∀ l ∈ range (N / M + 1), ((X : ℤ[X]) ^ M - 1).coeff (N - l * M)
      = (if N = (l + 1) * M then 1 else 0) - (if N = l * M then 1 else 0) := by
    intro l hl
    rw [mem_range] at hl
    have hlN : l * M ≤ N := (Nat.le_div_iff_mul_le hM0).1 (Nat.lt_succ_iff.1 hl)
    rw [coeff_sub, coeff_X_pow, coeff_one, add_one_mul]
    congr 1
    · by_cases h : N = l * M + M
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    · by_cases h : N = l * M
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  rw [sum_congr rfl h3, sum_range_sub (fun l => if N = l * M then (1 : ℤ) else 0)]
  rw [if_neg, if_neg]
  · simp
  · omega
  · have := Nat.lt_mul_div_succ N hM0
    rw [mul_comm] at this
    omega

/-- **`t ≡ 1 (mod M)`.** -/
theorem coeff_mod_one {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (h1 : t % M = 1) (k c : ℕ) (hc : c < t) (hc0 : 0 < c) (hcM : c ≤ M) :
    (cyclotomic (M * t) ℤ).coeff (t * k + c)
      = ∑ n ∈ range c, (psi M).coeff n * (cyclotomic M ℤ).coeff (k + c - n) := by
  rw [class_formula hM ht hdiv k c hc]
  have hZ := periodic_convolution hM (N := k + c) (by omega)
  rw [← sum_range_add_sum_Ico _ (show c ≤ k + c + 1 by omega), sum_Ico_eq_sum_range,
    show k + c + 1 - c = k + 1 by omega] at hZ
  have hfirst : ∑ i ∈ range c, (cyclotomic M ℤ).coeff (k + c - i) * (psi M).coeff (i % M)
      = ∑ n ∈ range c, (psi M).coeff n * (cyclotomic M ℤ).coeff (k + c - n) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega), mul_comm]
  have hsecond : ∑ i ∈ range (k + 1),
        (cyclotomic M ℤ).coeff (k + c - (c + i)) * (psi M).coeff ((c + i) % M)
      = ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j
          * (psi M).coeff ((t * (k - j) + c) % M) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show k + 1 - 1 - j = k - j by omega, show k + c - (c + (k - j)) = j by omega]
    congr 2
    have htm : t ≡ 1 [MOD M] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    have := (htm.mul_right (k - j)).add_right c
    rw [one_mul] at this
    rw [add_comm c]
    exact this.symm
  rw [hfirst, hsecond] at hZ
  linarith

/-- `ψ_M` is anti-palindromic. -/
lemma psi_reverse {M : ℕ} (hM : 2 ≤ M) : (psi M).reverse = - psi M := by
  have hM0 : 0 < M := by omega
  have h := congrArg reverse (cyclotomic_mul_psi hM0)
  rw [reverse_mul_of_domain, QuaternaryBound.cyclotomic_reverse M hM,
    dt_reverse_X_pow_sub_one M (by omega), ← cyclotomic_mul_psi hM0] at h
  apply mul_left_cancel₀ (cyclotomic_ne_zero M ℤ)
  rw [h]
  ring

lemma psi_coeff_symm {M : ℕ} (hM : 2 ≤ M) {i : ℕ} (hi : i ≤ (psi M).natDegree) :
    (psi M).coeff ((psi M).natDegree - i) = - (psi M).coeff i := by
  have h := congrArg (fun f => f.coeff i) (psi_reverse hM)
  simp only [coeff_reverse, coeff_neg, revAt_le hi] at h
  exact h

/-- If `x + y ≡ deg ψ_M (mod M)` then `ψ_M(x mod M) = -ψ_M(y mod M)`. -/
lemma psi_coeff_mod_symm {M : ℕ} (hM : 2 ≤ M) {x y : ℕ}
    (hxy : (x + y) % M = (psi M).natDegree) :
    (psi M).coeff (x % M) = - (psi M).coeff (y % M) := by
  have hM0 : 0 < M := by omega
  set D := (psi M).natDegree with hD
  have hDM : D < M := psi_natDegree_lt hM0
  set u := x % M
  set v := y % M
  have hu : u < M := Nat.mod_lt _ hM0
  have hv : v < M := Nat.mod_lt _ hM0
  have huv : (u + v) % M = D := by rw [← Nat.add_mod]; exact hxy
  have hsplit : u + v = D ∨ u + v = D + M := by
    have h1 := Nat.mod_add_div (u + v) M
    have h2 : (u + v) / M < 2 := by
      rw [Nat.div_lt_iff_lt_mul hM0]; omega
    interval_cases h : (u + v) / M <;> omega
  by_cases hvD : v ≤ D
  · have hu' : u = D - v := by omega
    rw [hu', psi_coeff_symm hM hvD]
  · have hu' : D < u := by omega
    rw [coeff_eq_zero_of_natDegree_lt hu', coeff_eq_zero_of_natDegree_lt (by omega : D < v)]
    simp

/-- **`t ≡ -1 (mod M)`.** -/
theorem coeff_mod_neg_one {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (h1 : t % M = M - 1) (k c : ℕ) (hc0 : 0 < c) (hcD : c ≤ (psi M).natDegree) :
    (cyclotomic (M * t) ℤ).coeff (t * k + ((psi M).natDegree - c))
      = - ∑ n ∈ range c, (psi M).coeff n * (cyclotomic M ℤ).coeff (k + c - n) := by
  have hM0 : 0 < M := by omega
  set D := (psi M).natDegree with hD
  have hDM : D < M := psi_natDegree_lt hM0
  have htM : M - 1 ≤ t := by rw [← h1]; exact Nat.mod_le t M
  rw [class_formula hM ht hdiv k (D - c) (by omega)]
  -- the class sum for c' = c, computed as for t ≡ 1
  have hZ := periodic_convolution hM (N := k + c) (by omega)
  rw [← sum_range_add_sum_Ico _ (show c ≤ k + c + 1 by omega), sum_Ico_eq_sum_range,
    show k + c + 1 - c = k + 1 by omega] at hZ
  have hfirst : ∑ i ∈ range c, (cyclotomic M ℤ).coeff (k + c - i) * (psi M).coeff (i % M)
      = ∑ n ∈ range c, (psi M).coeff n * (cyclotomic M ℤ).coeff (k + c - n) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega), mul_comm]
  have hsecond : ∑ i ∈ range (k + 1),
        (cyclotomic M ℤ).coeff (k + c - (c + i)) * (psi M).coeff ((c + i) % M)
      = - ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j
          * (psi M).coeff ((t * (k - j) + (D - c)) % M) := by
    rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show k + c - (c + (k + 1 - 1 - j)) = j by omega, show k + 1 - 1 - j = k - j by omega,
      psi_coeff_mod_symm hM (x := t * (k - j) + (D - c)) (y := c + (k - j))]
    · ring
    · -- (t (k-j) + D - c + c + (k - j)) = (t + 1)(k - j) + D ≡ D
      have ht1 : (t + 1) % M = 0 := by
        rw [Nat.add_mod, h1, Nat.one_mod_eq_one.2 (by omega)]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have : t * (k - j) + (D - c) + (c + (k - j)) = (t + 1) * (k - j) + D := by
        rw [add_one_mul]; omega
      rw [this, Nat.add_mod, Nat.mul_mod, ht1, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hDM]
  rw [hfirst, hsecond] at hZ
  linarith

end Quinary
