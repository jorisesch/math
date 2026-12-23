import Math.NumberTheory.Cyclotomic.Quinary.Basic

/-!
# Column sums and the lift from `m` to a tower base `m s`

For `2 ≤ M` and `u : ZMod M` the *walk* of `(M, u)` has rows `k < φ(M)` and columns
`x : ZMod M`,

  `V_k(x) = ∑_{l ≤ k} a_M(l) γ(x - l u)`,   `γ(x) = - ψ_M(x)`,

and the *column sum* is `C_j(M, u) = ∑_{k < φ(M)} V_k(j)`.

* `walk_eq_coeff`: for a prime `t` with `M < t` and `t ≡ u (mod M)`, every entry of the walk
  is a coefficient of `Φ_{Mt}`; so a flat `Φ_{Mt}` has `|C_j(M, u)| ≤ φ(M)` (`col_le_of_flat`).
* `transform_col`: at an `M`-th root of unity `ω` the transform `∑_j C_j ω^j` is
  `M ψ_M(ω) / ψ_M(ω^u)` when `ω` is primitive and `0` otherwise.
* `lift_identity` (a model of OpenAI; proof on paper by a model of OpenAI, checked by a
  Claude thread): for a prime `s ≡ ±1 (mod m)`, `u w ≡ 1 (mod m s)` and
  `Φ_m(X^w) = Φ_m(X) B(X)`, the column sums of `m s` are
  `C_j(ms, u) = s ∑_i b_i C_{(wj - i)/(ws)}(m, u) - w c_m(wj - τ)` with a Ramanujan sum `c_m`.
* `lift`: if `g w < s` (`g = φ(m)`) and `K g < |C_k(m, u)|`, then
  `K φ(ms) < |C_j(ms, u)|` for some `j`. With `K = 1` and `col_le_of_flat`: no `Φ_{mst}` with
  `t ≡ u (mod ms)`, `ms < t` is flat (`not_flat_of_lift`).

The paper version (notes/moments/towercolumns.tex) has `g (w + 1) < 2 s` in place of `g w < s`.
-/

open Polynomial Finset

namespace Quinary.Lift

/-! ### Powers indexed by `ZMod N` -/

/-- `ω ^ x.val`. -/
noncomputable def E (N : ℕ) (ω : ℂ) (x : ZMod N) : ℂ := ω ^ x.val

lemma pow_mod_of_pow_eq_one {N : ℕ} {ω : ℂ} (hω : ω ^ N = 1) (a : ℕ) : ω ^ (a % N) = ω ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a N, pow_add, pow_mul, hω, one_pow, mul_one]

lemma E_natCast {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (a : ℕ) :
    E N ω (a : ZMod N) = ω ^ a := by
  rw [E, ZMod.val_natCast, pow_mod_of_pow_eq_one hω]

lemma E_add {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (x y : ZMod N) :
    E N ω (x + y) = E N ω x * E N ω y := by
  rw [E, ZMod.val_add, pow_mod_of_pow_eq_one hω, pow_add]; rfl

lemma E_mul {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (x y : ZMod N) :
    E N ω (x * y) = (ω ^ x.val) ^ y.val := by
  rw [E, ZMod.val_mul, pow_mod_of_pow_eq_one hω, pow_mul]

lemma E_sub {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (x y : ZMod N) :
    E N ω (x - y) * E N ω y = E N ω x := by
  rw [← E_add hω, sub_add_cancel]

/-- A sum over `ZMod N` is a sum over `range N`. -/
lemma sum_zmod {N : ℕ} [NeZero N] {β : Type*} [AddCommMonoid β] (f : ZMod N → β) :
    ∑ x, f x = ∑ n ∈ range N, f n := by
  symm
  refine sum_bij (fun n _ => (n : ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt (mem_range.1 ha), ZMod.val_cast_of_lt (mem_range.1 hb)] at this
  · intro x _
    exact ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

/-- The transform of a polynomial of degree below `N`, read on `ZMod N`. -/
lemma sum_coeff_E {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ x : ZMod N, ((P.coeff x.val : ℤ) : ℂ) * E N ω x = (P.map (Int.castRingHom ℂ)).eval ω := by
  rw [sum_zmod, eval_eq_sum_range' (by rwa [natDegree_map_eq_of_injective
    (RingHom.injective_int (Int.castRingHom ℂ))])]
  refine sum_congr rfl fun n hn => ?_
  rw [ZMod.val_cast_of_lt (mem_range.1 hn), E_natCast hω, coeff_map]; rfl

/-- **Uniqueness of the transform.** Two functions on `ZMod N` with the same transform at every
`N`-th root of unity are equal. -/
lemma eq_of_transform {N : ℕ} [NeZero N] (f h : ZMod N → ℂ)
    (H : ∀ ω : ℂ, ω ^ N = 1 → ∑ x, f x * E N ω x = ∑ x, h x * E N ω x) : f = h := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  set D : ℂ[X] := ∑ n ∈ range N, C (f n - h n) * X ^ n
  have hDdeg : D.natDegree < N := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := N - 1) fun n hn => ?_) (by omega)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := mem_range.1 hn; omega
  have hD : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D (f := fun k : Fin N => ζ ^ (k : ℕ))
      ?_ ?_ (by simpa using hDdeg)
    · intro a b hab
      exact Fin.ext (hζ.pow_inj a.2 b.2 hab)
    · intro k
      have hk : (ζ ^ (k : ℕ)) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have := H _ hk
      rw [sum_zmod, sum_zmod, ← sub_eq_zero, ← sum_sub_distrib] at this
      simp only [D, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [← this]
      refine sum_congr rfl fun n hn => ?_
      rw [E_natCast hk, sub_mul]
  funext x
  have hx := congrArg (fun P => P.coeff x.val) hD
  simp only [D, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one,
    mul_zero] at hx
  rw [sum_ite_eq (range N) x.val, if_pos (mem_range.2 (ZMod.val_lt x)),
    ZMod.natCast_zmod_val] at hx
  exact sub_eq_zero.1 hx

/-! ### The walk and its column sums -/

/-- `γ(x) = - ψ_M(x)`, read on `ZMod M`. -/
noncomputable def gam (M : ℕ) (x : ZMod M) : ℤ := -(psi M).coeff x.val

/-- Row `k` of the walk of `(M, u)`. -/
noncomputable def V (M : ℕ) (u : ZMod M) (k : ℕ) (x : ZMod M) : ℤ :=
  ∑ l ∈ range (k + 1), (cyclotomic M ℤ).coeff l * gam M (x - l * u)

/-- The column sum `C_j(M, u)`. -/
noncomputable def col (M : ℕ) (u : ZMod M) (j : ZMod M) : ℤ :=
  ∑ k ∈ range M.totient, V M u k j

/-- **The walk lists coefficients of `Φ_{Mt}`.** -/
theorem walk_eq_coeff {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M) (hMt : M < t)
    (k : ℕ) (x : ZMod M) :
    V M (t : ZMod M) k x
      = (cyclotomic (M * t) ℤ).coeff (t * k + (x - ((t * k : ℕ) : ZMod M)).val) := by
  have : NeZero M := ⟨by omega⟩
  rw [class_formula hM ht hdiv k _ (lt_trans (ZMod.val_lt _) hMt), V, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hl)
  rw [gam, mul_neg, ← ZMod.val_natCast]
  congr 3
  push_cast [Nat.cast_sub hlk, ZMod.natCast_zmod_val]
  congr 1
  ring

/-- **The linear test.** A flat `Φ_{Mt}` with `M < t` bounds every column sum of the class of
`t` by `φ(M)`. -/
theorem col_le_of_flat {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M) (hMt : M < t)
    (hflat : ∀ n, |(cyclotomic (M * t) ℤ).coeff n| ≤ 1) (j : ZMod M) :
    |col M (t : ZMod M) j| ≤ M.totient := by
  rw [col]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range M.totient, |V M (t : ZMod M) k j|
      ≤ ∑ k ∈ range M.totient, (1 : ℤ) :=
        sum_le_sum fun k _ => by rw [walk_eq_coeff hM ht hdiv hMt]; exact hflat _
    _ = M.totient := by simp

/-! ### The transform of the column sums -/

/-- `ψ_M` over `ℂ`. -/
noncomputable def psiC (M : ℕ) : ℂ[X] := (psi M).map (Int.castRingHom ℂ)

lemma cyclotomic_mul_psiC {M : ℕ} (hM : 0 < M) : cyclotomic M ℂ * psiC M = X ^ M - 1 := by
  have h := congrArg (map (Int.castRingHom ℂ)) (cyclotomic_mul_psi hM)
  rwa [Polynomial.map_mul, map_cyclotomic, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one] at h

lemma psiC_eval_eq_zero {M : ℕ} (hM : 0 < M) {ω : ℂ} (hω : ω ^ M = 1)
    (hprim : ¬ IsPrimitiveRoot ω M) : (psiC M).eval ω = 0 := by
  have h := congrArg (eval ω) (cyclotomic_mul_psiC hM)
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, hω, sub_self] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd ((isRoot_cyclotomic_iff_charZero hM).1 h) hprim
  · exact h

lemma psiC_eval_ne_zero {M : ℕ} (hM : 0 < M) {ω : ℂ} (hprim : IsPrimitiveRoot ω M) :
    (psiC M).eval ω ≠ 0 := by
  rw [psiC, psi, Polynomial.map_prod, eval_prod]
  refine prod_ne_zero_iff.2 fun d hd => ?_
  rw [map_cyclotomic]
  intro h0
  have hd0 : 0 < d := Nat.pos_of_mem_properDivisors hd
  have := (isRoot_cyclotomic_iff_charZero hd0).1 h0
  have hdM := (Nat.mem_properDivisors.1 hd).2
  exact absurd (this.unique hprim) (by omega)

/-- At a primitive root, `Φ_M'(y) ψ_M(y) = M y^(M-1)`. -/
lemma deriv_mul_psiC {M : ℕ} (hM : 0 < M) {y : ℂ} (hy : IsPrimitiveRoot y M) :
    (derivative (cyclotomic M ℂ)).eval y * (psiC M).eval y = M * y ^ (M - 1) := by
  have h := congrArg (fun P => (derivative P).eval y) (cyclotomic_mul_psiC hM)
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
    eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
  have h0 : (cyclotomic M ℂ).eval y = 0 := ((isRoot_cyclotomic_iff_charZero hM).2 hy)
  rw [h0, zero_mul, add_zero] at h
  rw [h]

/-- `y P'(y) = ∑ l a_l y^l`. -/
lemma mul_deriv_eval (P : ℂ[X]) (y : ℂ) :
    y * (derivative P).eval y
      = ∑ l ∈ range (P.natDegree + 1), (l : ℂ) * P.coeff l * y ^ l := by
  rw [eval_eq_sum_range' (n := P.natDegree + 1)
    (lt_of_le_of_lt (natDegree_derivative_le P) (by omega)), mul_sum, sum_range_succ]
  conv_rhs => rw [sum_range_succ']
  simp only [coeff_derivative, Nat.cast_zero, zero_mul, add_zero]
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree + 1 by omega), zero_mul,
    zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun n _ => ?_
  push_cast; ring

lemma sum_trunc (c : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range n, ∑ l ∈ range (k + 1), c l = ∑ l ∈ range (n + 1), ((n : ℂ) - l) * c l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1)]
    push_cast
    rw [sub_self, zero_mul, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => by ring

lemma transform_V {M : ℕ} (hM : 2 ≤ M) (u : ZMod M) {ω : ℂ} (hω : ω ^ M = 1) (k : ℕ) :
    have : NeZero M := ⟨by omega⟩
    ∑ x : ZMod M, (V M u k x : ℂ) * E M ω x
      = - (psiC M).eval ω * ∑ l ∈ range (k + 1),
          (cyclotomic M ℂ).coeff l * (ω ^ u.val) ^ l := by
  intro _
  have hM0 : 0 < M := by omega
  have hγ : ∑ x : ZMod M, (gam M x : ℂ) * E M ω x = - (psiC M).eval ω := by
    rw [psiC, ← sum_coeff_E hω _ (psi_natDegree_lt hM0), ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [gam]; push_cast; ring
  simp only [V, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have hshift : ∑ x : ZMod M, ((cyclotomic M ℤ).coeff l : ℂ) * (gam M (x - l * u) : ℂ) * E M ω x
      = ((cyclotomic M ℤ).coeff l : ℂ) * E M ω (l * u) * ∑ y : ZMod M, (gam M y : ℂ) * E M ω y := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight ((l : ZMod M) * u)) _ _ fun x => ?_
    simp only [Equiv.subRight_apply]
    rw [← E_sub hω x ((l : ZMod M) * u)]; ring
  rw [hshift, hγ, E_mul hω, ZMod.val_natCast, ← pow_mul, mul_comm (l % M), pow_mul,
    pow_mod_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]), ← map_cyclotomic M
    (Int.castRingHom ℂ), coeff_map]
  simp only [eq_intCast]
  ring

/-- The transform of the column sums as a polynomial expression. -/
lemma transform_col_sum {M : ℕ} (hM : 2 ≤ M) (u : ZMod M) {ω : ℂ} (hω : ω ^ M = 1) :
    have : NeZero M := ⟨by omega⟩
    ∑ j : ZMod M, (col M u j : ℂ) * E M ω j
      = - (psiC M).eval ω * ∑ k ∈ range M.totient, ∑ l ∈ range (k + 1),
          (cyclotomic M ℂ).coeff l * (ω ^ u.val) ^ l := by
  intro _
  simp only [col, Int.cast_sum, sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun k _ => transform_V hM u hω k

/-- **The transform of the column sums** at a root of unity that is not primitive. -/
theorem transform_col_of_not {M : ℕ} (hM : 2 ≤ M) (u : ZMod M) {ω : ℂ} (hω : ω ^ M = 1)
    (hprim : ¬ IsPrimitiveRoot ω M) :
    have : NeZero M := ⟨by omega⟩
    ∑ j : ZMod M, (col M u j : ℂ) * E M ω j = 0 := by
  intro _
  rw [transform_col_sum hM u hω, psiC_eval_eq_zero (by omega) hω hprim, neg_zero, zero_mul]

/-- **The transform of the column sums** at a primitive root: `M ψ_M(ω) / ψ_M(ω^u)`. -/
theorem transform_col {M : ℕ} (hM : 2 ≤ M) (u : ZMod M) (hu : IsUnit u) {ω : ℂ}
    (hprim : IsPrimitiveRoot ω M) :
    have : NeZero M := ⟨by omega⟩
    ∑ j : ZMod M, (col M u j : ℂ) * E M ω j
      = M * (psiC M).eval ω / (psiC M).eval (ω ^ u.val) := by
  intro _
  have hM0 : 0 < M := by omega
  rw [transform_col_sum hM u hprim.pow_eq_one]
  set y := ω ^ u.val
  have hy : IsPrimitiveRoot y M := hprim.pow_of_coprime _ (ZMod.val_coe_unit_coprime hu.unit)
  have hdeg : (cyclotomic M ℂ).natDegree = M.totient := natDegree_cyclotomic M ℂ
  have hroot : (cyclotomic M ℂ).eval y = 0 := (isRoot_cyclotomic_iff_charZero hM0).2 hy
  rw [eval_eq_sum_range, hdeg] at hroot
  have hS : ∑ k ∈ range M.totient, ∑ l ∈ range (k + 1), (cyclotomic M ℂ).coeff l * y ^ l
      = - (y * (derivative (cyclotomic M ℂ)).eval y) := by
    rw [sum_trunc (fun l => (cyclotomic M ℂ).coeff l * y ^ l), mul_deriv_eval, hdeg]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hroot, mul_zero, zero_sub, mul_assoc]
  have hψy := psiC_eval_ne_zero hM0 hy
  have hd := deriv_mul_psiC hM0 hy
  have hyM : y ^ M = 1 := hy.pow_eq_one
  rw [hS, eq_div_iff hψy]
  calc -(psiC M).eval ω * -(y * (derivative (cyclotomic M ℂ)).eval y) * (psiC M).eval y
      = (psiC M).eval ω * (y * ((derivative (cyclotomic M ℂ)).eval y * (psiC M).eval y)) := by
        ring
    _ = (psiC M).eval ω * (M * y ^ M) := by
        have hpow : y ^ M = y * y ^ (M - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hd, hpow]; ring
    _ = M * (psiC M).eval ω := by rw [hyM]; ring

/-! ### Tools for the lift -/

lemma pow_eq_pow_of_mod {N : ℕ} {ω : ℂ} (hω : ω ^ N = 1) {a b : ℕ} (h : a % N = b % N) :
    ω ^ a = ω ^ b := by
  rw [← pow_mod_of_pow_eq_one hω a, h, pow_mod_of_pow_eq_one hω]

/-- A geometric sum over `ZMod N`. -/
lemma sum_pow_val {N : ℕ} [NeZero N] {z : ℂ} (hz : z ^ N = 1) :
    ∑ x : ZMod N, z ^ x.val = if z = 1 then (N : ℂ) else 0 := by
  rw [sum_zmod]
  have : ∀ n ∈ range N, z ^ ((n : ZMod N).val) = z ^ n := fun n hn => by
    rw [ZMod.val_cast_of_lt (mem_range.1 hn)]
  rw [sum_congr rfl this]
  split_ifs with h1
  · simp [h1]
  · rw [geom_sum_eq h1, hz, sub_self, zero_div]

/-- `ψ_M` is antipalindromic. -/
lemma psi_reverse {M : ℕ} (hM : 2 ≤ M) : (psi M).reverse = - psi M := by
  have hM0 : 0 < M := by omega
  have h := congrArg reverse (cyclotomic_mul_psi hM0)
  rw [reverse_mul_of_domain, QuaternaryBound.cyclotomic_reverse M hM,
    show (X ^ M - 1 : ℤ[X]) = X ^ M * 1 + C (-1) by simp [sub_eq_add_neg],
    reverse_add_C, reverse_X_pow_mul, show reverse (1 : ℤ[X]) = 1 by simpa using reverse_C (1 : ℤ)] at h
  have hdeg : (X ^ M * 1 : ℤ[X]).natDegree = M := by simp
  rw [hdeg] at h
  have h2 : cyclotomic M ℤ * ((psi M).reverse + psi M) = 0 := by
    rw [mul_add, h, cyclotomic_mul_psi hM0]; simp; ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (cyclotomic_ne_zero M ℤ)
  · exact eq_neg_of_add_eq_zero_left h3

/-- At an `M`-th root of unity `z`: `ψ_M(z⁻¹) = - z^φ(M) ψ_M(z)`. -/
lemma psiC_inv {M : ℕ} (hM : 2 ≤ M) {z : ℂ} (hz : z ^ M = 1) :
    (psiC M).eval z⁻¹ = - z ^ M.totient * (psiC M).eval z := by
  have hM0 : 0 < M := by omega
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact zero_ne_one hz
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have h := eval₂_reverse_mul_pow (Int.castRingHom ℂ) z⁻¹ (psi M)
  rw [psi_reverse hM, eval₂_neg, invOf_eq_inv, inv_inv] at h
  have hdeg := psi_natDegree hM0
  simp only [psiC, eval_map]
  have hzM : z ^ M.totient * z ^ (psi M).natDegree = 1 := by
    rw [← pow_add, add_comm, hdeg, hz]
  have hinv : z⁻¹ ^ (psi M).natDegree = z ^ M.totient := by
    rw [inv_pow]; exact inv_eq_of_mul_eq_one_left hzM
  rw [← h, hinv]; ring

/-- At a primitive `m`-th root `θ`: `B(θ) ψ_m(θ^w) = w ψ_m(θ)` for `Φ_m(X^w) = Φ_m B`. -/
lemma B_eval_prim {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (B : ℤ[X])
    (hB : expand ℤ w (cyclotomic m ℤ) = cyclotomic m ℤ * B) {θ : ℂ} (hθ : IsPrimitiveRoot θ m)
    (hθw : IsPrimitiveRoot (θ ^ w) m) :
    (B.map (Int.castRingHom ℂ)).eval θ * (psiC m).eval (θ ^ w) = w * (psiC m).eval θ := by
  have hBC : expand ℂ w (cyclotomic m ℂ) = cyclotomic m ℂ * B.map (Int.castRingHom ℂ) := by
    have := congrArg (map (Int.castRingHom ℂ)) hB
    rwa [map_expand, Polynomial.map_mul, map_cyclotomic] at this
  have hd := congrArg (fun P => (derivative P).eval θ) hBC
  simp only [derivative_expand, derivative_mul, eval_mul, eval_add, expand_eval, eval_natCast,
    eval_pow, eval_X] at hd
  have h0 : (cyclotomic m ℂ).eval θ = 0 := (isRoot_cyclotomic_iff_charZero hm).2 hθ
  rw [h0, zero_mul, add_zero] at hd
  have h1 := deriv_mul_psiC hm hθ
  have h2 := deriv_mul_psiC hm hθw
  have hψ := psiC_eval_ne_zero hm hθ
  have hθ0 : θ ≠ 0 := hθ.ne_zero (by omega)
  have hθm : θ ^ m = 1 := hθ.pow_eq_one
  -- multiply `hd` by `θ ψ(θ) ψ(θ^w)`
  have key := congrArg (fun x => x * θ * (psiC m).eval θ * (psiC m).eval (θ ^ w)) hd
  have e1 : (derivative (cyclotomic m ℂ)).eval (θ ^ w) * (w * θ ^ (w - 1)) * θ * (psiC m).eval θ
      * (psiC m).eval (θ ^ w)
      = w * (psiC m).eval θ * (m * ((θ ^ w) ^ (m - 1) * θ ^ (w - 1) * θ)) := by
    linear_combination ((w : ℂ) * θ ^ (w - 1) * θ * (psiC m).eval θ) * h2
  have e2 : (derivative (cyclotomic m ℂ)).eval θ * (B.map (Int.castRingHom ℂ)).eval θ * θ
      * (psiC m).eval θ * (psiC m).eval (θ ^ w)
      = (B.map (Int.castRingHom ℂ)).eval θ * (psiC m).eval (θ ^ w) * (m * (θ ^ (m - 1) * θ)) := by
    linear_combination ((B.map (Int.castRingHom ℂ)).eval θ * θ * (psiC m).eval (θ ^ w)) * h1
  have p1 : (θ ^ w) ^ (m - 1) * θ ^ (w - 1) * θ = 1 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hw, ← pow_mul, ← pow_add,
      show w * (m - 1) + w = m * w by rw [mul_comm m, ← Nat.mul_succ]; congr 1; omega,
      pow_mul, hθm, one_pow]
  have p2 : θ ^ (m - 1) * θ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hθm]
  rw [e1, e2, p1, p2] at key
  simp only [mul_one] at key
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have := mul_right_cancel₀ hm' key.symm
  rw [this]

lemma pow_eq_pow_of_cast {M : ℕ} {z : ℂ} (hz : z ^ M = 1) {a b : ℕ}
    (h : (a : ZMod M) = (b : ZMod M)) : z ^ a = z ^ b :=
  pow_eq_pow_of_mod hz ((ZMod.natCast_eq_natCast_iff' a b M).1 h)

lemma cast_val_cast {M N : ℕ} [NeZero N] (h : M ∣ N) (a : ℕ) :
    (((a : ZMod N).val : ℕ) : ZMod M) = (a : ZMod M) := by
  rw [ZMod.natCast_val, ZMod.cast_natCast h]

/-- The Ramanujan sum `c_m(a)`, read at `a : ZMod N`. -/
noncomputable def ram (m N : ℕ) (a : ZMod N) : ℂ := ∑ α ∈ primitiveRoots m ℂ, α ^ a.val

lemma abs_ram_le (m N : ℕ) (a : ZMod N) : ‖ram m N a‖ ≤ m.totient := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ram]
  calc ‖ram m N a‖ ≤ ∑ α ∈ primitiveRoots m ℂ, ‖α ^ a.val‖ := norm_sum_le _ _
    _ = ∑ α ∈ primitiveRoots m ℂ, (1 : ℝ) := sum_congr rfl fun α hα => by
        rw [norm_pow, ((mem_primitiveRoots hm).1 hα).norm'_eq_one (by omega), one_pow]
    _ = m.totient := by
        rw [sum_const, nsmul_one, (Complex.isPrimitiveRoot_exp m (by omega)).card_primitiveRoots]

/-- The transform of the column sums of a base. -/
noncomputable def colT (M : ℕ) [NeZero M] (u : ZMod M) (z : ℂ) : ℂ :=
  ∑ j : ZMod M, (col M u j : ℂ) * E M z j

/-- The first part of the right side of the lift identity. -/
noncomputable def rhs1 (m s u w : ℕ) [NeZero m] (B : ℤ[X]) (j : ZMod (m * s)) : ℂ :=
  ∑ i ∈ range (B.natDegree + 1), (B.coeff i : ℂ) *
    ∑ y : ZMod m, (if ((i + s * y.val : ℕ) : ZMod (m * s)) = (w : ZMod (m * s)) * j
      then (col m (u : ZMod m) (y * (u : ZMod m)) : ℂ) else 0)

/-- The right side of the lift identity. -/
noncomputable def rhs (m s u w τ : ℕ) [NeZero m] (B : ℤ[X]) (j : ZMod (m * s)) : ℂ :=
  s * rhs1 m s u w B j - w * ram m (m * s) ((w : ZMod (m * s)) * j - (τ : ZMod (m * s)))

lemma sum_ite_unit {N : ℕ} [NeZero N] {u w : ZMod N} (huw : u * w = 1) (x : ZMod N)
    (f : ZMod N → ℂ) : ∑ j, (if x = w * j then f j else 0) = f (u * x) := by
  have key : ∀ j, (x = w * j ↔ j = u * x) := fun j => by
    constructor
    · rintro rfl; rw [← mul_assoc, huw, one_mul]
    · rintro rfl; rw [← mul_assoc, mul_comm w, huw, one_mul]
  simp_rw [key]
  rw [sum_ite_eq' univ (u * x) f, if_pos (mem_univ _)]

section Tower

variable {m s u w : ℕ} [NeZero m] [NeZero (m * s)]

lemma unit_N (huw : (u * w) % (m * s) = 1) : (u : ZMod (m * s)) * (w : ZMod (m * s)) = 1 := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, huw, Nat.cast_one]

lemma unit_m (huw : (u * w) % (m * s) = 1) : (u : ZMod m) * (w : ZMod m) = 1 := by
  have := congrArg (ZMod.castHom (dvd_mul_right m s) (ZMod m)) (unit_N huw)
  simpa using this

/-- `((ω^u)^s)^w = ω^s` for `ω^(ms) = 1`. -/
lemma pow_u_s_w (huw : (u * w) % (m * s) = 1) {ω : ℂ} (hω : ω ^ (m * s) = 1) :
    ((ω ^ (u : ZMod (m * s)).val) ^ s) ^ (w : ZMod m).val = ω ^ s := by
  have hωs : (ω ^ s) ^ m = 1 := by rw [← pow_mul, mul_comm s m, hω]
  rw [← pow_mul, ← pow_mul, show (u : ZMod (m * s)).val * (s * (w : ZMod m).val)
    = s * ((u : ZMod (m * s)).val * (w : ZMod m).val) by ring, pow_mul]
  conv_rhs => rw [← pow_one (ω ^ s)]
  refine pow_eq_pow_of_cast hωs ?_
  rw [Nat.cast_mul, cast_val_cast (dvd_mul_right m s), ZMod.natCast_zmod_val, unit_m huw,
    Nat.cast_one]

/-- `(ω^u)^w = ω` for `ω^(ms) = 1`. -/
lemma pow_u_w (huw : (u * w) % (m * s) = 1) {ω : ℂ} (hω : ω ^ (m * s) = 1) :
    (ω ^ (u : ZMod (m * s)).val) ^ w = ω := by
  rw [← pow_mul]
  conv_rhs => rw [← pow_one ω]
  refine pow_eq_pow_of_cast hω ?_
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, unit_N huw, Nat.cast_one]

/-- `(ω^s)^u = (ω^u)^s` with `u` read modulo `m` on the left. -/
lemma pow_s_u {ω : ℂ} (hω : ω ^ (m * s) = 1) :
    (ω ^ s) ^ (u : ZMod m).val = (ω ^ (u : ZMod (m * s)).val) ^ s := by
  have hωs : (ω ^ s) ^ m = 1 := by rw [← pow_mul, mul_comm s m, hω]
  rw [← pow_mul, ← pow_mul, mul_comm _ s, pow_mul, pow_mul]
  refine pow_eq_pow_of_cast hωs ?_
  rw [ZMod.natCast_zmod_val, cast_val_cast (dvd_mul_right m s)]

theorem transform_rhs1 (huw : (u * w) % (m * s) = 1) (B : ℤ[X]) {ω : ℂ}
    (hω : ω ^ (m * s) = 1) :
    ∑ j, rhs1 m s u w B j * E (m * s) ω j
      = (B.map (Int.castRingHom ℂ)).eval (ω ^ (u : ZMod (m * s)).val)
          * colT m (u : ZMod m) (ω ^ s) := by
  set N := m * s with hNdef
  set θ := ω ^ (u : ZMod N).val with hθ
  have hθN : θ ^ N = 1 := by rw [hθ, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have huwN := unit_N huw
  have huwm := unit_m huw
  have hθs : (θ ^ s) ^ m = 1 := by rw [← pow_mul, mul_comm s m, hθN]
  have hωs : (ω ^ s) ^ m = 1 := by rw [← pow_mul, mul_comm s m, hω]
  have hA : ∀ (i : ℕ) (y : ZMod m), ∑ j, (if ((i + s * y.val : ℕ) : ZMod N) = (w : ZMod N) * j
      then (col m (u : ZMod m) (y * (u : ZMod m)) : ℂ) else 0) * E N ω j
      = (col m (u : ZMod m) (y * (u : ZMod m)) : ℂ) * (θ ^ i * (θ ^ s) ^ y.val) := by
    intro i y
    simp only [ite_mul, zero_mul]
    rw [sum_ite_unit huwN, E_mul hω, ← hθ,
      show θ ^ ((i + s * y.val : ℕ) : ZMod N).val = θ ^ (i + s * y.val) from E_natCast hθN _,
      pow_add, pow_mul]
  have hC : ∑ y : ZMod m, (col m (u : ZMod m) (y * (u : ZMod m)) : ℂ) * (θ ^ s) ^ y.val
      = colT m (u : ZMod m) (ω ^ s) := by
    have hunit : IsUnit (w : ZMod m) :=
      ⟨⟨(w : ZMod m), (u : ZMod m), by rw [mul_comm]; exact huwm, huwm⟩, rfl⟩
    rw [colT]
    refine (Fintype.sum_equiv (Units.mulRight hunit.unit) _ _ fun z => ?_).symm
    simp only [Units.mulRight_apply, IsUnit.unit_spec]
    rw [mul_assoc, mul_comm (w : ZMod m), huwm, mul_one, mul_comm z]
    show _ = _ * E m (θ ^ s) ((w : ZMod m) * z)
    rw [E_mul hθs, hθ, pow_u_s_w huw hω]
    rfl
  have hdegB : (B.map (Int.castRingHom ℂ)).natDegree < B.natDegree + 1 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ))]; omega
  rw [eval_eq_sum_range' hdegB, sum_mul]
  simp only [rhs1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hj : ∀ j : ZMod N, (B.coeff i : ℂ) * (∑ y : ZMod m, (if ((i + s * y.val : ℕ) : ZMod N)
      = (w : ZMod N) * j then (col m (u : ZMod m) (y * (u : ZMod m)) : ℂ) else 0)) * E N ω j
      = (B.coeff i : ℂ) * ∑ y : ZMod m, (if ((i + s * y.val : ℕ) : ZMod N)
      = (w : ZMod N) * j then (col m (u : ZMod m) (y * (u : ZMod m)) : ℂ) else 0) * E N ω j := by
    intro j; rw [mul_assoc, sum_mul]
  rw [sum_congr rfl fun j _ => hj j, ← mul_sum, sum_comm, sum_congr rfl fun y _ => hA i y,
    coeff_map, eq_intCast, ← hC, mul_sum, mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem transform_ram (huw : (u * w) % (m * s) = 1) (τ : ℕ) {ω : ℂ} (hω : ω ^ (m * s) = 1) :
    ∑ j, ram m (m * s) ((w : ZMod (m * s)) * j - (τ : ZMod (m * s))) * E (m * s) ω j
      = (ω ^ (u : ZMod (m * s)).val) ^ τ * ∑ α ∈ primitiveRoots m ℂ,
          (if α * ω ^ (u : ZMod (m * s)).val = 1 then ((m * s : ℕ) : ℂ) else 0) := by
  set N := m * s with hNdef
  set θ := ω ^ (u : ZMod N).val with hθ
  have hθN : θ ^ N = 1 := by rw [hθ, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have huwN := unit_N huw
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [ram, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  have hαm : α ^ m = 1 := ((mem_primitiveRoots hm0).1 hα).pow_eq_one
  have hαN : α ^ N = 1 := by rw [hNdef, pow_mul, hαm, one_pow]
  let e : ZMod N ≃ ZMod N :=
    { toFun := fun x => (u : ZMod N) * (x + τ)
      invFun := fun j => (w : ZMod N) * j - τ
      left_inv := fun x => by
        simp only
        rw [← mul_assoc, mul_comm (w : ZMod N), huwN, one_mul, add_sub_cancel_right]
      right_inv := fun j => by
        simp only
        rw [sub_add_cancel, ← mul_assoc, huwN, one_mul] }
  rw [← Equiv.sum_comp e]
  have hx : ∀ x : ZMod N, α ^ ((w : ZMod N) * e x - τ).val * E N ω (e x)
      = θ ^ τ * (α * θ) ^ x.val := fun x => by
    have h1 : (w : ZMod N) * e x - τ = x := e.left_inv x
    rw [h1]
    show α ^ x.val * E N ω ((u : ZMod N) * (x + τ)) = _
    rw [E_mul hω, ← hθ, show θ ^ (x + (τ : ZMod N)).val = E N θ (x + τ) from rfl, E_add hθN,
      E_natCast hθN, E, mul_pow]
    ring
  rw [sum_congr rfl fun x _ => hx x, ← mul_sum, sum_pow_val (by rw [mul_pow, hαN, hθN, one_mul])]

theorem transform_rhs (huw : (u * w) % (m * s) = 1) (τ : ℕ) (B : ℤ[X]) {ω : ℂ}
    (hω : ω ^ (m * s) = 1) :
    ∑ j, rhs m s u w τ B j * E (m * s) ω j
      = s * ((B.map (Int.castRingHom ℂ)).eval (ω ^ (u : ZMod (m * s)).val)
          * colT m (u : ZMod m) (ω ^ s))
        - w * ((ω ^ (u : ZMod (m * s)).val) ^ τ * ∑ α ∈ primitiveRoots m ℂ,
            (if α * ω ^ (u : ZMod (m * s)).val = 1 then ((m * s : ℕ) : ℂ) else 0)) := by
  rw [← transform_rhs1 huw B hω, ← transform_ram huw τ hω, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [rhs]; ring

end Tower

/-! ### The lift identity -/

lemma psiC_mul_prime {m s : ℕ} (hm : 0 < m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (z : ℂ) :
    (psiC (m * s)).eval z = (cyclotomic m ℂ).eval z * (psiC m).eval (z ^ s) := by
  have h := congrArg (map (Int.castRingHom ℂ)) (psi_mul_prime hm hs hdiv)
  rw [Polynomial.map_mul, map_cyclotomic, map_expand] at h
  rw [psiC, h, eval_mul, expand_eval]; rfl

lemma prim_of_pow {m s : ℕ} (hs : s.Prime) {ω : ℂ} (h : IsPrimitiveRoot (ω ^ s) m) :
    IsPrimitiveRoot ω m ∨ IsPrimitiveRoot ω (m * s) := by
  have hord : orderOf (ω ^ s) = m := h.eq_orderOf.symm
  rw [orderOf_pow' ω hs.ne_zero] at hord
  rcases hs.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (orderOf ω) s) with h1 | h1
  · left
    rw [h1, Nat.div_one] at hord
    rw [← hord]; exact IsPrimitiveRoot.orderOf ω
  · right
    have hsd : s ∣ orderOf ω := h1 ▸ Nat.gcd_dvd_left (orderOf ω) s
    rw [h1] at hord
    have : orderOf ω = m * s := by
      rw [← hord, Nat.div_mul_cancel hsd]
    rw [← this]; exact IsPrimitiveRoot.orderOf ω

/-- **The lift identity** (a model of OpenAI). For a prime `s ≡ ±1 (mod m)`, `u w ≡ 1 (mod m s)` and
`Φ_m(X^w) = Φ_m(X) B(X)`,
`C_j(ms, u) = s ∑_i b_i C_{(wj - i)/(ws)}(m, u) - w c_m(wj - τ)`,
with `τ = 0` for `s ≡ 1` and `τ = (w - 1) φ(m)` for `s ≡ -1`. -/
theorem lift_identity {m s u w : ℕ} [NeZero m] [NeZero (m * s)] (hm : 2 ≤ m) (hs : s.Prime)
    (hdiv : ¬ s ∣ m) (huw : (u * w) % (m * s) = 1) (hw : 0 < w) (B : ℤ[X])
    (hB : expand ℤ w (cyclotomic m ℤ) = cyclotomic m ℤ * B) (τ : ℕ)
    (hτ : (s % m = 1 ∧ τ = 0) ∨ (s % m = m - 1 ∧ τ = (w - 1) * m.totient))
    (j : ZMod (m * s)) :
    (col (m * s) (u : ZMod (m * s)) j : ℂ) = rhs m s u w τ B j := by
  suffices H : (fun j => (col (m * s) (u : ZMod (m * s)) j : ℂ)) = rhs m s u w τ B from
    congrFun H j
  set N := m * s with hNdef
  have hm0 : 0 < m := by omega
  have hN2 : 2 ≤ N := le_trans hm (Nat.le_mul_of_pos_right m hs.pos)
  have hN0 : 0 < N := by omega
  have hmN : m ≠ N := by
    have : m * 2 ≤ m * s := Nat.mul_le_mul_left m hs.two_le
    omega
  have huwN := unit_N huw
  have huwm := unit_m huw
  have huN : IsUnit (u : ZMod N) := ⟨⟨_, _, huwN, by rw [mul_comm]; exact huwN⟩, rfl⟩
  have hum : IsUnit (u : ZMod m) := ⟨⟨_, _, huwm, by rw [mul_comm]; exact huwm⟩, rfl⟩
  have hwm : IsUnit (w : ZMod m) := ⟨⟨_, _, by rw [mul_comm]; exact huwm, huwm⟩, rfl⟩
  have hcopN : Nat.Coprime (u : ZMod N).val N := by
    have := ZMod.val_coe_unit_coprime huN.unit
    rwa [IsUnit.unit_spec] at this
  have hcopm : Nat.Coprime (u : ZMod N).val m := hcopN.coprime_dvd_right (dvd_mul_right m s)
  have hcopw : Nat.Coprime w m := (ZMod.isUnit_iff_coprime w m).1 hwm
  have hcops : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2 hdiv
  have hBC : expand ℂ w (cyclotomic m ℂ) = cyclotomic m ℂ * B.map (Int.castRingHom ℂ) := by
    have := congrArg (map (Int.castRingHom ℂ)) hB
    rwa [map_expand, Polynomial.map_mul, map_cyclotomic] at this
  refine eq_of_transform _ _ fun ω hω => ?_
  rw [transform_rhs huw τ B hω]
  set θ := ω ^ (u : ZMod N).val with hθ
  have hθw : θ ^ w = ω := pow_u_w huw hω
  have hωsm : (ω ^ s) ^ m = 1 := by rw [← pow_mul, mul_comm s m, hω]
  by_cases ha : IsPrimitiveRoot ω N
  · -- `ω` of order `m s`
    have hL : ∑ j : ZMod N, (col N (u : ZMod N) j : ℂ) * E N ω j
        = N * (psiC N).eval ω / (psiC N).eval θ := transform_col hN2 _ huN ha
    rw [hL]
    have hθN : IsPrimitiveRoot θ N := ha.pow_of_coprime _ hcopN
    have hωs : IsPrimitiveRoot (ω ^ s) m := ha.pow hN0 (by rw [hNdef, mul_comm])
    have hθs : IsPrimitiveRoot (θ ^ s) m := hθN.pow hN0 (by rw [hNdef, mul_comm])
    have hT2 : ∑ α ∈ primitiveRoots m ℂ, (if α * θ = 1 then ((m * s : ℕ) : ℂ) else 0) = 0 := by
      refine sum_eq_zero fun α hα => if_neg fun h => hmN ?_
      have : θ = α⁻¹ := eq_inv_of_mul_eq_one_right h
      exact (this ▸ ((mem_primitiveRoots hm0).1 hα).inv).unique hθN
    have hΦθ : (cyclotomic m ℂ).eval θ ≠ 0 := fun h0 =>
      hmN (((isRoot_cyclotomic_iff_charZero hm0).1 h0).unique hθN)
    have hψθs := psiC_eval_ne_zero hm0 hθs
    have hBθ : (cyclotomic m ℂ).eval ω
        = (cyclotomic m ℂ).eval θ * (B.map (Int.castRingHom ℂ)).eval θ := by
      have := congrArg (eval θ) hBC
      rwa [expand_eval, hθw, eval_mul] at this
    have hcolT : colT m (u : ZMod m) (ω ^ s)
        = m * (psiC m).eval (ω ^ s) / (psiC m).eval (θ ^ s) := by
      rw [colT, transform_col hm _ hum hωs, pow_s_u hω]
    rw [hT2, hcolT, psiC_mul_prime hm0 hs hdiv, psiC_mul_prime hm0 hs hdiv, hBθ]
    clear_value θ
    field_simp
    rw [hNdef]
    push_cast
    ring
  rw [transform_col_of_not hN2 _ hω ha]
  by_cases hb : IsPrimitiveRoot ω m
  · -- `ω` of order `m`
    have hθm : IsPrimitiveRoot θ m := hb.pow_of_coprime _ hcopm
    have hωs : IsPrimitiveRoot (ω ^ s) m := hb.pow_of_coprime _ hcops
    have hθs : IsPrimitiveRoot (θ ^ s) m := hθm.pow_of_coprime _ hcops
    have hθ0 : θ ≠ 0 := hθm.ne_zero (by omega)
    have hT2 : ∑ α ∈ primitiveRoots m ℂ, (if α * θ = 1 then ((m * s : ℕ) : ℂ) else 0)
        = ((m * s : ℕ) : ℂ) := by
      simp_rw [mul_eq_one_iff_eq_inv₀ hθ0]
      rw [sum_ite_eq' (primitiveRoots m ℂ) θ⁻¹, if_pos ((mem_primitiveRoots hm0).2 hθm.inv)]
    have hcolT : colT m (u : ZMod m) (ω ^ s)
        = m * (psiC m).eval (ω ^ s) / (psiC m).eval (θ ^ s) := by
      rw [colT, transform_col hm _ hum hωs, pow_s_u hω]
    have hBψ : (B.map (Int.castRingHom ℂ)).eval θ * (psiC m).eval ω = w * (psiC m).eval θ := by
      have := B_eval_prim hm0 hw B hB hθm (hθw ▸ hb)
      rwa [hθw] at this
    have hψθ := psiC_eval_ne_zero hm0 hθm
    have hψθs := psiC_eval_ne_zero hm0 hθs
    rw [hT2, hcolT]
    rcases hτ with ⟨hs1, rfl⟩ | ⟨hs1, rfl⟩
    · have e1 : ω ^ s = ω := by
        conv_rhs => rw [← pow_one ω]
        exact pow_eq_pow_of_mod hb.pow_eq_one (by rw [hs1, Nat.one_mod_eq_one.2 (by omega)])
      have e2 : θ ^ s = θ := by
        conv_rhs => rw [← pow_one θ]
        exact pow_eq_pow_of_mod hθm.pow_eq_one (by rw [hs1, Nat.one_mod_eq_one.2 (by omega)])
      rw [e1, e2, pow_zero]
      clear_value θ
      field_simp
      push_cast
      linear_combination (-(↑s * ↑m) : ℂ) * hBψ
    · have hinv : ∀ z : ℂ, IsPrimitiveRoot z m → z ^ s = z⁻¹ := fun z hz => by
        have h1 : z ^ s = z ^ (m - 1) :=
          pow_eq_pow_of_mod hz.pow_eq_one (by rw [hs1, Nat.mod_eq_of_lt (by omega)])
        rw [h1]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ, Nat.sub_add_cancel hm0, hz.pow_eq_one]
      rw [hinv ω hb, hinv θ hθm, psiC_inv hm hb.pow_eq_one, psiC_inv hm hθm.pow_eq_one]
      have hωg : ω ^ m.totient = θ ^ ((w - 1) * m.totient) * θ ^ m.totient := by
        rw [← pow_add, ← hθw, ← pow_mul, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hw]
      have hθg : θ ^ m.totient ≠ 0 := pow_ne_zero _ hθ0
      clear_value θ
      field_simp
      push_cast
      rw [hωg]
      linear_combination (-(↑s * ↑m * θ ^ ((w - 1) * m.totient) * θ ^ m.totient) : ℂ) * hBψ
  · -- any other order
    have hωs : ¬ IsPrimitiveRoot (ω ^ s) m := fun h => (prim_of_pow hs h).elim hb ha
    have hcolT : colT m (u : ZMod m) (ω ^ s) = 0 := transform_col_of_not hm _ hωsm hωs
    have hT2 : ∑ α ∈ primitiveRoots m ℂ, (if α * θ = 1 then ((m * s : ℕ) : ℂ) else 0) = 0 := by
      refine sum_eq_zero fun α hα => if_neg fun h => hb ?_
      have : θ = α⁻¹ := eq_inv_of_mul_eq_one_right h
      have hθm : IsPrimitiveRoot θ m := this ▸ ((mem_primitiveRoots hm0).1 hα).inv
      exact hθw ▸ hθm.pow_of_coprime w hcopw
    rw [hcolT, hT2]
    ring

/-- `Φ_m(X) ∣ Φ_m(X^w)` for `w` prime to `m`. -/
lemma cyclotomic_dvd_expand {m : ℕ} (w : ℕ) (hcop : Nat.Coprime w m) (hw : 0 < w) :
    cyclotomic m ℤ ∣ expand ℤ w (cyclotomic m ℤ) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  rcases Nat.lt_or_ge w 2 with h | h
  · obtain rfl : w = 1 := by omega
    rw [expand_one]
  · obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd (by omega : w ≠ 1)
    obtain ⟨w', rfl⟩ := hpw
    have hw' : 0 < w' := Nat.pos_of_mul_pos_left hw
    have hlt : w' < p * w' := lt_mul_left hw' hp.one_lt
    obtain ⟨G, hG⟩ := ih w' hlt (Nat.Coprime.coprime_dvd_left (dvd_mul_left w' p) hcop) hw'
    have hpm : ¬ p ∣ m :=
      (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_left (dvd_mul_right p w') hcop)
    rw [expand_mul, hG, map_mul, cyclotomic_expand_eq_cyclotomic_mul hp hpm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-! ### The lift -/

/-- **The lift** (a model of OpenAI; with `g w < s` in place of `g (w + 1) < 2 s`). For a prime
`s ≡ ±1 (mod m)`, `u w ≡ 1 (mod m s)` with `g w < s` (`g = φ(m)`): if `K g < |C_k(m, u)|`, then
`K φ(m s) < |C_j(m s, u)|` for some `j`. -/
theorem lift {m s u w : ℕ} [NeZero m] [NeZero (m * s)] (hm : 2 ≤ m) (hs : s.Prime)
    (hdiv : ¬ s ∣ m) (huw : (u * w) % (m * s) = 1) (hw : 0 < w)
    (hτ : s % m = 1 ∨ s % m = m - 1) (hgw : m.totient * w < s) (K : ℕ) (k : ZMod m)
    (hK : (K * m.totient : ℤ) < |col m (u : ZMod m) k|) :
    ∃ j, (K * (m * s).totient : ℤ) < |col (m * s) (u : ZMod (m * s)) j| := by
  have hm0 : 0 < m := by omega
  -- `B = Φ_m(X^w) / Φ_m`
  obtain ⟨B, hB⟩ : cyclotomic m ℤ ∣ expand ℤ w (cyclotomic m ℤ) := by
    have huwm := unit_m huw
    have hwm : IsUnit (w : ZMod m) := ⟨⟨_, _, by rw [mul_comm]; exact huwm, huwm⟩, rfl⟩
    exact cyclotomic_dvd_expand w ((ZMod.isUnit_iff_coprime w m).1 hwm) hw
  have hcop : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2 hdiv
  set g := m.totient with hg
  have hBdeg : B.natDegree < s := by
    have hB0 : B ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hB
      exact (expand_ne_zero hw).2 (cyclotomic_ne_zero m ℤ) hB
    have h := congrArg natDegree hB
    rw [natDegree_expand, natDegree_mul (cyclotomic_ne_zero m ℤ) hB0, natDegree_cyclotomic] at h
    have : g * w = g + B.natDegree := h
    have : g ≤ g * w := Nat.le_mul_of_pos_right g hw
    omega
  have hB0 : B.coeff 0 = 1 := by
    have h := congrArg (fun P => P.coeff 0) hB
    simp only [coeff_expand hw, dvd_zero, if_true, Nat.zero_div, mul_coeff_zero,
      cyclotomic_coeff_zero ℤ (by omega : 1 < m), one_mul] at h
    exact h.symm
  have huwN := unit_N huw
  have huwm := unit_m huw
  set N := m * s with hNdef
  let τ := if s % m = 1 then 0 else (w - 1) * g
  have hτ' : (s % m = 1 ∧ τ = 0) ∨ (s % m = m - 1 ∧ τ = (w - 1) * g) := by
    by_cases h1 : s % m = 1
    · exact Or.inl ⟨h1, if_pos h1⟩
    · exact Or.inr ⟨hτ.resolve_left h1, if_neg h1⟩
  refine ⟨((s * k.val : ℕ) : ZMod N), ?_⟩
  have hid := lift_identity hm hs hdiv huw hw B hB τ hτ' ((s * k.val : ℕ) : ZMod N)
  -- the one surviving term
  have hcond : ∀ (i : ℕ) (y : ZMod m), i < s →
      (((i + s * y.val : ℕ) : ZMod N) = (w : ZMod N) * ((s * k.val : ℕ) : ZMod N)
        ↔ i = 0 ∧ y = (w : ZMod m) * k) := by
    intro i y hi
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h
      have hs' : i + s * y.val ≡ w * (s * k.val) [MOD s] := Nat.ModEq.of_mul_left m h
      have hi0 : i = 0 := by
        have h1 : i ≡ 0 [MOD s] := by
          have := hs'.add_right_cancel' 0
          simpa [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mul_mod_right,
            mul_left_comm w s] using hs'
        have := Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.1 h1) hi
        exact this
      refine ⟨hi0, ?_⟩
      subst hi0
      rw [zero_add, show w * (s * k.val) = s * (w * k.val) by ring, hNdef, mul_comm m s] at h
      have h2 := Nat.ModEq.mul_left_cancel' hs.ne_zero h
      have h3 := (ZMod.natCast_eq_natCast_iff _ _ m).2 h2
      rwa [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val] at h3
    · rintro ⟨rfl, rfl⟩
      rw [zero_add, show w * (s * k.val) = s * (w * k.val) by ring, hNdef, mul_comm m s]
      have hmod : ((w : ZMod m) * k).val ≡ w * k.val [MOD m] := by
        rw [ZMod.val_mul, ZMod.val_natCast]
        exact (Nat.mod_modEq _ m).trans (Nat.ModEq.mul_right _ (Nat.mod_modEq w m))
      exact Nat.ModEq.mul_left' s hmod
  have hrhs1 : rhs1 m s u w B ((s * k.val : ℕ) : ZMod N) = (col m (u : ZMod m) k : ℂ) := by
    rw [rhs1, sum_eq_single 0]
    · rw [hB0, Int.cast_one, one_mul, sum_eq_single ((w : ZMod m) * k)]
      · rw [if_pos ((hcond 0 _ hs.pos).2 ⟨rfl, rfl⟩), mul_assoc, mul_comm k, ← mul_assoc,
          mul_comm (w : ZMod m), huwm, one_mul]
      · intro y _ hy
        rw [if_neg fun h => hy ((hcond 0 y hs.pos).1 h).2]
      · intro h; exact absurd (mem_univ _) h
    · intro i hi hi0
      refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => if_neg fun h => hi0 ?_)
      exact ((hcond i y (lt_of_lt_of_le (mem_range.1 hi) (by omega))).1 h).1
    · intro h; exact absurd (mem_range.2 (Nat.succ_pos _)) h
  rw [rhs, hrhs1] at hid
  -- norms
  have hnorm : (s : ℝ) * |(col m (u : ZMod m) k : ℝ)|
      ≤ |(col N (u : ZMod N) ((s * k.val : ℕ) : ZMod N) : ℝ)| + w * g := by
    have h1 : (s : ℂ) * (col m (u : ZMod m) k : ℂ)
        = (col N (u : ZMod N) ((s * k.val : ℕ) : ZMod N) : ℂ)
          + w * ram m N ((w : ZMod N) * ((s * k.val : ℕ) : ZMod N) - (τ : ZMod N)) := by
      rw [hid]; ring
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at h2
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_intCast, norm_mul, Complex.norm_natCast]
    gcongr
    exact abs_ram_le m N _
  have htot : (N.totient : ℝ) = g * (s - 1) := by
    rw [hNdef, Nat.totient_mul hcop.symm, Nat.totient_prime hs, Nat.cast_mul,
      Nat.cast_sub hs.one_lt.le, Nat.cast_one]
  have hK' : (K * g + 1 : ℝ) ≤ |(col m (u : ZMod m) k : ℝ)| := by
    have := Int.add_one_le_of_lt hK
    exact_mod_cast (by simpa [Int.cast_abs] using this)
  have hgw' : (g * w : ℝ) < s := by exact_mod_cast hgw
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs.one_lt.le
  have hK0 : (0 : ℝ) ≤ K * g := by positivity
  have key : (K * N.totient : ℝ) < |(col N (u : ZMod N) ((s * k.val : ℕ) : ZMod N) : ℝ)| := by
    rw [htot]
    nlinarith [mul_le_mul_of_nonneg_left hK' (by positivity : (0 : ℝ) ≤ s)]
  exact_mod_cast key

/-- **Non-flatness from the lift.** Let `2 ≤ m`, `s` a prime with `s ≡ ±1 (mod m)`, `t` a prime
with `m s < t`, and `w` the inverse of `t` modulo `m s`, with `φ(m) w < s`. If some column sum of
the base `m` in the class of `t` exceeds `φ(m)`, then `Φ_{mst}` is not flat. -/
theorem not_flat_of_lift {m s t w : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m)
    (hτ : s % m = 1 ∨ s % m = m - 1) (ht : t.Prime) (hmst : m * s < t)
    (htw : (t * w) % (m * s) = 1) (hw : 0 < w) (hgw : m.totient * w < s) (k : ZMod m)
    (hcol : (m.totient : ℤ) < |col m (t : ZMod m) k|) :
    ∃ n, 2 ≤ |(cyclotomic (m * s * t) ℤ).coeff n| := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m * s) := ⟨Nat.mul_ne_zero (by omega) hs.ne_zero⟩
  obtain ⟨j, hj⟩ := lift hm hs hdiv htw hw hτ hgw 1 k (by simpa using hcol)
  by_contra hflat
  push_neg at hflat
  have hN2 : 2 ≤ m * s := le_trans hm (Nat.le_mul_of_pos_right m hs.pos)
  have htdiv : ¬ t ∣ m * s := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have := col_le_of_flat hN2 ht htdiv hmst (fun n => by have := hflat n; omega) j
  push_cast at hj
  rw [one_mul] at hj
  exact absurd hj (not_lt.2 this)

end Quinary.Lift
