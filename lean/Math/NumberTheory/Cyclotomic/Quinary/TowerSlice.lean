import Math.NumberTheory.Cyclotomic.Quinary.LiftHalf
import Math.NumberTheory.Cyclotomic.Quinary.Low

/-!
# The class of `1` over a tower base: the idempotent columns

Notes: `notes/moments/towerslice.tex` (moments §14). Notation: `m ≥ 2`, `g = φ(m)`, `a_e` the
coefficients of `Φ_m`, `h_z` those of `H = (1 - X^m) / Φ_m = -ψ_m`, `c_m` the Ramanujan sum,
`P(ν) = Σ_z h_z c_m(ν - z)`; `s` a prime with `s ≡ ±1 (mod m)`, `u w ≡ 1 (mod m s)` with
`w ≡ 1 (mod m)`, `d = w mod s`.

* `sum_a_cZ`, `sum_a_P`, `sum_e_a_P`: Lemma (a)–(c) of the note.
* `sum_idem`: for `d² ≡ d (mod m)`, `Σ_e a_e h_{c - d e} c_m(J - c + (d - 1) e) = 0`
  (Theorem `thm:idempotent`, the direction used). `prim_idem`: `α^(d-1) ω^d` is primitive.
* `sum_a_Lam`: the walk term `Σ_e a_e Λ(c - d e, J - e)` vanishes at idempotent `d`.
* `window_core`: the window `j = 0` as an identity of tables of the base.
* `col_one`: `C_y(m, 1) = c_m(y)`. `S_eq`: the finite form of the columns,
  `C(J) = - Σ_e Σ_{n < ms, n ≡ J - d e (s)} a_e ⌊n / m⌋ h_n c_m(J - e - n)`, from `lift_identity`.
* `col_window` (equation `window0`): for idempotent `d`, `g d < s` and `c = J mod s < d`,
  `C_j(m s, u) = s h_c c_m(J - c) - d c_m(J)` with `J = w j`.
* `hZ_witness`, `cZ_pqr` (Lemma `lem:signwitness`): `h_{k r + p} = 1`, `c_{pqr}(k r + p) = -1`.
* `col_neg` (Corollary `cor:slice`): `C_j(M, -u) = - C_{j + u φ(M)}(M, u)`.
* `not_flat_idem` (Theorem `thm:idemcols`, both classes `t ≡ ±1 (mod pqr)`): for
  `(p-1)(q-1) < r`, idempotent `d`, `φ(pqr) d < s` and `2 r + p < d`, `Φ_{pqrst}` is not flat.

Primes are letters throughout; `p = 3` is allowed.
-/

open Polynomial Finset

namespace Quinary.Slice

open Quinary.Lift

/-! ### Tables of the base `m` -/

/-- The Ramanujan sum `c_m(x)` on `ZMod m`. -/
noncomputable def cZ (m : ℕ) (x : ZMod m) : ℂ := ∑ α ∈ primitiveRoots m ℂ, α ^ x.val

/-- The coefficients `h_z` of `H = (1 - X^m) / Φ_m = - ψ_m`, read on `ZMod m`. -/
noncomputable def hZ (m : ℕ) (x : ZMod m) : ℂ := -((psi m).coeff x.val : ℂ)

/-- The coefficients `a_e` of `Φ_m`. -/
noncomputable def aC (m e : ℕ) : ℂ := ((cyclotomic m ℤ).coeff e : ℂ)

/-- `P(ν) = Σ_z h_z c_m(ν - z)`. -/
noncomputable def P (m : ℕ) [NeZero m] (ν : ZMod m) : ℂ := ∑ z : ZMod m, hZ m z * cZ m (ν - z)

set_option linter.unusedSectionVars false

variable {m : ℕ} [NeZero m]

lemma pow_val_sub {α : ℂ} (hα : α ^ m = 1) (x y : ZMod m) :
    α ^ (x - y).val = α ^ x.val * α⁻¹ ^ y.val := by
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow (NeZero.ne m)] at hα; exact zero_ne_one hα
  have h := E_sub hα x y
  simp only [E] at h
  rw [← h, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hα0), mul_one]

lemma inv_pow_val_natCast {α : ℂ} (hα : α ^ m = 1) (e : ℕ) :
    α⁻¹ ^ (e : ZMod m).val = α⁻¹ ^ e := by
  rw [ZMod.val_natCast, pow_mod_of_pow_eq_one (by rw [inv_pow, hα, inv_one])]

lemma pow_val_natCast {α : ℂ} (hα : α ^ m = 1) (e : ℕ) :
    α ^ (e : ZMod m).val = α ^ e := by
  rw [ZMod.val_natCast, pow_mod_of_pow_eq_one hα]

lemma eval_cyclotomic_eq_sum (y : ℂ) :
    (cyclotomic m ℂ).eval y = ∑ e ∈ range (m.totient + 1), aC m e * y ^ e := by
  rw [eval_eq_sum_range, natDegree_cyclotomic]
  refine sum_congr rfl fun e _ => ?_
  rw [aC, ← map_cyclotomic m (Int.castRingHom ℂ), coeff_map]; rfl

lemma sum_hZ_pow {β : ℂ} (hβ : β ^ m = 1) :
    ∑ z : ZMod m, hZ m z * β ^ z.val = - (psiC m).eval β := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [psiC, ← sum_coeff_E hβ _ (psi_natDegree_lt hm), ← sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [hZ, E]; ring

lemma prim_mem {α : ℂ} (hα : α ∈ primitiveRoots m ℂ) : IsPrimitiveRoot α m :=
  (mem_primitiveRoots (Nat.pos_of_ne_zero (NeZero.ne m))).1 hα

/-- **Lemma (a).** `Σ_e a_e c_m(x - e) = 0`. -/
theorem sum_a_cZ (x : ZMod m) :
    ∑ e ∈ range (m.totient + 1), aC m e * cZ m (x - e) = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [cZ, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun α hα => ?_
  have hp := prim_mem hα
  have hαm := hp.pow_eq_one
  simp_rw [pow_val_sub hαm, inv_pow_val_natCast hαm]
  have : ∑ e ∈ range (m.totient + 1), aC m e * (α ^ x.val * α⁻¹ ^ e)
      = α ^ x.val * (cyclotomic m ℂ).eval α⁻¹ := by
    rw [eval_cyclotomic_eq_sum, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [this, (isRoot_cyclotomic_iff_charZero hm).2 hp.inv, mul_zero]

/-- **Lemma (b).** `Σ_e a_e P(ν - e) = 0`. -/
theorem sum_a_P (ν : ZMod m) : ∑ e ∈ range (m.totient + 1), aC m e * P m (ν - e) = 0 := by
  simp only [P, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  have := sum_a_cZ (m := m) (ν - z)
  rw [← mul_zero (hZ m z), ← this, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [show ν - (e : ZMod m) - z = ν - z - e by ring]; ring

/-- **Lemma (c).** `Σ_e e a_e P(ν - e) = - m c_m(ν)`. -/
theorem sum_e_a_P (ν : ZMod m) :
    ∑ e ∈ range (m.totient + 1), (e : ℂ) * aC m e * P m (ν - e) = - m * cZ m ν := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have key : ∀ α ∈ primitiveRoots m ℂ, ∑ e ∈ range (m.totient + 1), (e : ℂ) * aC m e *
      ∑ z : ZMod m, hZ m z * α ^ (ν - e - z).val = - m * α ^ ν.val := by
    intro α hα
    have hp := prim_mem hα
    have hαm := hp.pow_eq_one
    have hβ : α⁻¹ ^ m = 1 := by rw [inv_pow, hαm, inv_one]
    have h1 : ∀ e : ℕ, ∑ z : ZMod m, hZ m z * α ^ (ν - e - z).val
        = α ^ ν.val * α⁻¹ ^ e * - (psiC m).eval α⁻¹ := by
      intro e
      simp_rw [pow_val_sub hαm (ν - e), pow_val_sub hαm ν, inv_pow_val_natCast hαm]
      rw [← sum_hZ_pow hβ, mul_sum]
      exact sum_congr rfl fun z _ => by ring
    simp_rw [h1]
    have h2 : ∑ e ∈ range (m.totient + 1), (e : ℂ) * aC m e *
        (α ^ ν.val * α⁻¹ ^ e * - (psiC m).eval α⁻¹)
        = - α ^ ν.val * (psiC m).eval α⁻¹ * (α⁻¹ * (derivative (cyclotomic m ℂ)).eval α⁻¹) := by
      rw [mul_deriv_eval, natDegree_cyclotomic, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [aC, ← map_cyclotomic m (Int.castRingHom ℂ), coeff_map]; simp only [eq_intCast]; ring
    rw [h2]
    have h3 := deriv_mul_psiC hm hp.inv
    have h4 : α⁻¹ * (α⁻¹ ^ (m - 1)) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hm, hβ]
    calc - α ^ ν.val * (psiC m).eval α⁻¹ * (α⁻¹ * (derivative (cyclotomic m ℂ)).eval α⁻¹)
        = - α ^ ν.val * (α⁻¹ * ((derivative (cyclotomic m ℂ)).eval α⁻¹ * (psiC m).eval α⁻¹)) := by
          ring
      _ = - m * α ^ ν.val := by rw [h3]; linear_combination (- (m : ℂ) * α ^ ν.val) * h4
  simp only [P, cZ, mul_sum]
  conv_lhs => arg 2; ext e; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun α hα => ?_
  rw [← key α hα]
  simp only [mul_sum]

/-! ### Idempotent residues -/

/-- For `d² ≡ d (mod m)` and primitive `m`-th roots `α, ω`, `α^(d-1) ω^d` is primitive. -/
theorem prim_idem {α ω : ℂ} (hα : IsPrimitiveRoot α m) (hω : IsPrimitiveRoot ω m) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : (d * d) % m = d % m) : IsPrimitiveRoot (α ^ (d - 1) * ω ^ d) m := by
  have hdvd : m ∣ (d - 1) * d := by
    have h1 : d ≡ d * d [MOD m] := hd.symm
    have := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left d (by omega))).1 h1
    rwa [show d * d - d = (d - 1) * d by rw [Nat.sub_one_mul]] at this
  refine ⟨?_, fun l hl => ?_⟩
  · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1), pow_mul, mul_comm d, pow_mul,
      hα.pow_eq_one, hω.pow_eq_one, one_pow, one_pow, one_mul]
  · -- `m ∣ d l`
    have hA : α ^ ((d - 1) * d * l) = 1 := by
      obtain ⟨c, hc⟩ := hdvd; rw [hc, mul_assoc, pow_mul, hα.pow_eq_one, one_pow]
    have h1 : m ∣ d * l := by
      rw [← hω.pow_eq_one_iff_dvd]
      have := congrArg (· ^ d) hl
      simp only [one_pow, mul_pow, ← pow_mul] at this
      rw [show d - 1 = d - 1 from rfl, show (d - 1) * l * d = (d - 1) * d * l by ring, hA,
        one_mul] at this
      rw [← this]
      exact pow_eq_pow_of_mod hω.pow_eq_one (by
        rw [show d * l * d = (d * d) * l by ring]; exact (Nat.ModEq.mul_right l hd).symm)
    have h2 : m ∣ (d - 1) * l := by
      rw [← hα.pow_eq_one_iff_dvd]
      have := congrArg (· ^ (d - 1)) hl
      simp only [one_pow, mul_pow, ← pow_mul] at this
      have hB : ω ^ (d * l * (d - 1)) = 1 := by
        obtain ⟨c, hc⟩ := hdvd
        rw [show d * l * (d - 1) = (d - 1) * d * l by ring, hc, mul_assoc, pow_mul,
          hω.pow_eq_one, one_pow]
      rw [hB, mul_one] at this
      -- `α^((d-1)² l) α^((d-1) l) = α^((d-1) d l) = 1`
      have h3 : α ^ ((d - 1) * l * (d - 1)) * α ^ ((d - 1) * l) = 1 := by
        rw [← pow_add, ← hA]; congr 1
        rw [show (d - 1) * d * l = (d - 1) * l * ((d - 1) + 1) by
          rw [Nat.sub_add_cancel hd1]; ring]
        ring
      rw [this, one_mul] at h3
      exact h3
    have := Nat.dvd_sub h1 h2
    rwa [← Nat.sub_mul, Nat.sub_sub_self hd1, one_mul] at this

/-- **The idempotent cancellation.** For `d² ≡ d (mod m)`,
`Σ_e a_e h_{c - d e} c_m(J - c + (d - 1) e) = 0`. -/
theorem sum_idem {d : ℕ} (hd1 : 1 ≤ d) (hd : (d * d) % m = d % m) (c J : ZMod m) :
    ∑ e ∈ range (m.totient + 1), aC m e * hZ m (c - d * e) * cZ m (J - c + (d - 1 : ℕ) * e)
      = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [cZ, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun α hα => ?_
  have hp := prim_mem hα
  have hαm := hp.pow_eq_one
  -- the inner function of `c` vanishes
  set f : ZMod m → ℂ := fun c => ∑ e ∈ range (m.totient + 1),
    aC m e * (α ^ (d - 1)) ^ e * hZ m (c - d * e) with hf
  have hf0 : f = fun _ => 0 := by
    refine eq_of_transform _ _ fun ω hω => ?_
    simp only [zero_mul, sum_const_zero]
    have hsh : ∀ y : ZMod m, ∑ x : ZMod m, hZ m (x - y) * E m ω x
        = E m ω y * ∑ x : ZMod m, hZ m x * E m ω x := fun y => by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
      simp only [Equiv.subRight_apply]
      rw [← E_sub hω x y]; ring
    have hH : ∑ x : ZMod m, hZ m x * E m ω x = - (psiC m).eval ω := by
      rw [← sum_hZ_pow hω]; rfl
    simp only [hf, sum_mul]
    rw [sum_comm]
    have : ∀ e ∈ range (m.totient + 1), ∑ x : ZMod m,
        aC m e * (α ^ (d - 1)) ^ e * hZ m (x - d * e) * E m ω x
        = aC m e * (α ^ (d - 1) * ω ^ d) ^ e * - (psiC m).eval ω := by
      intro e _
      simp_rw [mul_assoc, ← mul_sum]
      rw [hsh, hH, show ((d : ZMod m) * e) = ((d * e : ℕ) : ZMod m) by push_cast; ring,
        E_natCast hω, mul_pow, ← pow_mul ω]
      ring
    rw [sum_congr rfl this, ← sum_mul, ← eval_cyclotomic_eq_sum]
    by_cases hprim : IsPrimitiveRoot ω m
    · rw [(isRoot_cyclotomic_iff_charZero hm).2 (prim_idem hp hprim hd1 hd), zero_mul]
    · rw [psiC_eval_eq_zero hm hω hprim, neg_zero, mul_zero]
  have hfc := congrFun hf0 c
  simp only [hf] at hfc
  have : ∀ e ∈ range (m.totient + 1), aC m e * hZ m (c - d * e) *
      α ^ (J - c + ((d - 1 : ℕ) : ZMod m) * e).val
      = α ^ (J - c).val * (aC m e * (α ^ (d - 1)) ^ e * hZ m (c - d * e)) := by
    intro e _
    have h := E_add hαm (J - c) (((d - 1 : ℕ) : ZMod m) * e)
    simp only [E] at h
    rw [h, show ((d - 1 : ℕ) : ZMod m) * e = (((d - 1) * e : ℕ) : ZMod m) by push_cast; ring,
      pow_val_natCast hαm, ← pow_mul]
    ring
  rw [sum_congr rfl this, ← mul_sum, hfc, mul_zero]

/-! ### The walk in the class of `c` -/

lemma sum_affine (φ : ZMod m → ℂ) {ε : ZMod m} (hε : IsUnit ε) (ρ : ZMod m) :
    ∑ ℓ ∈ range m, φ (ρ + ε * ℓ) = ∑ x : ZMod m, φ x := by
  rw [← sum_zmod (fun y : ZMod m => φ (ρ + ε * y))]
  refine Fintype.sum_bijective (fun y => ρ + ε * y) ?_ _ _ fun _ => rfl
  refine (Finite.injective_iff_bijective).1 fun a b hab => ?_
  have : ε * a = ε * b := by simpa using hab
  exact hε.mul_left_cancel this

/-- `Λ(ρ, ν) = Σ_{ℓ < m} ℓ h_{ρ + ε ℓ} c_m(ν - ρ - ε ℓ)`. -/
noncomputable def Lam (m : ℕ) (ε ρ ν : ZMod m) : ℂ :=
  ∑ ℓ ∈ range m, (ℓ : ℂ) * (hZ m (ρ + ε * ℓ) * cZ m (ν - ρ - ε * ℓ))

lemma sum_range_shift (f : ℕ → ℂ) (hf : f m = f 0) :
    ∑ ℓ ∈ range m, f (ℓ + 1) = ∑ ℓ ∈ range m, f ℓ := by
  have h1 := sum_range_succ f m
  have h2 := sum_range_succ' f m
  rw [hf] at h1
  linear_combination h1 - h2

lemma Lam_shift {ε : ZMod m} (hε : IsUnit ε) (ρ ν : ZMod m) :
    Lam m ε (ρ + ε) ν = Lam m ε ρ ν - P m ν + m * (hZ m ρ * cZ m (ν - ρ)) := by
  set f : ℕ → ℂ := fun ℓ => hZ m (ρ + ε * ℓ) * cZ m (ν - ρ - ε * ℓ) with hf
  have hfm : f m = f 0 := by simp [hf]
  have hP : ∑ ℓ ∈ range m, f ℓ = P m ν := by
    rw [P, ← sum_affine (fun x => hZ m x * cZ m (ν - x)) hε ρ]
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [hf]; congr 2; ring
  have hL : Lam m ε (ρ + ε) ν = ∑ ℓ ∈ range m, (ℓ : ℂ) * f (ℓ + 1) := by
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [hf]; push_cast
    congr 3 <;> ring
  have h1 := sum_range_succ (fun ℓ => (ℓ : ℂ) * f ℓ) m
  have h2 := sum_range_succ' (fun ℓ => (ℓ : ℂ) * f ℓ) m
  have h3 := sum_range_shift f hfm
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ] at h1 h2
  rw [hL, Lam, ← hP]
  have e1 : ∑ ℓ ∈ range m, ((ℓ : ℂ) + 1) * f (ℓ + 1)
      = ∑ ℓ ∈ range m, (ℓ : ℂ) * f (ℓ + 1) + ∑ ℓ ∈ range m, f (ℓ + 1) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun ℓ _ => by ring
  have e2 : ∑ ℓ ∈ range m, (ℓ : ℂ) * (hZ m (ρ + ε * ℓ) * cZ m (ν - ρ - ε * ℓ))
      = ∑ ℓ ∈ range m, (ℓ : ℂ) * f ℓ := rfl
  rw [e2]
  have : f 0 = hZ m ρ * cZ m (ν - ρ) := by simp [hf]
  rw [← this]
  linear_combination (-1 : ℂ) * e1 - h2 + h1 - h3 + (m : ℂ) * hfm

lemma sum_Lam (ε : ZMod m) (ν : ZMod m) :
    ∑ c : ZMod m, Lam m ε c ν = (∑ ℓ ∈ range m, (ℓ : ℂ)) * P m ν := by
  simp only [Lam]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← mul_sum, P]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (ε * ℓ)) _ _ fun c => ?_
  simp only [Equiv.coe_addRight]; congr 2; ring

/-- **The walk term vanishes at an idempotent residue.** For a unit `ε` and `d² ≡ d (mod m)`,
`Σ_e a_e Λ(c - d e, J - e) = 0`. -/
theorem sum_a_Lam {ε : ZMod m} (hε : IsUnit ε) {d : ℕ} (hd1 : 1 ≤ d) (hd : (d * d) % m = d % m)
    (J c : ZMod m) :
    ∑ e ∈ range (m.totient + 1), aC m e * Lam m ε (c - d * e) (J - e) = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set Y : ZMod m → ℂ := fun c => ∑ e ∈ range (m.totient + 1), aC m e * Lam m ε (c - d * e) (J - e)
    with hY
  have hstep : ∀ c, Y (c + ε) = Y c := by
    intro c
    simp only [hY]
    have h1 : ∀ e ∈ range (m.totient + 1), aC m e * Lam m ε (c + ε - d * e) (J - e)
        = aC m e * Lam m ε (c - d * e) (J - e) - aC m e * P m (J - e)
          + m * (aC m e * hZ m (c - d * e) * cZ m (J - c + (d - 1 : ℕ) * e)) := by
      intro e _
      rw [show c + ε - d * e = (c - d * e) + ε by ring, Lam_shift hε,
        show J - (e : ZMod m) - (c - d * e) = J - c + ((d - 1 : ℕ) : ZMod m) * e by
          push_cast [Nat.cast_sub hd1]; ring]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_a_P, ← mul_sum,
      sum_idem hd1 hd c J]
    ring
  have hiter : ∀ k : ℕ, ∀ c, Y (c + k * ε) = Y c := by
    intro k
    induction k with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hstep, ih]
  have hconst : ∀ c, Y c = Y 0 := by
    intro c
    have := hiter ((↑hε.unit⁻¹ * c : ZMod m).val) 0
    rwa [ZMod.natCast_zmod_val, zero_add, mul_comm, ← mul_assoc, IsUnit.mul_val_inv,
      one_mul] at this
  have hsum : ∑ c : ZMod m, Y c = 0 := by
    simp only [hY]
    rw [sum_comm]
    have : ∀ e ∈ range (m.totient + 1), ∑ c : ZMod m, aC m e * Lam m ε (c - d * e) (J - e)
        = (∑ ℓ ∈ range m, (ℓ : ℂ)) * (aC m e * P m (J - e)) := by
      intro e _
      rw [← mul_sum]
      have : ∑ c : ZMod m, Lam m ε (c - d * e) (J - e) = ∑ c : ZMod m, Lam m ε c (J - e) :=
        Fintype.sum_equiv (Equiv.subRight ((d : ZMod m) * e)) _ _ fun c => rfl
      rw [this, sum_Lam]; ring
    rw [sum_congr rfl this, ← mul_sum, sum_a_P, mul_zero]
  have h0 : Y 0 = 0 := by
    have : ∑ c : ZMod m, Y c = m * Y 0 := by
      rw [sum_congr rfl fun c _ => hconst c, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum] at this
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact (mul_eq_zero.1 this.symm).resolve_left hm'
  have := hconst c
  rw [h0] at this
  exact this

/-! ### The window `0 ≤ c < d` -/

lemma aC_zero (hm : 2 ≤ m) : aC m 0 = 1 := by
  rw [aC, cyclotomic_coeff_zero ℤ (by omega : 1 < m)]; simp

/-- **The window `j = 0` at an idempotent residue, as an identity of tables.** Let `s` be a unit
modulo `m`, `d² ≡ d (mod m)`, and let `ρ_0 = c`, `ρ_e + d e = c + s` for `1 ≤ e ≤ φ(m)`. Then
`Σ_e a_e Σ_{ℓ < m} (n - (n mod m)) h_n c_m(J - e - n) = m d c_m(J) - s m h_c c_m(J - c)`, with
`n = ρ_e + s ℓ`. -/
theorem window_core (hm : 2 ≤ m) {s c d : ℕ} (hs : IsUnit (s : ZMod m)) (hd1 : 1 ≤ d)
    (hd : (d * d) % m = d % m) (ρ : ℕ → ℕ) (hρ0 : ρ 0 = c)
    (hρ : ∀ e, 1 ≤ e → e ≤ m.totient → ρ e + d * e = c + s) (J : ZMod m) :
    ∑ e ∈ range (m.totient + 1), aC m e * ∑ ℓ ∈ range m,
      (((ρ e + s * ℓ : ℕ) : ℂ) - (((ρ e + s * ℓ : ℕ) : ZMod m).val : ℂ)) *
        (hZ m (ρ e + s * ℓ : ℕ) * cZ m (J - e - (ρ e + s * ℓ : ℕ)))
      = m * d * cZ m J - s * m * (hZ m c * cZ m (J - c)) := by
  set ε : ZMod m := (s : ZMod m) with hεdef
  set g := m.totient with hg
  -- the residues of `ρ_e`
  have hρZ : ∀ e ∈ range (g + 1), ((ρ e : ℕ) : ZMod m)
      = (c - d * e : ZMod m) + (if e = 0 then 0 else ε) := by
    intro e he
    split_ifs with h0
    · subst h0; rw [hρ0]; simp
    · have h := congrArg (fun n : ℕ => (n : ZMod m)) (hρ e (by omega)
        (by have := mem_range.1 he; omega))
      simp only [Nat.cast_add, Nat.cast_mul] at h
      rw [hεdef]; linear_combination h
  have hρC : ∀ e ∈ range (g + 1), ((ρ e : ℕ) : ℂ)
      = (c : ℂ) + s - d * e - (if e = 0 then (s : ℂ) else 0) := by
    intro e he
    split_ifs with h0
    · subst h0; rw [hρ0]; ring
    · have h := congrArg (fun n : ℕ => (n : ℂ)) (hρ e (by omega)
        (by have := mem_range.1 he; omega))
      simp only [Nat.cast_add, Nat.cast_mul] at h
      linear_combination h
  -- split each inner sum
  have hsplit : ∀ e ∈ range (g + 1), ∑ ℓ ∈ range m,
      (((ρ e + s * ℓ : ℕ) : ℂ) - (((ρ e + s * ℓ : ℕ) : ZMod m).val : ℂ)) *
        (hZ m (ρ e + s * ℓ : ℕ) * cZ m (J - e - (ρ e + s * ℓ : ℕ)))
      = (ρ e : ℂ) * P m (J - e) + s * Lam m ε (ρ e) (J - e)
        - ∑ x : ZMod m, (x.val : ℂ) * (hZ m x * cZ m (J - e - x)) := by
    intro e _
    have hP : ∑ ℓ ∈ range m, hZ m ((ρ e : ZMod m) + ε * ℓ) * cZ m (J - e - ((ρ e : ZMod m) + ε * ℓ))
        = P m (J - e) := by
      rw [P, sum_affine (fun x => hZ m x * cZ m (J - e - x)) hs]
    have hV : ∑ ℓ ∈ range m, ((((ρ e : ZMod m) + ε * ℓ)).val : ℂ) *
        (hZ m ((ρ e : ZMod m) + ε * ℓ) * cZ m (J - e - ((ρ e : ZMod m) + ε * ℓ)))
        = ∑ x : ZMod m, (x.val : ℂ) * (hZ m x * cZ m (J - e - x)) :=
      sum_affine (fun x => (x.val : ℂ) * (hZ m x * cZ m (J - e - x))) hs _
    rw [← hP, ← hV, Lam, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [Nat.cast_add, Nat.cast_mul, hεdef]
    have : J - (e : ZMod m) - (ρ e + s * ℓ) = J - e - ρ e - s * ℓ := by ring
    rw [this]
    ring
  rw [sum_congr rfl fun e he => by rw [hsplit e he]]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  -- the part with `x.val` vanishes
  have hV0 : ∑ e ∈ range (g + 1), aC m e * ∑ x : ZMod m, (x.val : ℂ) * (hZ m x * cZ m (J - e - x))
      = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have := sum_a_cZ (m := m) (J - x)
    rw [← mul_zero ((x.val : ℂ) * hZ m x), ← this, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [show J - (e : ZMod m) - x = J - x - e by ring]; ring
  -- the part with `ρ_e P`
  have hR : ∑ e ∈ range (g + 1), aC m e * ((ρ e : ℂ) * P m (J - e))
      = m * d * cZ m J - s * P m J := by
    rw [sum_congr rfl fun e he => by rw [hρC e he]]
    have e1 : ∀ e ∈ range (g + 1), aC m e * (((c : ℂ) + s - d * e - (if e = 0 then (s : ℂ) else 0))
        * P m (J - e)) = ((c : ℂ) + s) * (aC m e * P m (J - e))
          - d * ((e : ℂ) * aC m e * P m (J - e))
          - (if e = 0 then (s : ℂ) * (aC m e * P m (J - e)) else 0) := by
      intro e _; split_ifs <;> ring
    rw [sum_congr rfl e1, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_a_P,
      sum_e_a_P, sum_ite_eq' (range (g + 1)) 0, if_pos (by simp), aC_zero hm]
    simp; ring
  -- the walk part
  have hL : ∑ e ∈ range (g + 1), aC m e * Lam m ε (ρ e) (J - e)
      = P m J - m * (hZ m c * cZ m (J - c)) := by
    set T : ℕ → ℂ := fun e => aC m e * (- P m (J - e)
      + m * (hZ m (c - d * e) * cZ m (J - c + (d - 1 : ℕ) * e))) with hT
    have e1 : ∀ e ∈ range (g + 1), aC m e * Lam m ε (ρ e) (J - e)
        = aC m e * Lam m ε (c - d * e) (J - e) + T e - (if e = 0 then T e else 0) := by
      intro e he
      rw [hρZ e he]
      split_ifs with h0
      · rw [add_zero]; ring
      · rw [Lam_shift hs, hT,
          show J - (e : ZMod m) - (c - d * e) = J - c + ((d - 1 : ℕ) : ZMod m) * e by
            push_cast [Nat.cast_sub hd1]; ring]
        ring
    rw [sum_congr rfl e1, sum_sub_distrib, sum_add_distrib, sum_a_Lam hs hd1 hd,
      sum_ite_eq' (range (g + 1)) 0, if_pos (by simp)]
    have hTsum : ∑ e ∈ range (g + 1), T e = 0 := by
      have h1 := sum_a_P (m := m) J
      have h2 := sum_idem hd1 hd (c : ZMod m) J
      calc ∑ e ∈ range (g + 1), T e
          = - ∑ e ∈ range (g + 1), aC m e * P m (J - e) + m * ∑ e ∈ range (g + 1),
              aC m e * hZ m (c - d * e) * cZ m (J - c + (d - 1 : ℕ) * e) := by
            simp only [hT, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
        _ = 0 := by rw [h1, h2]; ring
    rw [hTsum, hT]
    simp only [aC_zero hm, Nat.cast_zero, mul_zero, sub_zero, CharP.cast_eq_zero, zero_mul,
      add_zero]
    ring
  have hsL : ∑ e ∈ range (g + 1), aC m e * (s * Lam m ε (ρ e) (J - e))
      = s * ∑ e ∈ range (g + 1), aC m e * Lam m ε (ρ e) (J - e) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hV0, hR, hsL, hL]
  ring

/-! ### The base column of the class `1` and the finite form -/

/-- In the class `1` the columns of the base are Ramanujan sums: `C_y(m, 1) = c_m(y)`. -/
theorem col_one (hm : 2 ≤ m) (y : ZMod m) : (col m 1 y : ℂ) = cZ m y := by
  classical
  have hm0 : 0 < m := by omega
  suffices H : (fun y => (col m 1 y : ℂ)) = cZ m from congrFun H y
  refine eq_of_transform _ _ fun ω hω => ?_
  have hR : ∑ x : ZMod m, cZ m x * E m ω x = if IsPrimitiveRoot ω m then (m : ℂ) else 0 := by
    simp only [cZ, sum_mul]
    rw [sum_comm]
    have : ∀ α ∈ primitiveRoots m ℂ, ∑ x : ZMod m, α ^ x.val * E m ω x
        = if α = ω⁻¹ then (m : ℂ) else 0 := by
      intro α hα
      have hαm := (prim_mem hα).pow_eq_one
      have hω0 : ω ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega)] at hω; exact zero_ne_one hω
      simp only [E, ← mul_pow]
      rw [sum_pow_val (by rw [mul_pow, hαm, hω, one_mul])]
      congr 1
      exact propext ⟨fun h => eq_inv_of_mul_eq_one_left h, fun h => by rw [h, inv_mul_cancel₀ hω0]⟩
    rw [sum_congr rfl this, sum_ite_eq']
    by_cases hp : IsPrimitiveRoot ω m
    · rw [if_pos ((mem_primitiveRoots hm0).2 hp.inv), if_pos hp]
    · rw [if_neg, if_neg hp]
      intro h
      exact hp (by simpa using ((mem_primitiveRoots hm0).1 h).inv)
  rw [hR]
  by_cases hp : IsPrimitiveRoot ω m
  · rw [if_pos hp, transform_col hm 1 isUnit_one hp]
    have hval : (1 : ZMod m).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hval, pow_one, mul_div_assoc, div_self (psiC_eval_ne_zero hm0 hp), mul_one]
  · rw [if_neg hp, transform_col_of_not hm 1 hω hp]

/-- `c_m(a y) = c_m(y)` for `a` prime to `m`. -/
theorem cZ_mul (a : ℕ) (ha : Nat.Coprime a m) (y : ZMod m) : cZ m (a * y) = cZ m y := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).2 ha
  set b := ((↑hu.unit⁻¹ : ZMod m)).val with hb
  have hab : (a * b) % m = 1 % m := by
    have : (a : ZMod m) * (b : ZMod m) = 1 := by
      rw [hb, ZMod.natCast_zmod_val, IsUnit.mul_val_inv]
    rw [← Nat.cast_mul] at this
    have := (ZMod.natCast_eq_natCast_iff' (a * b) 1 m).1 (by rw [this, Nat.cast_one])
    exact this
  have hbcop : Nat.Coprime b m :=
    Nat.coprime_of_mul_modEq_one a (show b * a ≡ 1 [MOD m] by rw [mul_comm]; exact hab)
  simp only [cZ]
  refine sum_nbij' (fun α => α ^ a) (fun α => α ^ b) ?_ ?_ ?_ ?_ ?_
  · intro α hα; exact (mem_primitiveRoots hm0).2 ((prim_mem hα).pow_of_coprime a ha)
  · intro α hα; exact (mem_primitiveRoots hm0).2 ((prim_mem hα).pow_of_coprime b hbcop)
  · intro α hα
    show (α ^ a) ^ b = α
    rw [← pow_mul, pow_eq_pow_of_mod (prim_mem hα).pow_eq_one hab, pow_one]
  · intro α hα
    show (α ^ b) ^ a = α
    rw [← pow_mul, mul_comm, pow_eq_pow_of_mod (prim_mem hα).pow_eq_one hab, pow_one]
  · intro α hα
    have hαm := (prim_mem hα).pow_eq_one
    have h := E_mul hαm (a : ZMod m) y
    simp only [E] at h
    rw [h, pow_val_natCast hαm]

section Tower

variable {s : ℕ}

/-- The congruence of the lift identity, split by the Chinese remainder theorem. -/
lemma cond_iff [NeZero (m * s)] (hcop : Nat.Coprime m s) (i : ℕ) (y : ZMod m) (J : ZMod (m * s)) :
    ((i + s * y.val : ℕ) : ZMod (m * s)) = J
      ↔ (i : ZMod s) = (J.val : ZMod s) ∧ (i : ZMod m) + s * y = (J.val : ZMod m) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val J]
  rw [ZMod.natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, and_comm]
  refine and_congr ?_ ?_
  · rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp
  · rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_zmod_val]

/-- `(1 - y) Σ_{k < n} k y^k = Σ_{k < n} y^k - 1 - (n - 1) y^n`. -/
lemma geom_k (y : ℂ) (n : ℕ) :
    (1 - y) * ∑ k ∈ range n, (k : ℂ) * y ^ k = ∑ k ∈ range n, y ^ k - 1 - (n - 1) * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ, pow_succ]
    push_cast; ring

lemma geom_k_root {y : ℂ} {n : ℕ} (hy : y ^ n = 1) (hy1 : y ≠ 1) :
    (1 - y) * ∑ k ∈ range n, (k : ℂ) * y ^ k = - n := by
  rw [geom_k, hy, geom_sum_eq hy1 n, hy, sub_self, zero_div]; ring

lemma sum_hZ_range (z : ℂ) : ∑ r ∈ range m, hZ m r * z ^ r = - (psiC m).eval z := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [eval_eq_sum_range' (n := m) (by
    rw [psiC, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ))]
    exact psi_natDegree_lt hm), ← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [hZ, ZMod.val_cast_of_lt (mem_range.1 hr), psiC, coeff_map]; simp

/-- `Q(z) = Σ_{n < ms} ⌊n / m⌋ h_n z^n`. -/
noncomputable def Q (m s : ℕ) [NeZero m] (z : ℂ) : ℂ :=
  ∑ n ∈ range (m * s), ((n / m : ℕ) : ℂ) * hZ m n * z ^ n

/-- `Φ_m(z) Q(z) = - s` for `z^(ms) = 1`, `z^m ≠ 1`: the expansion of `1 / Φ_m(z)`. -/
lemma cyc_mul_Q {z : ℂ} (hz : z ^ (m * s) = 1) (hzm : z ^ m ≠ 1) :
    (cyclotomic m ℂ).eval z * Q m s z = - s := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hQ : Q m s z = (∑ k ∈ range s, (k : ℂ) * (z ^ m) ^ k) * (- (psiC m).eval z) := by
    rw [Q, sum_range_mul', ← sum_hZ_range, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have h1 : (m * k + r) / m = k := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr', add_zero]
    have h2 : ((m * k + r : ℕ) : ZMod m) = (r : ZMod m) := by push_cast; simp
    rw [h1, h2, pow_add, pow_mul]; ring
  have hprod := congrArg (eval z) (cyclotomic_mul_psiC hm)
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hprod
  have hys : (z ^ m) ^ s = 1 := by rw [← pow_mul, hz]
  rw [hQ]
  calc (cyclotomic m ℂ).eval z * ((∑ k ∈ range s, (k : ℂ) * (z ^ m) ^ k) * - (psiC m).eval z)
      = (1 - z ^ m) * ∑ k ∈ range s, (k : ℂ) * (z ^ m) ^ k := by
        linear_combination (- ∑ k ∈ range s, (k : ℂ) * (z ^ m) ^ k) * hprod
    _ = - s := geom_k_root hys hzm

/-- The filter of a residue class modulo `s` by `s`-th roots of unity. -/
lemma ind_root [NeZero s] (hs : s.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ s) (i : ℕ) (R : ZMod s) :
    ∑ x : ZMod s, (ζ ^ x.val) ^ i * ((ζ ^ x.val)⁻¹) ^ R.val
      = if (i : ZMod s) = R then (s : ℂ) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hs.ne_zero
  have : ∀ x : ZMod s, (ζ ^ x.val) ^ i * ((ζ ^ x.val)⁻¹) ^ R.val
      = (ζ ^ i * (ζ⁻¹) ^ R.val) ^ x.val := fun x => by
    simp only [mul_pow, inv_pow, ← pow_mul]; ring_nf
  have hr : (ζ ^ i * (ζ⁻¹) ^ R.val) ^ s = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
      mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
  rw [sum_congr rfl fun x _ => this x, sum_pow_val hr]
  congr 1
  apply propext
  rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hζ0)]
  constructor
  · intro h
    rw [← pow_mod_of_pow_eq_one hζ.pow_eq_one i] at h
    have := hζ.pow_inj (Nat.mod_lt _ hs.pos) (ZMod.val_lt R) h
    rw [← ZMod.natCast_zmod_val R, ZMod.natCast_eq_natCast_iff', ← this, Nat.mod_mod]
  · intro h
    rw [← pow_mod_of_pow_eq_one hζ.pow_eq_one i, ← ZMod.val_natCast, h]

/-- `B` at `ζ^x α⁻¹`: `w` at `x = 0`, else `Φ_m(ζ^(x w) α⁻¹) / Φ_m(ζ^x α⁻¹) = - Φ_m(ζ^(x w) α⁻¹) Q / s`. -/
lemma B_root [NeZero s] (hs : s.Prime) (hdiv : ¬ s ∣ m) {w : ℕ} (hw : 0 < w) (hw1 : w % m = 1)
    (B : ℤ[X]) (hB : expand ℤ w (cyclotomic m ℤ) = cyclotomic m ℤ * B) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ s) {α : ℂ} (hα : IsPrimitiveRoot α m) (x : ZMod s) :
    (B.map (Int.castRingHom ℂ)).eval (ζ ^ x.val * α⁻¹)
      = (if x = 0 then (w : ℂ) else 0)
        - 1 / s * (cyclotomic m ℂ).eval ((ζ ^ x.val) ^ w * α⁻¹) * Q m s (ζ ^ x.val * α⁻¹) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hβ : α⁻¹ ^ m = 1 := by rw [inv_pow, hα.pow_eq_one, inv_one]
  have h1m : 1 % m = 1 := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact Nat.mod_eq_of_lt h
    · have : m = 1 := by omega
      rw [this, Nat.mod_one] at hw1; exact absurd hw1 (by norm_num)
  have hαw : α⁻¹ ^ w = α⁻¹ := by
    rw [pow_eq_pow_of_mod hβ (show w % m = 1 % m by rw [hw1, h1m]), pow_one]
  have hBC : expand ℂ w (cyclotomic m ℂ) = cyclotomic m ℂ * B.map (Int.castRingHom ℂ) := by
    have := congrArg (map (Int.castRingHom ℂ)) hB
    rwa [map_expand, Polynomial.map_mul, map_cyclotomic] at this
  by_cases hx : x = 0
  · subst hx
    simp only [if_pos, ZMod.val_zero, pow_zero, one_pow, one_mul]
    rw [(isRoot_cyclotomic_iff_charZero hm0).2 hα.inv, mul_zero, zero_mul, sub_zero]
    have h := B_eval_prim hm0 hw B hB hα.inv (by rw [hαw]; exact hα.inv)
    rw [hαw] at h
    exact mul_right_cancel₀ (psiC_eval_ne_zero hm0 hα.inv) h
  · rw [if_neg hx, zero_sub]
    set z := ζ ^ x.val * α⁻¹ with hzdef
    have hz : z ^ (m * s) = 1 := by
      rw [hzdef, mul_pow, ← pow_mul, show x.val * (m * s) = s * (x.val * m) by ring,
        pow_mul, hζ.pow_eq_one, one_pow, pow_mul, hβ, one_pow, one_mul]
    have hzm : z ^ m ≠ 1 := by
      rw [hzdef, mul_pow, hβ, mul_one, ← pow_mul, Ne, hζ.pow_eq_one_iff_dvd]
      intro h
      rcases (Nat.Prime.dvd_mul hs).1 h with h1 | h1
      · have hv := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt x)
        exact hx ((ZMod.val_eq_zero x).1 hv)
      · exact hdiv h1
    have hΦ : (cyclotomic m ℂ).eval z ≠ 0 := by
      intro h0
      exact hzm ((isRoot_cyclotomic_iff_charZero hm0).1 h0).pow_eq_one
    have hzw : (ζ ^ x.val) ^ w * α⁻¹ = z ^ w := by rw [hzdef, mul_pow, hαw]
    have hBz := congrArg (eval z) hBC
    rw [expand_eval, eval_mul] at hBz
    have hq := cyc_mul_Q hz hzm
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne_zero
    rw [hzw, hBz]
    have : 1 / (s : ℂ) * ((cyclotomic m ℂ).eval z * (B.map (Int.castRingHom ℂ)).eval z) * Q m s z
        = 1 / s * (B.map (Int.castRingHom ℂ)).eval z * ((cyclotomic m ℂ).eval z * Q m s z) := by
      ring
    rw [this, hq]
    field_simp

/-- The first part of the lift identity in the class `1` modulo `m`. -/
lemma rhs1_one (hm : 2 ≤ m) [NeZero (m * s)] (hs : s.Prime) (hdiv : ¬ s ∣ m) {u w : ℕ}
    (hu1 : (u : ZMod m) = 1) (B : ℤ[X]) (j : ZMod (m * s)) :
    rhs1 m s u w B j = ∑ i ∈ range (B.natDegree + 1), (B.coeff i : ℂ) *
      (if (i : ZMod s) = ((((w : ZMod (m * s)) * j).val : ℕ) : ZMod s)
        then cZ m (((((w : ZMod (m * s)) * j).val : ℕ) : ZMod m) - i) else 0) := by
  have hsm : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2 hdiv
  rw [rhs1]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  set J := (w : ZMod (m * s)) * j
  simp_rw [cond_iff hsm.symm, hu1, mul_one, col_one hm]
  by_cases hA : (i : ZMod s) = ((J.val : ℕ) : ZMod s)
  · simp only [hA, true_and, if_true]
    have hsu : IsUnit (s : ZMod m) := (ZMod.isUnit_iff_coprime s m).2 hsm
    set y0 := (↑hsu.unit⁻¹ : ZMod m) * (((J.val : ℕ) : ZMod m) - i) with hy0
    have hsy0 : (s : ZMod m) * y0 = ((J.val : ℕ) : ZMod m) - i := by
      rw [hy0, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have key : ∀ y : ZMod m, ((i : ZMod m) + s * y = ((J.val : ℕ) : ZMod m) ↔ y = y0) := by
      intro y
      constructor
      · intro h
        have : (s : ZMod m) * y = ((J.val : ℕ) : ZMod m) - i := by rw [← h]; ring
        rw [hy0, ← this, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      · rintro rfl; rw [hsy0]; ring
    simp_rw [key]
    rw [sum_ite_eq' univ y0, if_pos (mem_univ _), ← cZ_mul s hsm y0, hsy0]
  · rw [if_neg hA]; exact sum_eq_zero fun y _ => if_neg fun h => hA h.1

lemma sum4 {ι κ μ ν : Type*} (A : Finset ι) (B : Finset κ) (C : Finset μ) (D : Finset ν)
    (G : ι → κ → μ → ν → ℂ) :
    ∑ x ∈ A, ∑ y ∈ B, ∑ e ∈ C, ∑ n ∈ D, G x y e n
      = ∑ e ∈ C, ∑ n ∈ D, ∑ x ∈ A, ∑ y ∈ B, G x y e n := by
  calc ∑ x ∈ A, ∑ y ∈ B, ∑ e ∈ C, ∑ n ∈ D, G x y e n
      = ∑ x ∈ A, ∑ e ∈ C, ∑ y ∈ B, ∑ n ∈ D, G x y e n := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x ∈ A, ∑ e ∈ C, ∑ n ∈ D, ∑ y ∈ B, G x y e n :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e ∈ C, ∑ x ∈ A, ∑ n ∈ D, ∑ y ∈ B, G x y e n := sum_comm
    _ = ∑ e ∈ C, ∑ n ∈ D, ∑ x ∈ A, ∑ y ∈ B, G x y e n := sum_congr rfl fun _ _ => sum_comm

/-- The double sum of the finite form. -/
noncomputable def T (m s w : ℕ) [NeZero m] (Jm : ZMod m) (Js : ZMod s) : ℂ :=
  ∑ e ∈ range (m.totient + 1), ∑ n ∈ range (m * s),
    if ((w * e + n : ℕ) : ZMod s) = Js then aC m e * (((n / m : ℕ) : ℂ) * hZ m n) * cZ m (Jm - e - n)
    else 0

/-- The sum over the residue class of `J` modulo `s`, through roots of unity. -/
lemma S_eq [NeZero s] (hs : s.Prime) (hdiv : ¬ s ∣ m) {w : ℕ} (hw : 0 < w) (hw1 : w % m = 1)
    (B : ℤ[X]) (hB : expand ℤ w (cyclotomic m ℤ) = cyclotomic m ℤ * B) (Jm : ZMod m)
    (Js : ZMod s) :
    (s : ℂ) * ∑ i ∈ range (B.natDegree + 1), (B.coeff i : ℂ) *
      (if (i : ZMod s) = Js then cZ m (Jm - i) else 0) = w * cZ m Jm - T m s w Jm Js := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / s) with hζdef
  have hζ : IsPrimitiveRoot ζ s := Complex.isPrimitiveRoot_exp s hs.ne_zero
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne_zero
  -- the summand at `x`, `α`
  set F : ZMod s → ℂ → ℂ := fun x α => ((ζ ^ x.val)⁻¹) ^ Js.val * α ^ Jm.val with hF
  have step1 : ∀ i : ℕ, (s : ℂ) * (if (i : ZMod s) = Js then cZ m (Jm - i) else 0)
      = ∑ x : ZMod s, ∑ α ∈ primitiveRoots m ℂ, F x α * (ζ ^ x.val * α⁻¹) ^ i := by
    intro i
    have : (s : ℂ) * (if (i : ZMod s) = Js then cZ m (Jm - i) else 0)
        = (if (i : ZMod s) = Js then (s : ℂ) else 0) * cZ m (Jm - i) := by
      split_ifs <;> ring
    rw [this, ← ind_root hs hζ i Js, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [cZ, mul_sum]
    refine sum_congr rfl fun α hα => ?_
    have hαm := (prim_mem hα).pow_eq_one
    rw [pow_val_sub hαm, inv_pow_val_natCast hαm, hF]
    simp only
    ring
  have hBev : ∀ z : ℂ, (B.map (Int.castRingHom ℂ)).eval z
      = ∑ i ∈ range (B.natDegree + 1), (B.coeff i : ℂ) * z ^ i := by
    intro z
    rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _)]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_map]; rfl
  -- the expansion of `F Φ Q`
  have step3 : ∀ x : ZMod s, ∀ α : ℂ, F x α * ((cyclotomic m ℂ).eval ((ζ ^ x.val) ^ w * α⁻¹)
      * Q m s (ζ ^ x.val * α⁻¹))
      = ∑ e ∈ range (m.totient + 1), ∑ n ∈ range (m * s), aC m e * (((n / m : ℕ) : ℂ) * hZ m n)
        * (((ζ ^ x.val) ^ (w * e + n) * ((ζ ^ x.val)⁻¹) ^ Js.val) * (α ^ Jm.val * α⁻¹ ^ (e + n))) := by
    intro x α
    rw [eval_cyclotomic_eq_sum, Q, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [hF]; simp only
    ring
  have step4 : ∀ e n : ℕ, ∑ x : ZMod s, ∑ α ∈ primitiveRoots m ℂ, aC m e * (((n / m : ℕ) : ℂ) * hZ m n)
        * (((ζ ^ x.val) ^ (w * e + n) * ((ζ ^ x.val)⁻¹) ^ Js.val) * (α ^ Jm.val * α⁻¹ ^ (e + n)))
      = s * (if ((w * e + n : ℕ) : ZMod s) = Js then
          aC m e * (((n / m : ℕ) : ℂ) * hZ m n) * cZ m (Jm - e - n) else 0) := by
    intro e n
    have hα : ∑ α ∈ primitiveRoots m ℂ, α ^ Jm.val * α⁻¹ ^ (e + n) = cZ m (Jm - e - n) := by
      rw [cZ]
      refine sum_congr rfl fun α hα => ?_
      have hαm := (prim_mem hα).pow_eq_one
      rw [show Jm - (e : ZMod m) - n = Jm - ((e + n : ℕ) : ZMod m) by push_cast; ring,
        pow_val_sub hαm, inv_pow_val_natCast hαm]
    simp_rw [← mul_sum, ← sum_mul]
    rw [hα, ind_root hs hζ (w * e + n) Js]
    split_ifs <;> ring
  -- assemble
  calc (s : ℂ) * ∑ i ∈ range (B.natDegree + 1), (B.coeff i : ℂ) *
        (if (i : ZMod s) = Js then cZ m (Jm - i) else 0)
      = ∑ i ∈ range (B.natDegree + 1), (B.coeff i : ℂ) * ∑ x : ZMod s,
          ∑ α ∈ primitiveRoots m ℂ, F x α * (ζ ^ x.val * α⁻¹) ^ i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← step1]; ring
    _ = ∑ x : ZMod s, ∑ α ∈ primitiveRoots m ℂ, F x α *
          (B.map (Int.castRingHom ℂ)).eval (ζ ^ x.val * α⁻¹) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun α _ => ?_
        rw [hBev, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ x : ZMod s, ∑ α ∈ primitiveRoots m ℂ, ((if x = 0 then w * F x α else 0)
          - 1 / s * (F x α * ((cyclotomic m ℂ).eval ((ζ ^ x.val) ^ w * α⁻¹)
            * Q m s (ζ ^ x.val * α⁻¹)))) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun α hα => ?_
        rw [B_root hs hdiv hw hw1 B hB hζ (prim_mem hα) x]
        split_ifs <;> ring
    _ = w * cZ m Jm - T m s w Jm Js := by
        simp only [sum_sub_distrib]
        congr 1
        · have : ∀ x : ZMod s, ∑ α ∈ primitiveRoots m ℂ, (if x = 0 then w * F x α else 0)
              = if x = 0 then ∑ α ∈ primitiveRoots m ℂ, w * F x α else 0 := fun x => by
            split_ifs <;> simp
          rw [sum_congr rfl fun x _ => this x, sum_ite_eq' univ (0 : ZMod s), if_pos (mem_univ _),
            ← mul_sum, cZ]
          congr 1
          refine sum_congr rfl fun α _ => ?_
          simp [hF]
        · simp_rw [← mul_sum, step3]
          rw [sum4, T, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [step4]
          field_simp

lemma ram_tower [NeZero (m * s)] (J : ZMod (m * s)) {τ : ℕ} (hτ : m ∣ τ) :
    ram m (m * s) (J - (τ : ZMod (m * s))) = cZ m ((J.val : ℕ) : ZMod m) := by
  rw [ram, cZ]
  refine sum_congr rfl fun α hα => ?_
  have hαm := (prim_mem hα).pow_eq_one
  have hαN : α ^ (m * s) = 1 := by rw [pow_mul, hαm, one_pow]
  rw [pow_val_sub (m := m * s) hαN, inv_pow_val_natCast (m := m * s) hαN, pow_val_natCast hαm]
  obtain ⟨k, rfl⟩ := hτ
  rw [pow_mul, inv_pow, hαm, inv_one, one_pow, mul_one]

/-- A sum over `n < m s` in one residue class modulo `s` is a sum over `ℓ < m`. -/
lemma sum_class (a : ℕ) (R : ZMod s) [NeZero s] (f : ℕ → ℂ) :
    ∑ n ∈ range (m * s), (if ((a + n : ℕ) : ZMod s) = R then f n else 0)
      = ∑ ℓ ∈ range m, f ((R - a).val + s * ℓ) := by
  rw [mul_comm m s, sum_range_mul']
  refine sum_congr rfl fun ℓ _ => ?_
  have key : ∀ b ∈ range s, (((a + (s * ℓ + b) : ℕ) : ZMod s) = R ↔ b = (R - a).val) := by
    intro b hb
    have hb' := mem_range.1 hb
    constructor
    · intro h
      have : (b : ZMod s) = R - a := by
        rw [← h]; push_cast; rw [ZMod.natCast_self]; ring
      rw [← this, ZMod.val_cast_of_lt hb']
    · rintro rfl
      push_cast; rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  rw [sum_congr rfl fun b hb => by rw [if_congr (key b hb) rfl rfl], sum_ite_eq' (range s),
    if_pos (mem_range.2 (ZMod.val_lt _)), add_comm]

/-- **The window `0 ≤ c < d` at an idempotent residue.** Let `s` be a prime with
`s ≡ ±1 (mod m)`, `u w ≡ 1 (mod m s)` with `w ≡ 1 (mod m)`, `d = w mod s` with `d² ≡ d (mod m)`
and `φ(m) d < s`. For `J = w j` with `c = J mod s < d`,
`C_j(m s, u) = s h_c c_m(J - c) - d c_m(J)`. -/
theorem col_window (hm : 2 ≤ m) [NeZero s] [NeZero (m * s)] (hs : s.Prime) (hdiv : ¬ s ∣ m)
    (hτ : s % m = 1 ∨ s % m = m - 1) {u w : ℕ} (huw : (u * w) % (m * s) = 1) (hw : 0 < w)
    (hw1 : w % m = 1) (hd : ((w % s) * (w % s)) % m = (w % s) % m)
    (hgd : m.totient * (w % s) < s) (j : ZMod (m * s))
    (hc : (((w : ZMod (m * s)) * j).val % s) < w % s) :
    (col (m * s) (u : ZMod (m * s)) j : ℂ)
      = s * hZ m ((((w : ZMod (m * s)) * j).val % s : ℕ) : ZMod m)
          * cZ m (((((w : ZMod (m * s)) * j).val : ℕ) : ZMod m)
            - ((((w : ZMod (m * s)) * j).val % s : ℕ) : ZMod m))
        - (w % s : ℕ) * cZ m ((((w : ZMod (m * s)) * j).val : ℕ) : ZMod m) := by
  have hm0 : 0 < m := by omega
  set J := (w : ZMod (m * s)) * j with hJ
  set c := J.val % s with hcdef
  set d := w % s with hddef
  set g := m.totient with hg
  have hsm : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2 hdiv
  -- `B = Φ_m(X^w) / Φ_m`
  have hwm : (w : ZMod m) = 1 := by
    rw [← ZMod.natCast_mod, hw1, Nat.cast_one]
  have hu1 : (u : ZMod m) = 1 := by
    have := unit_m huw; rwa [hwm, mul_one] at this
  obtain ⟨B, hB⟩ : cyclotomic m ℤ ∣ expand ℤ w (cyclotomic m ℤ) := by
    refine cyclotomic_dvd_expand w ?_ hw
    exact (ZMod.isUnit_iff_coprime w m).1 (by rw [hwm]; exact isUnit_one)
  let τ := if s % m = 1 then 0 else (w - 1) * g
  have hτ' : (s % m = 1 ∧ τ = 0) ∨ (s % m = m - 1 ∧ τ = (w - 1) * g) := by
    by_cases h1 : s % m = 1
    · exact Or.inl ⟨h1, if_pos h1⟩
    · exact Or.inr ⟨hτ.resolve_left h1, if_neg h1⟩
  have hτm : m ∣ τ := by
    simp only [τ]
    split_ifs
    · exact dvd_zero m
    · refine Dvd.dvd.mul_right ?_ g
      exact (Nat.modEq_iff_dvd' (by omega)).1 (show 1 ≡ w [MOD m] by
        rw [Nat.ModEq, hw1, Nat.mod_eq_of_lt (by omega)])
  have hid := lift_identity hm hs hdiv huw hw B hB τ hτ' j
  rw [hid, rhs, rhs1_one hm hs hdiv hu1 B j, S_eq hs hdiv hw hw1 B hB, ← hJ, ram_tower J hτm]
  -- the double sum `T` is the left side of `window_core`
  set Jm : ZMod m := ((J.val : ℕ) : ZMod m)
  set Js : ZMod s := ((J.val : ℕ) : ZMod s)
  set ρ : ℕ → ℕ := fun e => (Js - ((w * e : ℕ) : ZMod s)).val with hρdef
  have hT : (m : ℂ) * T m s w Jm Js = ∑ e ∈ range (g + 1), aC m e * ∑ ℓ ∈ range m,
      (((ρ e + s * ℓ : ℕ) : ℂ) - (((ρ e + s * ℓ : ℕ) : ZMod m).val : ℂ)) *
        (hZ m (ρ e + s * ℓ : ℕ) * cZ m (Jm - e - (ρ e + s * ℓ : ℕ))) := by
    rw [T, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_class (w * e) Js (fun n => aC m e * (((n / m : ℕ) : ℂ) * hZ m n) * cZ m (Jm - e - n)),
      mul_sum, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    have hdm : ((((ρ e + s * ℓ) / m : ℕ)) : ℂ) * m
        = ((ρ e + s * ℓ : ℕ) : ℂ) - (((ρ e + s * ℓ : ℕ) : ZMod m).val : ℂ) := by
      rw [ZMod.val_natCast, eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add,
        mul_comm, Nat.div_add_mod]
    rw [← hdm]
    simp only [hρdef]
    ring
  have hc1 : 1 ≤ d := by omega
  have hρ0 : ρ 0 = c := by
    simp only [hρdef, mul_zero, Nat.cast_zero, sub_zero, Js, ZMod.val_natCast]
    rfl
  have hρ : ∀ e, 1 ≤ e → e ≤ g → ρ e + d * e = c + s := by
    intro e he1 he
    have hde : d * e < s := lt_of_le_of_lt (Nat.mul_le_mul_left d he) (by rw [mul_comm]; exact hgd)
    have hde' : d ≤ d * e := Nat.le_mul_of_pos_right d he1
    have hcast : Js - ((w * e : ℕ) : ZMod s) = ((c + s - d * e : ℕ) : ZMod s) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [ZMod.natCast_self, hcdef, hddef, ZMod.natCast_mod, ZMod.natCast_mod]
      ring
    simp only [hρdef]
    rw [hcast, ZMod.val_cast_of_lt (by omega)]
    omega
  have hsu : IsUnit (s : ZMod m) := (ZMod.isUnit_iff_coprime s m).2 hsm
  have hcore := window_core hm hsu hc1 hd ρ hρ0 hρ Jm
  rw [← hT] at hcore
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hTv : T m s w Jm Js = d * cZ m Jm - s * (hZ m c * cZ m (Jm - c)) := by
    apply mul_left_cancel₀ hm'
    rw [hcore]; ring
  rw [hTv]
  ring

end Tower

/-! ### A sign witness and the idempotent columns -/

lemma cZ_zero : cZ m 0 = m.totient := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [cZ, ZMod.val_zero, pow_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [(Complex.isPrimitiveRoot_exp m hm.ne').card_primitiveRoots]

lemma csum_one (z : ℂ) (x : ℕ) : csum 1 z x = 1 := by
  simp [csum]

/-- `c_{pqr}(y) = -1` for `y` prime to `p`, `q`, `r`. -/
theorem cZ_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {y : ℕ} (hyp : ¬ p ∣ y) (hyq : ¬ q ∣ y) (hyr : ¬ r ∣ y) :
    haveI : NeZero (p * q * r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
    cZ (p * q * r) (y : ZMod (p * q * r)) = -1 := by
  haveI : NeZero (p * q * r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have hm : 0 < p * q * r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hy : ((y : ZMod (p * q * r))).val % (p * q * r) = y % (p * q * r) := by
    rw [ZMod.val_natCast, Nat.mod_mod]
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (p * q * r : ℕ))
  have hζ : IsPrimitiveRoot ζ (p * q * r) := Complex.isPrimitiveRoot_exp _ hm.ne'
  have h := ram_eq_csum hm (y : ZMod (p * q * r))
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a.Coprime b := fun a b ha hb hab =>
    (Nat.coprime_primes ha hb).2 hab
  rw [show cZ (p * q * r) (y : ZMod (p * q * r)) = ram (p * q * r) (p * q * r) y from rfl, h]
  set v := ((y : ZMod (p * q * r))).val with hv
  have hvy : ∀ ℓ : ℕ, ℓ ∣ p * q * r → (ℓ ∣ v ↔ ℓ ∣ y) := fun ℓ hℓ => by
    rw [hv, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hℓ).trans Iff.rfl
  have h1 : csum (p * q * r) ζ v = - csum (p * q) (ζ ^ r) v :=
    csum_mul_prime hr (Nat.Coprime.mul_right (hcop r p hr hp (by omega))
      (hcop r q hr hq (by omega))) (Nat.mul_pos hp.pos hq.pos) hζ
      (fun h => hyr ((hvy r (dvd_mul_left r _)).1 h))
  have hζr : IsPrimitiveRoot (ζ ^ r) (p * q) := hζ.pow hm (by ring)
  have h2 : csum (p * q) (ζ ^ r) v = - csum p ((ζ ^ r) ^ q) v :=
    csum_mul_prime hq (hcop q p hq hp (by omega)) hp.pos hζr
      (fun h => hyq ((hvy q ⟨p * r, by ring⟩).1 h))
  have hζq : IsPrimitiveRoot ((ζ ^ r) ^ q) (1 * p) := hζr.pow (Nat.mul_pos hp.pos hq.pos) (by ring)
  have h3 : csum (1 * p) ((ζ ^ r) ^ q) v = - csum 1 (((ζ ^ r) ^ q) ^ p) v :=
    csum_mul_prime hp (Nat.coprime_one_right p) one_pos hζq
      (fun h => hyp ((hvy p ⟨q * r, by ring⟩).1 h))
  rw [one_mul] at h3
  rw [h1, h2, h3, csum_one]; ring

/-- **The sign witness.** For `(p - 1)(q - 1) < r` and `1 ≤ k < p`: `h_{k r + p} = 1`, where
`H = (1 - X^m) / Φ_m`, `m = pqr`. -/
theorem hZ_witness {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hg : (p - 1) * (q - 1) < r) {k : ℕ} (hk : k < p) :
    haveI : NeZero (p * q * r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
    hZ (p * q * r) ((k * r + p : ℕ) : ZMod (p * q * r)) = 1 := by
  haveI : NeZero (p * q * r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have hp2 := hp.two_le
  have hy : k * r + p < p * q * r := by
    have : k * r + p < p * r := by nlinarith
    calc k * r + p < p * r := this
      _ ≤ p * q * r := by rw [mul_right_comm]; exact Nat.le_mul_of_pos_right _ hq.pos
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  rw [hZ, ZMod.val_cast_of_lt hy, psi_mul_prime (Nat.mul_pos hp.pos hq.pos) hr hdiv, coeff_mul,
    sum_eq_single (p, k * r)]
  · rw [coeff_expand hr.pos, if_pos (dvd_mul_left r k), Nat.mul_div_cancel _ hr.pos,
      psi_pq_coeff hp hq hpq.ne, if_neg (by omega), if_pos hk, apq_lt_q hp hq hpq.ne hpq, e,
      Nat.mod_self, if_pos rfl, if_neg (by omega)]
    norm_num
  · rintro ⟨a, b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    rw [coeff_expand hr.pos]
    split_ifs with hrb
    · obtain ⟨i, rfl⟩ := hrb
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · exfalso
          rcases Nat.eq_or_lt_of_le h with h | h
          · subst h; apply hne; rw [Prod.mk.injEq]
            exact ⟨by simp only at hab; rw [mul_comm r k] at hab; omega, by ring⟩
          · have : r * (k + 1) ≤ r * i := Nat.mul_le_mul_left r h
            nlinarith
      have ha : (cyclotomic (p * q) ℤ).natDegree < a := by
        rw [natDegree_cyclotomic, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne),
          Nat.totient_prime hp, Nat.totient_prime hq]
        have : r * (i + 1) ≤ r * k := Nat.mul_le_mul_left r hik
        nlinarith
      rw [coeff_eq_zero_of_natDegree_lt ha, zero_mul]
    · rw [mul_zero]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by ring)) h

/-- **The idempotent column.** Under the hypotheses of `not_flat_idem`, with `u w ≡ 1 (mod m s)`,
some column of `(m s, u)` equals `φ(m) s + d`. -/
theorem exists_col_idem {p q r s u w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hg : (p - 1) * (q - 1) < r)
    (hτ : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    (htw : (u * w) % (p * q * r * s) = 1) (hw1 : w % (p * q * r) = 1)
    (hd : ((w % s) * (w % s)) % (p * q * r) = (w % s) % (p * q * r))
    (hgd : (p * q * r).totient * (w % s) < s) (hy : 2 * r + p < w % s) :
    haveI : NeZero (p * q * r * s) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero)
        hs.ne_zero⟩
    ∃ j, col (p * q * r * s) (u : ZMod (p * q * r * s)) j
      = s * (p * q * r).totient + (w % s : ℕ) := by
  set m := p * q * r with hmdef
  have hm0 : m ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero s := ⟨hs.ne_zero⟩
  haveI : NeZero (m * s) := ⟨Nat.mul_ne_zero hm0 hs.ne_zero⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hm2 : 2 ≤ m := by
    have : 1 ≤ q * r := Nat.mul_pos hq.pos hr.pos
    calc 2 ≤ p := hp2
      _ ≤ p * (q * r) := Nat.le_mul_of_pos_right p this
      _ = m := by ring
  have hds : w % s < s := Nat.mod_lt _ hs.pos
  have hrs : r < s := by omega
  have hdiv : ¬ s ∣ m := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
      · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hr.pos h) (by omega)
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, Nat.zero_mod] at hw1; exact absurd hw1 (by norm_num)
    · exact h
  -- the witness `y = k r + p`
  obtain ⟨k, hk1, hk2, hkq⟩ : ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ ¬ q ∣ k * r + p := by
    by_cases h1 : q ∣ 1 * r + p
    · refine ⟨2, by norm_num, le_rfl, fun h2 => ?_⟩
      have := Nat.dvd_sub h2 h1
      rw [show 2 * r + p - (1 * r + p) = r by omega] at this
      exact absurd ((Nat.prime_dvd_prime_iff_eq hq hr).1 this) (by omega)
    · exact ⟨1, le_rfl, by norm_num, h1⟩
  set y := k * r + p with hydef
  have hkp : k < p := by omega
  have hyd : y < w % s := by
    have : k * r ≤ 2 * r := Nat.mul_le_mul_right r hk2
    omega
  have hys : y < s := by omega
  have hyms : y < m * s := lt_of_lt_of_le hys (Nat.le_mul_of_pos_left s (by omega))
  have hyp : ¬ p ∣ y := by
    intro h
    have h' : p ∣ k * r := (Nat.dvd_add_left (dvd_refl p)).1 h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
    · exact absurd (Nat.le_of_dvd (by omega) h'') (by omega)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hr).1 h'') (by omega)
  have hyr : ¬ r ∣ y := by
    intro h
    have : r ∣ p := (Nat.dvd_add_right (dvd_mul_left r k)).1 h
    exact absurd (Nat.le_of_dvd hp.pos this) (by omega)
  -- the column at `j = t y`
  set j : ZMod (m * s) := ((u * y : ℕ) : ZMod (m * s)) with hjdef
  have htwN : ((u : ZMod (m * s)) * (w : ZMod (m * s))) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, htw, Nat.cast_one]
  have hJ : (w : ZMod (m * s)) * j = (y : ZMod (m * s)) := by
    rw [hjdef, Nat.cast_mul, ← mul_assoc, mul_comm (w : ZMod (m * s)), htwN, one_mul]
  have hJval : ((w : ZMod (m * s)) * j).val = y := by rw [hJ, ZMod.val_cast_of_lt hyms]
  have hc : ((w : ZMod (m * s)) * j).val % s < w % s := by
    rw [hJval, Nat.mod_eq_of_lt hys]; exact hyd
  have hcol := col_window hm2 hs hdiv hτ htw hw hw1 hd hgd j hc
  rw [hJval, Nat.mod_eq_of_lt hys, sub_self, cZ_zero, hZ_witness hp hq hr hpq hqr hg hkp,
    cZ_pqr hp hq hr hpq hqr hyp hkq hyr] at hcol
  refine ⟨j, ?_⟩
  · have : (col (m * s) (u : ZMod (m * s)) j : ℂ) = ((s * m.totient + (w % s : ℕ) : ℤ) : ℂ) := by
      rw [hcol]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
    exact_mod_cast this

/-! ### The class of `-u` -/

/-- **Kaplan reflection of the columns** (Corollary `cor:slice`, second part):
`C_j(M, -u) = - C_{j + u φ(M)}(M, u)` for a unit `u`. -/
theorem col_neg {M : ℕ} (hM : 2 ≤ M) {u : ZMod M} (hu : IsUnit u) (j : ZMod M) :
    have : NeZero M := ⟨by omega⟩
    col M (-u) j = - col M u (j + u * (M.totient : ZMod M)) := by
  intro _
  have hM0 : 0 < M := by omega
  set a : ZMod M := u * (M.totient : ZMod M)
  suffices H : (fun j => (col M (-u) j : ℂ)) = fun j => - (col M u (j + a) : ℂ) by
    have := congrFun H j
    exact_mod_cast this
  refine eq_of_transform _ _ fun ω hω => ?_
  have hω0 : ω ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hω; exact zero_ne_one hω
  have hshift : ∑ x : ZMod M, - (col M u (x + a) : ℂ) * E M ω x
      = - (E M ω a)⁻¹ * ∑ x : ZMod M, (col M u x : ℂ) * E M ω x := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    have h := E_sub hω (x + a) a
    rw [add_sub_cancel_right] at h
    have hEa : E M ω a ≠ 0 := by rw [E]; exact pow_ne_zero _ hω0
    rw [← h]; field_simp
  rw [hshift]
  by_cases hp : IsPrimitiveRoot ω M
  · have hnu : IsUnit (-u) := hu.neg
    rw [transform_col hM (-u) hnu hp, transform_col hM u hu hp]
    set z := ω ^ u.val with hz
    have hzM : z ^ M = 1 := by rw [hz, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have hneg : ω ^ (-u).val = z⁻¹ := by
      have h := E_add hω (-u) u
      rw [neg_add_cancel] at h
      simp only [E, ZMod.val_zero, pow_zero] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    have hEa : E M ω a = z ^ M.totient := by
      rw [E_mul hω, ZMod.val_natCast, pow_mod_of_pow_eq_one hzM]
    have hzp : IsPrimitiveRoot z M := hp.pow_of_coprime _ (ZMod.val_coe_unit_coprime hu.unit)
    have hψz := psiC_eval_ne_zero hM0 hzp
    have hz0 : z ≠ 0 := hzp.ne_zero (by omega)
    rw [hneg, psiC_inv hM hzM, hEa]
    field_simp
  · rw [transform_col_of_not hM (-u) hω hp, transform_col_of_not hM u hω hp, mul_zero]

/-- **Theorem (idempotent columns), `thm:idemcols`.** Let `3 ≤ p < q < r` be primes with
`(p - 1)(q - 1) < r`, `m = pqr`, `s` a prime with `s ≡ ±1 (mod m)`, and `t` a prime with `m s < t`
and `t ≡ ±1 (mod m)`. Let `w ≡ 1 (mod m)` be the inverse of `±t` modulo `m s`, and `d = w mod s`.
If `d² ≡ d (mod m)` (that is, `d` is `0` or `1` modulo each of `p, q, r`), `φ(m) d < s` and
`2 r + p < d`, then `Φ_{pqrst}` is not flat. -/
theorem not_flat_idem {p q r s t w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hg : (p - 1) * (q - 1) < r)
    (hτ : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1) (hmst : p * q * r * s < t)
    (htw : (t * w) % (p * q * r * s) = 1 ∨ (t * w) % (p * q * r * s) = p * q * r * s - 1)
    (hw1 : w % (p * q * r) = 1)
    (hd : ((w % s) * (w % s)) % (p * q * r) = (w % s) % (p * q * r))
    (hgd : (p * q * r).totient * (w % s) < s) (hy : 2 * r + p < w % s) :
    ∃ n, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff n| := by
  set m := p * q * r with hmdef
  set N := m * s with hNdef
  have hm0 : m ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  haveI : NeZero N := ⟨Nat.mul_ne_zero hm0 hs.ne_zero⟩
  have hN2 : 2 ≤ N := by
    have h1 : 2 ≤ p := hp.two_le
    have h2 : 1 ≤ q * r * s := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
    calc 2 ≤ p := h1
      _ ≤ p * (q * r * s) := Nat.le_mul_of_pos_right p h2
      _ = N := by rw [hNdef, hmdef]; ring
  have hsm : ¬ s ∣ m := by
    intro h
    have hrs : r < s := by have := Nat.mod_lt w hs.pos; omega
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
      · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hr.pos h) (by omega)
  -- a column of `(N, t)` of absolute value `φ(m) s + d`
  obtain ⟨j, hj⟩ : ∃ j, |col N (t : ZMod N) j| = s * m.totient + (w % s : ℕ) := by
    rcases htw with h1 | h1
    · obtain ⟨j, hj⟩ := exists_col_idem hp hq hr hs hp3 hpq hqr hg hτ h1 hw1 hd hgd hy
      exact ⟨j, by rw [hj, abs_of_nonneg (by positivity)]⟩
    · set u := (-(t : ZMod N)).val with hu
      have huw : (u * w) % N = 1 := by
        have h2 : ((t * w : ℕ) : ZMod N) = -1 := by
          rw [← ZMod.natCast_mod, h1, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
            zero_sub]
        have h3 : ((u * w : ℕ) : ZMod N) = 1 := by
          rw [Nat.cast_mul, hu, ZMod.natCast_zmod_val, neg_mul, ← Nat.cast_mul, h2, neg_neg]
        have := (ZMod.natCast_eq_natCast_iff' (u * w) 1 N).1 (by rw [h3, Nat.cast_one])
        rwa [Nat.mod_eq_of_lt (by omega : 1 < N)] at this
      obtain ⟨j0, hj0⟩ := exists_col_idem hp hq hr hs hp3 hpq hqr hg hτ huw hw1 hd hgd hy
      have hut : (u : ZMod N) = -(t : ZMod N) := by rw [hu, ZMod.natCast_zmod_val]
      have htu : IsUnit (u : ZMod N) := by
        have : (u : ZMod N) * (w : ZMod N) = 1 := by
          rw [← Nat.cast_mul, ← ZMod.natCast_mod, huw, Nat.cast_one]
        exact IsUnit.of_mul_eq_one _ this
      have hrefl := col_neg hN2 htu (j0 - (u : ZMod N) * (N.totient : ZMod N))
      simp only [sub_add_cancel, hut, neg_neg] at hrefl
      rw [← hut] at hrefl
      refine ⟨j0 - (u : ZMod N) * (N.totient : ZMod N), ?_⟩
      rw [hrefl, abs_neg, hj0, abs_of_nonneg (by positivity)]
  by_contra hflat
  push_neg at hflat
  have htdiv : ¬ t ∣ N := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hle := col_le_of_flat hN2 ht htdiv hmst (fun n => by have := hflat n; omega) j
  rw [hj, hNdef, Nat.totient_mul ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hs).2 hsm))),
    Nat.totient_prime hs] at hle
  push_cast [Nat.cast_sub hs.one_lt.le] at hle
  have hg0 : (0 : ℤ) ≤ m.totient := by positivity
  have hd0 : (0 : ℤ) ≤ ((w % s : ℕ) : ℤ) := by positivity
  have hy' : (0 : ℤ) < ((w % s : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < w % s)
  nlinarith

end Quinary.Slice
