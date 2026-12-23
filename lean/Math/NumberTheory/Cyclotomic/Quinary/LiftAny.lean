import Math.NumberTheory.Cyclotomic.Quinary.Lift

/-!
# The column identity over any fourth prime

`notes/moments/towerslice.tex`, Proposition `prop:anys` (PR 85). For a prime `s ∤ m` (no condition
on `s mod m`), `u w ≡ 1 (mod m s)` and `Φ_m(X^w) = Φ_m(X) B(X)`,
`C_j(ms, u) = s Σ_i b_i C_{(wj - i)/(ws)}(m, u) - w D_j`, where
`D_j = Σ_{α ∈ μ_m^*} κ(α⁻¹) α^{w j}` and `κ(z) = ψ_m(z) ψ_m(z^{ws}) / (ψ_m(z^w) ψ_m(z^s))`.
Substituting `α ↦ α⁻¹` gives the note's `D_j = Σ_α κ(α) α^{-wj}`. For `s ≡ ±1 (mod m)` this is
`lift_identity` (Lift.lean).
-/

open Polynomial Finset

namespace Quinary.Lift

/-- `κ(z) = ψ_m(z) ψ_m(z^{ws}) / (ψ_m(z^w) ψ_m(z^s))`. -/
noncomputable def kap (m s w : ℕ) (z : ℂ) : ℂ :=
  (psiC m).eval z * (psiC m).eval (z ^ (w * s)) / ((psiC m).eval (z ^ w) * (psiC m).eval (z ^ s))

/-- `D(a) = Σ_{α ∈ μ_m^*} κ(α⁻¹) α^a`; the correction term is `D(w j)`. -/
noncomputable def Dk (m s w N : ℕ) (a : ZMod N) : ℂ :=
  ∑ α ∈ primitiveRoots m ℂ, kap m s w α⁻¹ * α ^ a.val

/-- The right side of the identity over any fourth prime. -/
noncomputable def rhsK (m s u w : ℕ) [NeZero m] (B : ℤ[X]) (j : ZMod (m * s)) : ℂ :=
  s * rhs1 m s u w B j - w * Dk m s w (m * s) ((w : ZMod (m * s)) * j)

section Any

variable {m s u w : ℕ} [NeZero m] [NeZero (m * s)]

theorem transform_Dk (huw : (u * w) % (m * s) = 1) {ω : ℂ} (hω : ω ^ (m * s) = 1) :
    ∑ j, Dk m s w (m * s) ((w : ZMod (m * s)) * j) * E (m * s) ω j
      = ∑ α ∈ primitiveRoots m ℂ, kap m s w α⁻¹ *
          (if α * ω ^ (u : ZMod (m * s)).val = 1 then ((m * s : ℕ) : ℂ) else 0) := by
  set N := m * s with hNdef
  set θ := ω ^ (u : ZMod N).val with hθ
  have hθN : θ ^ N = 1 := by rw [hθ, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have huwN := unit_N huw
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [Dk, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun α hα => ?_
  have hαm : α ^ m = 1 := ((mem_primitiveRoots hm0).1 hα).pow_eq_one
  have hαN : α ^ N = 1 := by rw [hNdef, pow_mul, hαm, one_pow]
  let e : ZMod N ≃ ZMod N :=
    { toFun := fun x => (u : ZMod N) * x
      invFun := fun j => (w : ZMod N) * j
      left_inv := fun x => by
        simp only
        rw [← mul_assoc, mul_comm (w : ZMod N), huwN, one_mul]
      right_inv := fun j => by
        simp only
        rw [← mul_assoc, huwN, one_mul] }
  rw [← Equiv.sum_comp e]
  have hx : ∀ x : ZMod N, kap m s w α⁻¹ * α ^ ((w : ZMod N) * e x).val * E N ω (e x)
      = kap m s w α⁻¹ * (α * θ) ^ x.val := fun x => by
    have h1 : (w : ZMod N) * e x = x := e.left_inv x
    rw [h1]
    show kap m s w α⁻¹ * α ^ x.val * E N ω ((u : ZMod N) * x) = _
    rw [E_mul hω, ← hθ]
    simp only [E, mul_pow]
    ring
  rw [sum_congr rfl fun x _ => hx x, ← mul_sum, sum_pow_val (by rw [mul_pow, hαN, hθN, one_mul])]

theorem transform_rhsK (huw : (u * w) % (m * s) = 1) (B : ℤ[X]) {ω : ℂ}
    (hω : ω ^ (m * s) = 1) :
    ∑ j, rhsK m s u w B j * E (m * s) ω j
      = s * ((B.map (Int.castRingHom ℂ)).eval (ω ^ (u : ZMod (m * s)).val)
          * colT m (u : ZMod m) (ω ^ s))
        - w * ∑ α ∈ primitiveRoots m ℂ, kap m s w α⁻¹ *
          (if α * ω ^ (u : ZMod (m * s)).val = 1 then ((m * s : ℕ) : ℂ) else 0) := by
  rw [← transform_rhs1 huw B hω, ← transform_Dk huw hω, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [rhsK]; ring

end Any

/-- **The column identity over any fourth prime** (Proposition `prop:anys`). For a prime `s ∤ m`,
`u w ≡ 1 (mod m s)` and `Φ_m(X^w) = Φ_m(X) B(X)`,
`C_j(ms, u) = s Σ_i b_i C_{(wj - i)/(ws)}(m, u) - w D(w j)`. -/
theorem lift_identity_any {m s u w : ℕ} [NeZero m] [NeZero (m * s)] (hm : 2 ≤ m) (hs : s.Prime)
    (hdiv : ¬ s ∣ m) (huw : (u * w) % (m * s) = 1) (hw : 0 < w) (B : ℤ[X])
    (hB : expand ℤ w (cyclotomic m ℤ) = cyclotomic m ℤ * B) (j : ZMod (m * s)) :
    (col (m * s) (u : ZMod (m * s)) j : ℂ) = rhsK m s u w B j := by
  suffices H : (fun j => (col (m * s) (u : ZMod (m * s)) j : ℂ)) = rhsK m s u w B from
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
  rw [transform_rhsK huw B hω]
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
    have hT2 : ∑ α ∈ primitiveRoots m ℂ, kap m s w α⁻¹ *
        (if α * θ = 1 then ((m * s : ℕ) : ℂ) else 0) = 0 := by
      refine sum_eq_zero fun α hα => ?_
      rw [if_neg fun h => hmN ?_, mul_zero]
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
    have hT2 : ∑ α ∈ primitiveRoots m ℂ, kap m s w α⁻¹ *
        (if α * θ = 1 then ((m * s : ℕ) : ℂ) else 0) = kap m s w θ * ((m * s : ℕ) : ℂ) := by
      simp_rw [mul_eq_one_iff_eq_inv₀ hθ0, mul_ite, mul_zero]
      rw [sum_ite_eq' (primitiveRoots m ℂ) θ⁻¹, if_pos ((mem_primitiveRoots hm0).2 hθm.inv),
        inv_inv]
    have hcolT : colT m (u : ZMod m) (ω ^ s)
        = m * (psiC m).eval (ω ^ s) / (psiC m).eval (θ ^ s) := by
      rw [colT, transform_col hm _ hum hωs, pow_s_u hω]
    have hBψ : (B.map (Int.castRingHom ℂ)).eval θ * (psiC m).eval ω = w * (psiC m).eval θ := by
      have := B_eval_prim hm0 hw B hB hθm (hθw ▸ hb)
      rwa [hθw] at this
    have hψω := psiC_eval_ne_zero hm0 hb
    have hψθs := psiC_eval_ne_zero hm0 hθs
    have hkap : kap m s w θ = (psiC m).eval θ * (psiC m).eval (ω ^ s)
        / ((psiC m).eval ω * (psiC m).eval (θ ^ s)) := by
      rw [kap, pow_mul, hθw]
    rw [hT2, hcolT, hkap]
    clear_value θ
    field_simp
    push_cast
    linear_combination (-(↑s * ↑m * (psiC m).eval (ω ^ s)) : ℂ) * hBψ
  · -- any other order
    have hωs : ¬ IsPrimitiveRoot (ω ^ s) m := fun h => (prim_of_pow hs h).elim hb ha
    have hcolT : colT m (u : ZMod m) (ω ^ s) = 0 := transform_col_of_not hm _ hωsm hωs
    have hT2 : ∑ α ∈ primitiveRoots m ℂ, kap m s w α⁻¹ *
        (if α * θ = 1 then ((m * s : ℕ) : ℂ) else 0) = 0 := by
      refine sum_eq_zero fun α hα => ?_
      rw [if_neg fun h => hb ?_, mul_zero]
      have : θ = α⁻¹ := eq_inv_of_mul_eq_one_right h
      have hθm : IsPrimitiveRoot θ m := this ▸ ((mem_primitiveRoots hm0).1 hα).inv
      exact hθw ▸ hθm.pow_of_coprime w hcopw
    rw [hcolT, hT2]
    ring

/-- **The lift over any fourth prime** (Proposition `prop:anys`, with `g w < s`). For a prime
`s ∤ m` and `u w ≡ 1 (mod m s)` with `g w < s`: if `K g < |C_k(m, u)|` and
`w |D(a)| < s + K g` for every `a`, then `K φ(m s) < |C_j(m s, u)|` for some `j`. -/
theorem lift_any {m s u w : ℕ} [NeZero m] [NeZero (m * s)] (hm : 2 ≤ m) (hs : s.Prime)
    (hdiv : ¬ s ∣ m) (huw : (u * w) % (m * s) = 1) (hw : 0 < w)
    (hgw : m.totient * w < s) (K : ℕ) (k : ZMod m)
    (hK : (K * m.totient : ℤ) < |col m (u : ZMod m) k|)
    (hD : ∀ a, (w : ℝ) * ‖Dk m s w (m * s) a‖ < s + K * m.totient) :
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
  refine ⟨((s * k.val : ℕ) : ZMod N), ?_⟩
  have hid := lift_identity_any hm hs hdiv huw hw B hB ((s * k.val : ℕ) : ZMod N)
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
  rw [rhsK, hrhs1] at hid
  -- norms
  set Dv := Dk m s w N ((w : ZMod N) * ((s * k.val : ℕ) : ZMod N)) with hDv
  have hnorm : (s : ℝ) * |(col m (u : ZMod m) k : ℝ)|
      ≤ |(col N (u : ZMod N) ((s * k.val : ℕ) : ZMod N) : ℝ)| + w * ‖Dv‖ := by
    have h1 : (s : ℂ) * (col m (u : ZMod m) k : ℂ)
        = (col N (u : ZMod N) ((s * k.val : ℕ) : ZMod N) : ℂ) + w * Dv := by
      rw [hid]; ring
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at h2
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_intCast, norm_mul, Complex.norm_natCast]
  have htot : (N.totient : ℝ) = g * (s - 1) := by
    rw [hNdef, Nat.totient_mul hcop.symm, Nat.totient_prime hs, Nat.cast_mul,
      Nat.cast_sub hs.one_lt.le, Nat.cast_one]
  have hK' : (K * g + 1 : ℝ) ≤ |(col m (u : ZMod m) k : ℝ)| := by
    have := Int.add_one_le_of_lt hK
    exact_mod_cast (by simpa [Int.cast_abs] using this)
  have hDb := hD ((w : ZMod N) * ((s * k.val : ℕ) : ZMod N))
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs.one_lt.le
  have key : (K * N.totient : ℝ) < |(col N (u : ZMod N) ((s * k.val : ℕ) : ZMod N) : ℝ)| := by
    rw [htot]
    nlinarith [mul_le_mul_of_nonneg_left hK' (by positivity : (0 : ℝ) ≤ s)]
  exact_mod_cast key

/-- For `w ≡ 1 (mod m)` (the class `u ≡ 1`), `κ = 1` on `μ_m^*` and `D` is the Ramanujan sum, for
every prime `s ∤ m`. -/
theorem Dk_of_w_one {m s w N : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (hw1 : w % m = 1)
    (a : ZMod N) : Dk m s w N a = ram m N a := by
  have hm0 : 0 < m := by omega
  have hcops : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2 hdiv
  refine sum_congr rfl fun α hα => ?_
  have hz : IsPrimitiveRoot α⁻¹ m := ((mem_primitiveRoots hm0).1 hα).inv
  have hzw : α⁻¹ ^ w = α⁻¹ := by
    conv_rhs => rw [← pow_one α⁻¹]
    exact pow_eq_pow_of_mod hz.pow_eq_one (by rw [hw1, Nat.one_mod_eq_one.2 (by omega)])
  have hψ := psiC_eval_ne_zero hm0 hz
  have hψs := psiC_eval_ne_zero hm0 (hz.pow_of_coprime s hcops)
  rw [kap, pow_mul, hzw, div_self (mul_ne_zero hψ hψs), one_mul]

end Quinary.Lift
