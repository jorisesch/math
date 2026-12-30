import Packed
import Algo

/-!
# What the packed operations compute

Each kernel operation of `Algo` on packed numbers, stated on digits or on residues.
-/

namespace MolProof

open Finset MolCert

theorem ones_eq {W : ℕ} (hW : 0 < W) (n : ℕ) :
    Nat.div (Nat.sub (Nat.shiftLeft 1 (W * n)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1)
      = ofDig (2 ^ W) (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  show (1 <<< (W * n) - 1) / (1 <<< W - 1) = _
  simp only [Nat.shiftLeft_eq, one_mul]
  unfold ofDig
  simp only [one_mul]
  rw [Nat.geomSum_eq h2, pow_mul]

section ctx

variable (L t W : ℕ)

theorem mkCtx_K : (mkCtx L t W).K = W * (L + 1) := rfl
theorem mkCtx_W : (mkCtx L t W).W = W := rfl
theorem mkCtx_L : (mkCtx L t W).L = L := rfl
theorem mkCtx_MASK : (mkCtx L t W).MASK = 2 ^ (W * (L + 1)) - 1 := by
  show 1 <<< (W * (L + 1)) - 1 = _
  rw [Nat.shiftLeft_eq, one_mul]
theorem mkCtx_h : (mkCtx L t W).h = 2 ^ (W - 1) := by
  show 1 <<< (W - 1) = _
  rw [Nat.shiftLeft_eq, one_mul]
theorem mkCtx_ONES (hW : 0 < W) : (mkCtx L t W).ONES = ofDig (2 ^ W) (fun _ => 1) (L + 1) := by
  have := ones_eq hW (L + 1)
  exact this
theorem mkCtx_BIAS (hW : 0 < W) :
    (mkCtx L t W).BIAS = ofDig (2 ^ W) (fun _ => 2 ^ (W - 1)) (L + 1) := by
  show Nat.mul (mkCtx L t W).h (mkCtx L t W).ONES = _
  rw [show Nat.mul (mkCtx L t W).h (mkCtx L t W).ONES = (mkCtx L t W).h * (mkCtx L t W).ONES from rfl,
    mkCtx_h, mkCtx_ONES L t W hW, ofDig_smul]
  simp

end ctx

/-- integer floor of a biased digit: `((c + h) >>> k) + h - h / 2^k = ⌊c / 2^k⌋ + h` -/
theorem bdig_shift {W k : ℕ} (hk : k < W) {c : ℤ} (hc1 : -(2 ^ (W - 1) : ℤ) ≤ c) :
    (c + (2 ^ (W - 1) : ℕ)).toNat >>> k + 2 ^ (W - 1) - 2 ^ (W - 1 - k)
      = (c / 2 ^ k + (2 ^ (W - 1) : ℕ)).toNat := by
  have hh : (2 : ℤ) ^ (W - 1) = 2 ^ (W - 1 - k) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hh' : (2 : ℕ) ^ (W - 1) = 2 ^ (W - 1 - k) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  have hdiv : (c + 2 ^ (W - 1)) / 2 ^ k = c / 2 ^ k + 2 ^ (W - 1 - k) := by
    rw [hh, Int.add_mul_ediv_right _ _ (ne_of_gt hpos)]
  have hq : 0 ≤ c / 2 ^ k + 2 ^ (W - 1 - k) := by
    rw [← hdiv]; apply Int.ediv_nonneg _ hpos.le; linarith
  rw [Nat.shiftRight_eq_div_pow]
  have h0 : (0 : ℤ) ≤ c + (2 ^ (W - 1) : ℕ) := by push_cast; linarith
  have e1 : (((c + (2 ^ (W - 1) : ℕ)).toNat / 2 ^ k : ℕ) : ℤ) = c / 2 ^ k + 2 ^ (W - 1 - k) := by
    rw [Int.natCast_div, Int.toNat_of_nonneg h0]; push_cast; exact hdiv
  have hle : 2 ^ (W - 1 - k) ≤ (c + (2 ^ (W - 1) : ℕ)).toNat / 2 ^ k + 2 ^ (W - 1) := by
    have : 2 ^ (W - 1 - k) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hX : (0 : ℤ) ≤ c / 2 ^ k + (2 ^ (W - 1) : ℕ) := by
    have : (2 : ℤ) ^ (W - 1 - k) ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg hX, Nat.cast_sub hle, Nat.cast_add, e1]
  push_cast
  ring

/-- `floorshift` divides every in-range coefficient by `2^k`, rounding down -/
theorem floorshift_ofDig {L t W k : ℕ} (hk : k < W) {c : ℕ → ℤ}
    (hc : ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ c i ∧ c i < 2 ^ (W - 1)) :
    (mkCtx L t W).floorshift (ofDig (2 ^ W) (bdig (2 ^ (W - 1)) c) (L + 1)) k
      = ofDig (2 ^ W) (bdig (2 ^ (W - 1)) (fun i => c i / 2 ^ k)) (L + 1) := by
  have hW : 0 < W := by omega
  unfold Ctx.floorshift
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hb : Nat.beq k 0 = false := by
    cases k with
    | zero => exact absurd rfl hk0
    | succ k => rfl
  rw [hb]
  simp only [Bool.cond_false]
  have hd : ∀ i < L + 1, bdig (2 ^ (W - 1)) c i < 2 ^ W := by
    intro i hi
    obtain ⟨h1, h2⟩ := hc i hi
    unfold bdig
    have hB : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
      push_cast; rw [← pow_succ']; congr 1; omega
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by push_cast; linarith), hB]; push_cast; linarith
  have hMS : Nat.sub (Nat.shiftLeft (mkCtx L t W).ONES (Nat.sub (mkCtx L t W).W k)) (mkCtx L t W).ONES
      = ofDig (2 ^ W) (fun _ => 2 ^ (W - k) - 1) (L + 1) := by
    show (mkCtx L t W).ONES <<< (W - k) - (mkCtx L t W).ONES = _
    rw [mkCtx_ONES L t W hW, Nat.shiftLeft_eq, mul_comm, ofDig_smul, ofDig_sub]
    · simp
    · intro i _; simp; exact Nat.one_le_two_pow
  have hBS : Nat.shiftLeft (mkCtx L t W).ONES (Nat.sub (Nat.sub (mkCtx L t W).W 1) k)
      = ofDig (2 ^ W) (fun _ => 2 ^ (W - 1 - k)) (L + 1) := by
    show (mkCtx L t W).ONES <<< (W - 1 - k) = _
    rw [mkCtx_ONES L t W hW, Nat.shiftLeft_eq, mul_comm, ofDig_smul]; simp
  rw [hMS, hBS]
  show (ofDig (2 ^ W) (bdig (2 ^ (W - 1)) c) (L + 1) >>> k &&& _) + (mkCtx L t W).BIAS - _ = _
  rw [shift_mask hk hd, mkCtx_BIAS L t W hW, ofDig_add, ofDig_sub]
  · apply ofDig_congr
    intro i hi
    exact bdig_shift hk (hc i hi).1
  · intro i _
    have : 2 ^ (W - 1 - k) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_add_left this

/-! ## Truncated evaluation at `B`, a ring homomorphism to `ZMod (B^n)` -/

section ev

open PowerSeries

/-- `f ↦ ∑_{i<n} f_i B^i` in `ZMod (B^n)` -/
noncomputable def ev (B n : ℕ) (f : PowerSeries ℤ) : ZMod (B ^ n) :=
  Polynomial.eval₂ (Int.castRingHom _) (B : ZMod (B ^ n)) (trunc n f)

theorem eval_trunc_coe (B n : ℕ) (P : Polynomial ℤ) :
    Polynomial.eval₂ (Int.castRingHom (ZMod (B ^ n))) (B : ZMod (B ^ n)) (trunc n (P : PowerSeries ℤ))
      = Polynomial.eval₂ (Int.castRingHom _) (B : ZMod (B ^ n)) P := by
  have hdvd : Polynomial.X ^ n ∣ P - trunc n (P : PowerSeries ℤ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  obtain ⟨Q, hQ⟩ := hdvd
  have : P = trunc n (P : PowerSeries ℤ) + Polynomial.X ^ n * Q := by rw [← hQ]; ring
  conv_rhs => rw [this]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have h0 : ((B : ZMod (B ^ n)) ^ n) = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [h0, zero_mul, add_zero]

theorem ev_mul (B n : ℕ) (f g : PowerSeries ℤ) : ev B n (f * g) = ev B n f * ev B n g := by
  unfold ev
  rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, eval_trunc_coe, Polynomial.eval₂_mul]

theorem ev_add (B n : ℕ) (f g : PowerSeries ℤ) : ev B n (f + g) = ev B n f + ev B n g := by
  unfold ev; simp [map_add, Polynomial.eval₂_add]

theorem ev_sub (B n : ℕ) (f g : PowerSeries ℤ) : ev B n (f - g) = ev B n f - ev B n g := by
  unfold ev; simp [map_sub, Polynomial.eval₂_sub]

theorem ev_X_pow (B n k : ℕ) : ev B n (X ^ k) = (B : ZMod (B ^ n)) ^ k := by
  unfold ev
  by_cases hk : k < n
  · rw [show (X : PowerSeries ℤ) ^ k = ((Polynomial.X ^ k : Polynomial ℤ) : PowerSeries ℤ) by simp,
      eval_trunc_coe]
    simp
  · have : trunc n ((X : PowerSeries ℤ) ^ k) = 0 := by
      ext d; simp [coeff_trunc, coeff_X_pow]; omega
    rw [this, Polynomial.eval₂_zero]
    have h0 : ((B : ZMod (B ^ n)) ^ n) = 0 := by
      rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    rw [show k = n + (k - n) by omega, pow_add, h0, zero_mul]

theorem ev_one (B n : ℕ) : ev B n 1 = 1 := by
  have := ev_X_pow B n 0; simpa using this

theorem ev_C (B m : ℕ) (a : ℤ) : ev B (m + 1) (C a) = (a : ZMod (B ^ (m + 1))) := by
  unfold ev
  rw [show (C a : PowerSeries ℤ) = ((Polynomial.C a : Polynomial ℤ) : PowerSeries ℤ) from
    (Polynomial.coe_C a).symm, eval_trunc_coe]
  simp

/-- the integer behind `ev`: the sum of the first `m + 1` terms -/
theorem ev_eq_sum (B m : ℕ) (f : PowerSeries ℤ) :
    ev B (m + 1) f = ((∑ i ∈ range (m + 1), coeff i f * (B : ℤ) ^ i : ℤ) : ZMod (B ^ (m + 1))) := by
  unfold ev
  erw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom (ZMod (B ^ (m + 1)))) (natDegree_trunc_lt f m)]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  simp [coeff_trunc, mem_range.1 hi]

end ev

/-! ## Residue semantics of the ring operations -/

section rep

open PowerSeries

/-- `N` represents the residue `e`: `N ≡ BIAS + e (mod B^(L+1))`, `B = 2^W` -/
def RepE (L t W N : ℕ) (e : ZMod ((2 ^ W) ^ (L + 1))) : Prop :=
  N < (2 ^ W) ^ (L + 1) ∧ (N : ZMod ((2 ^ W) ^ (L + 1))) = ((mkCtx L t W).BIAS : ZMod _) + e

/-- `N` represents the series `f`: `N ≡ BIAS + ∑_{i ≤ L} f_i B^i (mod B^(L+1))` -/
def Rep (L t W N : ℕ) (f : PowerSeries ℤ) : Prop := RepE L t W N (ev (2 ^ W) (L + 1) f)

theorem mask_eq (L t W x : ℕ) : Nat.land x (mkCtx L t W).MASK = x % (2 ^ W) ^ (L + 1) := by
  rw [mkCtx_MASK, ← pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod x _

theorem BIAS_lt {L t W : ℕ} (hW : 0 < W) : (mkCtx L t W).BIAS < (2 ^ W) ^ (L + 1) := by
  rw [mkCtx_BIAS L t W hW]
  apply ofDig_lt
  intro i _
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem cast_two_pow_K (L W s : ℕ) :
    ((2 ^ (W * (L + 1) + s) : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) = 0 := by
  have h : (2 : ℕ) ^ (W * (L + 1) + s) = (2 ^ W) ^ (L + 1) * 2 ^ s := by rw [pow_add, pow_mul]
  rw [h, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem sub1_repE {L t W N k : ℕ} {e : ZMod ((2 ^ W) ^ (L + 1))} (h : RepE L t W N e) :
    RepE L t W ((mkCtx L t W).sub1 N k) (e * (1 - (2 ^ W : ℕ) ^ k)) := by
  obtain ⟨hN, hc⟩ := h
  unfold Ctx.sub1
  rw [mask_eq]
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  rw [ZMod.natCast_mod]
  have hle : Nat.shiftLeft N (Nat.mul (mkCtx L t W).W k) ≤
      Nat.add (Nat.add N (Nat.shiftLeft (mkCtx L t W).BIAS (Nat.mul (mkCtx L t W).W k)))
        (Nat.shiftLeft 1 (Nat.add (mkCtx L t W).K (Nat.mul (mkCtx L t W).W k))) := by
    show N <<< (W * k) ≤ N + (mkCtx L t W).BIAS <<< (W * k) + 1 <<< (W * (L + 1) + W * k)
    simp only [Nat.shiftLeft_eq, one_mul]
    have : N * 2 ^ (W * k) ≤ 2 ^ (W * (L + 1) + W * k) := by
      rw [pow_add]; apply Nat.mul_le_mul_right; rw [pow_mul]; exact hN.le
    omega
  rw [show Nat.sub _ _ = _ - _ from rfl, Nat.cast_sub hle]
  show ((N + (mkCtx L t W).BIAS <<< (W * k) + 1 <<< (W * (L + 1) + W * k) : ℕ) :
      ZMod ((2 ^ W) ^ (L + 1))) - ((N <<< (W * k) : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) = _
  simp only [Nat.shiftLeft_eq, one_mul, Nat.cast_add, Nat.cast_mul, cast_two_pow_K, add_zero]
  rw [hc]
  push_cast
  rw [pow_mul]
  ring

theorem add1_repE {L t W N k : ℕ} (hW : 0 < W) {e : ZMod ((2 ^ W) ^ (L + 1))}
    (h : RepE L t W N e) :
    RepE L t W ((mkCtx L t W).add1 N k) (e * (1 + (2 ^ W : ℕ) ^ k)) := by
  obtain ⟨hN, hc⟩ := h
  unfold Ctx.add1
  rw [mask_eq]
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  rw [ZMod.natCast_mod]
  have hle : Nat.shiftLeft (mkCtx L t W).BIAS (Nat.mul (mkCtx L t W).W k) ≤
      Nat.add (Nat.add N (Nat.shiftLeft N (Nat.mul (mkCtx L t W).W k)))
        (Nat.shiftLeft 1 (Nat.add (mkCtx L t W).K (Nat.mul (mkCtx L t W).W k))) := by
    show (mkCtx L t W).BIAS <<< (W * k) ≤ N + N <<< (W * k) + 1 <<< (W * (L + 1) + W * k)
    simp only [Nat.shiftLeft_eq, one_mul]
    have : (mkCtx L t W).BIAS * 2 ^ (W * k) ≤ 2 ^ (W * (L + 1) + W * k) := by
      rw [pow_add]; apply Nat.mul_le_mul_right; rw [pow_mul]; exact (BIAS_lt hW).le
    omega
  rw [show Nat.sub _ _ = _ - _ from rfl, Nat.cast_sub hle]
  show ((N + N <<< (W * k) + 1 <<< (W * (L + 1) + W * k) : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) -
    (((mkCtx L t W).BIAS <<< (W * k) : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) = _
  simp only [Nat.shiftLeft_eq, one_mul, Nat.cast_add, Nat.cast_mul, cast_two_pow_K, add_zero]
  rw [hc]
  push_cast
  rw [pow_mul]
  ring

theorem B_pow_eq_zero {L W k : ℕ} (hk : L < k) :
    ((2 ^ W : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) ^ k = 0 := by
  have h0 : ((2 ^ W : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) ^ (L + 1) = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  obtain ⟨r, rfl⟩ : ∃ r, k = L + 1 + r := ⟨k - (L + 1), by omega⟩
  rw [pow_add (((2 ^ W : ℕ) : ZMod ((2 ^ W) ^ (L + 1)))) (L + 1) r, h0, zero_mul]

theorem B_pow_nilpotent {L W k : ℕ} (hk : 0 < k) :
    IsNilpotent (((2 ^ W : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) ^ k) :=
  ⟨L + 1, by
    rw [← pow_mul (((2 ^ W : ℕ) : ZMod ((2 ^ W) ^ (L + 1)))) k (L + 1)]
    exact B_pow_eq_zero (by have := Nat.mul_le_mul_right (L + 1) hk; omega)⟩

/-- the doubling loop divides by `1 - B^j` -/
theorem invLoop_repE {L t W : ℕ} (hW : 0 < W) :
    ∀ (fuel j N : ℕ) (e : ZMod ((2 ^ W) ^ (L + 1))), 0 < j → L < j * 2 ^ fuel →
      RepE L t W N e → ∃ e', RepE L t W ((mkCtx L t W).invLoop N j fuel) e' ∧
        e' * (1 - (2 ^ W : ℕ) ^ j) = e := by
  intro fuel
  induction fuel with
  | zero =>
    intro j N e _ hj h
    refine ⟨e, h, ?_⟩
    rw [B_pow_eq_zero (by simpa using hj)]; ring
  | succ fuel ih =>
    intro j N e hj0 hj h
    by_cases hLj : L < j
    · have : (mkCtx L t W).invLoop N j (fuel + 1) = N := by
        show (bif Nat.blt (mkCtx L t W).L j then N else _) = N
        rw [show Nat.blt (mkCtx L t W).L j = true from Nat.blt_eq.mpr hLj]; rfl
      rw [this]
      refine ⟨e, h, ?_⟩
      rw [B_pow_eq_zero hLj]; ring
    · have : (mkCtx L t W).invLoop N j (fuel + 1) =
          (mkCtx L t W).invLoop ((mkCtx L t W).add1 N j) (Nat.mul 2 j) fuel := by
        show (bif Nat.blt (mkCtx L t W).L j then N else _) = _
        rw [show Nat.blt (mkCtx L t W).L j = false from
          Bool.eq_false_iff.mpr (fun h' => hLj (Nat.blt_eq.mp h'))]; rfl
      rw [this]
      obtain ⟨e', h', he'⟩ := ih (Nat.mul 2 j) _ _ (by show 0 < 2 * j; omega)
        (by show L < 2 * j * 2 ^ fuel; rw [pow_succ] at hj; linarith) (add1_repE hW h)
      refine ⟨e', h', ?_⟩
      have hu : IsUnit (1 + ((2 ^ W : ℕ) : ZMod ((2 ^ W) ^ (L + 1))) ^ j) :=
        (B_pow_nilpotent hj0).isUnit_one_add
      apply hu.mul_right_cancel
      rw [show Nat.mul 2 j = j * 2 from Nat.mul_comm 2 j, pow_mul] at he'
      rw [← he']; ring

/-- the unit `1 - B^k` of `ZMod (B^(L+1))` -/
noncomputable def U (L W k : ℕ) (hk : 0 < k) : (ZMod ((2 ^ W) ^ (L + 1)))ˣ :=
  (by
    have := (B_pow_nilpotent (L := L) (W := W) hk).neg.isUnit_one_add
    exact this.unit)

theorem U_val (L W k : ℕ) (hk : 0 < k) :
    (U L W k hk : ZMod ((2 ^ W) ^ (L + 1))) = 1 - ((2 ^ W : ℕ) : ZMod _) ^ k := by
  unfold U; simp [IsUnit.unit_spec, sub_eq_add_neg]

/-- `binom` multiplies by `1 - B^k` (`e = true`) or divides by it -/
theorem binom_repE {L t W N k : ℕ} (hW : 0 < W) (hk : 0 < k) (hL : L < 2 ^ 14) (b : Bool)
    {x : ZMod ((2 ^ W) ^ (L + 1))} (h : RepE L t W N x) :
    RepE L t W ((mkCtx L t W).binom N k b)
      (x * ((if b then U L W k hk else (U L W k hk)⁻¹ : (ZMod ((2 ^ W) ^ (L + 1)))ˣ) : ZMod _)) := by
  unfold Ctx.binom
  by_cases hLk : L < k
  · have hb : Nat.blt (mkCtx L t W).L k = true := Nat.blt_eq.mpr hLk
    rw [hb]
    simp only [cond_true]
    have hU : (U L W k hk : ZMod ((2 ^ W) ^ (L + 1))) = 1 := by
      rw [U_val, B_pow_eq_zero hLk, sub_zero]
    have hU1 : U L W k hk = 1 := Units.ext hU
    cases b <;> simpa [hU1] using h
  · have hb : Nat.blt (mkCtx L t W).L k = false :=
      Bool.eq_false_iff.mpr (fun h' => hLk (Nat.blt_eq.mp h'))
    rw [hb]
    simp only [cond_false]
    cases b with
    | true =>
      simp only [cond_true, if_true]
      rw [U_val]
      exact sub1_repE h
    | false =>
      simp only [cond_false, Bool.false_eq_true, if_false]
      obtain ⟨e', h', he'⟩ := invLoop_repE (t := t) hW 14 k N x hk
        (by have : 2 ^ 14 ≤ k * 2 ^ 14 := Nat.le_mul_of_pos_left _ hk; omega) h
      have : e' = x * ((U L W k hk)⁻¹ : (ZMod ((2 ^ W) ^ (L + 1)))ˣ) := by
        rw [← he', ← U_val L W k hk, mul_assoc, Units.mul_inv, mul_one]
      rw [← this]; exact h'

end rep

/-! ## The slot range check -/

theorem xor_low_top {w : ℕ} (hw : 0 < w) : (2 ^ (w - 1) - 1) ^^^ (2 ^ w - 1) = 2 ^ (w - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases h1 : j < w - 1
  · have : j < w := by omega
    have h3 : ¬ (w - 1 = j) := by omega
    simp [h1, this, h3]
  · by_cases h2 : j < w
    · have : w - 1 = j := by omega
      simp [h1, h2, this]
    · have : ¬ (w - 1 = j) := by omega
      simp [h1, h2, this]

theorem two_cases_of_xor {w y : ℕ} (hw : 0 < w) (hy : y < 2 ^ w)
    (h : y ^^^ (2 ^ (w - 1) - 1) = ((y ^^^ (2 ^ (w - 1) - 1)) % 2) * (2 ^ w - 1)) :
    y = 2 ^ (w - 1) - 1 ∨ y = 2 ^ (w - 1) := by
  rcases Nat.mod_two_eq_zero_or_one (y ^^^ (2 ^ (w - 1) - 1)) with h0 | h0
  · rw [h0, zero_mul] at h
    left
    have := congrArg (· ^^^ (2 ^ (w - 1) - 1)) h
    simpa [Nat.xor_assoc, Nat.xor_self] using this
  · rw [h0, one_mul] at h
    right
    have := congrArg (· ^^^ (2 ^ (w - 1) - 1)) h
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    rw [this, Nat.xor_comm, xor_low_top hw]

/-- a passing range check bounds every digit: `h - 2^r ≤ u_i < h + 2^r` -/
theorem rangeOK_spec {L t W r : ℕ} (hr : r < W) {u : ℕ → ℕ} (hu : ∀ i < L + 1, u i < 2 ^ W)
    (h : (mkCtx L t W).rangeOK (ofDig (2 ^ W) u (L + 1)) r = true) :
    ∀ i < L + 1, 2 ^ (W - 1) - 2 ^ r ≤ u i ∧ u i < 2 ^ (W - 1) + 2 ^ r := by
  have hW : 0 < W := by omega
  have hwr : 0 < W - r := by omega
  unfold Ctx.rangeOK at h
  simp only [mkCtx_W] at h
  have hones := mkCtx_ONES L t W hW
  rw [hones] at h
  have e1 : Nat.sub (Nat.shiftLeft 1 (Nat.sub W r)) 1 = 2 ^ (W - r) - 1 := by
    show 1 <<< (W - r) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]
  have e2 : Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub W r) 1)) 1 = 2 ^ (W - r - 1) - 1 := by
    show 1 <<< (W - r - 1) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]
  rw [e1, e2] at h
  have m1 : Nat.mul (ofDig (2 ^ W) (fun _ => 1) (L + 1)) (2 ^ (W - r) - 1)
      = ofDig (2 ^ W) (fun _ => 2 ^ (W - r) - 1) (L + 1) := by
    rw [show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, mul_comm, ofDig_smul]; simp
  have m2 : Nat.mul (ofDig (2 ^ W) (fun _ => 1) (L + 1)) (2 ^ (W - r - 1) - 1)
      = ofDig (2 ^ W) (fun _ => 2 ^ (W - r - 1) - 1) (L + 1) := by
    rw [show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, mul_comm, ofDig_smul]; simp
  rw [m1, m2] at h
  have pw : ∀ a, a ≤ W → 2 ^ a - 1 < 2 ^ W := fun a ha => by
    have : 2 ^ a ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) ha
    have : 0 < 2 ^ a := by positivity
    omega
  have hy : ∀ i < L + 1, u i >>> r < 2 ^ (W - r) := fun i hi => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      Nat.sub_add_cancel hr.le]; exact hu i hi
  have hyW : ∀ i < L + 1, u i >>> r < 2 ^ W := fun i hi =>
    lt_of_lt_of_le (hy i hi) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hY : Nat.land (Nat.shiftRight (ofDig (2 ^ W) u (L + 1)) r)
      (ofDig (2 ^ W) (fun _ => 2 ^ (W - r) - 1) (L + 1)) = ofDig (2 ^ W) (fun i => u i >>> r) (L + 1) :=
    shift_mask hr hu
  rw [hY] at h
  have hxd : ∀ i < L + 1, (u i >>> r) ^^^ (2 ^ (W - r - 1) - 1) < 2 ^ W := fun i hi =>
    Nat.xor_lt_two_pow (hyW i hi) (pw _ (by omega))
  have hX : Nat.xor (ofDig (2 ^ W) (fun i => u i >>> r) (L + 1))
      (ofDig (2 ^ W) (fun _ => 2 ^ (W - r - 1) - 1) (L + 1))
      = ofDig (2 ^ W) (fun i => (u i >>> r) ^^^ (2 ^ (W - r - 1) - 1)) (L + 1) :=
    ofDig_xor hW hyW (fun i _ => pw _ (by omega))
  rw [hX] at h
  have hone : ∀ i < L + 1, (fun _ => 1) i < 2 ^ W := fun i _ => Nat.one_lt_two_pow (by omega)
  rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, ofDig_land hW hxd hone] at h
  have hbeq := Nat.eq_of_beq_eq_true h
  have hrhs : Nat.mul (ofDig (2 ^ W) (fun i => ((u i >>> r) ^^^ (2 ^ (W - r - 1) - 1)) &&& 1) (L + 1))
      (2 ^ (W - r) - 1) = ofDig (2 ^ W) (fun i =>
        (((u i >>> r) ^^^ (2 ^ (W - r - 1) - 1)) % 2) * (2 ^ (W - r) - 1)) (L + 1) := by
    rw [show ∀ a b : ℕ, Nat.mul a b = a * b from fun _ _ => rfl, mul_comm, ofDig_smul]
    apply ofDig_congr; intro i _; rw [Nat.and_one_is_mod, mul_comm]
  rw [hrhs] at hbeq
  have hdig := ofDig_inj hxd (fun i _ => by
    have : ((u i >>> r) ^^^ (2 ^ (W - r - 1) - 1)) % 2 ≤ 1 := by omega
    have : ((u i >>> r) ^^^ (2 ^ (W - r - 1) - 1)) % 2 * (2 ^ (W - r) - 1) ≤ 2 ^ (W - r) - 1 := by
      nlinarith
    exact lt_of_le_of_lt this (pw _ (by omega))) hbeq
  intro i hi
  have hc := two_cases_of_xor hwr (hy i hi) (by rw [show W - r - 1 = W - r - 1 from rfl]; exact hdig i hi)
  have hsplit : 2 ^ (W - 1) = 2 ^ (W - r - 1) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (W - r - 1) := by positivity
  have hdivmod := Nat.div_add_mod (u i) (2 ^ r)
  have hmod := Nat.mod_lt (u i) (show 0 < 2 ^ r by positivity)
  rw [Nat.shiftRight_eq_div_pow] at hc
  rcases hc with hc | hc
  · rw [hc] at hdivmod
    constructor
    · rw [hsplit]
      have : 2 ^ r * (2 ^ (W - r - 1) - 1) = 2 ^ (W - r - 1) * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_sub, mul_one, mul_comm]
      omega
    · rw [hsplit]
      have : 2 ^ r * (2 ^ (W - r - 1) - 1) + 2 ^ r = 2 ^ (W - r - 1) * 2 ^ r := by
        rw [Nat.mul_sub, mul_one, mul_comm, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_left _ hpos
      omega
  · rw [hc] at hdivmod
    constructor
    · rw [hsplit]
      have : 2 ^ r * 2 ^ (W - r - 1) = 2 ^ (W - r - 1) * 2 ^ r := mul_comm _ _
      omega
    · rw [hsplit]
      have : 2 ^ r * 2 ^ (W - r - 1) = 2 ^ (W - r - 1) * 2 ^ r := mul_comm _ _
      omega

/-! ## Spreading for the large-prime multiplication -/

theorem onesSq_eq (sq : ℕ) : ∀ f n, n < 2 ^ f → onesSq sq f n = ofDig (2 ^ sq) (fun _ => 1) n := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; rfl
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; rfl
    have hb : Nat.beq n 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
    have hh : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    have IH := ih (n / 2) hh
    have hsum : ∀ h, ofDig (2 ^ sq) (fun _ => 1) (2 * h)
        = ofDig (2 ^ sq) (fun _ => 1) h + ofDig (2 ^ sq) (fun _ => 1) h * 2 ^ (sq * h) := by
      intro h
      unfold ofDig
      rw [two_mul, sum_range_add, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [one_mul]
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    unfold onesSq
    simp only [hb, cond_false]
    show (bif Nat.beq (n % 2) 1 then _ else _) = _
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have hbm : Nat.beq (n % 2) 1 = false := by rw [hm]; rfl
      rw [hbm]
      show onesSq sq f (n / 2) + onesSq sq f (n / 2) <<< (sq * (n / 2)) = _
      rw [IH, Nat.shiftLeft_eq, ← hsum]
      congr 1; omega
    · have hbm : Nat.beq (n % 2) 1 = true := by rw [hm]; rfl
      rw [hbm]
      show onesSq sq f (n / 2) + onesSq sq f (n / 2) <<< (sq * (n / 2)) + 1 <<< (sq * (2 * (n / 2))) = _
      rw [IH, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← hsum, one_mul]
      have : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [this]
      unfold ofDig
      rw [sum_range_succ, one_mul, pow_mul]

theorem window_of_split {X A s u C : ℕ} (hX : X = A + 2 ^ s * (u + 2 ^ 16 * C))
    (hA : A < 2 ^ s) (hu : u < 2 ^ 16) : X / 2 ^ s % 2 ^ 16 = u := by
  subst hX
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

theorem ones_split (b : ℕ) {j m : ℕ} (hj : j < m) :
    ofDig b (fun _ => 1) m = ofDig b (fun _ => 1) j + b ^ j + b ^ j * b * ofDig b (fun _ => 1) (m - (j + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
  simp only [Nat.add_sub_cancel_left]
  unfold ofDig
  rw [sum_range_add, sum_range_succ, mul_sum]
  simp only [one_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_succ, ← pow_add]

theorem geom_ones_lt {e j : ℕ} (he : 1 ≤ e) (hj : 1 ≤ j) :
    ofDig (2 ^ e) (fun _ => 1) j < 2 ^ (e * (j - 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => unfold ofDig; simp
  | succ k ih =>
    unfold ofDig at ih ⊢
    rw [sum_range_succ]
    simp only [one_mul] at ih ⊢
    have h1 : 2 ^ (e * k + 1) ≤ 2 ^ (e * (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by
      rw [mul_add, mul_one]; omega)
    have h2 : (2 ^ e) ^ (k + 1) = 2 ^ (e * (k + 1)) := by rw [← pow_mul]
    have h3 : 2 ^ (e * (k + 1) + 1) = 2 ^ (e * (k + 1)) + 2 ^ (e * (k + 1)) := by
      rw [pow_succ]; ring
    omega

/-- one window of the spreading product: with `g = ∑_{i<m} u_i 2^{16 i}` and
`X = g ∑_{j<m} 2^{(sq-16) j}`, bits `[sq j, sq j + 16)` of `X` hold `u_j` -/
theorem spread_window {sq m : ℕ} (hsq : 16 * (m + 2) ≤ sq) {u : ℕ → ℕ} (hu : ∀ i < m, u i < 2 ^ 16)
    {j : ℕ} (hj : j < m) :
    ofDig (2 ^ 16) u m * ofDig (2 ^ (sq - 16)) (fun _ => 1) m / 2 ^ (sq * j) % 2 ^ 16 = u j := by
  set g := ofDig (2 ^ 16) u m with hg
  have hglt : g < 2 ^ (16 * m) := by rw [pow_mul]; exact ofDig_lt hu
  set e := sq - 16 * (j + 2) with he
  -- the powers of two involved, as products of four atoms
  set P := 2 ^ (16 * j) with hP
  set Q := 2 ^ ((sq - 16) * j) with hQ
  set T : ℕ := 2 ^ 16 with hT
  set E := 2 ^ e with hE
  have hPQ : 2 ^ (sq * j) = P * Q := by
    rw [hP, hQ, ← pow_add]; congr 1
    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
  have hPT : 2 ^ (16 * (j + 1)) = P * T := by rw [hP, hT, ← pow_add]; ring_nf
  have hS16 : 2 ^ (sq - 16) = T * P * E := by
    rw [hT, hP, hE, ← pow_add, ← pow_add]; congr 1; omega
  -- split g around digit j
  set glo := g % P with hglo
  set gh := g / (P * T) with hgh
  have hgsplit : g = glo + P * (u j + T * gh) := by
    have h1 := Nat.mod_add_div g P
    have h2 := Nat.mod_add_div (g / P) T
    have h3 : g / P % T = u j := by
      rw [hP, hT, pow_mul]; exact ofDig_digit hu hj
    have h4 : g / P / T = gh := by rw [Nat.div_div_eq_div_mul]
    rw [h3, h4] at h2
    nth_rewrite 1 [← h1]; rw [← h2]
  -- split the multiplier sum around j
  set Sj := ofDig (2 ^ (sq - 16)) (fun _ => 1) j with hSj
  set R := ofDig (2 ^ (sq - 16)) (fun _ => 1) (m - (j + 1)) with hR
  have hsum : ofDig (2 ^ (sq - 16)) (fun _ => 1) m = Sj + Q + Q * (T * P * E) * R := by
    rw [ones_split _ hj, hSj, hR, hQ, ← hS16, pow_mul]
  -- the low part, below 2^(sq j)
  have hAlt : g * Sj + glo * Q < P * Q := by
    have hlo : glo < P := Nat.mod_lt _ (by positivity)
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · have : Sj = 0 := by rw [hSj, h0]; rfl
      have hP1 : P = 1 := by rw [hP, h0]; rfl
      have h0' : glo = 0 := by rw [hP1] at hlo; omega
      rw [this, hP1, h0']; simp only [mul_zero, zero_mul, add_zero, one_mul]; positivity
    · have hS := geom_ones_lt (e := sq - 16) (j := j) (by omega) hpos
      rw [← hSj] at hS
      have e1 : g * Sj < Q := by
        calc g * Sj ≤ 2 ^ (16 * m) * 2 ^ ((sq - 16) * (j - 1) + 1) :=
              Nat.mul_le_mul hglt.le hS.le
          _ = 2 ^ (16 * m + (sq - 16) * (j - 1) + 1) := by rw [← pow_add]; ring_nf
          _ < Q := by
            rw [hQ]; apply Nat.pow_lt_pow_right (by norm_num)
            have : (sq - 16) * (j - 1) + (sq - 16) = (sq - 16) * j := by
              rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ j from hpos)]
            omega
      have e2 : glo * Q + Q ≤ P * Q := by
        rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hlo
      omega
  have hu' := hu j hj
  apply window_of_split (A := g * Sj + glo * Q) (C := gh + g * E * R) _ (by rw [hPQ]; exact hAlt) hu'
  rw [hsum, hPQ, ← hT]
  clear_value glo gh
  rw [hgsplit]
  ring

/-- keeping the low 16 bits of every `sq`-bit slot -/
theorem land_window {sq m : ℕ} (hsq : 16 ≤ sq) (X : ℕ) :
    X &&& ofDig (2 ^ sq) (fun _ => 2 ^ 16 - 1) m
      = ofDig (2 ^ sq) (fun j => X / 2 ^ (sq * j) % 2 ^ 16) m := by
  have hpos : 0 < sq := by omega
  have h16 : 2 ^ 16 ≤ 2 ^ sq := Nat.pow_le_pow_right (by norm_num) hsq
  have hd1 : ∀ i < m, (fun _ => 2 ^ 16 - 1) i < 2 ^ sq := fun i _ => by simp only; omega
  have hd2 : ∀ i < m, (fun j => X / 2 ^ (sq * j) % 2 ^ 16) i < 2 ^ sq := fun i _ => by
    simp only; exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) h16
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_land, testBit_ofDig hpos hd1, testBit_ofDig hpos hd2]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have hb : b % sq + sq * (b / sq) = b := Nat.mod_add_div b sq
  rw [hb]
  cases decide (b < sq * m) <;> cases decide (b % sq < 16) <;> simp

theorem ones_lt_pow {e m : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) :
    ofDig (2 ^ e) (fun _ => 1) m < 2 ^ (e * (m - 1) + 1) := geom_ones_lt he hm

theorem mulP_repE {L t W N q k0 m1 len : ℕ} (hW : 16 ≤ W) (hq : 0 < q) (hm : m1 < 2 ^ 40)
    (hsq : 16 * (m1 + 2) ≤ W * q) (hmL : (m1 - 1) * q ≤ L) {u : ℕ → ℕ} (hu : ∀ i < m1, u i < 2 ^ 16)
    {x : ZMod ((2 ^ W) ^ (L + 1))} (h : RepE L t W N x) :
    RepE L t W ((mkCtx L t W).mulP N q ⟨ofDig (2 ^ 16) u m1, len⟩ k0 m1)
      (x * ((k0 : ZMod _) + ∑ j ∈ range m1,
        (((u j : ℤ) - 2 ^ 15 : ℤ) : ZMod ((2 ^ W) ^ (L + 1))) * ((2 ^ W : ℕ) : ZMod _) ^ (q * j))) := by
  obtain ⟨hN, hc⟩ := h
  have hW0 : 0 < W := by omega
  set M := (2 ^ W) ^ (L + 1) with hM
  have hMpos : 0 < M := by positivity
  have hOn : onesSq (W * q) 40 m1 = ofDig (2 ^ (W * q)) (fun _ => 1) m1 :=
    onesSq_eq _ _ _ (by omega)
  have hOn2 : onesSq (W * q - 16) 40 m1 = ofDig (2 ^ (W * q - 16)) (fun _ => 1) m1 :=
    onesSq_eq _ _ _ (by omega)
  have hSp : (ofDig (2 ^ 16) u m1 * onesSq (W * q - 16) 40 m1) &&&
      (65535 * onesSq (W * q) 40 m1) = ofDig (2 ^ (W * q)) u m1 := by
    rw [hOn, hOn2]
    have h65 : 65535 * ofDig (2 ^ (W * q)) (fun _ => 1) m1
        = ofDig (2 ^ (W * q)) (fun _ => 2 ^ 16 - 1) m1 := by
      rw [ofDig_smul]; exact ofDig_congr fun _ _ => by norm_num
    rw [h65, land_window (by omega)]
    exact ofDig_congr fun j hj => spread_window hsq hu hj
  -- 2^15 * On fits below M
  have hOnle : 32768 * ofDig (2 ^ (W * q)) (fun _ => 1) m1 ≤ M := by
    rcases Nat.eq_zero_or_pos m1 with h0 | h1
    · subst h0; simp [ofDig]
    · have := ones_lt_pow (e := W * q) (m := m1) (by nlinarith) h1
      have h2 : 32768 * 2 ^ (W * q * (m1 - 1) + 1) ≤ M := by
        rw [hM, ← pow_mul, show (32768 : ℕ) = 2 ^ 15 by norm_num, ← pow_add]
        apply Nat.pow_le_pow_right (by norm_num)
        have : W * q * (m1 - 1) ≤ W * L := by
          rw [mul_assoc]; apply Nat.mul_le_mul_left; rw [mul_comm]; exact hmL
        nlinarith
      nlinarith
  have hT : (mkCtx L t W).MASK + 1 = M := by
    rw [mkCtx_MASK, hM, ← pow_mul]
    have : 0 < 2 ^ (W * (L + 1)) := by positivity
    omega
  have hB := BIAS_lt (L := L) (t := t) hW0
  unfold Ctx.mulP
  simp only [mkCtx_W, show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl,
    show ∀ a b, Nat.sub a b = a - b from fun _ _ => rfl,
    show ∀ a b, Nat.mul a b = a * b from fun _ _ => rfl,
    show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl]
  have hmask : ∀ y, y &&& (mkCtx L t W).MASK = y % M := fun y => mask_eq L t W y
  rw [hSp, hOn, hT, hmask, hmask, hmask]
  refine ⟨Nat.mod_lt _ hMpos, ?_⟩
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [hc]
  simp only [ZMod.natCast_self, add_zero, add_sub_cancel_left]
  unfold ofDig
  push_cast
  simp only [sub_mul, sum_sub_distrib, one_mul, ← pow_mul, ← mul_assoc, ← Finset.mul_sum]
  ring

end MolProof
