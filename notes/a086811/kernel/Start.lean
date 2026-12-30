import Split
/-!
# The initial state of the walk
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

open PowerSeries

theorem Tz_empty (z : Bool) : Tz ∅ z = bp 1 z := by
  rw [Tz_prod]; simp [pr]

/-- `α₀ = 2^F` in the first slot -/
def α0 (F : ℕ) (i : ℕ) : ℤ := if i = 0 then 2 ^ F else 0

theorem sval_α0 (B F L : ℕ) : sval B (α0 F) (L + 1) = 2 ^ F := by
  unfold sval α0
  rw [sum_range_succ']; simp

theorem a0_arep {L t W F : ℕ} (hW : 0 < W) (hF : F + 1 < W) :
    ARep L W (Nat.add (mkCtx L t W).BIAS (Nat.shiftLeft 1 F)) (α0 F) := by
  have hr : ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ α0 F i ∧ α0 F i < 2 ^ (W - 1) := by
    intro i _
    have : (2 : ℤ) ^ F < 2 ^ (W - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h1 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    have h2 : (0 : ℤ) < 2 ^ F := by positivity
    unfold α0; split_ifs <;> constructor <;> linarith
  refine ⟨?_, hr⟩
  apply Nat.cast_injective (R := ℤ)
  rw [ofDig_bdig (fun i hi => (hr i hi).1), sval_α0, mkCtx_BIAS L t W hW]
  show ((ofDig (2 ^ W) (fun _ => 2 ^ (W - 1)) (L + 1) + 1 <<< F : ℕ) : ℤ) = _
  rw [Nat.shiftLeft_eq, one_mul]; unfold bias; push_cast; rfl

theorem coeff_Pz_one (z : Bool) (i : ℕ) : -1 ≤ coeff i (Pz 1 z) ∧ coeff i (Pz 1 z) ≤ 1 := by
  cases z
  · simp only [Pz, Bool.false_eq_true, if_false, geom, coeff_mk]; simp
  · simp only [Pz, if_true, map_sub, coeff_one, coeff_X_pow]
    split_ifs <;> simp

theorem init_a {L t W F : ℕ} (hW : 16 ≤ W) (hF : F + 1 < W) (hL : L < 4096) (z : Bool) :
    ∃ α, ARep L W ((mkCtx L t W).binom (Nat.add (mkCtx L t W).BIAS (Nat.shiftLeft 1 F)) 1 z) α ∧
      ∀ i < L + 1, |(α i : ℚ) - coeff i (C (2 ^ F : ℚ) * Tz ∅ z)| ≤ (0 : ℕ) := by
  have hW0 : 0 < W := by omega
  have h := binom_rep (L := L) (t := t) hW0 Nat.one_pos (by omega) z ((a0_arep (t := t) hW0 hF).rep hW0)
  have hmk : PowerSeries.mk (α0 F) = C (2 ^ F : ℤ) := by
    ext i; simp only [coeff_mk, coeff_C, α0]
  rw [hmk] at h
  have hbd : ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ coeff i (C (2 ^ F : ℤ) * Pz 1 z) ∧
      coeff i (C (2 ^ F : ℤ) * Pz 1 z) < 2 ^ (W - 1) := by
    intro i _
    rw [coeff_C_mul]
    obtain ⟨h1, h2⟩ := coeff_Pz_one z i
    have : (2 : ℤ) ^ F < 2 ^ (W - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h0 : (0 : ℤ) < 2 ^ F := by positivity
    constructor <;> nlinarith
  refine ⟨_, rep_digits hW0 h hbd, fun i _ => ?_⟩
  have : ((coeff i (C (2 ^ F : ℤ) * Pz 1 z) : ℤ) : ℚ) = coeff i (C (2 ^ F : ℚ) * Tz ∅ z) := by
    rw [Tz_empty, ← map_Pz Nat.one_pos]
    calc ((coeff i (C (2 ^ F : ℤ) * Pz 1 z) : ℤ) : ℚ)
        = coeff i (PowerSeries.map (Int.castRingHom ℚ) (C (2 ^ F : ℤ) * Pz 1 z)) := by
          rw [PowerSeries.coeff_map]; rfl
      _ = _ := by rw [map_mul, PowerSeries.map_C]; simp
  simp only [this, sub_self, abs_zero, Nat.cast_zero, le_refl]

/-- the start of `G`: the constant `1` -/
theorem g_start_good (len : ℕ) (hl : 0 < len) :
    Good ⟨Nat.add (Nat.mul 32768 (onesG len)) 1, len⟩ 1 := by
  set γ : ℕ → ℤ := fun i => if i = 0 then 1 else 0 with hγ
  have hr : ∀ i < len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14 := by
    intro i _; simp only [hγ]; split_ifs <;> norm_num
  refine ⟨γ, ⟨?_, fun i hi => by have := hr i hi; constructor <;> linarith⟩, hr, fun i _ => ?_⟩
  · apply Nat.cast_injective (R := ℤ)
    rw [ofDig_bdig (fun i hi => by have := hr i hi; push_cast; linarith)]
    rw [biasG]
    obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
    unfold sval; rw [sum_range_succ']; simp [hγ]
  · simp only [hγ, coeff_one]; split_ifs <;> simp

theorem terms_start (L m : ℕ) : TermsOK L ∅ m [(1, true)] :=
  ⟨[∅], rfl, List.nodup_singleton _, fun U hU => by simp at hU; simp [hU],
    fun U hU _ => by rw [Finset.subset_empty.1 hU]; simp⟩

end MolProof
