import Checks
/-!
# The final arithmetic: `b 3076 3079 < 0`
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

def costZ (t p : ℕ) : ℤ := if p ∣ t then 0 else p

/-- `∏_{p ∈ B} (cost t p + λ p)` as an integer the kernel computes -/
def bfacZ (t L : ℕ) : ℤ :=
  (costZ t 2 + if L % 2 = 0 then 1 else -1) *
    ((oddPrimes3076.filter fun p => decide (L < p)).map fun p => costZ t p + 1).prod

theorem bfac_eq (hP : maskOf oddPrimes3076 = primesUpTo 3076) (hnd : nodupM oddPrimes3076 0 = true)
    (t L : ℕ) : ∏ p ∈ Bset 3076 L, ((cost t p : ℚ) + lam L p) = (bfacZ t L : ℚ) := by
  classical
  set T := (oddPrimes3076.filter fun p => decide (L < p)) with hT
  have hTnd : T.Nodup := (nodupM_sound _ _ hnd).filter _
  have hB : Bset 3076 L = insert 2 T.toFinset := by
    ext x
    simp only [Bset, Pset, mem_filter, mem_range, mem_insert, List.mem_toFinset, hT, List.mem_filter,
      mem_oddPrimes hP, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact Or.inl h3
      · by_cases hx : x = 2
        · exact Or.inl hx
        · exact Or.inr ⟨⟨by omega, h2, hx⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2, h3⟩, h4⟩)
      · exact ⟨⟨by norm_num, Nat.prime_two⟩, Or.inl rfl⟩
      · exact ⟨⟨by omega, h2⟩, Or.inr h4⟩
  have hT2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp
    rw [hT, List.mem_filter, mem_oddPrimes hP] at hp
    exact hp.1.2.2
  have h2T : 2 ∉ T.toFinset := fun h => hT2 2 (List.mem_toFinset.1 h) rfl
  rw [hB, prod_insert h2T, List.prod_toFinset _ hTnd]
  unfold bfacZ
  rw [← hT]
  clear_value T
  clear hTnd hB h2T hT
  rw [Int.cast_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold costZ cost lam
    simp only [if_true]
    split_ifs with h1 h2 h2 <;> push_cast <;>
      first
      | (rw [Even.neg_one_pow (Nat.even_iff.2 h2)]; norm_num) | (rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; norm_num)
  · induction T with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Int.cast_mul,
        ih fun q hq => hT2 q (List.mem_cons_of_mem _ hq)]
      refine congrArg₂ (· * ·) ?_ rfl
      unfold cost costZ lam
      rw [if_neg (hT2 p List.mem_cons_self)]
      split_ifs <;> push_cast <;> ring

theorem term_bound (c S1 S2 E1 E2 X1 X2 : ℚ) (h1 : |S1 - X1| ≤ E1) (h2 : |S2 - X2| ≤ E2) :
    c * (X1 + X2) ≤ c * (S1 + S2) + |c| * (E1 + E2) := by
  have : |c * (S1 + S2) - c * (X1 + X2)| ≤ |c| * (E1 + E2) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc |S1 + S2 - (X1 + X2)| = |(S1 - X1) + (S2 - X2)| := by ring_nf
      _ ≤ |S1 - X1| + |S2 - X2| := abs_add_le _ _
      _ ≤ E1 + E2 := add_le_add h1 h2
  have := neg_abs_le (c * (S1 + S2) - c * (X1 + X2))
  linarith

/-- the integer weight of the divisor `t`: `(n / t) · ∏ (cost + λ) · 2^{Σ sh}` -/
def numT (t : ℕ) : ℤ :=
  ((3076 / t : ℕ) : ℤ) * bfacZ t (3076 / t) * 2 ^ allSh (setup 3076 t 128 80 true).2.1

theorem t_bound (t D : ℕ) (ht : t ∣ 3076) (hP : maskOf oddPrimes3076 = primesUpTo 3076)
    (hnd : nodupM oddPrimes3076 0 = true) (hchk : lvCheck 3076 t 128 80 D = true)
    {S1 S2 : ℤ} {E1 E2 : ℕ} (h1 : runAll 3076 t 128 80 true = ⟨S1, E1, true⟩)
    (h2 : runAll 3076 t 128 80 false = ⟨S2, E2, true⟩) :
    (3076 : ℚ) / 2 * ((1 / (t : ℚ)) * ((Vz 3076 t (3076 / t) true + Vz 3076 t (3076 / t) false) *
      ∏ p ∈ Bset 3076 (3076 / t), ((cost t p : ℚ) + lam (3076 / t) p)))
      ≤ ((numT t * (S1 + S2) + |numT t| * ((E1 : ℤ) + E2) : ℤ) : ℚ) / 2 ^ 81 := by
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hL : 3076 / t < 4096 := by have := Nat.div_le_self 3076 t; omega
  have hX : ∀ z : Bool, ∀ (S : ℤ) (E : ℕ), runAll 3076 t 128 80 z = ⟨S, E, true⟩ →
      |(S : ℚ) - 2 ^ 80 / 2 ^ allSh (setup 3076 t 128 80 true).2.1 * Vz 3076 t (3076 / t) z| ≤ (E : ℚ) := by
    intro z S E hr
    obtain ⟨hlv, hwf, _, hpr, hnd', hneed, hA⟩ := lvCheck_sound z hP hchk
    have := run_approx 3076 t 128 80 z (by norm_num) (by norm_num) hL hlv hpr hnd' hneed (by rw [hr])
    rw [exVisit_Vz 3076 t z 80 _ hpr hnd' hwf hA, hr, setup_lv] at this
    exact this
  have hx1 := hX true S1 E1 h1
  have hx2 := hX false S2 E2 h2
  set sh := allSh (setup 3076 t 128 80 true).2.1 with hsh
  rw [bfac_eq hP hnd]
  set X1 := 2 ^ 80 / 2 ^ sh * Vz 3076 t (3076 / t) true
  set X2 := 2 ^ 80 / 2 ^ sh * Vz 3076 t (3076 / t) false
  have hV1 : Vz 3076 t (3076 / t) true = 2 ^ sh / 2 ^ 80 * X1 := by
    simp only [X1]; field_simp
  have hV2 : Vz 3076 t (3076 / t) false = 2 ^ sh / 2 ^ 80 * X2 := by
    simp only [X2]; field_simp
  rw [hV1, hV2]
  set c : ℚ := (numT t : ℚ) / 2 ^ 81 with hc
  have hct : (3076 : ℚ) / 2 * ((1 / (t : ℚ)) * ((2 ^ sh / 2 ^ 80 * X1 + 2 ^ sh / 2 ^ 80 * X2) *
      (bfacZ t (3076 / t) : ℚ))) = c * (X1 + X2) := by
    rw [hc, numT, ← hsh]
    obtain ⟨k, hk⟩ := ht
    have hk' : 3076 / t = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]
    rw [hk']
    have hkq : (3076 : ℚ) = t * k := by exact_mod_cast hk
    have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
    push_cast
    rw [hkq]
    field_simp
  rw [hct]
  refine (term_bound c S1 S2 E1 E2 X1 X2 hx1 hx2).trans (le_of_eq ?_)
  rw [hc, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 81)]
  push_cast
  ring

end MolProof
