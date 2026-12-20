import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Reduction
import SevenThirtyChecker

/-!
# The finite inequality for odd primes p < 101

Write q = p·K + ρ with 0 ≤ ρ < p. The arc counts `Acnt p q t`, the widths a and q − a and so the
deficits of the column bound are affine in K. For a selection of positions that depends only on
ρ (the largest deficits for large K, `STC.selL`), each of the two terms of `Jcol` is therefore
at most an affine function of K. The checker `STC.checkP` verifies, for every class ρ and every
B, d, b, an affine combination of these bounds below (7/15)·p²·q for all K ≥ `STC.k0 p ρ`.
`small_good` turns a passing check into the finite inequality (1) of the draft.
-/

open Finset

namespace QuaternaryBound

lemma allB_iff (n : ℕ) (f : ℕ → Bool) : STC.allB n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [STC.allB]
  | succ n ih =>
    simp only [STC.allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma Acnt_affine {p : ℕ} (hp : 0 < p) (K ρ t : ℕ) :
    Acnt p (p * K + ρ) t = K * STC.aslope p t + STC.acnt p ρ t := by
  unfold Acnt STC.acnt STC.aslope
  have e : (p * K + ρ) * ((p - 1) / 2 - t) + (p + 1) / 2
      = (ρ * ((p - 1) / 2 - t) + (p + 1) / 2) + p * (K * ((p - 1) / 2 - t)) := by ring
  rw [e, Nat.add_mul_div_left _ _ hp]
  ring

lemma posCnt_affine {p : ℕ} (hp : 0 < p) (K ρ b B w : ℕ) :
    posCnt p (p * K + ρ) b B w = K * STC.pS p b B w + STC.pI p ρ b B w := by
  unfold posCnt STC.pS STC.pI
  simp only [Acnt_affine hp]
  split_ifs <;> ring

/-! ## The selection -/

lemma selL_nodup (p ρ B d b sW : ℕ) (cW : ℤ) : (STC.selL p ρ B d b sW cW).Nodup := by
  unfold STC.selL
  apply List.Nodup.sublist (List.take_sublist _ _)
  exact (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_range.filter _)

lemma mem_selL {p ρ B d b sW : ℕ} {cW : ℤ} {w : ℕ} (h : w ∈ STC.selL p ρ B d b sW cW) :
    w < max b B := by
  unfold STC.selL at h
  have h1 := List.mem_of_mem_take h
  rw [List.mem_mergeSort, List.mem_filter, List.mem_range] at h1
  exact h1.1

lemma length_selL (p ρ B d b sW : ℕ) (cW : ℤ) :
    (STC.selL p ρ B d b sW cW).length ≤ max b B + McG p B b B - C0g p d b B (p - b) B := by
  unfold STC.selL
  exact List.length_take_le _ _

lemma C0_le {p B d b : ℕ} (hdB : d ≤ B) (hB : 2 * B ≤ p) :
    C0g p d b B (p - b) B ≤ max b B + McG p B b B := by
  unfold C0g McG
  have h1 : min (2 * d) (p - d + 2 * max (hgt b B) (hgt (p - b) B)) ≤ 2 * d := min_le_left _ _
  have h2 : B ≤ max b B := le_max_right _ _
  have h3 : B ≤ min (max b B) (p - B) := le_min h2 (by omega)
  omega

/-- The selection is admissible. -/
lemma selL_ok {p ρ B d b sW : ℕ} {cW : ℤ} (hdB : d ≤ B) (hB : 2 * B ≤ p) :
    SelOK p B d b (STC.selL p ρ B d b sW cW).toFinset := by
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [List.mem_toFinset] at hw
    exact Finset.mem_range.2 (mem_selL hw)
  · have h1 := List.toFinset_card_le (STC.selL p ρ B d b sW cW)
    have h2 := length_selL p ρ B d b sW cW
    have h3 := C0_le (b := b) hdB hB
    omega

/-! ## The two affine bounds on one column bound -/

lemma Jcol_affine {p ρ K B d b sW W : ℕ} {cW : ℤ} (hp : 0 < p) (hdB : d ≤ B) (hB : 2 * B ≤ p)
    (hW : (W : ℤ) = sW * K + cW) :
    ((Jcol p (p * K + ρ) B d b W (STC.selL p ρ B d b sW cW).toFinset : ℕ) : ℤ)
        ≤ (STC.opt1 p B d b sW cW).1 * K + (STC.opt1 p B d b sW cW).2 ∧
      ((Jcol p (p * K + ρ) B d b W (STC.selL p ρ B d b sW cW).toFinset : ℕ) : ℤ)
        ≤ (STC.opt2 p ρ B d b sW cW).1 * K + (STC.opt2 p ρ B d b sW cW).2 := by
  set l := STC.selL p ρ B d b sW cW with hl
  set S := l.toFinset with hS
  have hok := selL_ok (ρ := ρ) (sW := sW) (cW := cW) (b := b) hdB hB
  rw [← hl, ← hS] at hok
  have hX : max (C0g p d b B (p - b) B) (C1g p B d b B)
      = max (STC.cC0 p d b B) (STC.cC1 p B d b) := rfl
  have hLM : max b B + McG p B b B = STC.cL b B + STC.cM p B b := rfl
  unfold Jcol Jgen
  rw [hX, hLM]
  constructor
  · unfold STC.opt1
    have := min_le_left (W * max (STC.cC0 p d b B) (STC.cC1 p B d b))
      (W * (STC.cL b B + STC.cM p B b) - ∑ w ∈ S, (W - posCnt p (p * K + ρ) b B w))
    have h2 : ((W * max (STC.cC0 p d b B) (STC.cC1 p B d b) : ℕ) : ℤ)
        = (sW * max (STC.cC0 p d b B) (STC.cC1 p B d b) : ℤ) * K
          + cW * max (STC.cC0 p d b B) (STC.cC1 p B d b) := by
      push_cast; rw [hW]; ring
    calc _ ≤ ((W * max (STC.cC0 p d b B) (STC.cC1 p B d b) : ℕ) : ℤ) := by exact_mod_cast this
      _ = _ := by rw [h2]
  · unfold STC.opt2
    rw [← hl]
    have hmin := min_le_right (W * max (STC.cC0 p d b B) (STC.cC1 p B d b))
      (W * (STC.cL b B + STC.cM p B b) - ∑ w ∈ S, (W - posCnt p (p * K + ρ) b B w))
    -- the sum of the deficits is at most card · W ≤ (L + M) · W
    have hsumle : ∑ w ∈ S, (W - posCnt p (p * K + ρ) b B w) ≤ W * (STC.cL b B + STC.cM p B b) := by
      have h1 : ∑ w ∈ S, (W - posCnt p (p * K + ρ) b B w) ≤ ∑ _w ∈ S, W :=
        Finset.sum_le_sum (fun w _ => Nat.sub_le _ _)
      rw [Finset.sum_const, smul_eq_mul] at h1
      have h2 : S.card ≤ STC.cL b B + STC.cM p B b := by
        have := hok.2; rw [hLM] at this; omega
      calc _ ≤ S.card * W := h1
        _ ≤ (STC.cL b B + STC.cM p B b) * W := Nat.mul_le_mul_right _ h2
        _ = _ := by ring
    have hcast : ((W * (STC.cL b B + STC.cM p B b)
        - ∑ w ∈ S, (W - posCnt p (p * K + ρ) b B w) : ℕ) : ℤ)
        = (W : ℤ) * (STC.cL b B + STC.cM p B b)
          - ∑ w ∈ S, ((W - posCnt p (p * K + ρ) b B w : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsumle]; push_cast; ring
    have hterm : ∀ w ∈ S, (K : ℤ) * STC.dS p b B sW w + STC.dI p ρ b B cW w
        ≤ ((W - posCnt p (p * K + ρ) b B w : ℕ) : ℤ) := by
      intro w _
      rw [posCnt_affine hp]
      unfold STC.dS STC.dI
      have : (W : ℤ) - ((K * STC.pS p b B w + STC.pI p ρ b B w : ℕ) : ℤ)
          ≤ ((W - (K * STC.pS p b B w + STC.pI p ρ b B w) : ℕ) : ℤ) := by omega
      push_cast at this
      rw [hW] at this
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hl2 : ∑ w ∈ S, ((K : ℤ) * STC.dS p b B sW w + STC.dI p ρ b B cW w)
        = K * (l.map (STC.dS p b B sW)).sum + (l.map (STC.dI p ρ b B cW)).sum := by
      rw [hS, List.sum_toFinset _ (selL_nodup p ρ B d b sW cW), List.sum_map_add,
        List.sum_map_mul_left]
    rw [hl2] at hsum
    have := (Nat.cast_le (α := ℤ)).2 hmin
    rw [hcast] at this
    push_cast at this
    have hWc : (W : ℤ) * (STC.cL b B + STC.cM p B b)
        = (sW * (STC.cL b B + STC.cM p B b) : ℤ) * K + cW * (STC.cL b B + STC.cM p B b) := by
      rw [hW]; ring
    rw [hWc] at this
    have e : ((sW : ℤ) * ((STC.cL b B : ℤ) + STC.cM p B b)
          - (l.map (STC.dS p b B sW)).sum) * K
        + (cW * ((STC.cL b B : ℤ) + STC.cM p B b) - (l.map (STC.dI p ρ b B cW)).sum)
        = (sW * (STC.cL b B + STC.cM p B b) : ℤ) * K + cW * (STC.cL b B + STC.cM p B b)
          - (K * (l.map (STC.dS p b B sW)).sum + (l.map (STC.dI p ρ b B cW)).sum) := by ring
    push_cast
    rw [e]
    linarith

lemma aff_combine {u v J1 J2 s1 c1 s2 c2 K K0 S3 R : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : J1 ≤ s1 * K + c1) (h2 : J2 ≤ s2 * K + c2)
    (hsl : 15 * (u * s1 + v * s2) - S3 ≤ 0)
    (hic : 15 * (u * c1 + v * c2) - R + (15 * (u * s1 + v * s2) - S3) * K0 ≤ 0)
    (hK : K0 ≤ K) : 15 * (u * J1 + v * J2) ≤ S3 * K + R := by
  have a1 := mul_le_mul_of_nonneg_left h1 hu
  have a2 := mul_le_mul_of_nonneg_left h2 hv
  have a3 := mul_le_mul_of_nonpos_left hK hsl
  nlinarith

/-- One configuration that passes the check satisfies the finite inequality. -/
lemma cfg_sound {p ρ u B d b K0 K a a' : ℕ} (hp : 0 < p) (hup : u ≤ p) (hdB : d ≤ B)
    (hB : 2 * B ≤ p) (hchk : STC.cfgOK p ρ u B d b K0 = true) (hK : K0 ≤ K)
    (ha : (a : ℤ) = ((p - u : ℕ) : ℤ) * K + (STC.a0 p ρ u : ℤ))
    (ha' : (a' : ℤ) = (u : ℤ) * K + ((ρ : ℤ) - STC.a0 p ρ u)) :
    15 * (u * Jcol p (p * K + ρ) B d b a
        (STC.selL p ρ B d b (p - u) (STC.a0 p ρ u)).toFinset
      + (p - u) * Jcol p (p * K + ρ) B d (p - b) a'
        (STC.selL p ρ B d (p - b) u ((ρ : ℤ) - STC.a0 p ρ u)).toFinset)
      ≤ 7 * p ^ 2 * (p * K + ρ) := by
  have A := Jcol_affine (ρ := ρ) (K := K) (b := b) hp hdB hB ha
  have A' := Jcol_affine (ρ := ρ) (K := K) (b := p - b) hp hdB hB ha'
  set J1 := Jcol p (p * K + ρ) B d b a (STC.selL p ρ B d b (p - u) (STC.a0 p ρ u)).toFinset
  set J2 := Jcol p (p * K + ρ) B d (p - b) a'
    (STC.selL p ρ B d (p - b) u ((ρ : ℤ) - STC.a0 p ρ u)).toFinset
  have hu0 : (0 : ℤ) ≤ u := by positivity
  have hv0 : (0 : ℤ) ≤ ((p - u : ℕ) : ℤ) := by positivity
  have goal : 15 * ((u : ℤ) * J1 + ((p - u : ℕ) : ℤ) * J2)
      ≤ 7 * (p : ℤ) ^ 3 * K + 7 * (p : ℤ) ^ 2 * ρ := by
    unfold STC.cfgOK STC.affOK at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact aff_combine hu0 hv0 A.1 A'.1 h1 h2 (by exact_mod_cast hK)
    · exact aff_combine hu0 hv0 A.1 A'.2 h1 h2 (by exact_mod_cast hK)
    · exact aff_combine hu0 hv0 A.2 A'.1 h1 h2 (by exact_mod_cast hK)
    · exact aff_combine hu0 hv0 A.2 A'.2 h1 h2 (by exact_mod_cast hK)
  have e : (7 * (p : ℤ) ^ 3 * K + 7 * (p : ℤ) ^ 2 * ρ) = ((7 * p ^ 2 * (p * K + ρ) : ℕ) : ℤ) := by
    push_cast; ring
  rw [e] at goal
  exact_mod_cast goal

/-- The selection used for p < 101: by the width W, the first kind (W = a) or the second. -/
def smallSel (p q u B d : ℕ) (b W : ℕ) : Finset ℕ :=
  if W = (p * q + 1 - u * q) / p then
    (STC.selL p (q % p) B d b (p - u) (STC.a0 p (q % p) u)).toFinset
  else (STC.selL p (q % p) B d b u (((q % p : ℕ) : ℤ) - STC.a0 p (q % p) u)).toFinset

lemma smallSel_ok {p q u B d : ℕ} (hdB : d ≤ B) (hB : 2 * B ≤ p) (b W : ℕ) :
    SelOK p B d b (smallSel p q u B d b W) := by
  unfold smallSel
  split_ifs
  · exact selL_ok hdB hB
  · exact selL_ok hdB hB

/-- **The finite inequality for p < 101.** If `STC.checkP p` passes, then for every q > p in a
class with K = ⌊q/p⌋ ≥ `STC.k0 p (q mod p)`, every B, d and both orientations b, the bound
u·J(b, a) + (p − u)·J(p − b, q − a) is at most (7/15)·p²·q. -/
theorem small_good {p q u B d : ℕ} (hchk : STC.checkP p = true) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hu : u < p) (huq : u * q % p = 1) (hB1 : 1 ≤ B) (hB : 2 * B ≤ p) (hd1 : 1 ≤ d)
    (hdB : d ≤ B) (hK : STC.k0 p (q % p) ≤ q / p) (a a' b : ℕ) (haa : a + a' = q)
    (hab : a * p + u * q = p * q + 1) (hb : b = u ∨ b = p - u) :
    15 * (u * Jcol p q B d b a (smallSel p q u B d b a)
      + (p - u) * Jcol p q B d (p - b) a' (smallSel p q u B d (p - b) a')) ≤ 7 * p ^ 2 * q := by
  have hp0 : 0 < p := by omega
  set ρ := q % p with hρ
  set K := q / p with hKdef
  have hqK : q = p * K + ρ := (Nat.div_add_mod q p).symm
  have hρp : ρ < p := Nat.mod_lt _ hp0
  -- the check for this configuration
  have hρu : ρ * u % p = 1 := by
    rw [hρ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]; exact huq
  have hc := (allB_iff _ _).1 hchk ρ hρp
  rw [allB_iff] at hc
  have hc2 := hc u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc2
  rcases hc2 with hc2 | hc2
  · exact absurd hρu hc2
  have hBp : B - 1 < (p - 1) / 2 := by omega
  have hc3 := (allB_iff _ _).1 hc2 (B - 1) hBp
  have hc4 := (allB_iff _ _).1 hc3 (d - 1) (by omega)
  rw [Bool.and_eq_true] at hc4
  rw [show B - 1 + 1 = B by omega, show d - 1 + 1 = d by omega] at hc4
  -- the widths
  obtain ⟨v, hvdef⟩ : ∃ v, v = p - u := ⟨_, rfl⟩
  have hpv : p = v + u := by omega
  have haZ : (a : ℤ) * p + u * (p * K + ρ) = p * (p * K + ρ) + 1 := by
    rw [hqK] at hab; exact_mod_cast hab
  have hp' : (p : ℤ) = v + u := by exact_mod_cast hpv
  have hkey : ((ρ * v + 1 : ℕ) : ℤ) = p * ((a : ℤ) - (v : ℤ) * K) := by
    push_cast; rw [hp'] at haZ ⊢; linear_combination -haZ
  have hle : v * K ≤ a := by
    by_contra hcon
    push_neg at hcon
    have h1 : (a : ℤ) < v * K := by exact_mod_cast hcon
    have h2 : (0 : ℤ) < p := by exact_mod_cast hp0
    have h3 : (0 : ℤ) ≤ ((ρ * v + 1 : ℕ) : ℤ) := by positivity
    nlinarith
  have ha0 : STC.a0 p ρ u = a - v * K := by
    unfold STC.a0
    rw [← hvdef]
    have : ρ * v + 1 = p * (a - v * K) := by
      zify [hle]
      have := hkey
      push_cast at this
      exact this
    rw [this, Nat.mul_div_cancel_left _ hp0]
  have hA : (a : ℤ) = ((p - u : ℕ) : ℤ) * K + (STC.a0 p ρ u : ℤ) := by
    rw [← hvdef, ha0, Nat.cast_sub hle]; push_cast; ring
  have hA' : (a' : ℤ) = (u : ℤ) * K + ((ρ : ℤ) - STC.a0 p ρ u) := by
    have h1 : (a' : ℤ) = q - a := by
      have : (a : ℤ) + a' = q := by exact_mod_cast haa
      linarith
    rw [h1, hA, hqK, ← hvdef]
    push_cast
    rw [hp']
    ring
  -- the selections
  have haval : (p * q + 1 - u * q) / p = a := by
    have : p * q + 1 - u * q = a * p := by omega
    rw [this, Nat.mul_div_cancel _ hp0]
  have hane : a' ≠ a := by
    intro h; rw [h] at haa; omega
  have hs1 : smallSel p q u B d b a
      = (STC.selL p ρ B d b (p - u) (STC.a0 p ρ u)).toFinset := by
    unfold smallSel; rw [if_pos haval.symm]
  have hs2 : smallSel p q u B d (p - b) a'
      = (STC.selL p ρ B d (p - b) u ((ρ : ℤ) - STC.a0 p ρ u)).toFinset := by
    unfold smallSel; rw [if_neg (by rw [haval]; exact hane)]
  rw [hs1, hs2]
  have hcfg : STC.cfgOK p ρ u B d b (STC.k0 p ρ) = true := by
    rcases hb with rfl | rfl
    · exact hc4.1
    · exact hc4.2
  have := cfg_sound hp0 hu.le hdB hB hcfg hK hA hA'
  rw [← hqK] at this
  exact this

end QuaternaryBound
