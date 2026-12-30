import Ops
import Reduction
/-!
# The packed small series `G` (16-bit biased slots)
-/

namespace MolProof

open Finset MolCert

/-- `g` holds the integers `γ 0, …, γ (len-1)`, each biased by `2^15` in a 16-bit slot -/
def PGRep (g : PG) (γ : ℕ → ℤ) : Prop :=
  g.n = ofDig (2 ^ 16) (bdig (2 ^ 15) γ) g.len ∧ ∀ i < g.len, -(2 ^ 15 : ℤ) ≤ γ i ∧ γ i < 2 ^ 15

theorem onesG_eq (len : ℕ) : onesG len = ofDig (2 ^ 16) (fun _ => 1) len := by
  have := ones_eq (W := 16) (by norm_num) len
  unfold onesG
  exact this

theorem maskG_eq (len : ℕ) : maskG len = 2 ^ (16 * len) - 1 := by
  unfold maskG; show 1 <<< (16 * len) - 1 = _; rw [Nat.shiftLeft_eq, one_mul]

theorem land_maskG (x len : ℕ) : Nat.land x (maskG len) = x % (2 ^ 16) ^ len := by
  rw [maskG_eq, ← pow_mul]; exact Nat.and_two_pow_sub_one_eq_mod x _

theorem bdig_lt16 {γ : ℕ → ℤ} {i : ℕ} (h : -(2 ^ 15 : ℤ) ≤ γ i ∧ γ i < 2 ^ 15) :
    bdig (2 ^ 15) γ i < 2 ^ 16 := by
  unfold bdig
  have : (γ i + ((2 ^ 15 : ℕ) : ℤ)).toNat < 2 ^ 16 ↔ γ i + ((2 ^ 15 : ℕ) : ℤ) < ((2 ^ 16 : ℕ) : ℤ) := by
    rw [Int.toNat_lt (by push_cast; linarith [h.1])]
  rw [this]; push_cast; linarith [h.2]

theorem bits_range {u : ℕ} (hu : u < 2 ^ 16) (h : u.testBit 14 ≠ u.testBit 15) :
    2 ^ 14 ≤ u ∧ u < 3 * 2 ^ 14 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  have h15 : u / 2 ^ 15 < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have h14 : u / 2 ^ 14 < 4 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have e : u / 2 ^ 15 = u / 2 ^ 14 / 2 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have := Nat.div_add_mod u (2 ^ 14)
  have := Nat.mod_lt u (show 0 < 2 ^ 14 by positivity)
  interval_cases hq : u / 2 ^ 14 <;> simp_all <;> omega

/-- the slot check `okb`: bits 14 and 15 of every slot differ, so `-2^14 ≤ γ_i < 2^14` -/
theorem okb_spec {g : PG} {γ : ℕ → ℤ} (hg : PGRep g γ) (h : g.okb = true) :
    ∀ i < g.len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14 := by
  obtain ⟨hn, hr⟩ := hg
  intro i hi
  unfold PG.okb at h
  have hb := Nat.eq_of_beq_eq_true h
  set u := bdig (2 ^ 15) γ with hu
  have hud : ∀ j < g.len, u j < 2 ^ 16 := fun j hj => bdig_lt16 (hr j hj)
  have hT : Nat.shiftLeft (onesG g.len) 14 = ofDig (2 ^ 16) (fun _ => 2 ^ 14) g.len := by
    rw [onesG_eq]; show _ <<< 14 = _; rw [Nat.shiftLeft_eq, mul_comm, ofDig_smul]; simp
  rw [hT] at hb
  have hbit := congrArg (fun x => Nat.testBit x (16 * i + 14)) hb
  have h14 : ∀ j < g.len, (fun _ => (2 : ℕ) ^ 14) j < 2 ^ 16 := fun _ _ => by norm_num
  have hdiv1 : (16 * i + 14) / 16 = i := by omega
  have hmod1 : (16 * i + 14) % 16 = 14 := by omega
  have hdiv2 : (1 + (16 * i + 14)) / 16 = i := by omega
  have hmod2 : (1 + (16 * i + 14)) % 16 = 15 := by omega
  have hlt1 : 16 * i + 14 < 16 * g.len := by omega
  have hlt2 : 1 + (16 * i + 14) < 16 * g.len := by omega
  rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.xor a b = a ^^^ b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.shiftRight a b = a >>> b from fun _ _ => rfl,
    Nat.testBit_land, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_ofDig (by norm_num) h14, hn,
    testBit_ofDig (by norm_num) hud, testBit_ofDig (by norm_num) hud, hdiv1, hmod1, hdiv2, hmod2] at hbit
  simp only [hlt1, hlt2, decide_true, Bool.true_and, Nat.testBit_two_pow_self] at hbit
  have hne : (u i).testBit 14 ≠ (u i).testBit 15 := by
    intro heq; rw [heq] at hbit; simp at hbit
  obtain ⟨r1, r2⟩ := bits_range (hud i hi) hne
  have hval : ((u i : ℕ) : ℤ) = γ i + 2 ^ 15 := by
    rw [hu]; unfold bdig
    rw [Int.toNat_of_nonneg (by push_cast; linarith [(hr i hi).1])]; push_cast; ring
  constructor <;> [skip; skip] <;> zify at r1 r2 <;> linarith

/-! ## Shifts modulo `B^n` -/

/-- `γ` shifted up by `k` places -/
def shiftC (γ : ℕ → ℤ) (k : ℕ) (j : ℕ) : ℤ := if k ≤ j then γ (j - k) else 0

theorem sval_shift (B : ℕ) (γ : ℕ → ℤ) {k n : ℕ} (hk : k ≤ n) :
    sval B γ n * (B : ℤ) ^ k ≡ sval B (shiftC γ k) n [ZMOD ((B ^ n : ℕ) : ℤ)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [Int.modEq_iff_dvd]
  unfold sval
  have e1 : ∑ i ∈ range (m + k), shiftC γ k i * (B : ℤ) ^ i = ∑ i ∈ range m, γ i * (B : ℤ) ^ (k + i) := by
    rw [add_comm m k, sum_range_add]
    rw [sum_eq_zero (fun i hi => by simp [shiftC, show ¬ k ≤ i by have := mem_range.1 hi; omega]),
      zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp [shiftC]
  have e2 : (∑ i ∈ range (m + k), γ i * (B : ℤ) ^ i) * (B : ℤ) ^ k
      = ∑ i ∈ range m, γ i * (B : ℤ) ^ (k + i)
        + (B : ℤ) ^ (m + k) * ∑ i ∈ range k, γ (m + i) * (B : ℤ) ^ i := by
    rw [sum_range_add, add_mul, sum_mul, sum_mul, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  push_cast
  exact ⟨-(∑ i ∈ range k, γ (m + i) * (B : ℤ) ^ i), by ring⟩

theorem sval_sub (B : ℕ) (a b : ℕ → ℤ) (n : ℕ) :
    sval B (fun i => a i - b i) n = sval B a n - sval B b n := by
  unfold sval; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring

theorem sval_add (B : ℕ) (a b : ℕ → ℤ) (n : ℕ) :
    sval B (fun i => a i + b i) n = sval B a n + sval B b n := by
  unfold sval; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem biasG (len : ℕ) : (bias (2 ^ 16) (2 ^ 15) len : ℤ) = 32768 * (onesG len : ℤ) := by
  rw [onesG_eq, bias, ← Nat.cast_ofNat (n := 32768), ← Nat.cast_mul, ofDig_smul]; simp

theorem PGRep.n_lt {g : PG} {γ : ℕ → ℤ} (hg : PGRep g γ) : g.n < 2 ^ (16 * g.len) := by
  rw [hg.1, pow_mul]; exact ofDig_lt fun i hi => bdig_lt16 (hg.2 i hi)

theorem PGRep.n_eq {g : PG} {γ : ℕ → ℤ} (hg : PGRep g γ) :
    (g.n : ℤ) = bias (2 ^ 16) (2 ^ 15) g.len + sval (2 ^ 16) γ g.len := by
  rw [hg.1]; exact ofDig_bdig (by intro i hi; push_cast; exact (hg.2 i hi).1)

/-- the exactness step for `G`: a residue of an in-range sequence is that sequence -/
theorem PGRep_of_modEq {N len : ℕ} {γ : ℕ → ℤ} (hN : N < (2 ^ 16) ^ len)
    (hγ : ∀ i < len, -(2 ^ 15 : ℤ) ≤ γ i ∧ γ i < 2 ^ 15)
    (hmod : (N : ℤ) ≡ bias (2 ^ 16) (2 ^ 15) len + sval (2 ^ 16) γ len [ZMOD ((2 ^ 16) ^ len : ℕ)]) :
    PGRep ⟨N, len⟩ γ :=
  ⟨(digits_of_modEq (W := 16) (by norm_num) (by simpa using hγ) hN hmod).1, hγ⟩

/-- multiplying `G` by `1 - y^k` -/
theorem PG_sub1 {g : PG} {γ : ℕ → ℤ} (hg : PGRep g γ)
    (hb : ∀ i < g.len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14) {k : ℕ} (hk : k < g.len) :
    PGRep (g.sub1 k) (fun j => γ j - shiftC γ k j) ∧ (g.sub1 k).len = g.len := by
  have hble : Nat.ble g.len k = false := by
    rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
  have hlen : (g.sub1 k).len = g.len := by unfold PG.sub1; simp [hble]
  refine ⟨?_, hlen⟩
  unfold PG.sub1
  simp only [hble, cond_false]
  have hnlt := hg.n_lt
  set n := g.n
  set len := g.len
  have hle : Nat.shiftLeft n (Nat.mul 16 k) ≤ Nat.add (Nat.add n (Nat.shiftLeft (Nat.mul 32768 (onesG len))
      (Nat.mul 16 k))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 len) (Nat.mul 16 k))) := by
    show n <<< (16 * k) ≤ n + (32768 * onesG len) <<< (16 * k) + 1 <<< (16 * len + 16 * k)
    simp only [Nat.shiftLeft_eq, one_mul, pow_add]
    have : n * 2 ^ (16 * k) ≤ 2 ^ (16 * len) * 2 ^ (16 * k) := Nat.mul_le_mul_right _ hnlt.le
    omega
  rw [land_maskG]
  have hγ' : ∀ i < len, -(2 ^ 15 : ℤ) ≤ γ i - shiftC γ k i ∧ γ i - shiftC γ k i < 2 ^ 15 := by
    intro i hi
    have h1 := hb i hi
    have h2 : -(2 ^ 14 : ℤ) ≤ shiftC γ k i ∧ shiftC γ k i < 2 ^ 14 := by
      unfold shiftC; split_ifs
      · exact hb (i - k) (by omega)
      · norm_num
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine PGRep_of_modEq (Nat.mod_lt _ (by positivity)) hγ' ?_
  have hres : ((Nat.sub (Nat.add (Nat.add n (Nat.shiftLeft (Nat.mul 32768 (onesG len)) (Nat.mul 16 k)))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 len) (Nat.mul 16 k)))) (Nat.shiftLeft n (Nat.mul 16 k))
      % (2 ^ 16) ^ len : ℕ) : ℤ) ≡ ((Nat.sub (Nat.add (Nat.add n (Nat.shiftLeft (Nat.mul 32768 (onesG len))
      (Nat.mul 16 k))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 len) (Nat.mul 16 k))))
      (Nat.shiftLeft n (Nat.mul 16 k)) : ℕ) : ℤ) [ZMOD ((2 ^ 16) ^ len : ℕ)] := by
    rw [Int.natCast_mod]; exact Int.mod_modEq _ _
  refine hres.trans ?_
  rw [show ∀ a b : ℕ, Nat.sub a b = a - b from fun _ _ => rfl, Nat.cast_sub hle]
  show ((n + (32768 * onesG len) <<< (16 * k) + 1 <<< (16 * len + 16 * k) : ℕ) : ℤ)
      - ((n <<< (16 * k) : ℕ) : ℤ) ≡ _ [ZMOD _]
  simp only [Nat.shiftLeft_eq, one_mul]
  push_cast
  rw [hg.n_eq, biasG, sval_sub]
  have hsh := sval_shift (2 ^ 16) γ hk.le
  push_cast at hsh
  rw [pow_add, pow_mul, pow_mul]
  calc _ = 32768 * (onesG len : ℤ) + sval (2 ^ 16) γ len - sval (2 ^ 16) γ len * (2 ^ 16) ^ k
        + (2 ^ 16) ^ len * (2 ^ 16) ^ k := by ring
    _ ≡ 32768 * (onesG len : ℤ) + sval (2 ^ 16) γ len - sval (2 ^ 16) (shiftC γ k) len + 0
        [ZMOD (2 ^ 16) ^ len] := by
      refine Int.ModEq.add (Int.ModEq.sub (Int.ModEq.refl _) hsh) ?_
      exact Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
    _ = _ := by rw [show (bias 65536 32768 len : ℤ) = 32768 * onesG len from biasG len]; ring

theorem onesG_lt (len : ℕ) : 32768 * onesG len < 2 ^ (16 * len) := by
  have h := biasG len
  have hb : bias (2 ^ 16) (2 ^ 15) len < (2 ^ 16) ^ len :=
    ofDig_lt fun _ _ => by norm_num
  rw [← pow_mul] at hb
  have : (bias (2 ^ 16) (2 ^ 15) len : ℕ) = 32768 * onesG len := by exact_mod_cast h
  omega

/-- multiplying `G` by `1 + y^k` -/
theorem PG_add1 {g : PG} {γ : ℕ → ℤ} (hg : PGRep g γ)
    (hb : ∀ i < g.len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14) {k : ℕ} (hk : k < g.len) :
    PGRep (g.add1 k) (fun j => γ j + shiftC γ k j) ∧ (g.add1 k).len = g.len := by
  have hble : Nat.ble g.len k = false := by
    rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
  have hlen : (g.add1 k).len = g.len := by unfold PG.add1; simp [hble]
  refine ⟨?_, hlen⟩
  unfold PG.add1
  simp only [hble, cond_false]
  have hnlt := hg.n_lt
  set n := g.n
  set len := g.len
  have hOl := onesG_lt len
  have hle : Nat.shiftLeft (Nat.mul 32768 (onesG len)) (Nat.mul 16 k) ≤ Nat.add (Nat.add n
      (Nat.shiftLeft n (Nat.mul 16 k))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 len) (Nat.mul 16 k))) := by
    show (32768 * onesG len) <<< (16 * k) ≤ n + n <<< (16 * k) + 1 <<< (16 * len + 16 * k)
    simp only [Nat.shiftLeft_eq, one_mul, pow_add]
    have : 32768 * onesG len * 2 ^ (16 * k) ≤ 2 ^ (16 * len) * 2 ^ (16 * k) :=
      Nat.mul_le_mul_right _ hOl.le
    omega
  rw [land_maskG]
  have hγ' : ∀ i < len, -(2 ^ 15 : ℤ) ≤ γ i + shiftC γ k i ∧ γ i + shiftC γ k i < 2 ^ 15 := by
    intro i hi
    have h1 := hb i hi
    have h2 : -(2 ^ 14 : ℤ) ≤ shiftC γ k i ∧ shiftC γ k i < 2 ^ 14 := by
      unfold shiftC; split_ifs
      · exact hb (i - k) (by omega)
      · norm_num
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine PGRep_of_modEq (Nat.mod_lt _ (by positivity)) hγ' ?_
  have hres : ((Nat.sub (Nat.add (Nat.add n (Nat.shiftLeft n (Nat.mul 16 k)))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 len) (Nat.mul 16 k))))
      (Nat.shiftLeft (Nat.mul 32768 (onesG len)) (Nat.mul 16 k)) % (2 ^ 16) ^ len : ℕ) : ℤ)
      ≡ ((Nat.sub (Nat.add (Nat.add n (Nat.shiftLeft n (Nat.mul 16 k)))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 len) (Nat.mul 16 k))))
      (Nat.shiftLeft (Nat.mul 32768 (onesG len)) (Nat.mul 16 k)) : ℕ) : ℤ) [ZMOD ((2 ^ 16) ^ len : ℕ)] := by
    rw [Int.natCast_mod]; exact Int.mod_modEq _ _
  refine hres.trans ?_
  rw [show ∀ a b : ℕ, Nat.sub a b = a - b from fun _ _ => rfl, Nat.cast_sub hle]
  show ((n + n <<< (16 * k) + 1 <<< (16 * len + 16 * k) : ℕ) : ℤ)
      - (((32768 * onesG len) <<< (16 * k) : ℕ) : ℤ) ≡ _ [ZMOD _]
  simp only [Nat.shiftLeft_eq, one_mul]
  push_cast
  rw [hg.n_eq, biasG, sval_add]
  have hsh := sval_shift (2 ^ 16) γ hk.le
  push_cast at hsh
  rw [pow_add, pow_mul, pow_mul]
  calc _ = 32768 * (onesG len : ℤ) + sval (2 ^ 16) γ len + sval (2 ^ 16) γ len * (2 ^ 16) ^ k
        + (2 ^ 16) ^ len * (2 ^ 16) ^ k := by ring
    _ ≡ 32768 * (onesG len : ℤ) + sval (2 ^ 16) γ len + sval (2 ^ 16) (shiftC γ k) len + 0
        [ZMOD (2 ^ 16) ^ len] := by
      refine Int.ModEq.add (Int.ModEq.add (Int.ModEq.refl _) hsh) ?_
      exact Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
    _ = _ := by rw [show (bias 65536 32768 len : ℤ) = 32768 * onesG len from biasG len]; ring

/-! ## `G` as a truncated power series over `ℚ` -/

/-- `g` holds the first `len` coefficients of `F` (integers), each in `[-2^14, 2^14)` -/
def Good (g : PG) (F : PowerSeries ℚ) : Prop :=
  ∃ γ : ℕ → ℤ, PGRep g γ ∧ (∀ i < g.len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14) ∧
    ∀ i < g.len, (γ i : ℚ) = PowerSeries.coeff i F

theorem Good.congr {g : PG} {F F' : PowerSeries ℚ} (h : Good g F) (hc : MolRed.Cong g.len F F') :
    Good g F' := by
  obtain ⟨γ, h1, h2, h3⟩ := h
  exact ⟨γ, h1, h2, fun i hi => (h3 i hi).trans (hc.coeff hi)⟩

theorem coeff_mul_one_sub_X_pow (F : PowerSeries ℚ) (k j : ℕ) :
    PowerSeries.coeff j (F * (1 - PowerSeries.X ^ k)) =
      PowerSeries.coeff j F - if k ≤ j then PowerSeries.coeff (j - k) F else 0 := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']

theorem coeff_mul_one_add_X_pow (F : PowerSeries ℚ) (k j : ℕ) :
    PowerSeries.coeff j (F * (1 + PowerSeries.X ^ k)) =
      PowerSeries.coeff j F + if k ≤ j then PowerSeries.coeff (j - k) F else 0 := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow']

/-- after `sub1` the slots hold `F (1 - y^k)` (range `2^15`; `okb` restores `2^14`) -/
theorem Good_sub1 {g : PG} {F : PowerSeries ℚ} (h : Good g F) (k : ℕ) (hok : (g.sub1 k).okb = true) :
    Good (g.sub1 k) (F * (1 - PowerSeries.X ^ k)) := by
  obtain ⟨γ, h1, h2, h3⟩ := h
  by_cases hk : k < g.len
  · obtain ⟨h4, h5⟩ := PG_sub1 h1 h2 hk
    refine ⟨_, h4, okb_spec h4 hok, fun i hi => ?_⟩
    rw [h5] at hi
    rw [coeff_mul_one_sub_X_pow]
    unfold shiftC; push_cast
    rw [h3 i hi]
    split_ifs with hki
    · rw [h3 (i - k) (by omega)]
    · simp
  · have hble : Nat.ble g.len k = true := Nat.ble_eq_true_of_le (by omega)
    have hg : g.sub1 k = g := by unfold PG.sub1; simp [hble]
    rw [hg]
    refine ⟨γ, h1, h2, fun i hi => ?_⟩
    rw [coeff_mul_one_sub_X_pow, if_neg (by omega), sub_zero]; exact h3 i hi

theorem Good_add1 {g : PG} {F : PowerSeries ℚ} (h : Good g F) (k : ℕ) (hok : (g.add1 k).okb = true) :
    Good (g.add1 k) (F * (1 + PowerSeries.X ^ k)) := by
  obtain ⟨γ, h1, h2, h3⟩ := h
  by_cases hk : k < g.len
  · obtain ⟨h4, h5⟩ := PG_add1 h1 h2 hk
    refine ⟨_, h4, okb_spec h4 hok, fun i hi => ?_⟩
    rw [h5] at hi
    rw [coeff_mul_one_add_X_pow]
    unfold shiftC; push_cast
    rw [h3 i hi]
    split_ifs with hki
    · rw [h3 (i - k) (by omega)]
    · simp
  · have hble : Nat.ble g.len k = true := Nat.ble_eq_true_of_le (by omega)
    have hg : g.add1 k = g := by unfold PG.add1; simp [hble]
    rw [hg]
    refine ⟨γ, h1, h2, fun i hi => ?_⟩
    rw [coeff_mul_one_add_X_pow, if_neg (by omega), add_zero]; exact h3 i hi

theorem add1_len (g : PG) (k : ℕ) : (g.add1 k).len = g.len := by
  unfold PG.add1; cases Nat.ble g.len k <;> rfl

theorem sub1_len (g : PG) (k : ℕ) : (g.sub1 k).len = g.len := by
  unfold PG.sub1; cases Nat.ble g.len k <;> rfl

theorem cc_one_sub_X_pow {k : ℕ} (hk : 0 < k) :
    PowerSeries.constantCoeff (1 - PowerSeries.X ^ k : PowerSeries ℚ) ≠ 0 := by
  simp [map_sub, hk.ne']

theorem one_sub_inv_cong {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) (F : PowerSeries ℚ) :
    MolRed.Cong m F (F * (1 - PowerSeries.X ^ k)⁻¹) := by
  have h1 : (1 - PowerSeries.X ^ k : PowerSeries ℚ) * (1 - PowerSeries.X ^ k)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (cc_one_sub_X_pow hk)
  -- (1 - X^k)⁻¹ - 1 = X^k (1 - X^k)⁻¹
  unfold MolRed.Cong
  refine dvd_trans (pow_dvd_pow _ hm) ⟨-(F * (1 - PowerSeries.X ^ k)⁻¹), ?_⟩
  linear_combination (-F) * h1

theorem inv_two_step {k : ℕ} (hk : 0 < k) :
    (1 + PowerSeries.X ^ k : PowerSeries ℚ) * (1 - PowerSeries.X ^ (2 * k))⁻¹
      = (1 - PowerSeries.X ^ k)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (cc_one_sub_X_pow hk)]
  have h2 : (1 - PowerSeries.X ^ (2 * k) : PowerSeries ℚ) * (1 - PowerSeries.X ^ (2 * k))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (cc_one_sub_X_pow (by omega))
  rw [pow_mul'] at h2 ⊢
  linear_combination h2

theorem Good_inv : ∀ (fuel : ℕ) (g : PG) (k : ℕ) (ok : Bool) (F : PowerSeries ℚ),
    (ok = true → Good g F) → 0 < k → (PG.inv g k ok fuel).2 = true →
    ok = true ∧ Good (PG.inv g k ok fuel).1 (F * (1 - PowerSeries.X ^ k)⁻¹) ∧
      (PG.inv g k ok fuel).1.len = g.len := by
  intro fuel
  induction fuel with
  | zero => intro g k ok F _ _ h; simp [PG.inv] at h
  | succ fuel ih =>
    intro g k ok F hg hk h
    unfold PG.inv at h ⊢
    by_cases hle : g.len ≤ k
    · have hble : Nat.ble g.len k = true := Nat.ble_eq_true_of_le hle
      simp only [hble, cond_true] at h ⊢
      exact ⟨h, (hg h).congr (one_sub_inv_cong hk hle F), trivial⟩
    · have hble : Nat.ble g.len k = false := by
        rw [Bool.eq_false_iff]; intro h'; exact hle (Nat.le_of_ble_eq_true h')
      simp only [hble, cond_false] at h ⊢
      rw [show Nat.mul 2 k = 2 * k from rfl] at h ⊢
      have hg' : (ok && (g.add1 k).okb) = true → Good (g.add1 k) (F * (1 + PowerSeries.X ^ k)) := by
        intro h2
        rw [Bool.and_eq_true] at h2
        exact Good_add1 (hg h2.1) k h2.2
      obtain ⟨hok, hG, hlen⟩ := ih (g.add1 k) (2 * k) _ _ hg' (by omega) h
      rw [Bool.and_eq_true] at hok
      refine ⟨hok.1, ?_, by rw [hlen, add1_len]⟩
      rw [mul_assoc, inv_two_step hk] at hG
      exact hG

/-- `(1 - y^k)` or its inverse -/
noncomputable def bp (k : ℕ) (e : Bool) : PowerSeries ℚ :=
  if e then 1 - PowerSeries.X ^ k else (1 - PowerSeries.X ^ k)⁻¹

theorem Good_binom (g : PG) (k : ℕ) (e ok : Bool) (F : PowerSeries ℚ) (hg : ok = true → Good g F)
    (h : (g.binom k e ok).2 = true) :
    ok = true ∧ Good (g.binom k e ok).1 (F * bp k e) ∧ (g.binom k e ok).1.len = g.len := by
  unfold PG.binom at h ⊢
  by_cases hk : k = 0
  · subst hk; simp at h
  have hbeq : Nat.beq k 0 = false := by
    rw [Bool.eq_false_iff]; intro h'; exact hk (Nat.eq_of_beq_eq_true h')
  simp only [hbeq, cond_false] at h ⊢
  cases e
  · simp only [cond_false] at h ⊢
    obtain ⟨h1, h2, h3⟩ := Good_inv 20 g k ok F hg (Nat.pos_of_ne_zero hk) h
    exact ⟨h1, by simpa [bp] using h2, h3⟩
  · simp only [cond_true, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, by simpa [bp] using Good_sub1 (hg h.1) k h.2, sub1_len g k⟩

theorem ofDig_mod {B : ℕ} {d : ℕ → ℕ} {n m : ℕ} (hd : ∀ i < n, d i < B) (hm : m ≤ n) :
    ofDig B d n % B ^ m = ofDig B d m := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + r := ⟨n - m, by omega⟩
  have hsplit : ofDig B d (m + r) = ofDig B d m + B ^ m * ∑ i ∈ range r, d (m + i) * B ^ i := by
    unfold ofDig; rw [sum_range_add, mul_sum]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ofDig_lt fun i hi => hd i (by omega))]

theorem Good_take {g : PG} {F : PowerSeries ℚ} (h : Good g F) (m : ℕ) :
    Good (g.take m) F ∧ (g.take m).len = min g.len m := by
  unfold PG.take
  by_cases hle : g.len ≤ m
  · have hble : Nat.ble g.len m = true := Nat.ble_eq_true_of_le hle
    simp only [hble, cond_true]; exact ⟨h, (min_eq_left hle).symm⟩
  · have hble : Nat.ble g.len m = false := by
      rw [Bool.eq_false_iff]; intro h'; exact hle (Nat.le_of_ble_eq_true h')
    simp only [hble, cond_false]
    refine ⟨?_, (min_eq_right (by omega)).symm⟩
    obtain ⟨γ, ⟨h1, h1'⟩, h2, h3⟩ := h
    refine ⟨γ, ⟨?_, fun i hi => h1' i (by simp at hi; omega)⟩, fun i hi => h2 i (by simp at hi; omega),
      fun i hi => h3 i (by simp at hi; omega)⟩
    simp only
    rw [land_maskG, h1, ofDig_mod (fun i hi => bdig_lt16 (h1' i hi)) (by omega)]

/-- the binomial factors of a term list on `G`: `∏ (1 - y^m)^{±1}`, `+1` when `z ≠ μ` -/
noncomputable def gprod (z : Bool) : List (ℕ × Bool) → PowerSeries ℚ
  | [] => 1
  | (m, mu) :: rest => bp m (Bool.xor z mu) * gprod z rest

theorem Good_gsteps (z : Bool) : ∀ (ts : List (ℕ × Bool)) (g : PG) (ok : Bool) (F : PowerSeries ℚ),
    (ok = true → Good g F) → (gsteps z ts g ok).2 = true →
    ok = true ∧ Good (gsteps z ts g ok).1 (F * gprod z ts) ∧ (gsteps z ts g ok).1.len = g.len := by
  intro ts
  induction ts with
  | nil => intro g ok F hg h; simp only [gsteps] at h ⊢; exact ⟨h, by simpa [gprod] using hg h, trivial⟩
  | cons e rest ih =>
    obtain ⟨m, mu⟩ := e
    intro g ok F hg h
    simp only [gsteps] at h ⊢
    have hb : (g.binom m (Bool.xor z mu) ok).2 = true → Good (g.binom m (Bool.xor z mu) ok).1
        (F * bp m (Bool.xor z mu)) := fun h2 => (Good_binom g m _ ok F hg h2).2.1
    obtain ⟨h1, h2, h3⟩ := ih _ _ _ hb h
    obtain ⟨h4, _, h6⟩ := Good_binom g m _ ok F hg h1
    refine ⟨h4, ?_, by rw [h3, h6]⟩
    rw [gprod, ← mul_assoc]; exact h2

end MolProof
