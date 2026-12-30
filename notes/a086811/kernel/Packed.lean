import Mathlib

/-!
# Packed series: digits of a base-`B` number

A truncated integer series `c₀ + c₁ x + … + c_{n-1} x^{n-1}` is stored as one natural number,
coefficient `i` (plus a bias) in the `i`-th base-`B` digit, `B = 2^W`.  This file has the facts
about base-`B` digits that the certificate needs.
-/

namespace MolProof

open Finset

/-- a number given by its first `n` base-`B` digits -/
def ofDig (B : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, d i * B ^ i

theorem ofDig_succ' (B : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    ofDig B d (n + 1) = d 0 + B * ofDig B (fun i => d (i + 1)) n := by
  unfold ofDig
  rw [sum_range_succ', mul_sum]
  simp only [pow_succ, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

theorem ofDig_lt {B : ℕ} {d : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < B) :
    ofDig B d n < B ^ n := by
  induction n generalizing d with
  | zero => simp [ofDig]
  | succ n ih =>
    rw [ofDig_succ']
    have h0 := hd 0 (Nat.succ_pos n)
    have h1 : ofDig B (fun i => d (i + 1)) n < B ^ n := ih fun i hi => hd (i + 1) (by omega)
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0
    calc d 0 + B * ofDig B (fun i => d (i + 1)) n
        < B + B * ofDig B (fun i => d (i + 1)) n := by omega
      _ = B * (ofDig B (fun i => d (i + 1)) n + 1) := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_left _ h1
      _ = B ^ (n + 1) := by ring

/-- the `j`-th digit of `ofDig` -/
theorem ofDig_digit {B : ℕ} {d : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < B) {j : ℕ} (hj : j < n) :
    ofDig B d n / B ^ j % B = d j := by
  induction n generalizing d j with
  | zero => omega
  | succ n ih =>
    have h0 := hd 0 (Nat.succ_pos n)
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0
    rw [ofDig_succ']
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      have : (d 0 + B * ofDig B (fun i => d (i + 1)) n) / B ^ (j + 1)
          = ofDig B (fun i => d (i + 1)) n / B ^ j := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
      rw [this]
      exact ih (fun i hi => hd (i + 1) (by omega)) (by omega)

/-- two digit sequences with the same value agree (all digits below `B`) -/
theorem ofDig_inj {B : ℕ} {d e : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < B) (he : ∀ i < n, e i < B)
    (h : ofDig B d n = ofDig B e n) : ∀ i < n, d i = e i := by
  intro i hi
  rw [← ofDig_digit hd hi, ← ofDig_digit he hi, h]


/-! ## Biased signed coefficients -/

/-- the series value `∑ c_i B^i` of the first `n` coefficients -/
def sval (B : ℕ) (c : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, c i * (B : ℤ) ^ i

/-- the bias `h ∑ B^i` -/
def bias (B h n : ℕ) : ℕ := ofDig B (fun _ => h) n

/-- biased digits `c_i + h` of an in-range sequence -/
def bdig (h : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℕ := (c i + h).toNat

theorem ofDig_bdig {B h : ℕ} {c : ℕ → ℤ} {n : ℕ} (hc : ∀ i < n, -(h : ℤ) ≤ c i) :
    (ofDig B (bdig h c) n : ℤ) = bias B h n + sval B c n := by
  unfold bias sval bdig
  unfold ofDig
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Int.toNat_of_nonneg (by linarith [hc i (mem_range.1 hi)])]
  ring

/-- **Exactness.** A number below `B^n` that is congruent mod `B^n` to the biased value of an
in-range sequence holds exactly that sequence in its digits. -/
theorem digits_of_modEq {W n N : ℕ} (hW : 0 < W) {c : ℕ → ℤ}
    (hc : ∀ i < n, -(2 ^ (W - 1) : ℤ) ≤ c i ∧ c i < 2 ^ (W - 1))
    (hN : N < (2 ^ W) ^ n)
    (hmod : (N : ℤ) ≡ bias (2 ^ W) (2 ^ (W - 1)) n + sval (2 ^ W) c n [ZMOD ((2 ^ W) ^ n : ℕ)]) :
    N = ofDig (2 ^ W) (bdig (2 ^ (W - 1)) c) n ∧
      ∀ i < n, ((N / (2 ^ W) ^ i % 2 ^ W : ℕ) : ℤ) = c i + 2 ^ (W - 1) := by
  have hB : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd : ∀ i < n, bdig (2 ^ (W - 1)) c i < 2 ^ W := by
    intro i hi
    obtain ⟨h1, h2⟩ := hc i hi
    unfold bdig
    have : (c i + ((2 ^ (W - 1) : ℕ) : ℤ)).toNat < 2 ^ W ↔
        c i + ((2 ^ (W - 1) : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by
      rw [Int.toNat_lt (by push_cast; linarith)]
    rw [this, hB]; push_cast; linarith
  have hlt := ofDig_lt hd
  have hval := ofDig_bdig (B := 2 ^ W) (n := n) (c := c) (h := 2 ^ (W - 1))
    (fun i hi => by push_cast; exact (hc i hi).1)
  have heq : N = ofDig (2 ^ W) (bdig (2 ^ (W - 1)) c) n := by
    have h1 : (N : ℤ) ≡ (ofDig (2 ^ W) (bdig (2 ^ (W - 1)) c) n : ℕ) [ZMOD ((2 ^ W) ^ n : ℕ)] := by
      rw [hval]; push_cast at hmod ⊢; exact hmod
    have h3 : N ≡ ofDig (2 ^ W) (bdig (2 ^ (W - 1)) c) n [MOD (2 ^ W) ^ n] :=
      Int.natCast_modEq_iff.mp h1
    exact Nat.ModEq.eq_of_lt_of_lt h3 hN hlt
  refine ⟨heq, fun i hi => ?_⟩
  rw [heq, ofDig_digit hd hi]
  unfold bdig
  rw [Int.toNat_of_nonneg (by push_cast; linarith [(hc i hi).1])]
  push_cast; ring

/-! ## Bits of a packed number -/

theorem testBit_ofDig {W : ℕ} (hW : 0 < W) {e : ℕ → ℕ} {n : ℕ} (he : ∀ i < n, e i < 2 ^ W)
    (j : ℕ) : (ofDig (2 ^ W) e n).testBit j = (decide (j < W * n) && (e (j / W)).testBit (j % W)) := by
  by_cases hj : j < W * n
  · have hi : j / W < n := by
      rw [Nat.div_lt_iff_lt_mul hW]; linarith [mul_comm W n]
    have hjd : j = j % W + W * (j / W) := by rw [Nat.mod_add_div]
    have hdig := ofDig_digit he hi
    rw [← pow_mul] at hdig
    simp only [hj, decide_true, Bool.true_and]
    conv_lhs => rw [hjd]
    rw [← Nat.testBit_div_two_pow, ← hdig, Nat.testBit_mod_two_pow]
    simp [Nat.mod_lt j hW]
  · simp only [hj, decide_false, Bool.false_and]
    apply Nat.testBit_eq_false_of_lt
    calc ofDig (2 ^ W) e n < (2 ^ W) ^ n := ofDig_lt he
      _ = 2 ^ (W * n) := by rw [← pow_mul]
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- digitwise `&&&` of packed numbers -/
theorem ofDig_land {W : ℕ} (hW : 0 < W) {d e : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < 2 ^ W)
    (he : ∀ i < n, e i < 2 ^ W) :
    ofDig (2 ^ W) d n &&& ofDig (2 ^ W) e n = ofDig (2 ^ W) (fun i => d i &&& e i) n := by
  have hde : ∀ i < n, (d i &&& e i) < 2 ^ W := fun i hi => by
    exact lt_of_le_of_lt Nat.and_le_left (hd i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, testBit_ofDig hW hd, testBit_ofDig hW he, testBit_ofDig hW hde,
    Nat.testBit_land]
  cases decide (j < W * n) <;> simp

/-- digitwise `^^^` of packed numbers -/
theorem ofDig_xor {W : ℕ} (hW : 0 < W) {d e : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < 2 ^ W)
    (he : ∀ i < n, e i < 2 ^ W) :
    ofDig (2 ^ W) d n ^^^ ofDig (2 ^ W) e n = ofDig (2 ^ W) (fun i => d i ^^^ e i) n := by
  have hde : ∀ i < n, (d i ^^^ e i) < 2 ^ W := fun i hi => Nat.xor_lt_two_pow (hd i hi) (he i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_ofDig hW hd, testBit_ofDig hW he, testBit_ofDig hW hde,
    Nat.testBit_xor]
  cases decide (j < W * n) <;> simp

theorem ofDig_add {B : ℕ} (d e : ℕ → ℕ) (n : ℕ) :
    ofDig B d n + ofDig B e n = ofDig B (fun i => d i + e i) n := by
  unfold ofDig; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem ofDig_smul {B : ℕ} (k : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    k * ofDig B d n = ofDig B (fun i => k * d i) n := by
  unfold ofDig; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem ofDig_congr {B : ℕ} {d e : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, d i = e i) :
    ofDig B d n = ofDig B e n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

/-- subtraction digitwise, when no digit borrows -/
theorem ofDig_sub {B : ℕ} {d e : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, e i ≤ d i) :
    ofDig B d n - ofDig B e n = ofDig B (fun i => d i - e i) n := by
  have : ofDig B d n = ofDig B (fun i => d i - e i) n + ofDig B e n := by
    rw [ofDig_add]; exact ofDig_congr fun i hi => by have := h i hi; omega
  omega

/-- shifting right by `k < W` and keeping the low `W - k` bits of each slot divides each
digit by `2^k` -/
theorem shift_mask {W k : ℕ} (hk : k < W) {d : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < 2 ^ W) :
    (ofDig (2 ^ W) d n >>> k) &&& ofDig (2 ^ W) (fun _ => 2 ^ (W - k) - 1) n
      = ofDig (2 ^ W) (fun i => d i >>> k) n := by
  have hW : 0 < W := by omega
  have hm : ∀ i < n, (fun _ => 2 ^ (W - k) - 1) i < 2 ^ W := fun i _ => by
    have : 2 ^ (W - k) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 0 < 2 ^ (W - k) := by positivity
    simp only; omega
  have hs : ∀ i < n, d i >>> k < 2 ^ W := fun i hi => by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (hd i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, Nat.testBit_shiftRight, testBit_ofDig hW hd, testBit_ofDig hW hm,
    testBit_ofDig hW hs, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hj : j < W * n
  · have hjd : j / W < n := by rw [Nat.div_lt_iff_lt_mul hW]; linarith [mul_comm W n]
    by_cases hr : j % W < W - k
    · have hsplit : k + j = (k + j % W) + W * (j / W) := by
        have := Nat.mod_add_div j W; omega
      have e1 : (k + j) / W = j / W := by
        rw [hsplit, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
      have e2 : (k + j) % W = k + j % W := by
        rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hkj : k + j < W * n := by
        have := Nat.mod_add_div j W
        have : W * (j / W) + W ≤ W * n := by nlinarith
        omega
      simp [hj, hr, hkj, e1, e2]
    · have hb : (d (j / W)).testBit (k + j % W) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hd _ hjd)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hj, hr, hb]
  · have : ¬ (k + j < W * n) := by omega
    simp [hj, this]

end MolProof
