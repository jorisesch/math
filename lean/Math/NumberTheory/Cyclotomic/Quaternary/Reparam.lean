/-
Solving r x + s y + r s t = M: with B = M s⁻¹ mod r and A = (M − sB)/r, the solutions are
x = A − s(j+t), y = B + r j (j, t ≥ 0, s(j+t) ≤ A).
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Flat

open Finset

namespace Quaternary

/-- s⁻¹ mod r as a natural number. -/
def sbar (r s : ℕ) : ℕ := ((s : ZMod r)⁻¹).val

/-- B = M s⁻¹ mod r. -/
def Bv (r s M : ℕ) : ℕ := (M * sbar r s) % r

lemma sum_single_x (r c M N : ℕ) (hr : 0 < r) (hM : M < N) (φ : ℕ → ℤ) :
    (∑ x ∈ range N, if r * x + c = M then φ x else 0) =
      if c ≤ M ∧ r ∣ M - c then φ ((M - c) / r) else 0 := by
  split_ifs with h
  · obtain ⟨hc, k, hk⟩ := h
    have hx : (M - c) / r = k := by rw [hk, Nat.mul_div_cancel_left k hr]
    rw [hx, sum_eq_single k]
    · rw [if_pos (by rw [← hk]; omega)]
    · intro b _ hb
      rw [if_neg]
      intro h2
      apply hb
      have : r * b = r * k := by omega
      exact Nat.eq_of_mul_eq_mul_left hr this
    · intro hk2
      exfalso; apply hk2
      rw [mem_range]
      have : k ≤ r * k := Nat.le_mul_of_pos_left k hr
      omega
  · apply sum_eq_zero
    intro x _
    rw [if_neg]
    intro h2
    exact h ⟨by omega, ⟨x, by omega⟩⟩

section
variable {r s : ℕ} [hr : Fact r.Prime] (hs : s.Prime) (hrs : r ≠ s)
include hs hrs

lemma s_ne_zero_mod : (s : ZMod r) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hrs ((Nat.prime_dvd_prime_iff_eq hr.out hs).mp h)

lemma Bv_cast (M : ℕ) : ((Bv r s M : ℕ) : ZMod r) = (M : ZMod r) * (s : ZMod r)⁻¹ := by
  unfold Bv sbar
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id]

lemma Bv_lt (M : ℕ) : Bv r s M < r := Nat.mod_lt _ hr.out.pos

/-- r ∣ M − s y (with s y ≤ M) iff y ≡ B (mod r). -/
lemma dvd_iff_mod (M y : ℕ) (hy : s * y ≤ M) : r ∣ M - s * y ↔ y % r = Bv r s M := by
  have hsne := s_ne_zero_mod hs hrs
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hy, sub_eq_zero]
  rw [show (y % r = Bv r s M) ↔ ((y : ZMod r) = (Bv r s M : ZMod r)) by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Bv_lt (r := r) hs hrs M)]]
  rw [Bv_cast hs hrs]
  push_cast
  constructor
  · intro h; rw [h]; field_simp
  · intro h; rw [h]; field_simp

lemma dvd_sB (M : ℕ) (h : s * Bv r s M ≤ M) : r ∣ M - s * Bv r s M := by
  rw [dvd_iff_mod hs hrs M _ h, Nat.mod_eq_of_lt (Bv_lt hs hrs M)]

end

theorem reparam {r s : ℕ} [hr : Fact r.Prime] (hs : s.Prime) (hrs : r ≠ s) (N M : ℕ) (hM : M < N)
    (G H F : ℕ → ℤ) :
    (∑ x ∈ range N, ∑ y ∈ range N, ∑ t ∈ range N,
      if r * x + s * y + r * s * t = M then G x * H y * F t else 0) =
    if s * Bv r s M ≤ M then
      ∑ j ∈ range N, ∑ t ∈ range N,
        if s * (j + t) ≤ (M - s * Bv r s M) / r then
          F t * H (Bv r s M + r * j) * G ((M - s * Bv r s M) / r - s * (j + t)) else 0
    else 0 := by
  have hr0 := hr.out.pos
  have hs0 := hs.pos
  set B := Bv r s M with hB
  -- x innermost
  rw [sum_comm]
  rw [show (∑ y ∈ range N, ∑ x ∈ range N, ∑ t ∈ range N,
      if r * x + s * y + r * s * t = M then G x * H y * F t else 0) =
      ∑ y ∈ range N, ∑ t ∈ range N, ∑ x ∈ range N,
      if r * x + (s * y + r * s * t) = M then G x * H y * F t else 0 from by
    apply sum_congr rfl; intro y _; rw [sum_comm]
    apply sum_congr rfl; intro t _; apply sum_congr rfl; intro x _
    rw [show r * x + s * y + r * s * t = r * x + (s * y + r * s * t) by ring]]
  simp only [fun y t => sum_single_x r (s * y + r * s * t) M N hr0 hM (fun x => G x * H y * F t)]
  -- condition on y: y = B + r j
  have hcond : ∀ y t, (s * y + r * s * t ≤ M ∧ r ∣ M - (s * y + r * s * t)) ↔
      (s * y + r * s * t ≤ M ∧ y % r = B) := by
    intro y t
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, (dvd_iff_mod hs hrs M y (by omega)).1 ?_⟩
      have : M - s * y = (M - (s * y + r * s * t)) + r * (s * t) := by
        have : r * s * t = r * (s * t) := by ring
        omega
      rw [this]; exact dvd_add h2 (dvd_mul_right _ _)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hd := (dvd_iff_mod hs hrs M y (by omega)).2 h2
      have : M - (s * y + r * s * t) = (M - s * y) - r * (s * t) := by
        have : r * s * t = r * (s * t) := by ring
        omega
      rw [this]; exact Nat.dvd_sub hd (dvd_mul_right _ _)
  simp only [hcond]
  -- split y by y % r = B
  have hy : ∀ (Φ : ℕ → ℤ), (∀ y, N ≤ y → Φ y = 0) →
      (∑ y ∈ range N, if y % r = B then Φ y else 0) = ∑ j ∈ range N, Φ (B + r * j) := by
    intro Φ hΦ
    rw [← sum_filter]
    have hset : (range N).filter (fun y => y % r = B) =
        ((range N).filter (fun j => B + r * j < N)).image (fun j => B + r * j) := by
      ext y
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hyN, hyB⟩
        refine ⟨y / r, ⟨?_, ?_⟩, ?_⟩
        · have : y / r ≤ y := Nat.div_le_self y r
          omega
        · have := Nat.div_add_mod y r; rw [hyB] at this; omega
        · have := Nat.div_add_mod y r; rw [hyB] at this; omega
      · rintro ⟨j, ⟨_, hj⟩, rfl⟩
        refine ⟨hj, ?_⟩
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Bv_lt hs hrs M)]
    rw [hset, sum_image (fun a _ b _ h => by
      have : r * a = r * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hr0 this), sum_filter]
    apply sum_congr rfl; intro j _
    split_ifs with h
    · rfl
    · rw [hΦ _ (by omega)]
  -- move the y-condition out: Σ_y Σ_t [..∧ y%r=B] = Σ_y [y%r=B] Σ_t [..]
  rw [show (∑ y ∈ range N, ∑ t ∈ range N,
      if s * y + r * s * t ≤ M ∧ y % r = B then G ((M - (s * y + r * s * t)) / r) * H y * F t else 0) =
      ∑ y ∈ range N, if y % r = B then ∑ t ∈ range N,
        (if s * y + r * s * t ≤ M then G ((M - (s * y + r * s * t)) / r) * H y * F t else 0) else 0 from by
    apply sum_congr rfl; intro y _
    split_ifs with h
    · apply sum_congr rfl; intro t _
      by_cases h2 : s * y + r * s * t ≤ M
      · rw [if_pos ⟨h2, h⟩, if_pos h2]
      · rw [if_neg (fun h3 => h2 h3.1), if_neg h2]
    · apply sum_eq_zero; intro t _; rw [if_neg (fun h3 => h h3.2)]]
  rw [hy]
  swap
  · intro y hyN
    apply sum_eq_zero; intro t _
    rw [if_neg]
    intro h
    have : y ≤ s * y := Nat.le_mul_of_pos_left y hs0
    omega
  -- now y = B + r j
  split_ifs with hsB
  · apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro t _
    have hdiv : r ∣ M - s * B := dvd_sB hs hrs M hsB
    obtain ⟨A, hA⟩ := hdiv
    have hAeq : (M - s * B) / r = A := by rw [hA, Nat.mul_div_cancel_left A hr0]
    rw [hAeq]
    have key : s * (B + r * j) + r * s * t ≤ M ↔ s * (j + t) ≤ A := by
      constructor
      · intro h
        have : r * (s * (j + t)) ≤ r * A := by
          have e : s * (B + r * j) + r * s * t = s * B + r * (s * (j + t)) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left this hr0
      · intro h
        have : r * (s * (j + t)) ≤ r * A := Nat.mul_le_mul_left r h
        have e : s * (B + r * j) + r * s * t = s * B + r * (s * (j + t)) := by ring
        omega
    by_cases h : s * (j + t) ≤ A
    · rw [if_pos (key.2 h), if_pos h]
      have : (M - (s * (B + r * j) + r * s * t)) / r = A - s * (j + t) := by
        have e : M - (s * (B + r * j) + r * s * t) = r * (A - s * (j + t)) := by
          have e1 : s * (B + r * j) + r * s * t = s * B + r * (s * (j + t)) := by ring
          rw [e1, Nat.mul_sub, ← hA]; omega
        rw [e, Nat.mul_div_cancel_left _ hr0]
      rw [this]; ring
    · rw [if_neg (fun h2 => h (key.1 h2)), if_neg h]
  · apply sum_eq_zero; intro j _
    apply sum_eq_zero; intro t _
    rw [if_neg]
    intro h
    apply hsB
    have : s * B ≤ s * (B + r * j) := Nat.mul_le_mul_left s (by omega)
    omega

end Quaternary
