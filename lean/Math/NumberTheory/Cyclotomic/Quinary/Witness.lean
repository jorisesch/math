import Math.NumberTheory.Cyclotomic.Quinary.Setup

/-!
# Witnesses when `p ≥ 5` or `q ≢ 2 (mod 3)`

Write `q = A + ρ` with `A` a multiple of `p` and `ρ = q mod p`.

* `ρ ≤ p - 2`: the short sum with `c = ρ + 1` at `k = s ρ + κ`, `κ = q - 2ρ - 1`
  (`s ≡ 1`) or `κ = q - ρ - 1` (`s ≡ -1`), equals `-2`. It runs over the coefficients of
  `Φ_pq` on the window `[q - 2ρ, q]`, where the only nonzero ones are at `A`, `A + 1` and `q`.
* `ρ = p - 1`, `p ≥ 5`: the short sum with `c = 2` at `k = s + q - 2` (`s ≡ 1`) or
  `k = s + q - 1` (`s ≡ -1`) equals `-2`; it uses `a_pq(q) = 1`, `a_pq(q ± 1) = 0`.
-/

open Polynomial Finset

namespace Quinary

lemma e_mul_add {p a d : ℕ} (hd : d < p) :
    e p (a * p + d) = (if d = 0 then 1 else 0) - (if d = 1 then 1 else 0) := by
  unfold e
  rw [mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

lemma e_mul_sub {p a d : ℕ} (ha : 1 ≤ a) (hd1 : 1 ≤ d) (hd2 : d + 2 ≤ p) :
    e p (a * p - d) = 0 := by
  have : a * p - d = (a - 1) * p + (p - d) := by
    have : (a - 1) * p + p = a * p := by
      rw [← add_one_mul, Nat.sub_add_cancel ha]
    omega
  rw [this, e_mul_add (by omega)]
  rw [if_neg (by omega), if_neg (by omega)]
  norm_num

lemma e_zero (p : ℕ) : e p 0 = 1 := by simp [e]

/-- Two counting identities on `[0, ρ]²`. -/
lemma count_one (ρ : ℕ) :
    ∑ n ∈ range (ρ + 1), ∑ J ∈ range (ρ + 1),
      ((if J + n = ρ then (1 : ℤ) else 0) - (if J + n + 1 = ρ then 1 else 0)
        + (if J + n = 0 then 1 else 0)) = 2 := by
  have hin : ∀ n ∈ range (ρ + 1), (∑ J ∈ range (ρ + 1),
      ((if J + n = ρ then (1 : ℤ) else 0) - (if J + n + 1 = ρ then 1 else 0)
        + (if J + n = 0 then 1 else 0)))
      = 1 - (if n + 1 ≤ ρ then 1 else 0) + (if n = 0 then 1 else 0) := by
    intro n hn
    rw [mem_range] at hn
    rw [sum_add_distrib, sum_sub_distrib]
    have e1 : ∑ J ∈ range (ρ + 1), (if J + n = ρ then (1 : ℤ) else 0) = 1 := by
      rw [sum_eq_single (ρ - n)]
      · rw [if_pos (by omega)]
      · intro J _ hJ; rw [if_neg (by omega)]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    have e2 : ∑ J ∈ range (ρ + 1), (if J + n + 1 = ρ then (1 : ℤ) else 0)
        = if n + 1 ≤ ρ then 1 else 0 := by
      split_ifs with h
      · rw [sum_eq_single (ρ - n - 1)]
        · rw [if_pos (by omega)]
        · intro J _ hJ; rw [if_neg (by omega)]
        · intro h'; exact absurd (mem_range.2 (by omega)) h'
      · exact sum_eq_zero fun J _ => by rw [if_neg (by omega)]
    have e3 : ∑ J ∈ range (ρ + 1), (if J + n = 0 then (1 : ℤ) else 0)
        = if n = 0 then 1 else 0 := by
      split_ifs with h
      · rw [sum_eq_single 0]
        · rw [if_pos (by omega)]
        · intro J _ hJ; rw [if_neg (by omega)]
        · intro h'; exact absurd (mem_range.2 (by omega)) h'
      · exact sum_eq_zero fun J _ => by rw [if_neg (by omega)]
    rw [e1, e2, e3]
  rw [sum_congr rfl hin, sum_add_distrib, sum_sub_distrib]
  have f2 : ∑ n ∈ range (ρ + 1), (if n + 1 ≤ ρ then (1 : ℤ) else 0) = ρ := by
    rw [sum_range_succ, if_neg (by omega), add_zero]
    rw [sum_congr rfl (fun n hn => if_pos (by rw [mem_range] at hn; omega))]
    simp
  have f3 : ∑ n ∈ range (ρ + 1), (if n = 0 then (1 : ℤ) else 0) = 1 := by
    rw [sum_ite_eq']; simp
  rw [f2, f3]
  simp

lemma count_two (ρ : ℕ) :
    ∑ n ∈ range (ρ + 1), ∑ J ∈ range (ρ + 1),
      ((if J = n then (1 : ℤ) else 0) - (if J = n + 1 then 1 else 0)
        + (if J = ρ ∧ n = 0 then 1 else 0)) = 2 := by
  have hin : ∀ n ∈ range (ρ + 1), (∑ J ∈ range (ρ + 1),
      ((if J = n then (1 : ℤ) else 0) - (if J = n + 1 then 1 else 0)
        + (if J = ρ ∧ n = 0 then 1 else 0)))
      = 1 - (if n + 1 ≤ ρ then 1 else 0) + (if n = 0 then 1 else 0) := by
    intro n hn
    rw [mem_range] at hn
    rw [sum_add_distrib, sum_sub_distrib]
    have e1 : ∑ J ∈ range (ρ + 1), (if J = n then (1 : ℤ) else 0) = 1 := by
      rw [sum_ite_eq']; simp only [mem_range]; rw [if_pos (by omega)]
    have e2 : ∑ J ∈ range (ρ + 1), (if J = n + 1 then (1 : ℤ) else 0)
        = if n + 1 ≤ ρ then 1 else 0 := by
      rw [sum_ite_eq']
      simp only [mem_range]
      split_ifs <;> first | rfl | omega
    have e3 : ∑ J ∈ range (ρ + 1), (if J = ρ ∧ n = 0 then (1 : ℤ) else 0)
        = if n = 0 then 1 else 0 := by
      split_ifs with h
      · rw [sum_eq_single ρ]
        · rw [if_pos ⟨rfl, h⟩]
        · intro J _ hJ; rw [if_neg (by omega)]
        · intro h'; exact absurd (mem_range.2 (by omega)) h'
      · exact sum_eq_zero fun J _ => by rw [if_neg (by omega)]
    rw [e1, e2, e3]
  rw [sum_congr rfl hin, sum_add_distrib, sum_sub_distrib]
  have f2 : ∑ n ∈ range (ρ + 1), (if n + 1 ≤ ρ then (1 : ℤ) else 0) = ρ := by
    rw [sum_range_succ, if_neg (by omega), add_zero]
    rw [sum_congr rfl (fun n hn => if_pos (by rw [mem_range] at hn; omega))]
    simp
  have f3 : ∑ n ∈ range (ρ + 1), (if n = 0 then (1 : ℤ) else 0) = 1 := by
    rw [sum_ite_eq']; simp
  rw [f2, f3]
  simp

namespace Base

variable {p q r s : ℕ} (B : Base p q r s)
include B

lemma rho_pos : 1 ≤ q % p := by
  by_contra h
  have h0 : q % p = 0 := by omega
  have := (Nat.prime_dvd_prime_iff_eq B.hp B.hq).1 (Nat.dvd_of_mod_eq_zero h0)
  exact B.pq_ne this

lemma A_ge : 1 ≤ q / p := (Nat.one_le_div_iff B.hp.pos).2 B.pq.le

lemma q_split : q / p * p + q % p = q := by
  rw [mul_comm]; exact Nat.div_add_mod q p

/-- `a_pq(q) = 1 - [ρ = 1]`. -/
lemma apq_q : (cyclotomic (p * q) ℤ).coeff q = 1 - (if q % p = 1 then 1 else 0) := by
  rw [apq_lt_two_q B.hp B.hq B.pq_ne le_rfl (by have := B.hq.pos; omega), Nat.sub_self,
    e_zero]
  have hρ := B.rho_pos
  have hsplit := B.q_split
  conv_lhs => rw [← hsplit]
  rw [e_mul_add (Nat.mod_lt _ B.hp.pos), if_neg (by omega)]
  ring

section small
variable (hρ : q % p + 2 ≤ p)
include hρ

/-- Below `q`, near `A`: `a_pq(A + d) = [d = 0] - [d = 1]` for `d < ρ`. -/
lemma apq_up {d : ℕ} (hd : d < q % p) :
    (cyclotomic (p * q) ℤ).coeff (q / p * p + d) = (if d = 0 then 1 else 0) - (if d = 1 then 1 else 0) := by
  have hsplit := B.q_split
  rw [apq_lt_q B.hp B.hq B.pq_ne (by omega), e_mul_add (by omega)]

/-- `a_pq(A - d) = 0` for `1 ≤ d ≤ ρ`. -/
lemma apq_down {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ q % p) :
    (cyclotomic (p * q) ℤ).coeff (q / p * p - d) = 0 := by
  have hsplit := B.q_split
  rw [apq_lt_q B.hp B.hq B.pq_ne (by omega), e_mul_sub B.A_ge hd1 (by omega)]

lemma window_one {J n : ℕ} (hJ : J ≤ q % p) (hn : n ≤ q % p) :
    (cyclotomic (p * q) ℤ).coeff (q - J - n)
      = (if J + n = q % p then 1 else 0) - (if J + n + 1 = q % p then 1 else 0)
        + (if J + n = 0 then 1 else 0) := by
  have hsplit := B.q_split
  have hρ1 := B.rho_pos
  by_cases h0 : J + n = 0
  · rw [show q - J - n = q by omega, B.apq_q, if_pos h0]
    split_ifs <;> omega
  · rw [if_neg h0, add_zero]
    by_cases hle : J + n ≤ q % p
    · rw [show q - J - n = q / p * p + (q % p - J - n) by omega, B.apq_up hρ (by omega)]
      by_cases h2 : J + n = q % p
      · rw [if_pos (by omega), if_neg (by omega), if_pos h2, if_neg (by omega)]
      · rw [if_neg (by omega), if_neg h2]
        by_cases h3 : J + n + 1 = q % p
        · rw [if_pos (by omega), if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · rw [show q - J - n = q / p * p - (J + n - q % p) by omega,
        B.apq_down hρ (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      ring

lemma window_two {J n : ℕ} (hJ : J ≤ q % p) (hn : n ≤ q % p) :
    (cyclotomic (p * q) ℤ).coeff (q / p * p + J - n)
      = (if J = n then 1 else 0) - (if J = n + 1 then 1 else 0)
        + (if J = q % p ∧ n = 0 then 1 else 0) := by
  have hsplit := B.q_split
  have hρ1 := B.rho_pos
  by_cases htop : J = q % p ∧ n = 0
  · rw [show q / p * p + J - n = q by omega, B.apq_q, if_pos htop]
    split_ifs <;> omega
  · rw [if_neg htop, add_zero]
    by_cases hge : n ≤ J
    · rw [show q / p * p + J - n = q / p * p + (J - n) by omega, B.apq_up hρ (by omega)]
      by_cases h2 : J = n
      · rw [if_pos (by omega), if_neg (by omega), if_pos h2, if_neg (by omega)]
      · rw [if_neg (by omega), if_neg h2]
        by_cases h3 : J = n + 1
        · rw [if_pos (by omega), if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · rw [show q / p * p + J - n = q / p * p - (n - J) by omega,
        B.apq_down hρ (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      ring

/-- The short sum for `ρ ≤ p - 2` and `s ≡ 1 (mod pqr)`. -/
lemma witness_small_one (hs1 : s % (p * q * r) = 1) :
    ∑ n ∈ range (q % p + 1), (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff
            (s * (q % p) + (q - 2 * (q % p) - 1) + (q % p + 1) - n) = -2 := by
  have hsplit := B.q_split
  have hA := B.A_ge
  have hAp : p ≤ q / p * p := Nat.le_mul_of_pos_left p hA
  have hrq := B.r_ge
  rw [B.short_sum_small _ (by omega)]
  have h : ∀ n ∈ range (q % p + 1),
      (cyclotomic (p * q * r * s) ℤ).coeff (s * (q % p) + (q - 2 * (q % p) - 1) + (q % p + 1) - n)
        = ∑ J ∈ range (q % p + 1),
            ((if J + n = q % p then (1 : ℤ) else 0) - (if J + n + 1 = q % p then 1 else 0)
              + (if J + n = 0 then 1 else 0)) := by
    intro n hn
    rw [mem_range] at hn
    rw [show s * (q % p) + (q - 2 * (q % p) - 1) + (q % p + 1) - n
        = s * (q % p) + (q - q % p - n) by omega,
      B.level_two_small_one hs1 (by omega) (by omega)]
    refine sum_congr rfl fun J hJ => ?_
    rw [mem_range] at hJ
    rw [show q % p - J + (q - q % p - n) = q - J - n by omega, B.window_one hρ (by omega) (by omega)]
  rw [sum_congr rfl h, count_one]

/-- The short sum for `ρ ≤ p - 2` and `s ≡ -1 (mod pqr)`. -/
lemma witness_small_neg (hs1 : s % (p * q * r) = p * q * r - 1) :
    ∑ n ∈ range (q % p + 1), (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff
            (s * (q % p) + (q - q % p - 1) + (q % p + 1) - n) = -2 := by
  have hsplit := B.q_split
  have hA := B.A_ge
  have hAp : p ≤ q / p * p := Nat.le_mul_of_pos_left p hA
  have hrq := B.r_ge
  rw [B.short_sum_small _ (by omega)]
  have h : ∀ n ∈ range (q % p + 1),
      (cyclotomic (p * q * r * s) ℤ).coeff (s * (q % p) + (q - q % p - 1) + (q % p + 1) - n)
        = ∑ J ∈ range (q % p + 1),
            ((if J = n then (1 : ℤ) else 0) - (if J = n + 1 then 1 else 0)
              + (if J = q % p ∧ n = 0 then 1 else 0)) := by
    intro n hn
    rw [mem_range] at hn
    rw [show s * (q % p) + (q - q % p - 1) + (q % p + 1) - n = s * (q % p) + (q - n) by omega,
      B.level_two_small_neg hs1 (by omega) (by omega) (by omega)]
    refine sum_congr rfl fun J hJ => ?_
    rw [mem_range] at hJ
    rw [show q - n - (q % p - J) = q / p * p + J - n by omega,
      B.window_two hρ (by omega) (by omega)]
  rw [sum_congr rfl h, count_two]

end small

section big
variable (hρ : q % p = p - 1) (hp5 : 5 ≤ p)
include hρ hp5

lemma apq_q_big : (cyclotomic (p * q) ℤ).coeff q = 1 := by
  rw [B.apq_q, if_neg (by omega)]
  ring

lemma apq_q_succ : (cyclotomic (p * q) ℤ).coeff (q + 1) = 0 := by
  have hsplit := B.q_split
  have hq := B.q_ge
  rw [apq_lt_two_q B.hp B.hq B.pq_ne (by omega) (by omega), show q + 1 - q = 1 by omega]
  have h1 : q + 1 = (q / p + 1) * p + 0 := by rw [add_one_mul]; omega
  rw [h1, e_mul_add B.hp.pos]
  unfold e
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
  simp

lemma apq_q_pred : (cyclotomic (p * q) ℤ).coeff (q - 1) = 0 := by
  have hsplit := B.q_split
  rw [apq_lt_q B.hp B.hq B.pq_ne (by have := B.hq.pos; omega),
    show q - 1 = q / p * p + (p - 2) by omega, e_mul_add (by omega), if_neg (by omega),
    if_neg (by omega)]
  ring

lemma witness_big_one (hs1 : s % (p * q * r) = 1) :
    ∑ n ∈ range 2, (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff (s * 1 + (q - 2) + 2 - n) = -2 := by
  have hrq := B.r_ge
  have hq := B.q_ge
  rw [B.short_sum_small _ (by omega), sum_range_succ, sum_range_one,
    show s * 1 + (q - 2) + 2 - 0 = s * 1 + q by omega,
    show s * 1 + (q - 2) + 2 - 1 = s * 1 + (q - 1) by omega,
    B.level_two_small_one hs1 (by omega) (by omega),
    B.level_two_small_one hs1 (by omega) (by omega)]
  simp only [sum_range_succ]
  rw [show 1 - 0 + q = q + 1 by omega, show 1 - 1 + q = q by omega,
    show 1 - 0 + (q - 1) = q by omega, show 1 - 1 + (q - 1) = q - 1 by omega,
    B.apq_q_big hρ hp5, B.apq_q_succ hρ hp5, B.apq_q_pred hρ hp5]
  norm_num

lemma witness_big_neg (hs1 : s % (p * q * r) = p * q * r - 1) :
    ∑ n ∈ range 2, (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff (s * 1 + (q - 1) + 2 - n) = -2 := by
  have hrq := B.r_ge
  have hq := B.q_ge
  rw [B.short_sum_small _ (by omega), sum_range_succ, sum_range_one,
    show s * 1 + (q - 1) + 2 - 0 = s * 1 + (q + 1) by omega,
    show s * 1 + (q - 1) + 2 - 1 = s * 1 + q by omega,
    B.level_two_small_neg hs1 (by omega) (by omega) (by omega),
    B.level_two_small_neg hs1 (by omega) (by omega) (by omega)]
  simp only [sum_range_succ]
  rw [show q + 1 - (1 - 0) = q by omega, show q + 1 - (1 - 1) = q + 1 by omega,
    show q - (1 - 0) = q - 1 by omega, show q - (1 - 1) = q by omega,
    B.apq_q_big hρ hp5, B.apq_q_succ hρ hp5, B.apq_q_pred hρ hp5]
  norm_num

end big

end Base

end Quinary
