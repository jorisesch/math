import Math.NumberTheory.Cyclotomic.HigherBound.Mass
import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Reverse

/-!
# The mass of Φ_pqr

Main result: `ternary_mass`. For primes p < q < r, 9·S(Φ_pqr) ≤ 4·p²·q·r, where S is the sum of
the absolute values of the coefficients. This is Bzdęga's Lemma 5 (2012), d ≤ ε(2 − ε)/2 with
ε = 2/3.

Write a_m for the coefficients of Φ_pqr, N = qr and D = φ(pqr) for the degree. Three bounds hold:
* |a_m| ≤ 2(⌊m/N⌋ + 1) (Bloom), because the coefficients of Φ_pqr·(1 − X^N) are at most 2
  in size (`ternary_step`);
* the same bound read from the top end, since a_m = a_{D−m};
* |a_m| ≤ 2p/3 (`dt_two_thirds`).
As D < (p − 1)N, the m with ⌊m/N⌋ = j contribute at most N·min(2(j + 1), 2(p − 1 − j), ⌊2p/3⌋),
and the sum over j < p − 1 of these minima is at most 4p²/9 (with equality when 3 ∣ p).
-/

open Polynomial Finset QuaternaryBound

namespace HigherBound

/-- **Bloom's bound.** |a_m| ≤ 2(⌊m/qr⌋ + 1) for the coefficients of Φ_pqr. -/
theorem ternary_bloom {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (m : ℕ) :
    |(cyclotomic (p * q * r) ℤ).coeff m| ≤ 2 * ((m / (q * r) : ℕ) + 1 : ℤ) := by
  set Φ := cyclotomic (p * q * r) ℤ
  set N := q * r with hNdef
  have hN : 0 < N := Nat.mul_pos hq.pos hr.pos
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hstep := ternary_step hp hq hr hpq hrp hrq m
  have e : (Φ * (1 - X ^ N)).coeff m = Φ.coeff m - (if N ≤ m then Φ.coeff (m - N) else 0) := by
    rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
  rw [← hNdef, e] at hstep
  split_ifs at hstep with h
  · have hprev := ih (m - N) (by omega)
    have hd : m / N = (m - N) / N + 1 := by
      rw [← Nat.add_div_right _ hN, Nat.sub_add_cancel h]
    rw [hd, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at hstep hprev ⊢
    constructor <;> linarith [hstep.1, hstep.2, hprev.1, hprev.2]
  · rw [Nat.div_eq_of_lt (by omega)]
    simpa using hstep

/-- Summing a function of ⌊m/N⌋ over m < kN. -/
lemma sum_div_blocks (b : ℕ → ℤ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ∑ m ∈ range (k * N), b (m / N) = N * ∑ j ∈ range k, b j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl (g := fun _ => b k) fun x hx => by
      rw [show k * N + x = x + k * N by ring, Nat.add_mul_div_right x k hN,
        Nat.div_eq_of_lt (mem_range.1 hx), zero_add]]
    simp

/-- The partial sums of min(2(j + 1), A). -/
lemma sum_min_closed (A : ℕ) (k : ℕ) :
    ∑ j ∈ range (A / 2 + k), min (2 * (j + 1)) A = A / 2 * (A / 2 + 1) + k * A := by
  set t := A / 2 with ht
  have h0 : ∀ i ≤ t, ∑ j ∈ range i, min (2 * (j + 1)) A = i * (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [sum_range_succ, ih (by omega), min_eq_left (by omega)]
      ring
  induction k with
  | zero => simpa using h0 t le_rfl
  | succ k ih =>
    rw [← add_assoc, sum_range_succ, ih, min_eq_right (by omega)]
    ring

/-- The sum of the tent minima min(2(j + 1), 2(n − j), A) over j < n, for A ≤ n + 1 and
⌊A/2⌋ ≤ n. -/
lemma tent_sum (n A : ℕ) (hA : A ≤ n + 1) (ht : A / 2 ≤ n) :
    ∑ j ∈ range n, min (min (2 * (j + 1)) (2 * (n - j))) A + n * A
      = 2 * (A / 2 * (A / 2 + 1) + (n - A / 2) * A) := by
  have hrefl : ∑ j ∈ range n, min (2 * (n - j)) A = ∑ j ∈ range n, min (2 * (j + 1)) A := by
    rw [← sum_range_reflect (fun j => min (2 * (j + 1)) A) n]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    congr 2; omega
  have hterm : ∀ j ∈ range n, min (min (2 * (j + 1)) (2 * (n - j))) A + A
      = min (2 * (j + 1)) A + min (2 * (n - j)) A := by
    intro j hj
    have := mem_range.1 hj
    simp only [min_def]
    split_ifs <;> omega
  have hsplit := sum_congr rfl hterm
  rw [sum_add_distrib, sum_add_distrib, hrefl, sum_const, card_range, smul_eq_mul] at hsplit
  rw [hsplit]
  have := sum_min_closed A (n - A / 2)
  rw [Nat.add_sub_cancel' ht] at this
  rw [this]; ring

lemma tent_arith (t k A T : ℕ) (hA : A = 2 * t ∨ A = 2 * t + 1)
    (key : T + (t + k) * A = 2 * (t * (t + 1) + k * A)) (h3 : 3 * A ≤ 2 * (t + k + 1)) :
    9 * T ≤ 4 * (t + k + 1) ^ 2 := by
  rcases hA with rfl | rfl <;> nlinarith

/-- The counting inequality: 9·∑_{j<p−1} min(2(j + 1), 2(p − 1 − j), A) ≤ 4p² when 3A ≤ 2p. -/
lemma tent_bound (p A : ℕ) (hp : 2 ≤ p) (hA : 3 * A ≤ 2 * p) :
    9 * ∑ j ∈ range (p - 1), min (min (2 * (j + 1)) (2 * (p - 1 - j))) A ≤ 4 * p ^ 2 := by
  have key := tent_sum (p - 1) A (by omega) (by omega)
  have hk : p - 1 = A / 2 + (p - 1 - A / 2) := by omega
  rw [hk, Nat.add_sub_cancel_left] at key
  rw [← hk] at key
  have := tent_arith (A / 2) (p - 1 - A / 2) A _ (by omega) (by rw [← hk]; exact key)
    (by omega)
  rwa [← hk, Nat.sub_add_cancel (by omega)] at this

/-- **The mass of Φ_pqr.** For primes p < q < r, 9·S(Φ_pqr) ≤ 4·p²·q·r. -/
theorem ternary_mass {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    9 * mass (cyclotomic (p * q * r) ℤ) ≤ 4 * p ^ 2 * (q * r) := by
  set Φ := cyclotomic (p * q * r) ℤ
  set N := q * r with hNdef
  have hN : 0 < N := Nat.mul_pos hq.pos hr.pos
  have hp2 := hp.two_le
  set D := Φ.natDegree with hDdef
  -- the degree: D + 1 ≤ (p − 1)·N
  have hD : D = (p - 1) * (q * r).totient := by
    rw [hDdef, natDegree_cyclotomic, mul_assoc, Nat.totient_mul, Nat.totient_prime hp]
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hp hq).2 (by omega))
      ((Nat.coprime_primes hp hr).2 (by omega))
  have hφ : (q * r).totient + 1 ≤ N := by
    have := Nat.totient_lt (q * r) (by nlinarith [hq.two_le, hr.two_le]); omega
  have hDN : D + 1 ≤ (p - 1) * N := by
    have h1 : (p - 1) * ((q * r).totient + 1) ≤ (p - 1) * N := Nat.mul_le_mul_left _ hφ
    rw [mul_add, mul_one] at h1
    omega
  set n := p - 1
  set A := 2 * p / 3
  set b : ℕ → ℕ := fun j => min (min (2 * (j + 1)) (2 * (n - j))) A
  have hterm : ∀ m ∈ range (D + 1), |Φ.coeff m| ≤ ((b (m / N) : ℕ) : ℤ) := by
    intro m hm
    have hmD : m ≤ D := by have := mem_range.1 hm; omega
    set j := m / N
    have hjm : j * N ≤ m := Nat.div_mul_le_self m N
    have h1 : |Φ.coeff m| ≤ ((2 * (j + 1) : ℕ) : ℤ) := by
      have h : |Φ.coeff m| ≤ 2 * ((j : ℕ) + 1 : ℤ) :=
        ternary_bloom hp hq hr (by omega) (by omega) (by omega) m
      exact h.trans (le_of_eq (by push_cast; ring))
    have h2 : |Φ.coeff m| ≤ ((2 * (n - j) : ℕ) : ℤ) := by
      have hsym : Φ.coeff m = Φ.coeff (D - m) := by
        have hDt : D = (p * q * r).totient := natDegree_cyclotomic _ _
        have := cyclotomic_coeff_symm (p * q * r)
          (by nlinarith [hq.two_le, hr.two_le]) (k := m) (by rw [← hDt]; exact hmD)
        rw [← hDt] at this
        exact this.symm
      have hb := ternary_bloom hp hq hr (by omega) (by omega) (by omega) (D - m)
      rw [← hsym] at hb
      have hk : (D - m) / N + 1 ≤ n - j := by
        have : (D - m) / N < n - j := by
          rw [Nat.div_lt_iff_lt_mul hN, Nat.sub_mul]
          omega
        omega
      refine hb.trans ?_
      have : 2 * ((D - m) / N + 1) ≤ 2 * (n - j) := by omega
      exact_mod_cast this
    have h3 : |Φ.coeff m| ≤ (A : ℤ) := by
      have := dt_two_thirds hp hq hr hpq hqr m
      generalize |Φ.coeff m| = x at this ⊢
      omega
    simp only [b]
    rw [Nat.cast_min, Nat.cast_min]
    exact le_min (le_min h1 h2) h3
  have hsum : mass Φ ≤ N * ∑ j ∈ range n, ((b j : ℕ) : ℤ) := by
    rw [mass_eq, ← sum_div_blocks (fun j => ((b j : ℕ) : ℤ)) hN n]
    refine (sum_le_sum hterm).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by rw [mul_comm] at hDN ⊢; omega))
      fun i _ _ => by positivity
  have htent := tent_bound p A hp2 (by omega)
  have htent' : 9 * ∑ j ∈ range n, ((b j : ℕ) : ℤ) ≤ 4 * (p : ℤ) ^ 2 := by
    exact_mod_cast htent
  have hN0 : (0 : ℤ) ≤ N := by positivity
  calc 9 * mass Φ ≤ N * (9 * ∑ j ∈ range n, ((b j : ℕ) : ℤ)) := by linarith
    _ ≤ N * (4 * (p : ℤ) ^ 2) := mul_le_mul_of_nonneg_left htent' hN0
    _ = 4 * p ^ 2 * (q * r) := by rw [hNdef]; push_cast; ring

end HigherBound
