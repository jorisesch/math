import Math.NumberTheory.Cyclotomic.Quinary.Special

/-!
# The exceptional case `p = 3`, `q ≡ 2 (mod 3)`, `r < 4q`

`Special.lean` handles `p = 3`, `q ≡ 2 (mod 3)` when `r > 3q` (`s ≡ 1`) or `r > 4q`
(`s ≡ -1`). Here we close the remaining range `q < r < 4q`. The witnesses are short sums
`∑_{n<c} ψ_m(n) a_m(N - n)`, `m = 3qrs`, with `N` close to `r` or to `s + r`; every
coefficient involved reduces to a coefficient of `Φ_{3q}`, which is known in closed form.

| range           | `r mod 3` | `s mod 3qr` | `N`         | `c`      |
|-----------------|-----------|-------------|-------------|----------|
| `r < 2q`        | 2         | any         | `r`         | `1`      |
| `r < 2q`        | 1         | any         | `r`         | `q + 2`  |
| `2q < r < 3q`   | 1         | `-1`        | `s + r`     | `q + 2`  |
| `2q < r < 3q`   | 1         | `1`         | `s + r - 1` | `q + 2`  |
| `2q < r < 3q`   | 2         | `-1`        | `s + r + 1` | `q + 1`  |
| `2q < r < 3q`   | 2         | `1`         | `s + r`     | `q + 1`  |
| `3q < r < 4q`   | 1         | `-1`        | `s + r`     | `3q + 2` |
| `3q < r < 4q`   | 2         | `-1`        | `s + r + 1` | `3q + 1` |

Each short sum equals `-2`.
-/

open Polynomial Finset

set_option linter.unusedSectionVars false

namespace Quinary

namespace Base

variable {q r s : ℕ} (B : Base 3 q r s) (hq2 : q % 3 = 2)
include B hq2

omit B hq2 in
lemma ite_pos' {c : Prop} [Decidable c] (h : c) (a b : ℤ) : (if c then a else b) = a := by simp [h]

omit B hq2 in
lemma ite_neg' {c : Prop} [Decidable c] (h : ¬ c) (a b : ℤ) : (if c then a else b) = b := by simp [h]

/-! ### Closed forms -/

lemma a3q_lo {x : ℕ} (hx : x < q) : (cyclotomic (3 * q) ℤ).coeff x = e 3 x :=
  apq_lt_q B.hp B.hq B.pq_ne hx

lemma a3q_mid {x : ℕ} (h1 : q ≤ x) (h2 : x < 2 * q) :
    (cyclotomic (3 * q) ℤ).coeff x = e 3 x + e 3 (x - q) :=
  apq_lt_two_q B.hp B.hq B.pq_ne h1 h2

lemma r_lt_M : 2 * r < 3 * q * r := by
  have := B.q5 hq2
  have : 3 * q * r = (3 * q) * r := rfl
  nlinarith [B.hr.pos]

/-- `ψ_{3qr}(i) = -a_{3q}(i) - a_{3q}(i - r)` for `r ≤ i < 2r`. -/
lemma psiM_mid {i : ℕ} (h1 : r ≤ i) (h2 : i < 2 * r) :
    (psi (3 * q * r)).coeff i
      = - (cyclotomic (3 * q) ℤ).coeff i - (cyclotomic (3 * q) ℤ).coeff (i - r) := by
  have hdiv : ¬ r ∣ 3 * q := by
    intro h
    rcases (Nat.Prime.dvd_mul B.hr).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) h; have := B.qr; have := B.pq; omega
    · have := Nat.le_of_dvd B.hq.pos h; have := B.qr; omega
  rw [psi_mul_prime (by have := B.q5 hq2; omega) B.hr hdiv, mul_comm,
    coeff_expand_mul B.hr.pos _ _ (le_refl i)]
  rw [← sum_subset (s₁ := range 2) (range_subset_range.2 (by omega))]
  · rw [sum_range_succ, sum_range_one, ite_pos' (by omega), ite_pos' (by omega),
      psi_pq_coeff B.hp B.hq B.pq_ne, psi_pq_coeff B.hp B.hq B.pq_ne]
    have := B.q5 hq2
    rw [ite_neg' (by omega), ite_pos' (by omega), ite_neg' (by omega), ite_pos' (by omega),
      mul_zero, Nat.sub_zero, mul_one]
    ring
  · intro j _ hj
    rw [mem_range] at hj
    have : r * 2 ≤ r * j := Nat.mul_le_mul_left r (by omega)
    rw [ite_neg' (by omega)]

lemma psiM_lo {i : ℕ} (hi : i < r) :
    (psi (3 * q * r)).coeff i = - (cyclotomic (3 * q) ℤ).coeff i :=
  psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr hi

/-- Below `s` (and `2r`), `a_m = -ψ_{3qr}`. -/
lemma am_lo {N : ℕ} (hN : N < s) (hNr : N < 2 * r) :
    (cyclotomic (3 * q * r * s) ℤ).coeff N = - (psi (3 * q * r)).coeff N :=
  by
  have hNM : N < 3 * q * r := by have := B.r_lt_M hq2; omega
  have h := class_formula B.m'_ge B.hs B.sdiv 0 N hN
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h, sum_range_one, Nat.sub_zero, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hNM,
    cyclotomic_coeff_zero ℤ (by have := B.m'_ge; omega)]
  ring

/-- `a_m(s + γ)` for `s ≡ 1 (mod 3qr)`. -/
lemma am_one (hs1 : s % (3 * q * r) = 1) (hs : 5 * r < s) {N : ℕ} (h1 : s ≤ N) (h2 : N + 1 < s + 2 * r) :
    (cyclotomic (3 * q * r * s) ℤ).coeff N
      = - (psi (3 * q * r)).coeff (N - s + 1) - (psi (3 * q * r)).coeff (N - s) := by
  have := B.r_lt_M hq2; have := B.rs
  have h := level_two_one B.m'_ge B.hs B.sdiv hs1 1 (N - s) (by omega) (by omega)
  rw [show s * 1 + (N - s) = N by omega, sum_range_succ, sum_range_one,
    B.apqr_small (by norm_num), B.apqr_small (by norm_num)] at h
  rw [h, show 1 - 0 + (N - s) = N - s + 1 by omega, show 1 - 1 + (N - s) = N - s by omega]
  ring

/-- `a_m(s + γ)` for `s ≡ -1 (mod 3qr)`. -/
lemma am_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hs : 5 * r < s) {N : ℕ} (h1 : s + 1 ≤ N)
    (h2 : N < s + 2 * r) :
    (cyclotomic (3 * q * r * s) ℤ).coeff N
      = - (psi (3 * q * r)).coeff (N - s - 1) - (psi (3 * q * r)).coeff (N - s) := by
  have := B.r_lt_M hq2; have := B.rs
  have h := level_two_neg_one B.m'_ge B.hs B.sdiv hs1 1 (N - s) (by omega) (by omega) (by omega)
  rw [show s * 1 + (N - s) = N by omega, sum_range_succ, sum_range_one,
    B.apqr_small (by norm_num), B.apqr_small (by norm_num)] at h
  rw [h, show N - s - (1 - 0) = N - s - 1 by omega, show N - s - (1 - 1) = N - s by omega]
  ring

/-- `ψ_m(n)` for `n < 3q`, `n < r`. -/
lemma psi_m_lo {n : ℕ} (hn : n < 3 * q) (hnr : n < r) :
    (psi (3 * q * r * s)).coeff n
      = (if q ≤ n ∧ n < q + 3 then 1 else 0) - (if n < 3 then 1 else 0) := by
  have := B.rs
  rw [B.psi_m_eq hq2 (by omega), apqr_lt_r B.hp B.hq B.hr B.pq B.qr hnr, Nat.mod_eq_of_lt hn,
    psi_pq_coeff B.hp B.hq B.pq_ne]
  ring

lemma psi_m_3q {d : ℕ} (hd : d < 2) (hr : 3 * q + d < r) :
    (psi (3 * q * r * s)).coeff (3 * q + d) = -1 := by
  have := B.rs; have := B.q5 hq2
  rw [B.psi_m_eq hq2 (by omega), apqr_lt_r B.hp B.hq B.hr B.pq B.qr hr, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega), psi_pq_coeff B.hp B.hq B.pq_ne, ite_neg' (by omega),
    ite_pos' (by omega)]
  ring

lemma s_big (hs1 : s % (3 * q * r) = 1 ∨ s % (3 * q * r) = 3 * q * r - 1) : 5 * r < s := by
  have h1 := Nat.mod_add_div s (3 * q * r)
  have hM : 15 * r ≤ 3 * q * r := by
    have := B.q5 hq2
    have : 3 * q * r = (3 * q) * r := rfl
    nlinarith
  have := B.rs; have := B.r_ge
  generalize 3 * q * r = M at *
  rcases hs1 with h | h
  · rcases Nat.eq_zero_or_pos (s / M) with h0 | h0
    · rw [h0] at h1; omega
    · have : M ≤ M * (s / M) := Nat.le_mul_of_pos_right M h0
      omega
  · omega

/-! ### The collapsed short sums -/

lemma collapse_q1 (hr : q + 1 < r) (F : ℕ → ℤ) :
    ∑ n ∈ range (q + 1), (psi (3 * q * r * s)).coeff n * F n
      = - F 0 - F 1 - F 2 + F q := by
  have := B.q5 hq2
  rw [B.sum_collapse hq2 _ (fun n h1 h2 => by
    rw [B.psi_m_lo hq2 (by omega) (by omega), ite_neg' (by omega), ite_neg' (by omega)]; ring)]
  rw [B.psi_m_lo hq2 (by omega) (by omega), B.psi_m_lo hq2 (by omega) (by omega),
    B.psi_m_lo hq2 (by omega) (by omega), B.psi_m_lo hq2 (by omega) (by omega),
    ite_neg' (by omega), ite_pos' (by omega), ite_neg' (by omega), ite_pos' (by omega),
    ite_neg' (by omega), ite_pos' (by omega), ite_pos' (by omega), ite_neg' (by omega)]
  ring

lemma collapse_q2 (hr : q + 1 < r) (F : ℕ → ℤ) :
    ∑ n ∈ range (q + 2), (psi (3 * q * r * s)).coeff n * F n
      = - F 0 - F 1 - F 2 + F q + F (q + 1) := by
  have := B.q5 hq2
  rw [sum_range_succ, B.collapse_q1 hq2 hr, B.psi_m_lo hq2 (by omega) (by omega),
    ite_pos' (by omega), ite_neg' (by omega)]
  ring

lemma collapse_3q1 (hr : 3 * q < r) (F : ℕ → ℤ) :
    ∑ n ∈ range (3 * q + 1), (psi (3 * q * r * s)).coeff n * F n
      = - F 0 - F 1 - F 2 + F q + F (q + 1) + F (q + 2) - F (3 * q) := by
  have := B.q5 hq2
  rw [B.sum_collapse7 hq2 _ (fun n h1 h2 h3 => by
    rw [B.psi_m_lo hq2 h2 (by omega), ite_neg' (by omega), ite_neg' (by omega)]; ring)]
  have h3 := B.psi_m_3q hq2 (d := 0) (by norm_num) (by omega)
  rw [add_zero] at h3
  rw [h3, B.psi_m_lo hq2 (by omega) (by omega), B.psi_m_lo hq2 (by omega) (by omega),
    B.psi_m_lo hq2 (by omega) (by omega), B.psi_m_lo hq2 (by omega) (by omega),
    B.psi_m_lo hq2 (by omega) (by omega), B.psi_m_lo hq2 (by omega) (by omega),
    ite_neg' (by omega), ite_pos' (by omega), ite_neg' (by omega), ite_pos' (by omega),
    ite_neg' (by omega), ite_pos' (by omega), ite_pos' (by omega), ite_neg' (by omega),
    ite_pos' (by omega), ite_neg' (by omega), ite_pos' (by omega), ite_neg' (by omega)]
  ring

lemma collapse_3q2 (hr : 3 * q + 1 < r) (F : ℕ → ℤ) :
    ∑ n ∈ range (3 * q + 2), (psi (3 * q * r * s)).coeff n * F n
      = - F 0 - F 1 - F 2 + F q + F (q + 1) + F (q + 2) - F (3 * q) - F (3 * q + 1) := by
  rw [sum_range_succ, B.collapse_3q1 hq2 (by omega), B.psi_m_3q hq2 (by norm_num) hr]
  ring

/-! ### The witnesses -/

/-- `r < 2q`, `r ≡ 2 (mod 3)`: `a_m(r) = 2`. -/
theorem witness_A (hs : 5 * r < s) (hr3 : r % 3 = 2) (hr : r < 2 * q) :
    ∑ n ∈ range 1, (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (r - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  rw [sum_range_one, B.psi_m_lo hq2 (by omega) (by omega), Nat.sub_zero]
  simp (disch := omega) only [B.am_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_mid hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `r < 2q`, `r ≡ 1 (mod 3)`. -/
theorem witness_B (hs : 5 * r < s) (hr3 : r % 3 = 1) (hr : r < 2 * q) :
    ∑ n ∈ range (q + 2), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (r - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  rw [B.collapse_q2 hq2 (by omega)]
  simp (disch := omega) only [B.am_lo hq2, B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_mid hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `2q < r < 3q`, `r ≡ 1 (mod 3)`, `s ≡ -1`. -/
theorem witness_C_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hs : 5 * r < s)
    (hr3 : r % 3 = 1) (hr1 : 2 * q < r) (hr2 : r < 3 * q) :
    ∑ n ∈ range (q + 2), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s + r - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  have := odd_of_prime_ge B.hr (by omega); have := odd_of_prime_ge B.hq (by omega)
  rw [B.collapse_q2 hq2 (by omega)]
  simp (disch := omega) only [B.am_neg hq2 hs1 hs]
  simp (disch := omega) only [B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_mid hq2, B.a3q_top hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `2q < r < 3q`, `r ≡ 1 (mod 3)`, `s ≡ 1`. -/
theorem witness_C_one (hs1 : s % (3 * q * r) = 1) (hs : 5 * r < s)
    (hr3 : r % 3 = 1) (hr1 : 2 * q < r) (hr2 : r < 3 * q) :
    ∑ n ∈ range (q + 2), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s + r - 1 - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  have := odd_of_prime_ge B.hr (by omega); have := odd_of_prime_ge B.hq (by omega)
  rw [B.collapse_q2 hq2 (by omega)]
  simp (disch := omega) only [B.am_one hq2 hs1 hs]
  simp (disch := omega) only [B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_mid hq2, B.a3q_top hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `2q < r < 3q`, `r ≡ 2 (mod 3)`, `s ≡ -1`. -/
theorem witness_D_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hs : 5 * r < s)
    (hr3 : r % 3 = 2) (hr1 : 2 * q < r) (hr2 : r < 3 * q) :
    ∑ n ∈ range (q + 1), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s + r + 1 - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  have := odd_of_prime_ge B.hr (by omega); have := odd_of_prime_ge B.hq (by omega)
  rw [B.collapse_q1 hq2 (by omega)]
  simp (disch := omega) only [B.am_neg hq2 hs1 hs]
  simp (disch := omega) only [B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_mid hq2, B.a3q_top hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `2q < r < 3q`, `r ≡ 2 (mod 3)`, `s ≡ 1`. -/
theorem witness_D_one (hs1 : s % (3 * q * r) = 1) (hs : 5 * r < s)
    (hr3 : r % 3 = 2) (hr1 : 2 * q < r) (hr2 : r < 3 * q) :
    ∑ n ∈ range (q + 1), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s + r - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  have := odd_of_prime_ge B.hr (by omega); have := odd_of_prime_ge B.hq (by omega)
  rw [B.collapse_q1 hq2 (by omega)]
  simp (disch := omega) only [B.am_one hq2 hs1 hs]
  simp (disch := omega) only [B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_mid hq2, B.a3q_top hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `3q < r < 4q`, `r ≡ 1 (mod 3)`, `s ≡ -1`. -/
theorem witness_E_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hs : 5 * r < s)
    (hr3 : r % 3 = 1) (hr1 : 3 * q < r) (hr2 : r < 4 * q) :
    ∑ n ∈ range (3 * q + 2), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s + r - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  have := odd_of_prime_ge B.hr (by omega); have := odd_of_prime_ge B.hq (by omega)
  rw [B.collapse_3q2 hq2 (by omega)]
  simp (disch := omega) only [B.am_neg hq2 hs1 hs]
  simp (disch := omega) only [B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_top hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-- `3q < r < 4q`, `r ≡ 2 (mod 3)`, `s ≡ -1`. -/
theorem witness_F_neg (hs1 : s % (3 * q * r) = 3 * q * r - 1) (hs : 5 * r < s)
    (hr3 : r % 3 = 2) (hr1 : 3 * q < r) (hr2 : r < 4 * q) :
    ∑ n ∈ range (3 * q + 1), (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (s + r + 1 - n) = -2 := by
  have := B.q5 hq2; have := B.r_ge
  have := odd_of_prime_ge B.hr (by omega); have := odd_of_prime_ge B.hq (by omega)
  rw [B.collapse_3q1 hq2 (by omega)]
  simp (disch := omega) only [B.am_neg hq2 hs1 hs]
  simp (disch := omega) only [B.psiM_lo hq2, B.psiM_mid hq2]
  simp (disch := omega) only [B.a3q_lo hq2, B.a3q_top hq2]
  simp only [e]
  simp (disch := omega) only [ite_pos', ite_neg']
  norm_num

/-! ### Assembling the cases -/

lemma r_mod_three : r % 3 = 1 ∨ r % 3 = 2 := by
  have := B.q5 hq2; have := B.r_ge
  rcases Nat.lt_or_ge (r % 3) 1 with h | h
  · have h3 : 3 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.Prime.eq_one_or_self_of_dvd B.hr 3 h3) with h' | h' <;> omega
  · omega

/-- A short sum of absolute value `2` with `N = k + c`, in the form `lift` needs. -/
lemma of_N {k c N : ℕ} (hc : c ≤ N) (hk : k = N - c)
    (h : ∑ n ∈ range c, (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (N - n) = -2) :
    |∑ n ∈ range c, (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (k + c - n)| = 2 := by
  rw [hk, Nat.sub_add_cancel hc, h]; norm_num

/-- **The exceptional range.** If `s ≡ ±1 (mod 3qr)`, `r < 4q`, and not
(`s ≡ 1` and `r > 3q`), there is a short sum of absolute value `2` with `0 < c ≤ s`. -/
theorem exceptional (hs1 : s % (3 * q * r) = 1 ∨ s % (3 * q * r) = 3 * q * r - 1)
    (hr4 : r < 4 * q) (hnot : ¬ (s % (3 * q * r) = 1 ∧ 3 * q < r)) :
    ∃ k c, 0 < c ∧ c ≤ s ∧ |∑ n ∈ range c, (psi (3 * q * r * s)).coeff n
        * (cyclotomic (3 * q * r * s) ℤ).coeff (k + c - n)| = 2 := by
  have hs := B.s_big hq2 hs1
  have := B.q5 hq2; have := B.r_ge
  have hro := odd_of_prime_ge B.hr (by omega)
  have hqo := odd_of_prime_ge B.hq (by omega)
  rcases B.r_mod_three hq2 with h3 | h3
  · -- `r ≡ 1 (mod 3)`
    by_cases h2 : r < 2 * q
    · exact ⟨r - (q + 2), q + 2, by omega, by omega,
        B.of_N hq2 (by omega) rfl (B.witness_B hq2 hs h3 h2)⟩
    by_cases h3q : r < 3 * q
    · rcases hs1 with h1 | h1
      · exact ⟨s + r - 1 - (q + 2), q + 2, by omega, by omega,
          B.of_N hq2 (by omega) rfl (B.witness_C_one hq2 h1 hs h3 (by omega) h3q)⟩
      · exact ⟨s + r - (q + 2), q + 2, by omega, by omega,
          B.of_N hq2 (by omega) rfl (B.witness_C_neg hq2 h1 hs h3 (by omega) h3q)⟩
    · rcases hs1 with h1 | h1
      · exact absurd ⟨h1, by omega⟩ hnot
      · exact ⟨s + r - (3 * q + 2), 3 * q + 2, by omega, by omega,
          B.of_N hq2 (by omega) rfl (B.witness_E_neg hq2 h1 hs h3 (by omega) hr4)⟩
  · -- `r ≡ 2 (mod 3)`
    by_cases h2 : r < 2 * q
    · exact ⟨r - 1, 1, by omega, by omega,
        B.of_N hq2 (by omega) rfl (B.witness_A hq2 hs h3 h2)⟩
    by_cases h3q : r < 3 * q
    · rcases hs1 with h1 | h1
      · exact ⟨s + r - (q + 1), q + 1, by omega, by omega,
          B.of_N hq2 (by omega) rfl (B.witness_D_one hq2 h1 hs h3 (by omega) h3q)⟩
      · exact ⟨s + r + 1 - (q + 1), q + 1, by omega, by omega,
          B.of_N hq2 (by omega) rfl (B.witness_D_neg hq2 h1 hs h3 (by omega) h3q)⟩
    · rcases hs1 with h1 | h1
      · exact absurd ⟨h1, by omega⟩ hnot
      · exact ⟨s + r + 1 - (3 * q + 1), 3 * q + 1, by omega, by omega,
          B.of_N hq2 (by omega) rfl (B.witness_F_neg hq2 h1 hs h3 (by omega) hr4)⟩

end Base

end Quinary
