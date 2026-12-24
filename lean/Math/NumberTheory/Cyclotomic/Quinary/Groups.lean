import Math.NumberTheory.Cyclotomic.Quinary.Column

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the fourth prime between `q r` and `(p - 1) q r`

For primes `3 ≤ p < q < r < s` with `p r < s < (p - 1) q r` and a prime `t ≡ ±1 (mod pqrs)`,
the polynomial `Φ_pqrst` has a coefficient of absolute value at least `2`
(`exists_coeff_two_of_mid`). There is no condition on `q` or on `r`.

`Column.lean` used the first `p` centers `0, r, …, (p - 1) r` of `ψ_pqr = Φ_pq(X) ψ_pq(X^r)`.
Here both groups of centers are used: `α r` with `α < p`, where `ψ_pq(α) = -1`, and with
`q ≤ α < q + p`, where `ψ_pq(α) = 1`.

* `R_eq_all`: for every center `α₀ r ≤ z`, `x = z - α₀ r` and `1 ≤ d ≤ min(g, x)`,
  `R_z(x + 1 - d) = ψ_pq(α₀) ∑_l b_l W_{x - l r}(d)`.
* `Lam_ineq_all`: if the column `R_z` is nonnegative, then
  `0 ≤ ψ_pq(α₀) T(α₀)` with `T(α) = ∑_l b_l Λ(z - (α + l) r)`.
* `group_sum`: `∑_{i<p} T(a + i) = ∑ Λ(z - k r)` over the `k = a + j q`, `j < p`, because
  `Φ_pq (1 + ⋯ + X^{p-1}) = 1 + X^q + ⋯ + X^{(p-1)q}`.
* So with `G = ∑_{j ≥ 1} Λ(z - j q r)`: the first group gives `G - 1 ≤ 0` and the second gives
  `0 ≤ G`. But every term of `G` is `-1`, except at most one, which is `p - 1`; with `J` terms,
  `1 ≤ J ≤ p - 2`, the value `-J` or `p - J` is not `0` or `1` (`lt_qr_of_column`).
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

variable {p q r : ℕ}

/-! ### Two sums -/

lemma sum_range_guard (F : ℕ → ℤ) (α N : ℕ) :
    ∑ k ∈ range N, (if α ≤ k then F k else 0) = ∑ l ∈ range (N - α), F (α + l) := by
  rw [← sum_Ico_eq_sum_range, ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- A window of the coefficients of `Φ_pq`, as a difference of prefix sums. -/
lemma window (p q M w : ℕ) :
    ∑ i ∈ range w, (if i ≤ M then b p q (M - i) else 0) = V p q (M + 1) - V p q (M + 1 - w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ih]
    by_cases h : w ≤ M
    · rw [if_pos h, show M + 1 - w = M - w + 1 by omega, V_succ p q (M - w),
        show M + 1 - (w + 1) = M - w by omega]
      ring
    · rw [if_neg h, show M + 1 - w = 0 by omega, show M + 1 - (w + 1) = 0 by omega]
      ring

/-- Two multiples of `r` below `z` with the same remainder of `z` modulo a prime `ℓ ∤ r`. -/
lemma dvd_sub_of {ℓ r z k k' : ℕ} (hℓ : ℓ.Prime) (hℓr : ¬ ℓ ∣ r) (hkk : k ≤ k')
    (hk' : k' * r ≤ z) (h1 : ℓ ∣ z - k * r) (h2 : ℓ ∣ z - k' * r) : ℓ ∣ k' - k := by
  have hle : k * r ≤ k' * r := Nat.mul_le_mul_right r hkk
  have h3 : ℓ ∣ (z - k * r) - (z - k' * r) := Nat.dvd_sub h1 h2
  rw [show z - k * r - (z - k' * r) = (k' - k) * r by rw [Nat.sub_mul]; omega] at h3
  rcases (Nat.Prime.dvd_mul hℓ).1 h3 with h4 | h4
  · exact h4
  · exact absurd h4 hℓr

/-! ### `ψ_pqr` and the column at every center -/

/-- `ψ_pqr = Φ_pq(X) ψ_pq(X^r)`, read at one coefficient. -/
lemma psi_pqr_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {y N : ℕ} (hy : y ≤ N) :
    (psi (p * q * r)).coeff y
      = ∑ α ∈ range (N + 1),
          if α * r ≤ y then (psi (p * q)).coeff α * b p q (y - α * r) else 0 := by
  rw [psi_mul_prime (Nat.mul_pos hp.pos hq.pos) hr (r_ndvd hp hq hr hlt hqr),
    mul_comm (cyclotomic (p * q) ℤ), coeff_expand_mul hr.pos _ _ hy]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm r j, b]

/-- `R_z(c)` as a sum over all centers `α r ≤ z`. -/
lemma R_centers_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {z c : ℕ} (hcz : c ≤ z) :
    ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)
      = ∑ α ∈ range (z + 1),
          if α * r ≤ z then (psi (p * q)).coeff α * K p q r (z - α * r) c else 0 := by
  have hterm : ∀ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)
        = ∑ α ∈ range (z + 1), if α * r ≤ z then (psi (p * q)).coeff α *
            (if n ≤ z - α * r
              then (cyclotomic (p * q * r) ℤ).coeff n * b p q (z - α * r - n) else 0)
            else 0 := by
    intro n hn
    rw [mem_range] at hn
    rw [psi_pqr_all hp hq hr hlt hqr (Nat.sub_le z n), mul_sum]
    refine sum_congr rfl fun α _ => ?_
    by_cases h1 : α * r ≤ z - n
    · rw [if_pos h1, if_pos (by omega : α * r ≤ z), if_pos (by omega : n ≤ z - α * r),
        show z - n - α * r = z - α * r - n by omega]
      ring
    · rw [if_neg h1]
      by_cases h2 : α * r ≤ z
      · rw [if_pos h2, if_neg (by omega : ¬ n ≤ z - α * r)]
        ring
      · rw [if_neg h2]
        ring
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun α _ => ?_
  by_cases h2 : α * r ≤ z
  · simp only [if_pos h2]
    rw [K, mul_sum]
  · simp only [if_neg h2]
    exact sum_const_zero

/-- **The column at every center.** For `x = z - α₀ r` and `1 ≤ d ≤ min(g, x)`, `g < r`:
`R_z(x + 1 - d) = ψ_pq(α₀) ∑_l b_l W_{x - l r}(d)`. -/
theorem R_eq_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {z α0 x d : ℕ} (hrz : ¬ r ∣ z) (hx : x + α0 * r = z)
    (hd1 : 1 ≤ d) (hdg : d ≤ (p - 1) * (q - 1)) (hdx : d ≤ x) :
    ∑ n ∈ range (x + 1 - d),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)
      = (psi (p * q)).coeff α0 * ∑ l ∈ range (x / r + 1), b p q l * Wt p q (x - l * r) d := by
  have hα0 : α0 ≤ α0 * r := Nat.le_mul_of_pos_right α0 hr.pos
  rw [R_centers_all hp hq hr hlt hqr (by omega : x + 1 - d ≤ z),
    sum_eq_single_of_mem α0 (mem_range.2 (by omega)), if_pos (by omega : α0 * r ≤ z),
    show z - α0 * r = x by omega, K_tail' hp hq hr hlt hqr (by omega) (by omega),
    show x + 1 - (x + 1 - d) = d by omega]
  intro α _ hne
  by_cases h2 : α * r ≤ z
  · rw [if_pos h2]
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
    · -- an earlier center: the tails start above `g`
      have h1 : (α + 1) * r ≤ α0 * r := Nat.mul_le_mul_right r hlt'
      rw [add_one_mul] at h1
      have hzero : ∑ l ∈ range ((z - α * r) / r + 1),
          b p q l * Wt p q (z - α * r - l * r) (z - α * r + 1 - (x + 1 - d)) = 0 :=
        sum_eq_zero fun l _ => by rw [Wt_of_gt hp hq hlt.ne (by omega), mul_zero]
      rw [K_tail' hp hq hr hlt hqr (by omega) (by omega), hzero, mul_zero]
    · -- a later center: the prefix reaches it
      have h1 : (α0 + 1) * r ≤ α * r := Nat.mul_le_mul_right r hgt
      rw [add_one_mul] at h1
      have hnd : ¬ r ∣ z - α * r := by
        intro hdvd
        apply hrz
        have h3 : r ∣ z - α * r + α * r :=
          (Nat.dvd_add_right (Dvd.intro_left α rfl)).2 hdvd |>.trans (dvd_of_eq (add_comm _ _))
        rwa [show z - α * r + α * r = z by omega] at h3
      rw [K_full hp hq hr hlt hqr (by omega) hnd, mul_zero]
  · rw [if_neg h2]

/-- The summed column at the center `α r`: `T(α) = ∑_l b_l Λ(z - (α + l) r)`. -/
noncomputable def Tc (p q r z α : ℕ) : ℤ :=
  ∑ l ∈ range ((z - α * r) / r + 1), b p q l * Lam p q (z - α * r - l * r)

/-- **The summed inequality at every center.** If the column `R_z` is nonnegative, then
`0 ≤ ψ_pq(α₀) T(α₀)` for every center `α₀ r ≤ z`. -/
theorem Lam_ineq_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {z α0 : ℕ} (hrz : ¬ r ∣ z) (hα : α0 * r ≤ z)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)) :
    0 ≤ (psi (p * q)).coeff α0 * Tc p q r z α0 := by
  have key : ∀ d ∈ Ico 1 ((p - 1) * (q - 1) + 1),
      0 ≤ (psi (p * q)).coeff α0 * ∑ l ∈ range ((z - α0 * r) / r + 1),
        b p q l * Wt p q (z - α0 * r - l * r) d := by
    intro d hd
    rw [mem_Ico] at hd
    by_cases hdx : d ≤ z - α0 * r
    · have h1 := R_eq_all hp hq hr hlt hqr hrg hrz (by omega : z - α0 * r + α0 * r = z) hd.1
        (by omega) hdx
      have h2 := hR (z - α0 * r + 1 - d) (by omega) (by omega)
      rw [h1] at h2
      exact h2
    · have hzero : ∑ l ∈ range ((z - α0 * r) / r + 1),
          b p q l * Wt p q (z - α0 * r - l * r) d = 0 :=
        sum_eq_zero fun l _ => by rw [Wt_of_lt (by omega), mul_zero]
      rw [hzero, mul_zero]
  have hsum := sum_nonneg key
  rw [← mul_sum, sum_comm] at hsum
  have h3 : ∀ l ∈ range ((z - α0 * r) / r + 1),
      ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), b p q l * Wt p q (z - α0 * r - l * r) d
        = b p q l * Lam p q (z - α0 * r - l * r) := by
    intro l _
    rw [← mul_sum, sum_Wt' hp hq hlt.ne]
  rw [sum_congr rfl h3] at hsum
  exact hsum

/-! ### The sum of `T` over a group of `p` centers -/

lemma Tc_k (hr : 0 < r) {z α : ℕ} (hα : α ≤ z / r) :
    Tc p q r z α
      = ∑ k ∈ range (z / r + 1), if α ≤ k then b p q (k - α) * Lam p q (z - k * r) else 0 := by
  have hle : α * r ≤ z := le_trans (Nat.mul_le_mul_right r hα) (Nat.div_mul_le_self z r)
  have hxr : (z - α * r) / r = z / r - α := by
    have h1 := Nat.add_mul_div_right (z - α * r) α hr
    rw [show z - α * r + α * r = z by omega] at h1
    omega
  rw [Tc, hxr, sum_range_guard, show z / r + 1 - α = z / r - α + 1 by omega]
  refine sum_congr rfl fun l _ => ?_
  rw [Nat.add_sub_cancel_left, show z - α * r - l * r = z - (α + l) * r by rw [add_mul]; omega]

/-- **A group of `p` centers.** `∑_{i<p} T(a + i)` is the sum of `Λ(z - k r)` over
`k = a + j q`, `j < p`. -/
lemma group_sum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hr : 0 < r) (z a : ℕ) :
    ∑ i ∈ range p, (if a + i ≤ z / r then Tc p q r z (a + i) else 0)
      = ∑ k ∈ range (z / r + 1),
          if a ≤ k ∧ q ∣ k - a ∧ (k - a) / q < p then Lam p q (z - k * r) else 0 := by
  have h1 : ∀ i ∈ range p, (if a + i ≤ z / r then Tc p q r z (a + i) else 0)
      = ∑ k ∈ range (z / r + 1),
          (if a + i ≤ k then b p q (k - (a + i)) else 0) * Lam p q (z - k * r) := by
    intro i _
    by_cases h : a + i ≤ z / r
    · rw [if_pos h, Tc_k hr h]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    · rw [if_neg h]
      symm
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      rw [if_neg (by omega), zero_mul]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul]
  by_cases hak : a ≤ k
  · have h2 : ∑ i ∈ range p, (if a + i ≤ k then b p q (k - (a + i)) else 0)
        = ∑ i ∈ range p, (if i ≤ k - a then b p q (k - a - i) else 0) :=
      sum_congr rfl fun i _ => by
        by_cases h : a + i ≤ k
        · rw [if_pos h, if_pos (by omega), show k - (a + i) = k - a - i by omega]
        · rw [if_neg h, if_neg (by omega)]
    rw [h2, window, V_step hp hq hpq]
    by_cases h3 : q ∣ k - a ∧ (k - a) / q < p
    · rw [if_pos h3, if_pos ⟨hak, h3⟩, one_mul]
    · rw [if_neg h3, if_neg (fun h => h3 h.2), zero_mul]
  · have h2 : ∑ i ∈ range p, (if a + i ≤ k then b p q (k - (a + i)) else 0) = 0 :=
      sum_eq_zero fun i _ => if_neg (by omega)
    rw [h2, zero_mul, if_neg (fun h => hak h.1)]

/-! ### No nonnegative column between `q r` and `(p - 1) q r` -/

/-- **A nonnegative column lies below `q r`.** Let `g < r` and let `z < (p - 1) q r` be prime
to `pqr`. If every `R_z(c) = ∑_{n<c} a_pqr(n) ψ_pqr(z - n)`, `0 < c ≤ z`, is nonnegative,
then `z < q r`. -/
theorem lt_qr_of_column (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) {z : ℕ} (hz2 : z < (p - 1) * q * r)
    (hpz : ¬ p ∣ z) (hqz : ¬ q ∣ z) (hrz : ¬ r ∣ z)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)) : z < q * r := by
  by_contra hz1
  rw [not_lt] at hz1
  have hr0 := hr.pos
  have hq0 := hq.pos
  have hhq : q ≤ z / r := (Nat.le_div_iff_mul_le hr0).2 hz1
  have hhP : z / r < (p - 1) * q := Nat.div_lt_of_lt_mul (by rw [← mul_comm]; exact hz2)
  have hhr : z / r * r ≤ z := Nat.div_mul_le_self z r
  have hJ1 : 1 ≤ z / r / q := (Nat.le_div_iff_mul_le hq0).2 (by omega)
  have hJ2 : z / r / q < p - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hhP)
  have hJq : q * (z / r / q) ≤ z / r := Nat.mul_div_le _ _
  have hPq : (p - 1) * q ≤ q * p := by
    rw [mul_comm q p]
    exact Nat.mul_le_mul_right q (Nat.sub_le p 1)
  have hle : ∀ k, k ≤ z / r → k * r ≤ z := fun k hk =>
    le_trans (Nat.mul_le_mul_right r hk) hhr
  have hpos : ∀ k, k ≤ z / r → 0 < z - k * r := by
    intro k hk
    have h1 := hle k hk
    have h2 : k * r ≠ z := fun he => hrz (Dvd.intro_left k he)
    omega
  -- the signs of `T` in the two groups
  have hT1 : ∀ i ∈ range p, (if 0 + i ≤ z / r then Tc p q r z (0 + i) else 0) ≤ 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [zero_add]
    by_cases h : i ≤ z / r
    · rw [if_pos h]
      have h1 := Lam_ineq_all hp hq hr hlt hqr hrg hrz (hle i h) hR
      rw [psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos hi] at h1
      linarith
    · rw [if_neg h]
  have hT2 : ∀ i ∈ range p, 0 ≤ (if q + i ≤ z / r then Tc p q r z (q + i) else 0) := by
    intro i hi
    rw [mem_range] at hi
    by_cases h : q + i ≤ z / r
    · rw [if_pos h]
      have h1 := Lam_ineq_all hp hq hr hlt hqr hrg hrz (hle (q + i) h) hR
      rw [psi_pq_coeff hp hq hlt.ne, if_pos (by omega), if_neg (by omega)] at h1
      linarith
    · rw [if_neg h]
  have hS1 := sum_nonpos hT1
  have hS2 := sum_nonneg hT2
  rw [group_sum hp hq hlt.ne hr0] at hS1 hS2
  -- both group sums over the multiples of `q`
  have e1 : ∀ k ∈ range (z / r + 1),
      (if 0 ≤ k ∧ q ∣ k - 0 ∧ (k - 0) / q < p then Lam p q (z - k * r) else 0)
        = if k % q = 0 then Lam p q (z - k * r) else 0 := by
    intro k hk
    rw [mem_range] at hk
    rw [Nat.sub_zero]
    by_cases h : k % q = 0
    · rw [if_pos h, if_pos ⟨Nat.zero_le k, Nat.dvd_of_mod_eq_zero h,
        Nat.div_lt_of_lt_mul (by omega)⟩]
    · rw [if_neg h, if_neg (fun h' => h (Nat.mod_eq_zero_of_dvd h'.2.1))]
  have e2 : ∀ k ∈ range (z / r + 1),
      (if q ≤ k ∧ q ∣ k - q ∧ (k - q) / q < p then Lam p q (z - k * r) else 0)
        = if k % q = 0 then (if q ≤ k then Lam p q (z - k * r) else 0) else 0 := by
    intro k hk
    rw [mem_range] at hk
    by_cases hqk : q ≤ k
    · by_cases h : k % q = 0
      · have hd : q ∣ k - q := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h) (dvd_refl q)
        rw [if_pos h, if_pos hqk, if_pos ⟨hqk, hd, Nat.div_lt_of_lt_mul (by omega)⟩]
      · rw [if_neg h, if_neg]
        intro h'
        apply h
        have hd : q ∣ k - q + q := Nat.dvd_add h'.2.1 (dvd_refl q)
        rw [show k - q + q = k by omega] at hd
        exact Nat.mod_eq_zero_of_dvd hd
    · rw [if_neg (fun h' => hqk h'.1)]
      by_cases h : k % q = 0
      · rw [if_pos h, if_neg hqk]
      · rw [if_neg h]
  rw [sum_congr rfl e1, sum_mod_zero q (fun k => Lam p q (z - k * r)), sum_range_succ',
    mul_zero, zero_mul, Nat.sub_zero, Lam_unit hpz hqz] at hS1
  rw [sum_congr rfl e2,
    sum_mod_zero q (fun k => if q ≤ k then Lam p q (z - k * r) else 0), sum_range_succ',
    mul_zero, if_neg (by omega : ¬ q ≤ 0), add_zero] at hS2
  have e3 : ∀ j ∈ range (z / r / q),
      (if q ≤ q * (j + 1) then Lam p q (z - q * (j + 1) * r) else 0)
        = Lam p q (z - q * (j + 1) * r) := by
    intro j _
    have : q ≤ q * (j + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos j)
    rw [if_pos this]
  rw [sum_congr rfl e3] at hS2
  -- the terms of `G`
  have hpr : ¬ p ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hr).1 h; omega
  have hpq' : ¬ p ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h; omega
  have hkj : ∀ j, j < z / r / q → q * (j + 1) ≤ z / r := fun j hj =>
    le_trans (Nat.mul_le_mul_left q (by omega : j + 1 ≤ z / r / q)) hJq
  have hqn : ∀ j, j < z / r / q → ¬ q ∣ z - q * (j + 1) * r := by
    intro j hj hd
    apply hqz
    have h1 := hle _ (hkj j hj)
    have h2 : q ∣ z - q * (j + 1) * r + q * (j + 1) * r :=
      Nat.dvd_add hd (Dvd.intro ((j + 1) * r) (by ring))
    rwa [show z - q * (j + 1) * r + q * (j + 1) * r = z by omega] at h2
  by_cases hex : ∃ j0, j0 < z / r / q ∧ p ∣ z - q * (j0 + 1) * r
  · obtain ⟨j0, hj0, hpj0⟩ := hex
    have hmem : j0 ∈ range (z / r / q) := mem_range.2 hj0
    have hF : ∀ j ∈ (range (z / r / q)).erase j0, Lam p q (z - q * (j + 1) * r) = -1 := by
      intro j hj
      rw [mem_erase, mem_range] at hj
      refine Lam_unit (fun hpj => hj.1 ?_) (hqn j hj.2)
      have key : ∀ a c, a ≤ c → c < z / r / q → p ∣ z - q * (a + 1) * r →
          p ∣ z - q * (c + 1) * r → a = c := by
        intro a c hac hc ha hcd
        have h1 := dvd_sub_of hp hpr (Nat.mul_le_mul_left q (by omega : a + 1 ≤ c + 1))
          (hle _ (hkj c hc)) ha hcd
        rw [← Nat.mul_sub, show c + 1 - (a + 1) = c - a by omega] at h1
        rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
        · exact absurd h2 hpq'
        · have := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
          omega
      rcases Nat.le_total j j0 with h | h
      · exact key j j0 h hj0 hpj hpj0
      · exact (key j0 j h hj.2 hpj0 hpj).symm
    rw [← add_sum_erase _ _ hmem, sum_congr rfl hF, sum_const, card_erase_of_mem hmem,
      card_range, nsmul_eq_mul,
      Lam_p (hpos _ (hkj j0 hj0)) hpj0 (hqn j0 hj0)] at hS1
    have hp' : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by
      have : 1 ≤ p := by omega
      omega
    omega
  · push Not at hex
    have hF : ∀ j ∈ range (z / r / q), Lam p q (z - q * (j + 1) * r) = -1 := by
      intro j hj
      rw [mem_range] at hj
      exact Lam_unit (hex j hj) (hqn j hj)
    rw [sum_congr rfl hF, sum_const, card_range, nsmul_eq_mul] at hS2
    omega

/-! ### Five primes -/

variable {s t : ℕ}

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, `p r < s < (p - 1) q r`.** For primes
`3 ≤ p < q < r < s` with `p r < s < (p - 1) q r` and a prime `t ≡ ±1 (mod pqrs)`, the
polynomial `Φ_pqrst` has a coefficient of absolute value at least `2`. -/
theorem exists_coeff_two_of_mid (B : Base p q r s) (hs1 : p * r < s) (hs2 : s < (p - 1) * q * r)
    (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  by_contra hc
  push Not at hc
  have hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1 := fun N => by
    have := hc N; omega
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hp3 := B.p3
  have hrH := r_gt_of_flat B ht ht1 hflat
  have hg := g_add p B.hq.pos
  have hrg : (p - 1) * (q - 1) < r := by omega
  have hsm : s < p * q * r := by
    have h1 : (p - 1) * q * r ≤ p * q * r :=
      Nat.mul_le_mul_right r (Nat.mul_le_mul_right q (Nat.sub_le p 1))
    omega
  have hps : ¬ p ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hs).1 h; omega
  have hqs : ¬ q ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hs).1 h; omega
  have hrs' : ¬ r ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hr B.hs).1 h; omega
  have hR : ∀ c, 0 < c → c ≤ s → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s - n) := by
    intro c hc0 hcs
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨N, hN⟩ := exists_coeff_of_at B ht ht1 hsm hc0 hcs hneg
    have := hflat N
    omega
  have h1 := lt_qr_of_column B.hp B.hq B.hr hp3 hlt hqr hrg hs2 hps hqs hrs' hR
  exact no_column B.hp B.hq B.hr hp3 hlt hqr hrg hs1.le h1 hps hqs hrs' hR

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then
`s > (p - 1) q r`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. -/
theorem of_flat_five_mid (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    (p - 1) * q * r < s ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1 := by
  obtain ⟨h1, h2, h3⟩ := of_flat_five B ht ht1 hflat
  refine ⟨?_, h2, h3⟩
  by_contra hc
  have hlt := B.pq
  have hne : s ≠ (p - 1) * q * r := by
    intro he
    rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left ((p - 1) * q) he.symm) with h | h
    · have := B.hr.two_le
      omega
    · have := B.rs
      omega
  have hpr : p * r < s := by
    have : p * r ≤ q * r := Nat.mul_le_mul_right r hlt.le
    omega
  obtain ⟨N, hN⟩ := exists_coeff_two_of_mid B hpr (by omega) ht ht1
  have := hflat N
  omega

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `s > (p - 1) q r`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. There is no other
case. -/
theorem covered_mid (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ ((p - 1) * q * r < s ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1) := by
  by_cases h : ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|
  · exact Or.inl h
  · push Not at h
    exact Or.inr (of_flat_five_mid B ht ht1 (fun N => by have := h N; omega))

end Quinary.Column
