import Math.NumberTheory.Cyclotomic.Quinary.Strip

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the fourth prime between `p r` and `q r`

For primes `3 ≤ p < q < r < s` with `p r < s < q r` and a prime `t ≡ ±1 (mod pqrs)`, the
polynomial `Φ_pqrst` has a coefficient of absolute value at least `2`
(`exists_coeff_two_of_wide`). There is no condition on `q` or on `r`.

The proof is about one column of the three-prime base. For `0 < z` put
`R_z(c) = ∑_{n<c} a_pqr(n) ψ_pqr(z - n)`.

* `apqr_all`: `a_pqr(m) = ∑_{l ≤ m / r} b_l c(m - l r)` at every degree, with `b` the
  coefficients of `Φ_pq` and `c` those of `1 / Φ_pq`.
* `R_eq'`: for `p r ≤ z < q r`, `r ∤ z`, `x = z - c₀ r` with `c₀ < p`, and `1 ≤ d ≤ g < r`,
  `R_z(x + 1 - d) = - ∑_l b_l W_{x - l r}(d)`.
* Summing over `d` (`Lam_ineq'`): if every `R_z(c)` is nonnegative, then
  `∑_l b_l Λ(x - l r) ≤ 0`.
* Below `q` the coefficients `b_l` are `1` at the multiples of `p` and `-1` one step later.
  With `σ(c) = ∑ Λ(z - k r)` over `c ≤ k ≤ z / r`, `k ≡ c (mod p)`, the inequality reads
  `σ(c) ≤ σ(c + 1)` for `c < p` (`sig_step`), and `σ(p) = σ(0) + 1` (`sig_p`).
* `no_column`: the chain `σ(0) ≤ σ(1) ≤ ⋯ ≤ σ(p) = σ(0) + 1` is impossible. The class `A` with
  `p ∣ z - A r` has terms `p - 1` or `-(p - 1)(q - 1)`, the others have terms `-1` or `q - 1`,
  and at most one `z - k r` with `k ≤ z / r < q` is divisible by `q`.

The statement `no_column` is for every `z` prime to `pqr`, not only for a prime. For a flat
`Φ_pqrst` the column `z = s` is nonnegative by `Strip.exists_coeff_of_at`.
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

variable {p q r : ℕ}

/-! ### Sums over a residue class -/

lemma sum_mod_zero (p : ℕ) (F : ℕ → ℤ) (L : ℕ) :
    ∑ l ∈ range (L + 1), (if l % p = 0 then F l else 0) = ∑ i ∈ range (L / p + 1), F (p * i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    by_cases h : p ∣ L + 1
    · have e1 : (L + 1) / p = L / p + 1 := by rw [Nat.succ_div, if_pos h]
      have e2 : p * (L / p + 1) = L + 1 := by rw [← e1]; exact Nat.mul_div_cancel' h
      rw [if_pos (Nat.mod_eq_zero_of_dvd h), e1, sum_range_succ _ (L / p + 1), e2]
    · have e1 : (L + 1) / p = L / p := by rw [Nat.succ_div, if_neg h, add_zero]
      rw [if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h')), add_zero, e1]

lemma mod_succ_one {p : ℕ} (hp : 2 ≤ p) (l : ℕ) : (l + 1) % p = 1 ↔ l % p = 0 := by
  have h1 : (l + 1) % p = (l % p + 1) % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have h2 : l % p < p := Nat.mod_lt l (by omega)
  rw [h1]
  rcases Nat.lt_or_ge (l % p + 1) p with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have h3 : l % p + 1 = p := by omega
    rw [h3, Nat.mod_self]
    omega

lemma sum_mod_one {p : ℕ} (hp : 2 ≤ p) (F : ℕ → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ range (L + 1), (if l % p = 1 then F l else 0)
      = ∑ i ∈ range ((L - 1) / p + 1), F (p * i + 1) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have h0 := sum_mod_zero p (fun l => F (l + 1)) L'
  rw [sum_range_succ', Nat.zero_mod, if_neg (by omega : ¬ (0 : ℕ) = 1), add_zero,
    Nat.add_sub_cancel, ← h0]
  refine sum_congr rfl fun l _ => ?_
  have h := mod_succ_one hp l
  by_cases hl : l % p = 0
  · rw [if_pos hl, if_pos (h.2 hl)]
  · rw [if_neg hl, if_neg (fun h' => hl (h.1 h'))]

/-! ### `Φ_pqr` at every degree -/

/-- `Φ_pqr` at every degree: `a_pqr(m) = ∑_{l ≤ m / r} b_l c(m - l r)`. -/
lemma apqr_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r) (m : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff m
      = ∑ l ∈ range (m / r + 1), b p q l * cz p q (m - l * r) := by
  have h := class_formula (M := p * q) (two_le_mul2 hp hq) hr (r_ndvd hp hq hr hlt hqr) (m / r)
    (m % r) (Nat.mod_lt m hr.pos)
  rw [Nat.div_add_mod] at h
  rw [h, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have h1 : r * (m / r - l) + m % r = m - l * r := by
    have h2 := Nat.div_add_mod m r
    have e1 : r * (m / r - l) = r * (m / r) - r * l := Nat.mul_sub r _ _
    have e2 : r * l ≤ r * (m / r) := Nat.mul_le_mul_left r (by omega)
    rw [mul_comm l r]
    omega
  rw [h1, b, cz]
  ring

lemma apqr_guard (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {z j : ℕ} (hj : j ≤ z) :
    (cyclotomic (p * q * r) ℤ).coeff (z - j)
      = ∑ l ∈ range (z / r + 1),
          if j + l * r ≤ z then b p q l * cz p q (z - l * r - j) else 0 := by
  rw [apqr_all hp hq hr hlt hqr, ← sum_filter]
  have hset : (range (z / r + 1)).filter (fun l => j + l * r ≤ z) = range ((z - j) / r + 1) := by
    ext l
    rw [mem_filter, mem_range, mem_range, Nat.lt_succ_iff, Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le hr.pos, Nat.le_div_iff_mul_le hr.pos]
    omega
  rw [hset]
  refine sum_congr rfl fun l _ => ?_
  rw [show z - j - l * r = z - l * r - j by omega]

/-- The tail of `Φ_pq` against `Φ_pqr`, at every degree. -/
lemma tail_all (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {z d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ Ico d (z + 1), b p q j * (cyclotomic (p * q * r) ℤ).coeff (z - j)
      = ∑ l ∈ range (z / r + 1), b p q l * Wt p q (z - l * r) d := by
  have h1 : ∀ j ∈ Ico d (z + 1), b p q j * (cyclotomic (p * q * r) ℤ).coeff (z - j)
      = ∑ l ∈ range (z / r + 1),
          b p q l * (if j + l * r ≤ z then b p q j * cz p q (z - l * r - j) else 0) := by
    intro j hj
    rw [mem_Ico] at hj
    rw [apqr_guard hp hq hr hlt hqr (by omega : j ≤ z), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have h2 := sum_Ico_shift_guard (fun j => b p q j * cz p q (z - l * r - j)) hd z (l * r)
  rw [← mul_sum, h2, Wt]

/-- A prefix of `Φ_pqr` against `Φ_pq`, below `x`: a sum of tails. -/
lemma K_tail' (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {x c : ℕ} (hc0 : 0 < c) (hcx : c ≤ x) :
    K p q r x c = ∑ l ∈ range (x / r + 1), b p q l * Wt p q (x - l * r) (x + 1 - c) := by
  have h0 : K p q r x c
      = ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n) := by
    rw [K]
    exact sum_congr rfl fun n hn => by
      rw [mem_range] at hn
      exact if_pos (by omega)
  rw [h0, ← tail_all hp hq hr hlt hqr (by omega : 1 ≤ x + 1 - c),
    sum_Ico_eq_sum_range, show x + 1 - (x + 1 - c) = c by omega, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show x - (c - 1 - k) = x + 1 - c + k by omega,
    show x - (x + 1 - c + k) = c - 1 - k by omega]
  ring

/-! ### One column of the base `pqr` -/

/-- **The column at the centers.** For `p r ≤ z < q r`, `x = z - c₀ r` with `c₀ < p`, and
`1 ≤ d ≤ g < r`: `R_z(x + 1 - d) = - ∑_l b_l W_{x - l r}(d)`. -/
theorem R_eq' (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {z c0 x d : ℕ} (hz1 : p * r ≤ z) (hz2 : z < q * r)
    (hrz : ¬ r ∣ z) (hc0 : c0 < p) (hx : x + c0 * r = z) (hd1 : 1 ≤ d)
    (hdg : d ≤ (p - 1) * (q - 1)) :
    ∑ n ∈ range (x + 1 - d),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)
      = - ∑ l ∈ range (x / r + 1), b p q l * Wt p q (x - l * r) d := by
  have hc0r : (c0 + 1) * r ≤ p * r := Nat.mul_le_mul_right r hc0
  rw [add_one_mul] at hc0r
  rw [R_centers hp hq hr hlt hqr hz1 hz2 (by omega),
    sum_eq_single_of_mem c0 (mem_range.2 hc0), show z - c0 * r = x by omega,
    K_tail' hp hq hr hlt hqr (by omega) (by omega),
    show x + 1 - (x + 1 - d) = d by omega]
  intro α hα hne
  rw [mem_range] at hα
  have hαr : (α + 1) * r ≤ p * r := Nat.mul_le_mul_right r hα
  rw [add_one_mul] at hαr
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
  · -- an earlier center: the tails start above `g`
    have h1 : (α + 1) * r ≤ c0 * r := Nat.mul_le_mul_right r hlt'
    rw [add_one_mul] at h1
    rw [K_tail' hp hq hr hlt hqr (by omega) (by omega)]
    refine sum_eq_zero fun l _ => ?_
    rw [Wt_of_gt hp hq hlt.ne (by omega), mul_zero]
  · -- a later center: the prefix reaches it
    have h1 : (c0 + 1) * r ≤ α * r := Nat.mul_le_mul_right r hgt
    rw [add_one_mul] at h1
    refine K_full hp hq hr hlt hqr (by omega) (fun hdvd => hrz ?_)
    have h2 : r ∣ z - α * r + α * r := (Nat.dvd_add_right (Dvd.intro_left α rfl)).2 hdvd |>.trans
      (dvd_of_eq (add_comm _ _))
    rwa [show z - α * r + α * r = z by omega] at h2

/-- **The summed inequality.** If the column `R_z` is nonnegative, then
`∑_l b_l Λ(x - l r) ≤ 0` at every `x = z - c₀ r`, `c₀ < p`. -/
theorem Lam_ineq' (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {z c0 x : ℕ} (hz1 : p * r ≤ z) (hz2 : z < q * r)
    (hrz : ¬ r ∣ z) (hc0 : c0 < p) (hx : x + c0 * r = z)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)) :
    ∑ l ∈ range (x / r + 1), b p q l * Lam p q (x - l * r) ≤ 0 := by
  have hc0r : (c0 + 1) * r ≤ p * r := Nat.mul_le_mul_right r hc0
  rw [add_one_mul] at hc0r
  have key : ∀ d ∈ Ico 1 ((p - 1) * (q - 1) + 1),
      ∑ l ∈ range (x / r + 1), b p q l * Wt p q (x - l * r) d ≤ 0 := by
    intro d hd
    rw [mem_Ico] at hd
    have h1 := R_eq' hp hq hr hlt hqr hrg hz1 hz2 hrz hc0 hx hd.1 (by omega)
    have h2 := hR (x + 1 - d) (by omega) (by omega)
    rw [h1] at h2
    linarith
  have hsum := sum_nonpos key
  rw [sum_comm] at hsum
  have h3 : ∀ l ∈ range (x / r + 1),
      ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), b p q l * Wt p q (x - l * r) d
        = b p q l * Lam p q (x - l * r) := by
    intro l _
    rw [← mul_sum, sum_Wt' hp hq hlt.ne]
  rw [sum_congr rfl h3] at hsum
  exact hsum

/-! ### The sums `σ` -/

/-- The sum of `Λ(z - k r)` over `c ≤ k ≤ z / r`, `k ≡ c (mod p)`. -/
def sig (p q r z c : ℕ) : ℤ :=
  ∑ i ∈ range ((z / r - c) / p + 1), Lam p q (z - (c + p * i) * r)

/-- The summed inequality is `σ(c) - σ(c + 1)`. -/
lemma sig_step (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hr : 0 < r) {z c x : ℕ}
    (hx : x + c * r = z) (hc : c + 1 ≤ z / r) (hzq : z / r < q + c) :
    ∑ l ∈ range (x / r + 1), b p q l * Lam p q (x - l * r)
      = sig p q r z c - sig p q r z (c + 1) := by
  have hxr : x / r = z / r - c := by
    rw [← hx, Nat.add_mul_div_right _ _ hr, Nat.add_sub_cancel]
  have h1 : ∀ l ∈ range (x / r + 1), b p q l * Lam p q (x - l * r)
      = (if l % p = 0 then Lam p q (z - (c + l) * r) else 0)
        - (if l % p = 1 then Lam p q (z - (c + l) * r) else 0) := by
    intro l hl
    rw [mem_range] at hl
    rw [b, apq_lt_q hp hq hlt.ne (by omega : l < q), e,
      show x - l * r = z - (c + l) * r by rw [add_mul]; omega]
    split_ifs <;> ring
  have hA := sum_mod_zero p (fun l => Lam p q (z - (c + l) * r)) (z / r - c)
  have hB := sum_mod_one hp.two_le (fun l => Lam p q (z - (c + l) * r))
    (by omega : 1 ≤ z / r - c)
  rw [sum_congr rfl h1, sum_sub_distrib, hxr, hA, hB, sig, sig,
    show z / r - (c + 1) = z / r - c - 1 by omega]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show c + (p * i + 1) = c + 1 + p * i by ring]

/-- `σ(p) = σ(0) + 1`. -/
lemma sig_p (hp0 : 0 < p) {z : ℕ} (hpz : ¬ p ∣ z) (hqz : ¬ q ∣ z) (hh : p ≤ z / r) :
    sig p q r z p = sig p q r z 0 + 1 := by
  have h1 : (z / r - p) / p + 1 = z / r / p := by
    have h2 := Nat.sub_mul_div (z / r) p 1
    have h3 : 1 ≤ z / r / p := (Nat.le_div_iff_mul_le hp0).2 (by omega)
    rw [mul_one] at h2
    omega
  have e0 : Lam p q (z - (0 + p * 0) * r) = -1 := by
    rw [mul_zero, add_zero, zero_mul, Nat.sub_zero, Lam_unit hpz hqz]
  have es : sig p q r z 0
      = ∑ i ∈ range (z / r / p), Lam p q (z - (0 + p * (i + 1)) * r)
        + Lam p q (z - (0 + p * 0) * r) := by
    rw [sig, Nat.sub_zero, sum_range_succ']
  have ep : sig p q r z p = ∑ i ∈ range (z / r / p), Lam p q (z - (p + p * i) * r) := by
    rw [sig, h1]
  have h4 : ∀ i ∈ range (z / r / p),
      Lam p q (z - (p + p * i) * r) = Lam p q (z - (0 + p * (i + 1)) * r) :=
    fun i _ => by rw [show p + p * i = 0 + p * (i + 1) by ring]
  rw [es, ep, e0, sum_congr rfl h4]
  ring

/-! ### No nonnegative column between `p r` and `q r` -/

/-- **No nonnegative column.** Let `p r ≤ z < q r` with `z` prime to `pqr`, and `g < r`. Then
some `R_z(c) = ∑_{n<c} a_pqr(n) ψ_pqr(z - n)`, `0 < c ≤ z`, is negative. -/
theorem no_column (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) {z : ℕ} (hz1 : p * r ≤ z) (hz2 : z < q * r)
    (hpz : ¬ p ∣ z) (hqz : ¬ q ∣ z) (hrz : ¬ r ∣ z)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hr0 := hr.pos
  have hhp : p ≤ z / r := (Nat.le_div_iff_mul_le hr0).2 hz1
  have hhq : z / r < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hz2)
  have hhr : z / r * r ≤ z := Nat.div_mul_le_self z r
  -- the chain `σ(j) ≤ σ(k)` for `j ≤ k ≤ p`
  have step : ∀ c, c < p → sig p q r z c ≤ sig p q r z (c + 1) := by
    intro c hc
    have hcr : (c + 1) * r ≤ p * r := Nat.mul_le_mul_right r hc
    rw [add_one_mul] at hcr
    have h1 := Lam_ineq' hp hq hr hlt hqr hrg hz1 hz2 hrz hc (x := z - c * r) (by omega) hR
    rw [sig_step hp hq hlt hr0 (by omega : z - c * r + c * r = z) (by omega) (by omega)] at h1
    linarith
  have chain : ∀ j k, j ≤ k → k ≤ p → sig p q r z j ≤ sig p q r z k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hjk ih => intro hkp; exact le_trans (ih (by omega)) (step k (by omega))
  have top := sig_p hp.pos (r := r) hpz hqz hhp
  -- the class `A` with `p ∣ z - A r`
  have hpr : ¬ p ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hr).1 h; omega
  have hqr' : ¬ q ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq hr).1 h; omega
  have hr0' : (r : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpr
  have hz0' : (z : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpz
  obtain ⟨A, hAp, hA⟩ : ∃ A, A < p ∧ (A : ZMod p) * (r : ZMod p) = (z : ZMod p) := by
    refine ⟨((z : ZMod p) * (r : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0', mul_one]
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hA
      exact absurd hA.symm hz0'
    · exact h
  -- bounds and divisibility along the classes
  have hbound : ∀ c i, c ≤ z / r → i ≤ (z / r - c) / p → c + p * i ≤ z / r := by
    intro c i hc hi
    have h1 : p * i ≤ p * ((z / r - c) / p) := Nat.mul_le_mul_left p hi
    have h2 : p * ((z / r - c) / p) ≤ z / r - c := Nat.mul_div_le _ _
    omega
  have hle : ∀ k, k ≤ z / r → k * r ≤ z := fun k hk =>
    le_trans (Nat.mul_le_mul_right r hk) hhr
  have hpos : ∀ k, k ≤ z / r → 0 < z - k * r := by
    intro k hk
    have h1 := hle k hk
    have h2 : k * r ≠ z := fun he => hrz (Dvd.intro_left k he)
    omega
  have hdivA : ∀ i, A + p * i ≤ z / r → p ∣ z - (A + p * i) * r := by
    intro i hi
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub (hle _ hi)]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    rw [hA, sub_self]
  have hndiv : ∀ c, c < p → c ≠ A → ∀ i, c + p * i ≤ z / r → ¬ p ∣ z - (c + p * i) * r := by
    intro c hc hcA i hi hdvd
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub (hle _ hi)] at h0
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at h0
    rw [← hA, ← sub_mul] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have h2 : (A : ZMod p) = (c : ZMod p) := sub_eq_zero.1 h1
      have h3 : A % p = c % p := (ZMod.natCast_eq_natCast_iff A c p).1 h2
      rw [Nat.mod_eq_of_lt hAp, Nat.mod_eq_of_lt hc] at h3
      exact hcA h3.symm
    · exact hr0' h1
  have huniq : ∀ k k', k ≤ k' → k' ≤ z / r → q ∣ z - k * r → q ∣ z - k' * r → k = k' := by
    intro k k' hkk hk' h1 h2
    have hle1 := hle k' hk'
    have hle2 : k * r ≤ k' * r := Nat.mul_le_mul_right r hkk
    have h3 : q ∣ (z - k * r) - (z - k' * r) := Nat.dvd_sub h1 h2
    rw [show z - k * r - (z - k' * r) = (k' - k) * r by rw [Nat.sub_mul]; omega] at h3
    rcases (Nat.Prime.dvd_mul hq).1 h3 with h4 | h4
    · have := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
      omega
    · exact absurd h4 hqr'
  have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hq' : (p : ℤ) + 2 ≤ q := by
    have h1 := odd_of_prime_ge hp hp3
    have h2 := odd_of_prime_ge hq (by omega)
    have h3 : p + 2 ≤ q := by omega
    exact_mod_cast h3
  by_cases hcase : ∃ i, i ≤ (z / r - A) / p ∧ q ∣ z - (A + p * i) * r
  · -- some `z - k r` is divisible by `p q`: compare the classes `A - 1` and `A`
    obtain ⟨i0, hi0, hq0⟩ := hcase
    have hk0 := hbound A i0 (by omega) hi0
    have hF : ∀ i ∈ range ((z / r - A) / p + 1), Lam p q (z - (A + p * i) * r) ≤ (p : ℤ) - 1 := by
      intro i hi
      rw [mem_range] at hi
      have hk := hbound A i (by omega) (by omega)
      by_cases hqi : q ∣ z - (A + p * i) * r
      · rw [Lam_pq hp hq hlt.ne (hpos _ hk) (hdivA i hk) hqi]
        nlinarith
      · rw [Lam_p (hpos _ hk) (hdivA i hk) hqi]
    have hmem : i0 ∈ range ((z / r - A) / p + 1) := mem_range.2 (by omega)
    have hup : sig p q r z A
        ≤ ((p : ℤ) + q - p * q - 1) + ((z / r - A) / p : ℕ) * ((p : ℤ) - 1) := by
      rw [sig, ← add_sum_erase _ _ hmem, Lam_pq hp hq hlt.ne (hpos _ hk0) (hdivA i0 hk0) hq0]
      have h1 := sum_le_card_nsmul ((range ((z / r - A) / p + 1)).erase i0)
        (fun i => Lam p q (z - (A + p * i) * r)) ((p : ℤ) - 1)
        (fun i hi => hF i (mem_of_mem_erase hi))
      rw [card_erase_of_mem hmem, card_range, Nat.add_sub_cancel, nsmul_eq_mul] at h1
      linarith
    have hlow : -((((z / r - (A - 1)) / p : ℕ) : ℤ) + 1) ≤ sig p q r z (A - 1) := by
      have h1 := card_nsmul_le_sum (range ((z / r - (A - 1)) / p + 1))
        (fun i => Lam p q (z - (A - 1 + p * i) * r)) (-1) (fun i hi => by
          rw [mem_range] at hi
          have hk := hbound (A - 1) i (by omega) (by omega)
          exact Lam_ge hp hq (Or.inr (Or.inl (hndiv (A - 1) (by omega) (by omega) i hk))))
      rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
      rw [sig]
      linarith
    have hst := step (A - 1) (by omega)
    rw [show A - 1 + 1 = A by omega] at hst
    -- arithmetic
    have hu : p * ((z / r - A) / p) ≤ z / r - A := Nat.mul_div_le _ _
    have hw : p * ((z / r - (A - 1)) / p) ≤ z / r - (A - 1) := Nat.mul_div_le _ _
    have hu' : (p : ℤ) * ((z / r - A) / p : ℕ) ≤ (q : ℤ) - 2 := by
      have h1 : p * ((z / r - A) / p) ≤ q - 2 := by omega
      have h2 : 2 ≤ q := by omega
      have h3 : ((p * ((z / r - A) / p) : ℕ) : ℤ) ≤ ((q - 2 : ℕ) : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_sub h2] at h3
      push_cast at h3
      exact h3
    have hw' : (p : ℤ) * ((z / r - (A - 1)) / p : ℕ) ≤ (q : ℤ) - 1 := by
      have h1 : p * ((z / r - (A - 1)) / p) ≤ q - 1 := by omega
      have h2 : 1 ≤ q := by omega
      have h3 : ((p * ((z / r - (A - 1)) / p) : ℕ) : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub h2] at h3
      push_cast at h3
      exact h3
    have hU0 : (0 : ℤ) ≤ ((z / r - A) / p : ℕ) := Nat.cast_nonneg _
    have hW0 : (0 : ℤ) ≤ ((z / r - (A - 1)) / p : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hU0 (by linarith : (0 : ℤ) ≤ (p : ℤ) - 3),
      mul_nonneg hW0 (by linarith : (0 : ℤ) ≤ (p : ℤ) - 3),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (p : ℤ) - 3) (by linarith : (0 : ℤ) ≤ (q : ℤ) - 1)]
  · -- no `z - k r` in the class `A` is divisible by `q`
    push Not at hcase
    have hsA : (p : ℤ) - 1 ≤ sig p q r z A := by
      have hF : ∀ i ∈ range ((z / r - A) / p + 1),
          Lam p q (z - (A + p * i) * r) = (p : ℤ) - 1 := by
        intro i hi
        rw [mem_range] at hi
        have hk := hbound A i (by omega) (by omega)
        exact Lam_p (hpos _ hk) (hdivA i hk) (hcase i (by omega))
      have h1 := single_le_sum (f := fun i => Lam p q (z - (A + p * i) * r))
        (s := range ((z / r - A) / p + 1)) (fun i hi => by
          rw [hF i hi]; linarith) (mem_range.2 (Nat.succ_pos _))
      rw [hF 0 (mem_range.2 (Nat.succ_pos _))] at h1
      rw [sig]
      exact h1
    have hc1 := chain A p hAp.le le_rfl
    have hex : ∀ c, c < p → c ≠ A →
        ∃ i, i ≤ (z / r - c) / p ∧ q ∣ z - (c + p * i) * r := by
      intro c hc hcA
      have hc2 := chain 0 c (Nat.zero_le c) hc.le
      by_contra hno
      push Not at hno
      have h1 : sig p q r z c ≤ 0 := by
        rw [sig]
        refine sum_nonpos fun i hi => ?_
        rw [mem_range] at hi
        have hk := hbound c i (by omega) (by omega)
        exact Lam_le_zero (Or.inr ⟨hndiv c hc hcA i hk, hno i (by omega)⟩)
      linarith
    have two : ∀ c, c < p → c ≠ A → 0 < c → False := by
      intro c hc hcA hc0
      obtain ⟨i1, hi1, hq1⟩ := hex 0 (by omega) (by omega)
      obtain ⟨i2, hi2, hq2⟩ := hex c hc hcA
      have hk1 := hbound 0 i1 (Nat.zero_le _) hi1
      have hk2 := hbound c i2 (by omega) hi2
      have heq : 0 + p * i1 = c + p * i2 := by
        rcases Nat.le_total (0 + p * i1) (c + p * i2) with h | h
        · exact huniq _ _ h hk2 hq1 hq2
        · exact (huniq _ _ h hk1 hq2 hq1).symm
      have hd : p ∣ p * i2 + c := ⟨i1, by omega⟩
      have hd2 : p ∣ c := (Nat.dvd_add_right (Dvd.intro i2 rfl)).1 hd
      have := Nat.le_of_dvd hc0 hd2
      omega
    by_cases hA1' : A = 1
    · exact two 2 (by omega) (by omega) (by omega)
    · exact two 1 (by omega) (by omega) (by omega)

/-! ### Five primes -/

variable {s t : ℕ}

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, `p r < s < q r`.** For primes `3 ≤ p < q < r < s` with
`p r < s < q r` and a prime `t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` has a coefficient
of absolute value at least `2`. -/
theorem exists_coeff_two_of_wide (B : Base p q r s) (hs1 : p * r < s) (hs2 : s < q * r)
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
    have h1 : q * r ≤ p * (q * r) := Nat.le_mul_of_pos_left _ B.hp.pos
    rw [← mul_assoc] at h1
    omega
  have hps : ¬ p ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hs).1 h; omega
  have hqs : ¬ q ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hs).1 h; omega
  have hrs' : ¬ r ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hr B.hs).1 h; omega
  refine no_column B.hp B.hq B.hr hp3 hlt hqr hrg hs1.le hs2 hps hqs hrs' (fun c hc0 hcs => ?_)
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨N, hN⟩ := exists_coeff_of_at B ht ht1 hsm hc0 hcs hneg
  have := hflat N
  omega

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then `s > q r`,
`r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. -/
theorem of_flat_five (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    q * r < s ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1 := by
  obtain ⟨h1, h2, h3⟩ := Strip.of_flat_five' B ht ht1 hflat
  refine ⟨?_, h2, h3⟩
  by_contra hc
  have hlt := B.pq
  have hqr := B.qr
  have hne : s ≠ q * r := by
    intro he
    rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left q he.symm) with h | h
    · have := B.hr.two_le
      omega
    · have := B.rs
      omega
  have hpr : p * r < s := by
    rw [add_one_mul] at h1
    omega
  obtain ⟨N, hN⟩ := exists_coeff_two_of_wide B hpr (by omega) ht ht1
  have := hflat N
  omega

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `s > q r`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. There is no other case. -/
theorem covered (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ (q * r < s ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1) := by
  by_cases h : ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|
  · exact Or.inl h
  · push Not at h
    exact Or.inr (of_flat_five B ht ht1 (fun N => by have := h N; omega))

end Quinary.Column
