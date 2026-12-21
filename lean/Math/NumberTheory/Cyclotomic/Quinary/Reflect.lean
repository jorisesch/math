import Math.NumberTheory.Cyclotomic.Quinary.Groups

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the fourth prime away from the multiples of `pqr`

For primes `3 ≤ p < q < r < s` and a prime `t ≡ ±1 (mod pqrs)`: if `s mod pqr` lies in
`[(p - 1) r, pqr - (p - 1) r]`, then `Φ_pqrst` has a coefficient of absolute value at least `2`
(`exists_coeff_two_of_far`). There is no condition on `q` or on `r`, and `s` may be larger than
`pqr`.

* **Duality at degree `s`, every prime `s ∤ m`** (`short_at_mod`). For `0 < c ≤ s`,
  `∑_{n<c} ψ_ms(n) a_ms(s - n) = ∑_{n<c} a_m(n) ψ_m((s - n) mod m) - a_m(1)`.
  So a flat `Φ_pqrst` makes the column of `z = s mod pqr` nonnegative (`column_of_flat`).
* **Reflection** (`column_reflect`). For `0 < z < m`, if the column
  `R_z(c) = ∑_{n<c} a_m(n) ψ_m(z - n)`, `0 < c ≤ z`, is nonnegative, then so is the column of
  `m - z`. This is `Φ_m` palindromic, `ψ_m` anti-palindromic and `Φ_m ψ_m = X^m - 1`:
  `R_{m-z}(c) = R_z(φ(m) + 1 - c)`.
* **A column below `p r`** (`units_of_column`). If it is nonnegative, then
  `Λ(z) ≤ Λ(z - r) ≤ … ≤ Λ(z - h r) ≤ 0` with `h = ⌊z / r⌋`. So every `z - k r` is prime to
  `p q`, and `h ≤ p - 2`.

With `no_column` and `lt_qr_of_column` (applied to `z` and to `pqr - z`) this gives
`near_of_columns`, and `of_flat_five_near`: a flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` has
`s > pqr - (p - 1) r`, `s mod pqr` within `(p - 1) r` of `0` or of `pqr`,
`r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`.
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

/-! ### Duality at degree `s`, for every prime `s` -/

/-- `Φ_{ms}` at degree `s`. -/
lemma coeff_at_prime_mod {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) :
    (cyclotomic (m * s) ℤ).coeff s = - (psi m).coeff (s % m) + (cyclotomic m ℤ).coeff 1 := by
  have h := class_formula (M := m) hm hs hdiv 1 0 hs.pos
  rw [mul_one, add_zero] at h
  rw [h, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ hm,
    show (s * (1 - 0) + 0) % m = s % m by rw [Nat.sub_zero, mul_one, add_zero],
    show (s * (1 - 1) + 0) % m = 0 by simp, psi_coeff_zero hm]
  ring

/-- **Duality at degree `s`**, with no bound on `s`. -/
theorem short_at_mod {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) {c : ℕ}
    (hc0 : 0 < c) (hcs : c ≤ s) :
    ∑ n ∈ range c, (psi (m * s)).coeff n * (cyclotomic (m * s) ℤ).coeff (s - n)
      = ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff ((s - n) % m)
        - (cyclotomic m ℤ).coeff 1 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have hterm : ∀ n ∈ range c',
      (psi (m * s)).coeff (n + 1) * (cyclotomic (m * s) ℤ).coeff (s - (n + 1))
        = (cyclotomic m ℤ).coeff (n + 1) * (psi m).coeff ((s - (n + 1)) % m) := by
    intro n hn
    rw [mem_range] at hn
    rw [psi_mul_prime_coeff hm hs hdiv (by omega : n + 1 < s),
      coeff_lt_prime hm hs hdiv (by omega : s - (n + 1) < s)]
    ring
  rw [sum_congr rfl hterm, psi_mul_prime_coeff hm hs hdiv hs.pos, Nat.sub_zero,
    coeff_at_prime_mod hm hs hdiv, cyclotomic_coeff_zero ℤ hm]
  ring

/-! ### Reflection of a column -/

/-- A sum of a function that vanishes from `N` on, written over `range N`. -/
lemma sum_range_trunc (f : ℕ → ℤ) {N : ℕ} (h : ∀ n, N ≤ n → f n = 0) (c : ℕ) :
    ∑ n ∈ range c, f n = ∑ n ∈ range N, if n < c then f n else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro x hx
    rw [mem_filter, mem_range] at hx
    exact mem_range.2 hx.2
  · intro x hx hx'
    rw [mem_range] at hx
    rw [mem_filter, mem_range, not_and] at hx'
    refine h x ?_
    by_contra hc
    exact hx' (by omega) hx

/-- `Φ_m` is palindromic, coefficient by coefficient. -/
lemma cyclotomic_coeff_symm {m : ℕ} (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m.totient) :
    (cyclotomic m ℤ).coeff (m.totient - i) = (cyclotomic m ℤ).coeff i := by
  have h := congrArg (fun f => f.coeff i) (QuaternaryBound.cyclotomic_reverse m hm)
  simp only [coeff_reverse, natDegree_cyclotomic, revAt_le hi] at h
  exact h

/-- A whole column sums to zero: the coefficient of `X^w` in `Φ_m ψ_m = X^m - 1`. -/
lemma column_full {m : ℕ} (hm : 2 ≤ m) {w : ℕ} (hw0 : 0 < w) (hwm : w < m) :
    ∑ n ∈ range (w + 1), (cyclotomic m ℤ).coeff n * (psi m).coeff (w - n) = 0 := by
  have h := periodic_convolution hm (N := w) hw0
  rw [← h, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show w + 1 - 1 - j = w - j by omega, show w - (w - j) = j by omega,
    Nat.mod_eq_of_lt (by omega : j < m)]

/-- **Reflection.** If the column of `z` is nonnegative, so is the column of `m - z`. -/
theorem column_reflect {m z : ℕ} (hm : 2 ≤ m) (hz0 : 0 < z) (hzm : z < m)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic m ℤ).coeff n * (psi m).coeff (z - n)) :
    ∀ c, 0 < c → c ≤ m - z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic m ℤ).coeff n * (psi m).coeff (m - z - n) := by
  intro c hc0 hcz
  have hm0 : 0 < m := by omega
  have hDE := psi_natDegree hm0
  have hA0 : ∀ n, m.totient + 1 ≤ n → (cyclotomic m ℤ).coeff n = 0 := fun n hn =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega)
  have hsymm : ∀ i, i ≤ m.totient →
      (cyclotomic m ℤ).coeff (m.totient - i) = (cyclotomic m ℤ).coeff i :=
    fun i hi => cyclotomic_coeff_symm hm hi
  have hP0 : ∀ k, (psi m).natDegree < k → (psi m).coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt hk
  have hPs : ∀ i, i ≤ (psi m).natDegree →
      (psi m).coeff ((psi m).natDegree - i) = - (psi m).coeff i :=
    fun i hi => psi_coeff_symm hm hi
  generalize m.totient = D at hDE hA0 hsymm
  generalize (psi m).natDegree = E at hDE hP0 hPs
  -- the sum over `range (D + 1)`, reflected
  have hA : ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff (m - z - n)
      = ∑ n ∈ range (D + 1),
          if n < c then (cyclotomic m ℤ).coeff n * (psi m).coeff (m - z - n) else 0 :=
    sum_range_trunc _ (fun n hn => by rw [hA0 n hn, zero_mul]) c
  have hB : ∑ n ∈ range (D + 1),
        (if n < c then (cyclotomic m ℤ).coeff n * (psi m).coeff (m - z - n) else 0)
      = ∑ j ∈ range (D + 1), if D - j < c ∧ j ≤ z
          then - ((cyclotomic m ℤ).coeff j * (psi m).coeff (z - j)) else 0 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show D + 1 - 1 - j = D - j by omega]
    by_cases h1 : D - j < c
    · rw [if_pos h1, hsymm j (by omega)]
      by_cases h2 : j ≤ z
      · rw [if_pos ⟨h1, h2⟩, show m - z - (D - j) = E - (z - j) by omega,
          hPs (z - j) (by omega)]
        ring
      · rw [if_neg (fun h => h2 h.2), hP0 _ (by omega), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  rw [hA, hB]
  by_cases hK : D + 1 - c ≤ z
  · -- add the whole column of `z`, which is zero
    have hfull := column_full hm hz0 hzm
    have hF : ∑ n ∈ range (z + 1), (cyclotomic m ℤ).coeff n * (psi m).coeff (z - n)
        = ∑ j ∈ range (D + 1),
            if j < z + 1 then (cyclotomic m ℤ).coeff j * (psi m).coeff (z - j) else 0 :=
      sum_range_trunc _ (fun n hn => by rw [hA0 n hn, zero_mul]) (z + 1)
    have hG : ∑ n ∈ range (D + 1 - c), (cyclotomic m ℤ).coeff n * (psi m).coeff (z - n)
        = ∑ j ∈ range (D + 1),
            if j < D + 1 - c then (cyclotomic m ℤ).coeff j * (psi m).coeff (z - j) else 0 :=
      sum_range_trunc _ (fun n hn => by rw [hA0 n hn, zero_mul]) (D + 1 - c)
    have hsum : ∑ j ∈ range (D + 1), (if D - j < c ∧ j ≤ z
          then - ((cyclotomic m ℤ).coeff j * (psi m).coeff (z - j)) else 0)
        + ∑ j ∈ range (D + 1),
            (if j < z + 1 then (cyclotomic m ℤ).coeff j * (psi m).coeff (z - j) else 0)
        = ∑ j ∈ range (D + 1),
            if j < D + 1 - c then (cyclotomic m ℤ).coeff j * (psi m).coeff (z - j) else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      by_cases h1 : j ≤ z
      · by_cases h2 : D - j < c
        · rw [if_pos ⟨h2, h1⟩, if_pos (by omega), if_neg (by omega)]
          ring
        · rw [if_neg (fun h => h2 h.1), if_pos (by omega), if_pos (by omega)]
          ring
      · rw [if_neg (fun h => h1 h.2), if_neg (by omega), if_neg (by omega)]
        ring
    rw [← hF, hfull, add_zero, ← hG] at hsum
    rw [hsum]
    rcases Nat.eq_zero_or_pos (D + 1 - c) with h0 | h0
    · rw [h0, sum_range_zero]
    · exact hR _ h0 hK
  · refine le_of_eq (Eq.symm (sum_eq_zero fun j hj => ?_))
    rw [mem_range] at hj
    rw [if_neg (by omega)]

variable {p q r : ℕ}

/-! ### A nonnegative column below `p r` -/

/-- `T(α)` when `⌊z / r⌋ < p`: two terms. -/
lemma Tc_low (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hr : 0 < r) {z α : ℕ}
    (hzp : z / r < p) (hα : α ≤ z / r) :
    Tc p q r z α = Lam p q (z - α * r)
      - (if α + 1 ≤ z / r then Lam p q (z - (α + 1) * r) else 0) := by
  have h2 := hp.two_le
  rw [Tc_k hr hα]
  have h1 : ∀ k ∈ range (z / r + 1),
      (if α ≤ k then b p q (k - α) * Lam p q (z - k * r) else 0)
        = (if k = α then Lam p q (z - k * r) else 0)
          - (if k = α + 1 then Lam p q (z - k * r) else 0) := by
    intro k hk
    rw [mem_range] at hk
    by_cases h : α ≤ k
    · rw [if_pos h, b, apq_lt_q hp hq hlt.ne (by omega : k - α < q), Quinary.e,
        Nat.mod_eq_of_lt (by omega : k - α < p)]
      by_cases h0 : k = α
      · rw [if_pos (by omega), if_neg (by omega), if_pos h0, if_neg (by omega)]
        ring
      · by_cases h1 : k = α + 1
        · rw [if_neg (by omega), if_pos (by omega), if_neg h0, if_pos h1]
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg h0, if_neg h1]
          ring
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), sub_zero]
  rw [sum_congr rfl h1, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega))]
  congr 1
  by_cases h : α + 1 ≤ z / r
  · rw [if_pos (mem_range.2 (by omega)), if_pos h]
  · rw [if_neg (by rw [mem_range]; omega), if_neg h]

/-- **A nonnegative column below `p r`.** Then `z < (p - 1) r` and every `z - k r` is prime
to `p q`. -/
theorem units_of_column (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) {z : ℕ} (hz : z < p * r)
    (hpz : ¬ p ∣ z) (hqz : ¬ q ∣ z) (hrz : ¬ r ∣ z)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)) :
    z < (p - 1) * r ∧ ∀ k, k * r ≤ z → ¬ p ∣ z - k * r ∧ ¬ q ∣ z - k * r := by
  have : Fact p.Prime := ⟨hp⟩
  have hr0 := hr.pos
  have h2 := hp.two_le
  have hhp : z / r < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hz)
  have hhr : z / r * r ≤ z := Nat.div_mul_le_self z r
  have hle : ∀ k, k ≤ z / r → k * r ≤ z := fun k hk =>
    le_trans (Nat.mul_le_mul_right r hk) hhr
  have hpos : ∀ k, k ≤ z / r → 0 < z - k * r := by
    intro k hk
    have h1 := hle k hk
    have h2 : k * r ≠ z := fun he => hrz (Dvd.intro_left k he)
    omega
  have hT : ∀ α, α ≤ z / r → Tc p q r z α ≤ 0 := by
    intro α hα
    have h1 := Lam_ineq_all hp hq hr hlt hqr hrg hrz (hle α hα) hR
    rw [psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos (by omega)] at h1
    linarith
  have step : ∀ α, α + 1 ≤ z / r → Lam p q (z - α * r) ≤ Lam p q (z - (α + 1) * r) := by
    intro α hα
    have h1 := hT α (by omega)
    rw [Tc_low hp hq hlt hr0 hhp (by omega), if_pos hα] at h1
    linarith
  have top : Lam p q (z - z / r * r) ≤ 0 := by
    have h1 := hT (z / r) le_rfl
    rw [Tc_low hp hq hlt hr0 hhp le_rfl, if_neg (by omega), sub_zero] at h1
    exact h1
  have chain : ∀ j k, j ≤ k → k ≤ z / r → Lam p q (z - j * r) ≤ Lam p q (z - k * r) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hjk ih => intro hk; exact le_trans (ih (by omega)) (step k hk)
  have h0 : Lam p q (z - 0 * r) = -1 := by rw [zero_mul, Nat.sub_zero, Lam_unit hpz hqz]
  have hunit : ∀ k, k ≤ z / r → ¬ p ∣ z - k * r ∧ ¬ q ∣ z - k * r := by
    intro k hk
    have hlo := chain 0 k (Nat.zero_le k) hk
    have hhi := le_trans (chain k (z / r) hk le_rfl) top
    rw [h0] at hlo
    have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    by_cases h1 : p ∣ z - k * r
    · by_cases h3 : q ∣ z - k * r
      · rw [Lam_pq hp hq hlt.ne (hpos k hk) h1 h3] at hlo
        nlinarith
      · rw [Lam_p (hpos k hk) h1 h3] at hhi
        linarith
    · by_cases h3 : q ∣ z - k * r
      · rw [Lam_q (hpos k hk) h1 h3] at hhi
        linarith
      · exact ⟨h1, h3⟩
  refine ⟨?_, fun k hk => hunit k ((Nat.le_div_iff_mul_le hr0).2 hk)⟩
  -- `⌊z / r⌋ = p - 1` would give a multiple of `p` among the `z - k r`
  by_contra hc
  rw [not_lt] at hc
  have hh : p - 1 ≤ z / r := (Nat.le_div_iff_mul_le hr0).2 hc
  have hpr : ¬ p ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hr).1 h; omega
  have hr0' : (r : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpr
  obtain ⟨A, hAp, hA⟩ : ∃ A, A < p ∧ (A : ZMod p) * (r : ZMod p) = (z : ZMod p) := by
    refine ⟨((z : ZMod p) * (r : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0', mul_one]
  have hAh : A ≤ z / r := by omega
  refine (hunit A hAh).1 ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
  rw [Nat.cast_sub (hle A hAh), Nat.cast_mul, hA, sub_self]

/-- **Both columns.** If the column of `z` is nonnegative (`z` prime to `pqr`), then `z` is
within `(p - 1) r` of `0` or of `pqr`. -/
theorem near_of_columns (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p)
    (hlt : p < q) (hqr : q < r) (hrg : (p - 1) * (q - 1) < r) {z : ℕ} (hzm : z < p * q * r)
    (hpz : ¬ p ∣ z) (hqz : ¬ q ∣ z) (hrz : ¬ r ∣ z)
    (hR : ∀ c, 0 < c → c ≤ z → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (z - n)) :
    z < (p - 1) * r ∨ p * q * r - (p - 1) * r < z := by
  have hm : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hz0 : 0 < z := Nat.pos_of_ne_zero (fun h => hpz (h ▸ dvd_zero p))
  have hR' := column_reflect hm hz0 hzm hR
  have hpm : p ∣ p * q * r := ⟨q * r, mul_assoc p q r⟩
  have hqm : q ∣ p * q * r := ⟨p * r, by ring⟩
  have hrm : r ∣ p * q * r := Dvd.intro_left (p * q) rfl
  have hback : p * q * r - (p * q * r - z) = z := by omega
  have hpz' : ¬ p ∣ p * q * r - z := fun h => hpz (by
    have := Nat.dvd_sub hpm h; rwa [hback] at this)
  have hqz' : ¬ q ∣ p * q * r - z := fun h => hqz (by
    have := Nat.dvd_sub hqm h; rwa [hback] at this)
  have hrz' : ¬ r ∣ p * q * r - z := fun h => hrz (by
    have := Nat.dvd_sub hrm h; rwa [hback] at this)
  -- each of `z`, `pqr - z` is below `p r` or at least `(p - 1) q r`
  have key : ∀ w, ¬ p ∣ w → ¬ q ∣ w → ¬ r ∣ w →
      (∀ c, 0 < c → c ≤ w → 0 ≤ ∑ n ∈ range c,
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (w - n)) →
      w < p * r ∨ (p - 1) * q * r ≤ w := by
    intro w h1 h2 h3 h4
    by_contra hc
    rw [not_or, not_lt, not_le] at hc
    have h5 := lt_qr_of_column hp hq hr hp3 hlt hqr hrg hc.2 h1 h2 h3 h4
    exact no_column hp hq hr hp3 hlt hqr hrg hc.1 h5 h1 h2 h3 h4
  rcases key z hpz hqz hrz hR with h1 | h1
  · exact Or.inl (units_of_column hp hq hr hlt hqr hrg h1 hpz hqz hrz hR).1
  · rcases key (p * q * r - z) hpz' hqz' hrz' hR' with h2 | h2
    · have := (units_of_column hp hq hr hlt hqr hrg h2 hpz' hqz' hrz' hR').1
      right
      omega
    · exfalso
      have h3 : (p + 1) * (q * r) ≤ (p - 1 + (p - 1)) * (q * r) :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : 0 < q * r := Nat.mul_pos hq.pos hr.pos
      rw [add_mul (p - 1) (p - 1), add_one_mul, ← mul_assoc, ← mul_assoc] at h3
      omega

/-! ### Five primes -/

variable {s t : ℕ}

/-- **From three primes to five, every `s`.** A flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` makes
the column of `z = s mod pqr` nonnegative. -/
theorem column_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    ∀ c, 0 < c → c ≤ s % (p * q * r) → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s % (p * q * r) - n) := by
  intro c hc0 hcz
  have hm := B.m'_ge
  have hzs : s % (p * q * r) ≤ s := Nat.mod_le _ _
  have hzm : s % (p * q * r) < p * q * r := Nat.mod_lt _ (by omega)
  have hdm := Nat.mod_add_div s (p * q * r)
  by_contra hneg
  rw [not_le] at hneg
  have hdeg := B.s_le_deg_psi
  have ha1 : (cyclotomic (p * q * r) ℤ).coeff 1 = 1 := B.apqr_small (by have := B.p3; omega)
  have hsum : ∑ n ∈ range c,
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff ((s - n) % (p * q * r))
      = ∑ n ∈ range c,
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s % (p * q * r) - n) := by
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [show s - n = s % (p * q * r) - n + p * q * r * (s / (p * q * r)) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hST : ShortTwo (p * q * r * s) s := by
    refine ⟨s - c, c, hc0, by omega, ?_⟩
    rw [show s - c + c = s by omega, short_at_mod hm B.hs B.sdiv hc0 (by omega), hsum, ha1,
      le_abs']
    left
    linarith
  obtain ⟨N, hN⟩ := hST.exists_coeff B.m_ge ht (t_ndvd B ht ht1) ht1 B.s_le_m (by omega)
  have := hflat N
  omega

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: `s` away from the multiples of `pqr`.** For primes
`3 ≤ p < q < r < s` with `(p - 1) r ≤ s mod pqr ≤ pqr - (p - 1) r` and a prime
`t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` has a coefficient of absolute value at least
`2`. -/
theorem exists_coeff_two_of_far (B : Base p q r s) (hs1 : (p - 1) * r ≤ s % (p * q * r))
    (hs2 : s % (p * q * r) ≤ p * q * r - (p - 1) * r) (ht : t.Prime)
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
  have hm := B.m'_ge
  have hrH := r_gt_of_flat B ht ht1 hflat
  have hg := g_add p B.hq.pos
  have hrg : (p - 1) * (q - 1) < r := by omega
  have hpm : p ∣ p * q * r := ⟨q * r, mul_assoc p q r⟩
  have hqm : q ∣ p * q * r := ⟨p * r, by ring⟩
  have hrm : r ∣ p * q * r := Dvd.intro_left (p * q) rfl
  have hps : ¬ p ∣ s % (p * q * r) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hs).1 ((Nat.dvd_mod_iff hpm).1 h); omega
  have hqs : ¬ q ∣ s % (p * q * r) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hs).1 ((Nat.dvd_mod_iff hqm).1 h); omega
  have hrs' : ¬ r ∣ s % (p * q * r) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hr B.hs).1 ((Nat.dvd_mod_iff hrm).1 h); omega
  have hzm : s % (p * q * r) < p * q * r := Nat.mod_lt _ (by omega)
  have hR := column_of_flat B ht ht1 hflat
  rcases near_of_columns B.hp B.hq B.hr hp3 hlt hqr hrg hzm hps hqs hrs' hR with h | h <;> omega

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then
`s > pqr - (p - 1) r`, `s mod pqr` is within `(p - 1) r` of `0` or of `pqr`,
`r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. -/
theorem of_flat_five_near (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    p * q * r - (p - 1) * r < s
      ∧ (s % (p * q * r) < (p - 1) * r ∨ p * q * r - (p - 1) * r < s % (p * q * r))
      ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1 := by
  obtain ⟨h1, h2, h3⟩ := of_flat_five_mid B ht ht1 hflat
  have hnear : s % (p * q * r) < (p - 1) * r ∨ p * q * r - (p - 1) * r < s % (p * q * r) := by
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    obtain ⟨N, hN⟩ := exists_coeff_two_of_far B hc.1 hc.2 ht ht1
    have := hflat N
    omega
  refine ⟨?_, hnear, h2, h3⟩
  have hzs : s % (p * q * r) ≤ s := Nat.mod_le _ _
  rcases Nat.lt_or_ge s (p * q * r) with hsm | hsm
  · rw [Nat.mod_eq_of_lt hsm] at hnear
    have hqr1 : (p - 1) * r ≤ (p - 1) * q * r := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left r B.hq.pos)
    omega
  · omega

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `s > pqr - (p - 1) r`, `s mod pqr` is within `(p - 1) r` of `0` or of `pqr`,
`r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. There is no other case. -/
theorem covered_near (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ (p * q * r - (p - 1) * r < s
        ∧ (s % (p * q * r) < (p - 1) * r ∨ p * q * r - (p - 1) * r < s % (p * q * r))
        ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1) := by
  by_cases h : ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|
  · exact Or.inl h
  · push Not at h
    exact Or.inr (of_flat_five_near B ht ht1 (fun N => by have := h N; omega))

end Quinary.Column
